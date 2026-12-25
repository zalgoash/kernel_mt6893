// SPDX-License-Identifier: GPL-2.0
/*
 * Copyright (c) 2019 MediaTek Inc.
 */

#include "btmtk_main.h"
#include "btmtk_chip_if.h"
#include "btmtk_fw_log.h"
#include "btmtk_dbg_tp_evt_if.h"
#include <linux/miscdevice.h>
#include <linux/mutex.h>
#include <net/bluetooth/hci_core.h>

MODULE_LICENSE("Dual BSD/GPL");

#if (USE_DEVICE_NODE == 1)

/*******************************************************************************
*                                 M A C R O S
********************************************************************************
*/
#define BT_DRIVER_NAME      "mtk_bt_chrdev"
#define BT_DRIVER_NODE_NAME "stpbt"

/*******************************************************************************
*                              C O N S T A N T S
********************************************************************************
*/
#define BT_BUFFER_SIZE				(2048)
#define FTRACE_STR_LOG_SIZE			(256)
#define COMBO_IOC_MAGIC				0xb0
#define COMBO_IOCTL_BT_HOST_DEBUG	_IOW(COMBO_IOC_MAGIC, 4, void*)
#define COMBO_IOCTL_BT_INTTRX		_IOW(COMBO_IOC_MAGIC, 5, void*)
#define IOCTL_BT_HOST_DEBUG_BUF_SIZE	(32)
#define IOCTL_BT_HOST_INTTRX_SIZE		(128)

/*******************************************************************************
*                             D A T A   T Y P E S
********************************************************************************
*/
enum chip_reset_state {
	CHIP_RESET_NONE,
	CHIP_RESET_START,
	CHIP_RESET_END,
	CHIP_RESET_NOTIFIED
};

/*******************************************************************************
*                            P U B L I C   D A T A
********************************************************************************
*/

/*******************************************************************************
*                           P R I V A T E   D A T A
********************************************************************************
*/
static int32_t BT_devs = 1;
static int32_t BT_major = 192;
module_param(BT_major, uint, 0);
static struct cdev BT_cdev;
static struct class *BT_class;
static struct device *BT_dev;

static uint8_t i_buf[BT_BUFFER_SIZE]; /* Input buffer for read */
static uint8_t o_buf[BT_BUFFER_SIZE]; /* Output buffer for write */
static uint8_t ioc_buf[IOCTL_BT_HOST_INTTRX_SIZE];

extern struct btmtk_dev *g_sbdev;
extern bool g_bt_trace_pt;
extern struct btmtk_btif_dev g_btif_dev;
extern void bthost_debug_init(void);
extern void bthost_debug_save(uint32_t id, uint32_t value, char* desc);
static struct semaphore wr_mtx, rd_mtx;
static struct bt_wake_lock bt_wakelock;
/* Wait queue for poll and read */
static wait_queue_head_t inq;
static DECLARE_WAIT_QUEUE_HEAD(BT_wq);
static int32_t flag;
static int32_t bt_ftrace_flag;
/*
 * Reset flag for whole chip reset scenario, to indicate reset status:
 *   0 - normal, no whole chip reset occurs
 *   1 - reset start
 *   2 - reset end, have not sent Hardware Error event yet
 *   3 - reset end, already sent Hardware Error event
 */
static uint32_t rstflag = CHIP_RESET_NONE;
static uint8_t HCI_EVT_HW_ERROR[] = {0x04, 0x10, 0x01, 0x00};
static loff_t rd_offset;

/*******************************************************************************
*                              F U N C T I O N S
********************************************************************************
*/

static int32_t ftrace_print(const uint8_t *str, ...)
{
#ifdef BT_CONFIG_TRACING
	va_list args;
	uint8_t temp_string[FTRACE_STR_LOG_SIZE];

	if (bt_ftrace_flag) {
		va_start(args, str);
		if (vsnprintf(temp_string, FTRACE_STR_LOG_SIZE, str, args) < 0)
			BTMTK_INFO("%s: vsnprintf error", __func__);
		va_end(args);
		trace_printk("%s\n", temp_string);
	}
#endif
	return 0;
}

static size_t bt_report_hw_error(uint8_t *buf, size_t count, loff_t *f_pos)
{
	size_t bytes_rest, bytes_read;

	if (*f_pos == 0)
		BTMTK_INFO("Send Hardware Error event to stack to restart Bluetooth");

	bytes_rest = sizeof(HCI_EVT_HW_ERROR) - *f_pos;
	bytes_read = count < bytes_rest ? count : bytes_rest;
	memcpy(buf, HCI_EVT_HW_ERROR + *f_pos, bytes_read);
	*f_pos += bytes_read;

	return bytes_read;
}

static void bt_state_cb(u_int8_t state)
{
	switch (state) {

	case FUNC_ON:
		rstflag = CHIP_RESET_NONE;
		break;
	case RESET_START:
		rstflag = CHIP_RESET_START;
		break;
	case FUNC_OFF:
		if (rstflag != CHIP_RESET_START) {
			rstflag = CHIP_RESET_NONE;
			break;
		}
	case RESET_END:
		rstflag = CHIP_RESET_END;
		rd_offset = 0;
		flag = 1;
		wake_up_interruptible(&inq);
		wake_up(&BT_wq);
		break;
	default:
		break;
	}
	return;
}

static void BT_event_cb(void)
{
	ftrace_print("%s get called", __func__);

	/*
	 * Hold wakelock for 100ms to avoid system enter suspend in such case:
	 *   FW has sent data to host, STP driver received the data and put it
	 *   into BT rx queue, then send sleep command and release wakelock as
	 *   quick sleep mechanism for low power, BT driver will wake up stack
	 *   hci thread stuck in poll or read.
	 *   But before hci thread comes to read data, system enter suspend,
	 *   hci command timeout timer keeps counting during suspend period till
	 *   expires, then the RTC interrupt wakes up system, command timeout
	 *   handler is executed and meanwhile the event is received.
	 *   This will false trigger FW assert and should never happen.
	 */
	bt_hold_wake_lock_timeout(&bt_wakelock, 100);

	/*
	 * Finally, wake up any reader blocked in poll or read
	 */
	flag = 1;
	wake_up_interruptible(&inq);
	wake_up(&BT_wq);
	ftrace_print("%s wake_up triggered", __func__);
}


static DEFINE_MUTEX(ioc_mtx);

#define BT_RAW_RX_QUEUE_MAX	(128)
static struct hci_dev *bt_mon_hdev;
static struct sk_buff_head bt_raw_rx_q;
static DECLARE_WAIT_QUEUE_HEAD(bt_raw_wq);
static atomic_t bt_raw_open_cnt = ATOMIC_INIT(0);
static bool bt_raw_registered;

static int bt_mon_dummy_open(struct hci_dev *hdev)
{
	/* Never power on or touch soc3_0 hardware from hci_power_on */
	return -ENODEV;
}

static int bt_mon_dummy_close(struct hci_dev *hdev) { return 0; }
static int bt_mon_dummy_flush(struct hci_dev *hdev) { return 0; }
static int bt_mon_dummy_send(struct hci_dev *hdev, struct sk_buff *skb)
{
	kfree_skb(skb);
	return -EOPNOTSUPP;
}

void btmtk_raw_tap_tx(const uint8_t *buf, uint32_t count)
{
	struct sk_buff *skb;

	if (!bt_mon_hdev || !buf || count <= 1)
		return;

	skb = alloc_skb(count - 1, GFP_ATOMIC);
	if (!skb)
		return;

	hci_skb_pkt_type(skb) = buf[0];
	bt_cb(skb)->incoming = 0;
	memcpy(skb_put(skb, count - 1), buf + 1, count - 1);
	hci_send_to_monitor(bt_mon_hdev, skb);
	kfree_skb(skb);
}

void btmtk_raw_tap_rx(struct sk_buff *skb)
{
	struct sk_buff *cskb;

	if (!skb || skb->len == 0)
		return;

	if (bt_mon_hdev) {
		bt_cb(skb)->incoming = 1;
		hci_send_to_monitor(bt_mon_hdev, skb);
	}

	if (atomic_read(&bt_raw_open_cnt) > 0) {
		if (skb_queue_len(&bt_raw_rx_q) >= BT_RAW_RX_QUEUE_MAX)
			kfree_skb(skb_dequeue(&bt_raw_rx_q));

		cskb = alloc_skb(skb->len + 1, GFP_ATOMIC);
		if (cskb) {
			*(uint8_t *)skb_put(cskb, 1) = hci_skb_pkt_type(skb);
			memcpy(skb_put(cskb, skb->len), skb->data, skb->len);
			skb_queue_tail(&bt_raw_rx_q, cskb);
			wake_up_interruptible(&bt_raw_wq);
		}
	}
}

static int bt_raw_open(struct inode *inode, struct file *file)
{
	atomic_inc(&bt_raw_open_cnt);
	return 0;
}

static int bt_raw_release(struct inode *inode, struct file *file)
{
	if (atomic_dec_and_test(&bt_raw_open_cnt))
		skb_queue_purge(&bt_raw_rx_q);
	return 0;
}

static unsigned int bt_raw_poll(struct file *filp, poll_table *wait)
{
	unsigned int mask = POLLOUT | POLLWRNORM;

	poll_wait(filp, &bt_raw_wq, wait);
	if (!skb_queue_empty(&bt_raw_rx_q))
		mask |= POLLIN | POLLRDNORM;
	return mask;
}

static ssize_t bt_raw_read(struct file *filp, char __user *buf,
			   size_t count, loff_t *f_pos)
{
	struct sk_buff *skb;
	ssize_t len;
	int ret;

	for (;;) {
		skb = skb_dequeue(&bt_raw_rx_q);
		if (skb)
			break;
		if (filp->f_flags & O_NONBLOCK)
			return -EAGAIN;
		ret = wait_event_interruptible(bt_raw_wq, !skb_queue_empty(&bt_raw_rx_q));
		if (ret)
			return ret;
	}

	if (count < skb->len) {
		skb_queue_head(&bt_raw_rx_q, skb);
		return -EMSGSIZE;
	}

	len = skb->len;
	if (copy_to_user(buf, skb->data, len))
		len = -EFAULT;
	kfree_skb(skb);
	return len;
}

static ssize_t bt_raw_write(struct file *filp, const char __user *buf,
			    size_t count, loff_t *f_pos)
{
	struct btmtk_btif_dev *cif_dev;
	uint8_t *tmp;
	int ret;

	if (!g_sbdev || !g_sbdev->hdev || !g_sbdev->cif_dev)
		return -ENODEV;
	if (rstflag != CHIP_RESET_NONE)
		return -EIO;
	cif_dev = (struct btmtk_btif_dev *)g_sbdev->cif_dev;
	if (cif_dev->bt_state != FUNC_ON)
		return -ENETDOWN;
	if (count < 2 || count > BT_BUFFER_SIZE)
		return -EINVAL;

	tmp = kmalloc(count, GFP_KERNEL);
	if (!tmp)
		return -ENOMEM;
	if (copy_from_user(tmp, buf, count)) {
		kfree(tmp);
		return -EFAULT;
	}
	if (tmp[0] != HCI_COMMAND_PKT && tmp[0] != HCI_ACLDATA_PKT &&
	    tmp[0] != HCI_SCODATA_PKT) {
		kfree(tmp);
		return -EINVAL;
	}

	ret = btmtk_send_data(g_sbdev->hdev, tmp, count);
	kfree(tmp);
	return ret < 0 ? ret : (ssize_t)count;
}

static const struct file_operations bt_raw_fops = {
	.owner = THIS_MODULE,
	.open = bt_raw_open,
	.release = bt_raw_release,
	.read = bt_raw_read,
	.write = bt_raw_write,
	.poll = bt_raw_poll,
};

static struct miscdevice bt_raw_miscdev = {
	.minor = MISC_DYNAMIC_MINOR,
	.name = "bt_raw",
	.fops = &bt_raw_fops,
	.mode = 0600,
};

static unsigned int BT_poll(struct file *filp, poll_table *wait)
{
	uint32_t mask = 0;

	//bt_dbg_tp_evt(TP_ACT_POLL, 0, 0, NULL);
	if ((!btmtk_rx_data_valid() && rstflag == CHIP_RESET_NONE) ||
	    (rstflag == CHIP_RESET_START) || (rstflag == CHIP_RESET_NOTIFIED)) {
		/*
		 * BT RX queue is empty, or whole chip reset start, or already sent Hardware Error event
		 * for whole chip reset end, add to wait queue.
		 */
		poll_wait(filp, &inq, wait);
		/*
		 * Check if condition changes before poll_wait return, in case of
		 * wake_up_interruptible is called before add_wait_queue, otherwise,
		 * do_poll will get into sleep and never be waken up until timeout.
		 */
		if (!((!btmtk_rx_data_valid() && rstflag == CHIP_RESET_NONE) ||
		      (rstflag == CHIP_RESET_START) || (rstflag == CHIP_RESET_NOTIFIED)))
			mask |= POLLIN | POLLRDNORM;	/* Readable */
	} else {
		/* BT RX queue has valid data, or whole chip reset end, have not sent Hardware Error event yet */
		mask |= POLLIN | POLLRDNORM;	/* Readable */
	}

	/* Do we need condition here? */
	mask |= POLLOUT | POLLWRNORM;	/* Writable */
	ftrace_print("%s: return mask = 0x%04x", __func__, mask);

	return mask;
}

static ssize_t __bt_write(uint8_t *buf, size_t count, uint32_t flags)
{
	int32_t retval = 0;

	if (g_bt_trace_pt)
		bt_dbg_tp_evt(TP_ACT_WR_IN, 0, count, buf);
	retval = btmtk_send_data(g_sbdev->hdev, buf, count);

	if (retval < 0)
		BTMTK_ERR("bt_core_send_data failed, retval %d", retval);
	else if (retval == 0) {
		/*
		  * TX queue cannot be digested in time and no space is available for write.
		  *
		  * If nonblocking mode, return -EAGAIN to let user retry,
		  * native program should not call write with no delay.
		  */
		if (flags & O_NONBLOCK) {
			BTMTK_WARN("Non-blocking write, no space is available!");
			retval = -EAGAIN;
		} else {
			/*TODO: blocking write case */
		}
	} else
		BTMTK_DBG("Write bytes %d/%zd", retval, count);

	return retval;
}

static ssize_t BT_write_iter(struct kiocb *iocb, struct iov_iter *from)
{
	ssize_t retval = 0;
	size_t count = iov_iter_count(from);

	ftrace_print("%s get called, count %zd", __func__, count);
	down(&wr_mtx);

	BTMTK_DBG("count %zd", count);

	if (rstflag != CHIP_RESET_NONE) {
		BTMTK_ERR("whole chip reset occurs! rstflag=%d", rstflag);
		retval = -EIO;
		goto OUT;
	}

	if (count > 0) {
		if (count > BT_BUFFER_SIZE) {
			BTMTK_WARN("Shorten write count from %zd to %d", count, BT_BUFFER_SIZE);
			count = BT_BUFFER_SIZE;
		}

		if (copy_from_iter(o_buf, count, from) != count) {
			retval = -EFAULT;
			goto OUT;
		}

		retval = __bt_write(o_buf, count, iocb->ki_filp->f_flags);
	}

OUT:
	up(&wr_mtx);
	return retval;
}

static ssize_t BT_write(struct file *filp, const char __user *buf, size_t count, loff_t *f_pos)
{
	ssize_t retval = 0;

	ftrace_print("%s get called, count %zd", __func__, count);
	down(&wr_mtx);

	BTMTK_DBG("count %zd pos %lld", count, *f_pos);

	if (rstflag != CHIP_RESET_NONE) {
		BTMTK_ERR("whole chip reset occurs! rstflag=%d", rstflag);
		retval = -EIO;
		goto OUT;
	}

	if (count > 0) {
		if (count > BT_BUFFER_SIZE) {
			BTMTK_WARN("Shorten write count from %zd to %d", count, BT_BUFFER_SIZE);
			count = BT_BUFFER_SIZE;
		}

		if (copy_from_user(o_buf, buf, count)) {
			retval = -EFAULT;
			goto OUT;
		}

		retval = __bt_write(o_buf, count, filp->f_flags);
	}

OUT:
	up(&wr_mtx);
	return retval;
}

static ssize_t BT_read(struct file *filp, char __user *buf, size_t count, loff_t *f_pos)
{
	ssize_t retval = 0;

	if (g_bt_trace_pt)
		bt_dbg_tp_evt(TP_ACT_RD_IN, 0, count, NULL);
	ftrace_print("%s get called, count %zd", __func__, count);
	down(&rd_mtx);

	BTMTK_DBG("%s: count %zd pos %lld", __func__, count, *f_pos);

	if (rstflag != CHIP_RESET_NONE) {
		while (rstflag != CHIP_RESET_END && rstflag != CHIP_RESET_NONE) {
			/*
			 * If nonblocking mode, return -EIO directly.
			 * O_NONBLOCK is specified during open().
			 */
			if (filp->f_flags & O_NONBLOCK) {
				BTMTK_ERR("Non-blocking read, whole chip reset occurs! rstflag=%d", rstflag);
				retval = -EIO;
				goto OUT;
			}

			wait_event(BT_wq, flag != 0);
			flag = 0;
		}
		/*
		 * Reset end, send Hardware Error event to stack only once.
		 * To avoid high frequency read from stack before process is killed, set rstflag to 3
		 * to block poll and read after Hardware Error event is sent.
		 */
		retval = bt_report_hw_error(i_buf, count, &rd_offset);
		if (rd_offset == sizeof(HCI_EVT_HW_ERROR)) {
			rd_offset = 0;
			rstflag = CHIP_RESET_NOTIFIED;
		}

		if (copy_to_user(buf, i_buf, retval)) {
			retval = -EFAULT;
			if (rstflag == CHIP_RESET_NOTIFIED)
				rstflag = CHIP_RESET_END;
		}

		goto OUT;
	}

	if (count > BT_BUFFER_SIZE) {
		BTMTK_WARN("Shorten read count from %zd to %d", count, BT_BUFFER_SIZE);
		count = BT_BUFFER_SIZE;
	}

	do {
		retval = btmtk_receive_data(g_sbdev->hdev, i_buf, count);
		if (retval < 0) {
			BTMTK_ERR("bt_core_receive_data failed, retval %d", retval);
			goto OUT;
		} else if (retval == 0) { /* Got nothing, wait for RX queue's signal */
			/*
			 * If nonblocking mode, return -EAGAIN to let user retry.
			 * O_NONBLOCK is specified during open().
			 */
			if (filp->f_flags & O_NONBLOCK) {
				BTMTK_ERR("Non-blocking read, no data is available!");
				retval = -EAGAIN;
				goto OUT;
			}

			wait_event(BT_wq, flag != 0);
			flag = 0;
		} else { /* Got something from RX queue */
			if (g_bt_trace_pt)
				bt_dbg_tp_evt(TP_ACT_RD_OUT, 0, retval, i_buf);
			break;
		}
	} while (btmtk_rx_data_valid() && rstflag == CHIP_RESET_NONE);

	if (retval == 0) {
		if (rstflag != CHIP_RESET_END) { /* Should never happen */
			WARN(1, "Blocking read is waken up in unexpected case, rstflag=%d", rstflag);
			retval = -EIO;
			goto OUT;
		} else { /* Reset end, send Hardware Error event only once */
			retval = bt_report_hw_error(i_buf, count, &rd_offset);
			if (rd_offset == sizeof(HCI_EVT_HW_ERROR)) {
				rd_offset = 0;
				rstflag = CHIP_RESET_NOTIFIED;
			}
		}
	}

	if (copy_to_user(buf, i_buf, retval)) {
		retval = -EFAULT;
		if (rstflag == CHIP_RESET_NOTIFIED)
			rstflag = CHIP_RESET_END;
	}

OUT:
	up(&rd_mtx);
	return retval;
}

int _ioctl_copy_evt_to_buf(uint8_t *buf, int len)
{
	BTMTK_INFO("%s", __func__);
	memset(ioc_buf, 0x00, sizeof(ioc_buf));
	if (!buf || len <= 0 || len > IOCTL_BT_HOST_INTTRX_SIZE - 1)
		return -EINVAL;
	ioc_buf[0] = 0x04; // evt packet type
	memcpy(ioc_buf + 1, buf, len); // copy evt to ioctl buffer
	BTMTK_INFO_RAW(ioc_buf, len + 1, "%s: len[%d] RX: ", __func__, len + 1);
	return 0;
}

static long BT_unlocked_ioctl(struct file *filp, unsigned int cmd, unsigned long arg)
{
	int32_t retval = 0;
	BTMTK_INFO("%s: cmd[0x%08x]", __func__, cmd);

	mutex_lock(&ioc_mtx);
	memset(ioc_buf, 0x00, sizeof(ioc_buf));
	switch (cmd) {
	case COMBO_IOCTL_BT_HOST_DEBUG:
		/* input: arg(buf_size = 32): id[0:3], value[4:7], desc[8:31]
		   output: none
		*/
		if (copy_from_user(ioc_buf, (uint8_t __user*)arg, IOCTL_BT_HOST_DEBUG_BUF_SIZE))
			retval = -EFAULT;
		else {
			uint32_t* pint32 = (uint32_t*)&ioc_buf[0];
			BTMTK_INFO("%s: id[%x], value[0x%08x], desc[%s]", __func__, pint32[0], pint32[1], &ioc_buf[8]);
			bthost_debug_save(pint32[0], pint32[1], (char*)&ioc_buf[8]);
		}
		break;
	case COMBO_IOCTL_BT_INTTRX:
		/* input: arg(buf_size = 128): hci cmd raw data
		   output: arg(buf_size = 128): hci evt raw data
		*/
		if (copy_from_user(ioc_buf, (uint8_t __user*)arg, IOCTL_BT_HOST_INTTRX_SIZE))
			retval = -EFAULT;
		else {
			{
				size_t tx_len = min_t(size_t, (size_t)ioc_buf[3] + 4,
						      IOCTL_BT_HOST_INTTRX_SIZE);
				BTMTK_INFO_RAW(ioc_buf, tx_len, "%s: len[%zu] TX: ", __func__, tx_len);
			}
			/* DynamicAdjustTxPower function */
			if (ioc_buf[0] == 0x01 && ioc_buf[1] == 0x2D && ioc_buf[2] == 0xFC) {
				if (btmtk_inttrx_DynamicAdjustTxPower(ioc_buf[4], ioc_buf[5], _ioctl_copy_evt_to_buf, TRUE) == 0) {
					if (copy_to_user((uint8_t __user*)arg, ioc_buf, IOCTL_BT_HOST_INTTRX_SIZE))
						retval = -EFAULT;
				}
			} else
				retval = -EFAULT;
		}
		break;
	default:
		break;
	}

	mutex_unlock(&ioc_mtx);
	return retval;
}

static long BT_compat_ioctl(struct file *filp, unsigned int cmd, unsigned long arg)
{
	return BT_unlocked_ioctl(filp, cmd, arg);
}

static int BT_open(struct inode *inode, struct file *file)
{
	int32_t ret;

	bt_hold_wake_lock(&bt_wakelock);
	BTMTK_INFO("major %d minor %d (pid %d)", imajor(inode), iminor(inode), current->pid);

	/* Turn on BT */
	ret = g_sbdev->hdev->open(g_sbdev->hdev);
	if (ret) {
		BTMTK_ERR("BT turn on fail!");
		bt_release_wake_lock(&bt_wakelock);
		return ret;
	}

	BTMTK_INFO("BT turn on OK!");

	btmtk_register_rx_event_cb(g_sbdev->hdev, BT_event_cb);

	bt_ftrace_flag = 1;
	bt_release_wake_lock(&bt_wakelock);
	bthost_debug_init();
	return 0;
}

static int BT_close(struct inode *inode, struct file *file)
{
	int32_t ret;

	bt_hold_wake_lock(&bt_wakelock);
	BTMTK_INFO("major %d minor %d (pid %d)", imajor(inode), iminor(inode), current->pid);
	bt_ftrace_flag = 0;
	//bt_core_unregister_rx_event_cb();

	ret = g_sbdev->hdev->close(g_sbdev->hdev);
	bt_release_wake_lock(&bt_wakelock);
	bthost_debug_init();

	if (ret) {
		BTMTK_ERR("BT turn off fail!");
		return ret;
	}

	BTMTK_INFO("BT turn off OK!");
	return 0;
}

const struct file_operations BT_fops = {
	.open = BT_open,
	.release = BT_close,
	.read = BT_read,
	.write = BT_write,
	.write_iter = BT_write_iter,
	/* .ioctl = BT_ioctl, */
	.unlocked_ioctl = BT_unlocked_ioctl,
	.compat_ioctl = BT_compat_ioctl,
	.poll = BT_poll
};

int BT_init(void)
{
	int32_t alloc_err = 0;
	int32_t cdv_err = 0;
	dev_t dev = MKDEV(BT_major, 0);

	sema_init(&wr_mtx, 1);
	sema_init(&rd_mtx, 1);
	init_waitqueue_head(&inq);

	/* Initialize wake lock for I/O operation */
	strncpy(bt_wakelock.name, "bt_drv_io", 9);
	bt_wakelock.name[9] = 0;
	bt_wake_lock_init(&bt_wakelock);

	g_btif_dev.state_change_cb[0] = fw_log_bt_state_cb;
	g_btif_dev.state_change_cb[1] = bt_state_cb;

	/* Allocate char device */
	alloc_err = register_chrdev_region(dev, BT_devs, BT_DRIVER_NAME);
	if (alloc_err) {
		BTMTK_ERR("Failed to register device numbers");
		goto alloc_error;
	}

	cdev_init(&BT_cdev, &BT_fops);
	BT_cdev.owner = THIS_MODULE;

	cdv_err = cdev_add(&BT_cdev, dev, BT_devs);
	if (cdv_err)
		goto cdv_error;

	BT_class = class_create(THIS_MODULE, BT_DRIVER_NODE_NAME);
	if (IS_ERR(BT_class))
		goto create_node_error;
	BT_dev = device_create(BT_class, NULL, dev, NULL, BT_DRIVER_NODE_NAME);
	if (IS_ERR(BT_dev))
		goto create_node_error;

	skb_queue_head_init(&bt_raw_rx_q);
	if (misc_register(&bt_raw_miscdev) == 0)
		bt_raw_registered = true;
	else
		BTMTK_WARN("failed to register /dev/bt_raw");

	bt_mon_hdev = hci_alloc_dev();
	if (bt_mon_hdev) {
		bt_mon_hdev->bus = HCI_VIRTUAL;
		bt_mon_hdev->dev_type = HCI_PRIMARY;
		bt_mon_hdev->open = bt_mon_dummy_open;
		bt_mon_hdev->close = bt_mon_dummy_close;
		bt_mon_hdev->flush = bt_mon_dummy_flush;
		bt_mon_hdev->send = bt_mon_dummy_send;
		set_bit(HCI_QUIRK_RAW_DEVICE, &bt_mon_hdev->quirks);
		if (hci_register_dev(bt_mon_hdev) < 0) {
			BTMTK_WARN("failed to register bt_mon hci_dev");
			hci_free_dev(bt_mon_hdev);
			bt_mon_hdev = NULL;
		}
	}

	BTMTK_INFO("%s driver(major %d) installed", BT_DRIVER_NAME, BT_major);
	return 0;

create_node_error:
	if (BT_class && !IS_ERR(BT_class)) {
		class_destroy(BT_class);
		BT_class = NULL;
	}

	cdev_del(&BT_cdev);

cdv_error:
	unregister_chrdev_region(dev, BT_devs);

alloc_error:
	main_driver_exit();
	return -1;
}

void BT_exit(void)
{
	dev_t dev = MKDEV(BT_major, 0);

	if (bt_mon_hdev) {
		hci_unregister_dev(bt_mon_hdev);
		hci_free_dev(bt_mon_hdev);
		bt_mon_hdev = NULL;
	}
	if (bt_raw_registered) {
		misc_deregister(&bt_raw_miscdev);
		bt_raw_registered = false;
	}
	skb_queue_purge(&bt_raw_rx_q);

	if (BT_dev && !IS_ERR(BT_dev)) {
		device_destroy(BT_class, dev);
		BT_dev = NULL;
	}
	if (BT_class && !IS_ERR(BT_class)) {
		class_destroy(BT_class);
		BT_class = NULL;
	}

	cdev_del(&BT_cdev);
	unregister_chrdev_region(dev, BT_devs);

	g_btif_dev.state_change_cb[0] = NULL;
	g_btif_dev.state_change_cb[1] = NULL;

	/* Destroy wake lock */
	bt_wake_lock_deinit(&bt_wakelock);

	BTMTK_INFO("%s driver removed", BT_DRIVER_NAME);
}

#else

int BT_init(void) {
	BTMTK_INFO("%s: not device node, return", __func__);
	return 0;
}

void BT_exit(void) {
	BTMTK_INFO("%s: not device node, return", __func__);
	return;
}

#endif // USE_DEVICE_NODE


#ifdef MTK_WCN_REMOVE_KERNEL_MODULE
/* build-in mode */
int mtk_wcn_stpbt_drv_init(void)
{
	return main_driver_init();
}
EXPORT_SYMBOL(mtk_wcn_stpbt_drv_init);

void mtk_wcn_stpbt_drv_exit(void)
{
	return main_driver_exit();
}
EXPORT_SYMBOL(mtk_wcn_stpbt_drv_exit);
#endif
