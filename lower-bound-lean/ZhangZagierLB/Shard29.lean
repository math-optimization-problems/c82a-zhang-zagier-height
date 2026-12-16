module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard21

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_640_ok : checkRange false 640 64 = (true, 30080159332) := by decide +kernel
theorem chunk_out_5312_ok : checkRange true 5312 64 = (true, 46652844279) := by decide +kernel
theorem chunk_out_6336_ok : checkRange true 6336 64 = (true, 132669013989) := by decide +kernel
theorem chunk_out_9728_ok : checkRange true 9728 64 = (true, 246724931376) := by decide +kernel
theorem chunk_out_10112_ok : checkRange true 10112 64 = (true, 253748431728) := by decide +kernel
theorem chunk_out_11200_ok : checkRange true 11200 64 = (true, 267204176261) := by decide +kernel
theorem chunk_out_12032_ok : checkRange true 12032 64 = (true, 271281263068) := by decide +kernel

end ZhangZagierC82a
