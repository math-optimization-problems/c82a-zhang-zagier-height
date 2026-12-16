module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard8

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1344_ok : checkRange false 1344 64 = (true, 12693938054) := by decide +kernel
theorem chunk_in_2944_ok : checkRange false 2944 64 = (true, (-140155904258)) := by decide +kernel
theorem chunk_out_4352_s0_ok : checkRange true 4352 32 = (true, (-31548297949)) := by decide +kernel
theorem chunk_out_4352_s1_ok : checkRange true 4384 32 = (true, (-30934260870)) := by decide +kernel
theorem chunk_out_5824_ok : checkRange true 5824 64 = (true, 97009017698) := by decide +kernel
theorem chunk_out_6464_ok : checkRange true 6464 64 = (true, 139781670602) := by decide +kernel
theorem chunk_out_8128_ok : checkRange true 8128 64 = (true, 204529884338) := by decide +kernel

end ZhangZagierC82a
