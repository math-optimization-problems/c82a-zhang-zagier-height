module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard1

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1472_ok : checkRange false 1472 64 = (true, 6795833696) := by decide +kernel
theorem chunk_in_3968_s0_ok : checkRange false 3968 16 = (true, (-17176014976)) := by decide +kernel
theorem chunk_in_3968_s1_ok : checkRange false 3984 16 = (true, (-17112851834)) := by decide +kernel
theorem chunk_in_3968_s2_ok : checkRange false 4000 16 = (true, (-17057143937)) := by decide +kernel
theorem chunk_in_3968_s3_ok : checkRange false 4016 16 = (true, (-17008051322)) := by decide +kernel
theorem chunk_out_8576_ok : checkRange true 8576 64 = (true, 218332822559) := by decide +kernel
theorem chunk_out_10048_ok : checkRange true 10048 64 = (true, 252662389615) := by decide +kernel

end ZhangZagierC82a
