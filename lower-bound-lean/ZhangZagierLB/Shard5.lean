module

public import ZhangZagierLB.PanelCore

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1280_ok : checkRange false 1280 64 = (true, 15212169497) := by decide +kernel
theorem chunk_in_3072_ok : checkRange false 3072 64 = (true, (-136362965923)) := by decide +kernel
theorem chunk_out_4224_s0_ok : checkRange true 4224 16 = (true, (-16549190836)) := by decide +kernel
theorem chunk_out_4224_s1_ok : checkRange true 4240 16 = (true, (-16493787181)) := by decide +kernel
theorem chunk_out_4224_s2_ok : checkRange true 4256 16 = (true, (-16430726038)) := by decide +kernel
theorem chunk_out_4224_s3_ok : checkRange true 4272 16 = (true, (-16359115044)) := by decide +kernel
theorem chunk_out_6592_ok : checkRange true 6592 64 = (true, 146296391919) := by decide +kernel
theorem chunk_out_9280_ok : checkRange true 9280 64 = (true, 236958001730) := by decide +kernel

end ZhangZagierC82a
