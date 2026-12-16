module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard5

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1664_ok : checkRange false 1664 64 = (true, (-4746897628)) := by decide +kernel
theorem chunk_in_3008_ok : checkRange false 3008 64 = (true, (-139143700360)) := by decide +kernel
theorem chunk_out_4288_s0_ok : checkRange true 4288 32 = (true, (-32464931913)) := by decide +kernel
theorem chunk_out_4288_s1_ok : checkRange true 4320 32 = (true, (-32055056103)) := by decide +kernel
theorem chunk_out_4928_ok : checkRange true 4928 64 = (true, (-4197058804)) := by decide +kernel
theorem chunk_out_6528_ok : checkRange true 6528 64 = (true, 143114259484) := by decide +kernel
theorem chunk_out_9408_ok : checkRange true 9408 64 = (true, 239924710002) := by decide +kernel

end ZhangZagierC82a
