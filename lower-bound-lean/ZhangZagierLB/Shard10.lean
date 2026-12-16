module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard4

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1536_ok : checkRange false 1536 64 = (true, 3347542583) := by decide +kernel
theorem chunk_in_2816_ok : checkRange false 2816 64 = (true, (-136574106977)) := by decide +kernel
theorem chunk_in_3776_s0_ok : checkRange false 3776 32 = (true, (-37331175584)) := by decide +kernel
theorem chunk_in_3776_s1_ok : checkRange false 3808 32 = (true, (-36574798394)) := by decide +kernel
theorem chunk_out_9216_ok : checkRange true 9216 64 = (true, 235421408749) := by decide +kernel
theorem chunk_out_9472_ok : checkRange true 9472 64 = (true, 241354920742) := by decide +kernel
theorem chunk_out_12224_ok : checkRange true 12224 64 = (true, 271469055992) := by decide +kernel

end ZhangZagierC82a
