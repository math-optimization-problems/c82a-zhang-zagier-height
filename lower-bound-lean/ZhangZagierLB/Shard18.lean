module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard14

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1088_ok : checkRange false 1088 64 = (true, 21379282542) := by decide +kernel
theorem chunk_in_2368_ok : checkRange false 2368 64 = (true, (-84215580537)) := by decide +kernel
theorem chunk_out_4736_ok : checkRange true 4736 64 = (true, (-30127998475)) := by decide +kernel
theorem chunk_out_5184_ok : checkRange true 5184 64 = (true, 30844483291) := by decide +kernel
theorem chunk_out_6272_ok : checkRange true 6272 64 = (true, 128916627765) := by decide +kernel
theorem chunk_out_8960_ok : checkRange true 8960 64 = (true, 228926624644) := by decide +kernel
theorem chunk_out_11584_ok : checkRange true 11584 64 = (true, 269746393519) := by decide +kernel

end ZhangZagierC82a
