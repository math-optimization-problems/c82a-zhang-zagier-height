module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard3

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1216_ok : checkRange false 1216 64 = (true, 17482715146) := by decide +kernel
theorem chunk_in_2048_ok : checkRange false 2048 64 = (true, (-41288323223)) := by decide +kernel
theorem chunk_in_2560_ok : checkRange false 2560 64 = (true, (-111053338095)) := by decide +kernel
theorem chunk_in_3392_ok : checkRange false 3392 64 = (true, (-106744418613)) := by decide +kernel
theorem chunk_in_3840_s0_ok : checkRange false 3840 32 = (true, (-35927963943)) := by decide +kernel
theorem chunk_in_3840_s1_ok : checkRange false 3872 32 = (true, (-35384627331)) := by decide +kernel
theorem chunk_out_10240_ok : checkRange true 10240 64 = (true, 255820439778) := by decide +kernel

end ZhangZagierC82a
