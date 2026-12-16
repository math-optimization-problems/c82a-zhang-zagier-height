module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard0

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_192_ok : checkRange false 192 64 = (true, 33712637244) := by decide +kernel
theorem chunk_in_1984_ok : checkRange false 1984 64 = (true, (-33843448894)) := by decide +kernel
theorem chunk_in_3328_ok : checkRange false 3328 64 = (true, (-113783063819)) := by decide +kernel
theorem chunk_in_3712_s0_ok : checkRange false 3712 32 = (true, (-39186830524)) := by decide +kernel
theorem chunk_in_3712_s1_ok : checkRange false 3744 32 = (true, (-38201184036)) := by decide +kernel
theorem chunk_out_6208_ok : checkRange true 6208 64 = (true, 124987390486) := by decide +kernel
theorem chunk_out_7808_ok : checkRange true 7808 64 = (true, 193358046342) := by decide +kernel
theorem chunk_out_11776_ok : checkRange true 11776 64 = (true, 270592411273) := by decide +kernel

end ZhangZagierC82a
