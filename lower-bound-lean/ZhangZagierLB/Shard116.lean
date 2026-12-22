module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard98

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1984_64_ok : checkRange false 1984 64 = (true, 12114216027) := by decide +kernel
theorem chunk_in_5056_64_ok : checkRange false 5056 64 = (true, (-52339356467)) := by decide +kernel
theorem chunk_out_18432_64_ok : checkRange true 18432 64 = (true, 117671128763) := by decide +kernel

end ZhangZagierC82a
