module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard81

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2880_64_ok : checkRange false 2880 64 = (true, 4587752013) := by decide +kernel
theorem chunk_in_5952_64_ok : checkRange false 5952 64 = (true, (-70165530758)) := by decide +kernel
theorem chunk_out_16640_64_ok : checkRange true 16640 64 = (true, 105236230891) := by decide +kernel
theorem chunk_out_22784_64_ok : checkRange true 22784 64 = (true, 134430997413) := by decide +kernel

end ZhangZagierC82a
