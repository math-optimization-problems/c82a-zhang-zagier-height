module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard52

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_704_64_ok : checkRange false 704 64 = (true, 16512132078) := by decide +kernel
theorem chunk_in_3776_64_ok : checkRange false 3776 64 = (true, (-11053280745)) := by decide +kernel
theorem chunk_in_6848_64_ok : checkRange false 6848 64 = (true, (-52563873954)) := by decide +kernel
theorem chunk_out_20992_64_ok : checkRange true 20992 64 = (true, 129844668764) := by decide +kernel

end ZhangZagierC82a
