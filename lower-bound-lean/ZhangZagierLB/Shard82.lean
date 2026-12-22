module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard96

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_0_64_ok : checkRange false 0 64 = (true, 17093383522) := by decide +kernel
theorem chunk_in_3072_64_ok : checkRange false 3072 64 = (true, 2130338516) := by decide +kernel
theorem chunk_in_6144_64_ok : checkRange false 6144 64 = (true, (-68726554062)) := by decide +kernel
theorem chunk_out_22400_64_ok : checkRange true 22400 64 = (true, 133711651493) := by decide +kernel

end ZhangZagierC82a
