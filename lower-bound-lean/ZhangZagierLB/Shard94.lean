module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard86

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2688_64_ok : checkRange false 2688 64 = (true, 6687258632) := by decide +kernel
theorem chunk_in_5760_64_ok : checkRange false 5760 64 = (true, (-69514051409)) := by decide +kernel
theorem chunk_out_17024_64_ok : checkRange true 17024 64 = (true, 108147920874) := by decide +kernel
theorem chunk_out_23168_64_ok : checkRange true 23168 64 = (true, 135008099930) := by decide +kernel

end ZhangZagierC82a
