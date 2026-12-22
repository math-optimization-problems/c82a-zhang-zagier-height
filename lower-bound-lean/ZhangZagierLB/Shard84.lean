module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard77

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_3008_64_ok : checkRange false 3008 64 = (true, 2993006713) := by decide +kernel
theorem chunk_in_6080_64_ok : checkRange false 6080 64 = (true, (-69427326885)) := by decide +kernel
theorem chunk_out_16384_64_ok : checkRange true 16384 64 = (true, 103191214332) := by decide +kernel
theorem chunk_out_22528_64_ok : checkRange true 22528 64 = (true, 133967275142) := by decide +kernel

end ZhangZagierC82a
