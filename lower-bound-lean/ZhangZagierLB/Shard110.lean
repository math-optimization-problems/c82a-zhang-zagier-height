module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard102

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2176_64_ok : checkRange false 2176 64 = (true, 10924051800) := by decide +kernel
theorem chunk_in_5248_64_ok : checkRange false 5248 64 = (true, (-58692018299)) := by decide +kernel
theorem chunk_out_18048_64_ok : checkRange true 18048 64 = (true, 115245138562) := by decide +kernel
theorem chunk_out_24192_64_ok : checkRange true 24192 64 = (true, 135854943527) := by decide +kernel

end ZhangZagierC82a
