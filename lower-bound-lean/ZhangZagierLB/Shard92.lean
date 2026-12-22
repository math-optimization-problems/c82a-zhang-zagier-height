module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard84

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2752_64_ok : checkRange false 2752 64 = (true, 6023624181) := by decide +kernel
theorem chunk_in_5824_64_ok : checkRange false 5824 64 = (true, (-69966940832)) := by decide +kernel
theorem chunk_out_16896_64_ok : checkRange true 16896 64 = (true, 107196987533) := by decide +kernel
theorem chunk_out_23040_64_ok : checkRange true 23040 64 = (true, 134831503925) := by decide +kernel

end ZhangZagierC82a
