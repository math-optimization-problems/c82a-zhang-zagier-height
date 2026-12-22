module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard32

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1344_64_ok : checkRange false 1344 64 = (true, 14958076756) := by decide +kernel
theorem chunk_in_4416_64_ok : checkRange false 4416 64 = (true, (-29934869944)) := by decide +kernel
theorem chunk_in_7488_64_ok : checkRange false 7488 64 = (true, (-38254130673)) := by decide +kernel
theorem chunk_out_19712_64_ok : checkRange true 19712 64 = (true, 124613508854) := by decide +kernel

end ZhangZagierC82a
