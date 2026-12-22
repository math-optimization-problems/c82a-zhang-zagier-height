module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard66

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_384_64_ok : checkRange false 384 64 = (true, 16910797679) := by decide +kernel
theorem chunk_in_3456_64_ok : checkRange false 3456 64 = (true, (-4124398529)) := by decide +kernel
theorem chunk_in_6528_64_ok : checkRange false 6528 64 = (true, (-61189323259)) := by decide +kernel
theorem chunk_out_21632_64_ok : checkRange true 21632 64 = (true, 131843471681) := by decide +kernel

end ZhangZagierC82a
