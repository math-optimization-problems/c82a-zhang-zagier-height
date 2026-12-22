module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard28

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_out_10752_64_ok : checkRange true 10752 64 = (true, 26141077744) := by decide +kernel
theorem chunk_out_13824_64_ok : checkRange true 13824 64 = (true, 79897981853) := by decide +kernel
theorem chunk_out_17472_64_ok : checkRange true 17472 64 = (true, 111348180777) := by decide +kernel
theorem chunk_out_23616_64_ok : checkRange true 23616 64 = (true, 135502254424) := by decide +kernel

end ZhangZagierC82a
