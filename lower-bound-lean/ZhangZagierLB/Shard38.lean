module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard114

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1408_64_ok : checkRange false 1408 64 = (true, 14739172651) := by decide +kernel
theorem chunk_in_4480_64_ok : checkRange false 4480 64 = (true, (-32117492900)) := by decide +kernel
theorem chunk_in_7552_64_ok : checkRange false 7552 64 = (true, (-37382645388)) := by decide +kernel
theorem chunk_out_19584_64_ok : checkRange true 19584 64 = (true, 123997772574) := by decide +kernel

end ZhangZagierC82a
