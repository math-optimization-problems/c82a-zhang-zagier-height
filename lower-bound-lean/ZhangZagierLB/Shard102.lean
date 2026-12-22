module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard95

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2432_64_ok : checkRange false 2432 64 = (true, 9023038583) := by decide +kernel
theorem chunk_in_5504_64_ok : checkRange false 5504 64 = (true, (-65513669786)) := by decide +kernel
theorem chunk_out_17536_64_ok : checkRange true 17536 64 = (true, 111792871943) := by decide +kernel
theorem chunk_out_23680_64_ok : checkRange true 23680 64 = (true, 135557132214) := by decide +kernel

end ZhangZagierC82a
