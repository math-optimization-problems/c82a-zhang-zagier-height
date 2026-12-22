module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard79

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2944_64_ok : checkRange false 2944 64 = (true, 3811352402) := by decide +kernel
theorem chunk_in_6016_64_ok : checkRange false 6016 64 = (true, (-69910912710)) := by decide +kernel
theorem chunk_out_16512_64_ok : checkRange true 16512 64 = (true, 104224600885) := by decide +kernel
theorem chunk_out_22656_64_ok : checkRange true 22656 64 = (true, 134207048725) := by decide +kernel

end ZhangZagierC82a
