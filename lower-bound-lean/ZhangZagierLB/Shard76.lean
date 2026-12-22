module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard72

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_192_64_ok : checkRange false 192 64 = (true, 17041436850) := by decide +kernel
theorem chunk_in_3264_64_ok : checkRange false 3264 64 = (true, (-749172853)) := by decide +kernel
theorem chunk_in_6336_64_ok : checkRange false 6336 64 = (true, (-65552745315)) := by decide +kernel
theorem chunk_out_22016_64_ok : checkRange true 22016 64 = (true, 132849414747) := by decide +kernel

end ZhangZagierC82a
