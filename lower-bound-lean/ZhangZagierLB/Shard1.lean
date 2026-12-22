module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard125

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_out_8192_4_ok : checkRange true 8192 4 = (true, 1098181509) := by decide +kernel
theorem chunk_out_8224_4_ok : checkRange true 8224 4 = (true, (-2105028365)) := by decide +kernel

end ZhangZagierC82a
