module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard40

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1088_64_ok : checkRange false 1088 64 = (true, 15711471016) := by decide +kernel
theorem chunk_in_4160_64_ok : checkRange false 4160 64 = (true, (-21636936077)) := by decide +kernel
theorem chunk_in_7232_64_ok : checkRange false 7232 64 = (true, (-42884969270)) := by decide +kernel
theorem chunk_out_20224_64_ok : checkRange true 20224 64 = (true, 126906365958) := by decide +kernel

end ZhangZagierC82a
