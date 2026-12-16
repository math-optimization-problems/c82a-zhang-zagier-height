module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard19

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1152_ok : checkRange false 1152 64 = (true, 19530976007) := by decide +kernel
theorem chunk_in_2112_ok : checkRange false 2112 64 = (true, (-49249670620)) := by decide +kernel
theorem chunk_out_5632_ok : checkRange true 5632 64 = (true, 80088154574) := by decide +kernel
theorem chunk_out_6784_ok : checkRange true 6784 64 = (true, 155008459614) := by decide +kernel
theorem chunk_out_9536_ok : checkRange true 9536 64 = (true, 242749871255) := by decide +kernel
theorem chunk_out_10496_ok : checkRange true 10496 64 = (true, 259568260982) := by decide +kernel
theorem chunk_out_11008_ok : checkRange true 11008 64 = (true, 265505748174) := by decide +kernel

end ZhangZagierC82a
