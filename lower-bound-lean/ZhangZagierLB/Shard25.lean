module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard29

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_256_ok : checkRange false 256 64 = (true, 33431292628) := by decide +kernel
theorem chunk_out_5248_ok : checkRange true 5248 64 = (true, 38930872620) := by decide +kernel
theorem chunk_out_7552_ok : checkRange true 7552 64 = (true, 183716599647) := by decide +kernel
theorem chunk_out_9024_ok : checkRange true 9024 64 = (true, 230601088225) := by decide +kernel
theorem chunk_out_9792_ok : checkRange true 9792 64 = (true, 247980669755) := by decide +kernel
theorem chunk_out_11712_ok : checkRange true 11712 64 = (true, 270341809872) := by decide +kernel
theorem chunk_out_12096_ok : checkRange true 12096 64 = (true, 271375163427) := by decide +kernel

end ZhangZagierC82a
