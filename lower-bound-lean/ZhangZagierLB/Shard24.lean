module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard26

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_128_ok : checkRange false 128 64 = (true, 33921975215) := by decide +kernel
theorem chunk_out_5504_ok : checkRange true 5504 64 = (true, 67652672592) := by decide +kernel
theorem chunk_out_7424_ok : checkRange true 7424 64 = (true, 178923737604) := by decide +kernel
theorem chunk_out_7872_ok : checkRange true 7872 64 = (true, 195683562402) := by decide +kernel
theorem chunk_out_9088_ok : checkRange true 9088 64 = (true, 232242443743) := by decide +kernel
theorem chunk_out_11072_ok : checkRange true 11072 64 = (true, 266103683141) := by decide +kernel
theorem chunk_out_11648_ok : checkRange true 11648 64 = (true, 270059812640) := by decide +kernel

end ZhangZagierC82a
