module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard31

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_768_ok : checkRange false 768 64 = (true, 28224176635) := by decide +kernel
theorem chunk_out_6016_ok : checkRange true 6016 64 = (true, 111968210920) := by decide +kernel
theorem chunk_out_7360_ok : checkRange true 7360 64 = (true, 176563780372) := by decide +kernel
theorem chunk_out_7680_ok : checkRange true 7680 64 = (true, 188583382330) := by decide +kernel
theorem chunk_out_8000_ok : checkRange true 8000 64 = (true, 200198690919) := by decide +kernel
theorem chunk_out_10816_ok : checkRange true 10816 64 = (true, 263520409062) := by decide +kernel
theorem chunk_out_11456_ok : checkRange true 11456 64 = (true, 269025172491) := by decide +kernel

end ZhangZagierC82a
