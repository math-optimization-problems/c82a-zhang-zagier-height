module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard99

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2304_64_ok : checkRange false 2304 64 = (true, 10022297399) := by decide +kernel
theorem chunk_in_5376_64_ok : checkRange false 5376 64 = (true, (-62391463781)) := by decide +kernel
theorem chunk_out_17792_64_ok : checkRange true 17792 64 = (true, 113545474984) := by decide +kernel
theorem chunk_out_23936_64_ok : checkRange true 23936 64 = (true, 135737405683) := by decide +kernel

end ZhangZagierC82a
