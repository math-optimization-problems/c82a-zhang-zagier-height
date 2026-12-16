module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard12

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1024_ok : checkRange false 1024 64 = (true, 23047181923) := by decide +kernel
theorem chunk_in_2496_ok : checkRange false 2496 64 = (true, (-102287024738)) := by decide +kernel
theorem chunk_in_3648_ok : checkRange false 3648 64 = (true, (-81790009928)) := by decide +kernel
theorem chunk_out_4544_ok : checkRange true 4544 64 = (true, (-50671986191)) := by decide +kernel
theorem chunk_out_5568_ok : checkRange true 5568 64 = (true, 74000806884) := by decide +kernel
theorem chunk_out_6912_ok : checkRange true 6912 64 = (true, 160204812059) := by decide +kernel
theorem chunk_out_8384_ok : checkRange true 8384 64 = (true, 212659034453) := by decide +kernel

end ZhangZagierC82a
