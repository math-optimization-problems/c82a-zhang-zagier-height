module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard62

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_448_64_ok : checkRange false 448 64 = (true, 16849451972) := by decide +kernel
theorem chunk_in_3520_64_ok : checkRange false 3520 64 = (true, (-5373559855)) := by decide +kernel
theorem chunk_in_6592_64_ok : checkRange false 6592 64 = (true, (-59548339205)) := by decide +kernel
theorem chunk_out_21504_64_ok : checkRange true 21504 64 = (true, 131476051537) := by decide +kernel

end ZhangZagierC82a
