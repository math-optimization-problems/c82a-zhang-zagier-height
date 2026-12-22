module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard111

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_out_8640_64_ok : checkRange true 8640 64 = (true, (-32097504380)) := by decide +kernel
theorem chunk_out_11712_64_ok : checkRange true 11712 64 = (true, 49234711802) := by decide +kernel
theorem chunk_out_14784_64_ok : checkRange true 14784 64 = (true, 88694245234) := by decide +kernel
theorem chunk_out_19392_64_ok : checkRange true 19392 64 = (true, 123041888000) := by decide +kernel

end ZhangZagierC82a
