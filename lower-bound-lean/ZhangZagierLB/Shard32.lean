module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard108

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1600_64_ok : checkRange false 1600 64 = (true, 14002056053) := by decide +kernel
theorem chunk_in_4672_64_ok : checkRange false 4672 64 = (true, (-38798463266)) := by decide +kernel
theorem chunk_in_7744_64_ok : checkRange false 7744 64 = (true, (-35432665590)) := by decide +kernel
theorem chunk_out_19200_64_ok : checkRange true 19200 64 = (true, 122046972164) := by decide +kernel

end ZhangZagierC82a
