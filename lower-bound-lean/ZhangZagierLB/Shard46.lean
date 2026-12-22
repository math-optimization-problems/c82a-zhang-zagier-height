module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard38

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1152_64_ok : checkRange false 1152 64 = (true, 15540684025) := by decide +kernel
theorem chunk_in_4224_64_ok : checkRange false 4224 64 = (true, (-23632399262)) := by decide +kernel
theorem chunk_in_7296_64_ok : checkRange false 7296 64 = (true, (-41560431905)) := by decide +kernel
theorem chunk_out_20096_64_ok : checkRange true 20096 64 = (true, 126358482792) := by decide +kernel

end ZhangZagierC82a
