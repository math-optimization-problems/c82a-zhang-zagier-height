module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard120

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1728_64_ok : checkRange false 1728 64 = (true, 13438319605) := by decide +kernel
theorem chunk_in_4800_64_ok : checkRange false 4800 64 = (true, (-43288679881)) := by decide +kernel
theorem chunk_out_18944_64_ok : checkRange true 18944 64 = (true, 120659135804) := by decide +kernel

end ZhangZagierC82a
