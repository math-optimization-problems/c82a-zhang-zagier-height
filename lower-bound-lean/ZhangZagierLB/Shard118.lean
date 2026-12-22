module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard80

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1920_64_ok : checkRange false 1920 64 = (true, 12471664867) := by decide +kernel
theorem chunk_in_4992_64_ok : checkRange false 4992 64 = (true, (-50086540063)) := by decide +kernel
theorem chunk_out_18560_64_ok : checkRange true 18560 64 = (true, 118444768380) := by decide +kernel

end ZhangZagierC82a
