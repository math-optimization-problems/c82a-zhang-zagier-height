module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard122

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1664_64_ok : checkRange false 1664 64 = (true, 13727808698) := by decide +kernel
theorem chunk_in_4736_64_ok : checkRange false 4736 64 = (true, (-41041514975)) := by decide +kernel
theorem chunk_out_19072_64_ok : checkRange true 19072 64 = (true, 121361846603) := by decide +kernel

end ZhangZagierC82a
