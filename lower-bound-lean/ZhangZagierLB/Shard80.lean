module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard94

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_64_64_ok : checkRange false 64 64 = (true, 17084737862) := by decide +kernel
theorem chunk_in_3136_64_ok : checkRange false 3136 64 = (true, 1220847993) := by decide +kernel
theorem chunk_in_6208_64_ok : checkRange false 6208 64 = (true, (-67828489216)) := by decide +kernel
theorem chunk_out_22272_64_ok : checkRange true 22272 64 = (true, 133440152809) := by decide +kernel

end ZhangZagierC82a
