module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard92

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_128_64_ok : checkRange false 128 64 = (true, 17067432093) := by decide +kernel
theorem chunk_in_3200_64_ok : checkRange false 3200 64 = (true, 261921836) := by decide +kernel
theorem chunk_in_6272_64_ok : checkRange false 6272 64 = (true, (-66763811461)) := by decide +kernel
theorem chunk_out_22144_64_ok : checkRange true 22144 64 = (true, 133152750541) := by decide +kernel

end ZhangZagierC82a
