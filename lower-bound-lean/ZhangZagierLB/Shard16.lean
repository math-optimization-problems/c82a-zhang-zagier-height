module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard7

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_896_ok : checkRange false 896 64 = (true, 25907771704) := by decide +kernel
theorem chunk_in_2688_ok : checkRange false 2688 64 = (true, (-126251974354)) := by decide +kernel
theorem chunk_in_3584_ok : checkRange false 3584 64 = (true, (-87072707528)) := by decide +kernel
theorem chunk_out_5120_ok : checkRange true 5120 64 = (true, 22420363707) := by decide +kernel
theorem chunk_out_7616_ok : checkRange true 7616 64 = (true, 186149538426) := by decide +kernel
theorem chunk_out_9664_ok : checkRange true 9664 64 = (true, 245434686458) := by decide +kernel
theorem chunk_out_10432_ok : checkRange true 10432 64 = (true, 258680491391) := by decide +kernel

end ZhangZagierC82a
