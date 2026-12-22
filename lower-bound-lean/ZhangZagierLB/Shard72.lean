module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard68

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_320_64_ok : checkRange false 320 64 = (true, 16963186411) := by decide +kernel
theorem chunk_in_3392_64_ok : checkRange false 3392 64 = (true, (-2939337767)) := by decide +kernel
theorem chunk_in_6464_64_ok : checkRange false 6464 64 = (true, (-62749105712)) := by decide +kernel
theorem chunk_out_21760_64_ok : checkRange true 21760 64 = (true, 132194813046) := by decide +kernel

end ZhangZagierC82a
