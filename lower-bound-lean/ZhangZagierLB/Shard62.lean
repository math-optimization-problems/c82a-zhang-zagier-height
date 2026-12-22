module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard54

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_640_64_ok : checkRange false 640 64 = (true, 16610531147) := by decide +kernel
theorem chunk_in_3712_64_ok : checkRange false 3712 64 = (true, (-9528579857)) := by decide +kernel
theorem chunk_in_6784_64_ok : checkRange false 6784 64 = (true, (-54333343269)) := by decide +kernel
theorem chunk_out_21120_64_ok : checkRange true 21120 64 = (true, 130276869065) := by decide +kernel

end ZhangZagierC82a
