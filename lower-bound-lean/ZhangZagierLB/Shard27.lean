module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard30

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_704_ok : checkRange false 704 64 = (true, 29205381812) := by decide +kernel
theorem chunk_out_5376_ok : checkRange true 5376 64 = (true, 54004889667) := by decide +kernel
theorem chunk_out_7104_ok : checkRange true 7104 64 = (true, 167314921150) := by decide +kernel
theorem chunk_out_8832_ok : checkRange true 8832 64 = (true, 225488209661) := by decide +kernel
theorem chunk_out_9920_ok : checkRange true 9920 64 = (true, 250389395798) := by decide +kernel
theorem chunk_out_11328_ok : checkRange true 11328 64 = (true, 268177875931) := by decide +kernel
theorem chunk_out_11840_ok : checkRange true 11840 64 = (true, 270811639286) := by decide +kernel

end ZhangZagierC82a
