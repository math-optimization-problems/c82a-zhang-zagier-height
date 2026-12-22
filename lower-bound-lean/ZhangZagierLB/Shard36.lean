module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard112

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1472_64_ok : checkRange false 1472 64 = (true, 14507196750) := by decide +kernel
theorem chunk_in_4544_64_ok : checkRange false 4544 64 = (true, (-34328152588)) := by decide +kernel
theorem chunk_in_7616_64_ok : checkRange false 7616 64 = (true, (-36624961209)) := by decide +kernel
theorem chunk_out_19456_64_ok : checkRange true 19456 64 = (true, 123364837652) := by decide +kernel

end ZhangZagierC82a
