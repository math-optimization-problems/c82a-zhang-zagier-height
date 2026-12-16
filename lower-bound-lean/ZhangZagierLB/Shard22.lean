module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard18

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1728_ok : checkRange false 1728 64 = (true, (-9483646739)) := by decide +kernel
theorem chunk_in_2304_ok : checkRange false 2304 64 = (true, (-75253987270)) := by decide +kernel
theorem chunk_out_4864_ok : checkRange true 4864 64 = (true, (-13135030950)) := by decide +kernel
theorem chunk_out_5696_ok : checkRange true 5696 64 = (true, 85946941306) := by decide +kernel
theorem chunk_out_7488_ok : checkRange true 7488 64 = (true, 181307645325) := by decide +kernel
theorem chunk_out_7936_ok : checkRange true 7936 64 = (true, 197964088218) := by decide +kernel
theorem chunk_out_11968_ok : checkRange true 11968 64 = (true, 271156049993) := by decide +kernel

end ZhangZagierC82a
