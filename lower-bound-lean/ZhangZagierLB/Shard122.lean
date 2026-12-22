module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard118

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1792_64_ok : checkRange false 1792 64 = (true, 13132939840) := by decide +kernel
theorem chunk_in_4864_64_ok : checkRange false 4864 64 = (true, (-45548599010)) := by decide +kernel
theorem chunk_out_18816_64_ok : checkRange true 18816 64 = (true, 119938760041) := by decide +kernel

end ZhangZagierC82a
