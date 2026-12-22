module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard83

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2816_64_ok : checkRange false 2816 64 = (true, 5324463322) := by decide +kernel
theorem chunk_in_5888_64_ok : checkRange false 5888 64 = (true, (-70184818840)) := by decide +kernel
theorem chunk_out_16768_64_ok : checkRange true 16768 64 = (true, 106226760130) := by decide +kernel
theorem chunk_out_22912_64_ok : checkRange true 22912 64 = (true, 134639142988) := by decide +kernel

end ZhangZagierC82a
