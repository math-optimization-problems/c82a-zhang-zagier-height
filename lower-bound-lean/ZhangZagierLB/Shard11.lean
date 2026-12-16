module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard13

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1408_ok : checkRange false 1408 64 = (true, 9899271329) := by decide +kernel
theorem chunk_out_4416_s0_ok : checkRange true 4416 32 = (true, (-30204277601)) := by decide +kernel
theorem chunk_out_4416_s1_ok : checkRange true 4448 32 = (true, (-29351585813)) := by decide +kernel
theorem chunk_out_6080_ok : checkRange true 6080 64 = (true, 116519720915) := by decide +kernel
theorem chunk_out_6144_ok : checkRange true 6144 64 = (true, 120857773323) := by decide +kernel
theorem chunk_out_8064_ok : checkRange true 8064 64 = (true, 202387190350) := by decide +kernel
theorem chunk_out_11392_ok : checkRange true 11392 64 = (true, 268617303232) := by decide +kernel

end ZhangZagierC82a
