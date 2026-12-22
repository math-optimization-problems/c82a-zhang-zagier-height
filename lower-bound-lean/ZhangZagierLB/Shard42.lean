module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard34

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1280_64_ok : checkRange false 1280 64 = (true, 15164357714) := by decide +kernel
theorem chunk_in_4352_64_ok : checkRange false 4352 64 = (true, (-27788381624)) := by decide +kernel
theorem chunk_in_7424_64_ok : checkRange false 7424 64 = (true, (-39241420293)) := by decide +kernel
theorem chunk_out_19840_64_ok : checkRange true 19840 64 = (true, 125212144596) := by decide +kernel

end ZhangZagierC82a
