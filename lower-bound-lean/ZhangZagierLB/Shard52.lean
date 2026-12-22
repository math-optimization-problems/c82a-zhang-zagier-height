module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard44

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_960_64_ok : checkRange false 960 64 = (true, 16019940608) := by decide +kernel
theorem chunk_in_4032_64_ok : checkRange false 4032 64 = (true, (-17845222608)) := by decide +kernel
theorem chunk_in_7104_64_ok : checkRange false 7104 64 = (true, (-45828950583)) := by decide +kernel
theorem chunk_out_20480_64_ok : checkRange true 20480 64 = (true, 127951977596) := by decide +kernel

end ZhangZagierC82a
