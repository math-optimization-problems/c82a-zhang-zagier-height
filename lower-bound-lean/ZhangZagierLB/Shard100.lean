module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard93

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2496_64_ok : checkRange false 2496 64 = (true, 8483523836) := by decide +kernel
theorem chunk_in_5568_64_ok : checkRange false 5568 64 = (true, (-66818386347)) := by decide +kernel
theorem chunk_out_17408_64_ok : checkRange true 17408 64 = (true, 110900930952) := by decide +kernel
theorem chunk_out_23552_64_ok : checkRange true 23552 64 = (true, 135443450439) := by decide +kernel

end ZhangZagierC82a
