module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard10

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_384_ok : checkRange false 384 64 = (true, 32644204886) := by decide +kernel
theorem chunk_in_3136_ok : checkRange false 3136 64 = (true, (-132129392257)) := by decide +kernel
theorem chunk_in_3456_ok : checkRange false 3456 64 = (true, (-99762129927)) := by decide +kernel
theorem chunk_out_6848_ok : checkRange true 6848 64 = (true, 157661527503) := by decide +kernel
theorem chunk_out_9600_ok : checkRange true 9600 64 = (true, 244109730572) := by decide +kernel
theorem chunk_out_9984_ok : checkRange true 9984 64 = (true, 251542767834) := by decide +kernel
theorem chunk_out_10368_ok : checkRange true 10368 64 = (true, 257760017174) := by decide +kernel

end ZhangZagierC82a
