module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard106

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2048_64_ok : checkRange false 2048 64 = (true, 11737759301) := by decide +kernel
theorem chunk_in_5120_64_ok : checkRange false 5120 64 = (true, (-54540021667)) := by decide +kernel
theorem chunk_out_18304_64_ok : checkRange true 18304 64 = (true, 116879811795) := by decide +kernel
theorem chunk_out_24448_64_ok : checkRange true 24448 64 = (true, 135909786316) := by decide +kernel

end ZhangZagierC82a
