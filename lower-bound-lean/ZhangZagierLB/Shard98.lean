module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard90

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2560_64_ok : checkRange false 2560 64 = (true, 7915463935) := by decide +kernel
theorem chunk_in_5632_64_ok : checkRange false 5632 64 = (true, (-67929356209)) := by decide +kernel
theorem chunk_out_17280_64_ok : checkRange true 17280 64 = (true, 109997776666) := by decide +kernel
theorem chunk_out_23424_64_ok : checkRange true 23424 64 = (true, 135314059107) := by decide +kernel

end ZhangZagierC82a
