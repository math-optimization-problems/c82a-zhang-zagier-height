module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard88

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2624_64_ok : checkRange false 2624 64 = (true, 7317271839) := by decide +kernel
theorem chunk_in_5696_64_ok : checkRange false 5696 64 = (true, (-68831879441)) := by decide +kernel
theorem chunk_out_17152_64_ok : checkRange true 17152 64 = (true, 109080907347) := by decide +kernel
theorem chunk_out_23296_64_ok : checkRange true 23296 64 = (true, 135168946423) := by decide +kernel

end ZhangZagierC82a
