module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard50

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_768_64_ok : checkRange false 768 64 = (true, 16404077285) := by decide +kernel
theorem chunk_in_3840_64_ok : checkRange false 3840 64 = (true, (-12648229912)) := by decide +kernel
theorem chunk_in_6912_64_ok : checkRange false 6912 64 = (true, (-50811196930)) := by decide +kernel
theorem chunk_out_20864_64_ok : checkRange true 20864 64 = (true, 129396140712) := by decide +kernel

end ZhangZagierC82a
