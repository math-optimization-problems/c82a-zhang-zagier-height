module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard70

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_256_64_ok : checkRange false 256 64 = (true, 17006707970) := by decide +kernel
theorem chunk_in_3328_64_ok : checkRange false 3328 64 = (true, (-1815277392)) := by decide +kernel
theorem chunk_in_6400_64_ok : checkRange false 6400 64 = (true, (-64209300592)) := by decide +kernel
theorem chunk_out_21888_64_ok : checkRange true 21888 64 = (true, 132530114142) := by decide +kernel

end ZhangZagierC82a
