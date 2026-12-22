module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard10

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_8128_4_ok : checkRange false 8128 4 = (true, (-2116035737)) := by decide +kernel
theorem chunk_in_8160_4_ok : checkRange false 8160 4 = (true, (-2111372627)) := by decide +kernel

end ZhangZagierC82a
