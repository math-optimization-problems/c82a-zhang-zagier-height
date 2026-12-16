module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard11

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_448_ok : checkRange false 448 64 = (true, 32132851816) := by decide +kernel
theorem chunk_in_3520_ok : checkRange false 3520 64 = (true, (-93124041213)) := by decide +kernel
theorem chunk_out_4480_ok : checkRange true 4480 64 = (true, (-55632771721)) := by decide +kernel
theorem chunk_out_5760_ok : checkRange true 5760 64 = (true, 91586592107) := by decide +kernel
theorem chunk_out_6976_ok : checkRange true 6976 64 = (true, 162649860335) := by decide +kernel
theorem chunk_out_8256_ok : checkRange true 8256 64 = (true, 208680653096) := by decide +kernel
theorem chunk_out_10176_ok : checkRange true 10176 64 = (true, 254801062576) := by decide +kernel

end ZhangZagierC82a
