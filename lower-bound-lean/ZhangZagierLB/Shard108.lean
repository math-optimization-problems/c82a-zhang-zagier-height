module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard100

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2240_64_ok : checkRange false 2240 64 = (true, 10484742063) := by decide +kernel
theorem chunk_in_5312_64_ok : checkRange false 5312 64 = (true, (-60606519869)) := by decide +kernel
theorem chunk_out_17920_64_ok : checkRange true 17920 64 = (true, 114402886808) := by decide +kernel
theorem chunk_out_24064_64_ok : checkRange true 24064 64 = (true, 135804013507) := by decide +kernel

end ZhangZagierC82a
