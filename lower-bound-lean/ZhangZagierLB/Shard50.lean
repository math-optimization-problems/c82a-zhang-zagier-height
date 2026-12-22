module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard42

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1024_64_ok : checkRange false 1024 64 = (true, 15871122387) := by decide +kernel
theorem chunk_in_4096_64_ok : checkRange false 4096 64 = (true, (-19708891287)) := by decide +kernel
theorem chunk_in_7168_64_ok : checkRange false 7168 64 = (true, (-44310906138)) := by decide +kernel
theorem chunk_out_20352_64_ok : checkRange true 20352 64 = (true, 127437504725) := by decide +kernel

end ZhangZagierC82a
