module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard104

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2112_64_ok : checkRange false 2112 64 = (true, 11341369523) := by decide +kernel
theorem chunk_in_5184_64_ok : checkRange false 5184 64 = (true, (-56663989681)) := by decide +kernel
theorem chunk_out_18176_64_ok : checkRange true 18176 64 = (true, 116071016191) := by decide +kernel
theorem chunk_out_24320_64_ok : checkRange true 24320 64 = (true, 135890200064) := by decide +kernel

end ZhangZagierC82a
