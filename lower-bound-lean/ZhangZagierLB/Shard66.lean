module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard58

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_512_64_ok : checkRange false 512 64 = (true, 16779043309) := by decide +kernel
theorem chunk_in_3584_64_ok : checkRange false 3584 64 = (true, (-6689545275)) := by decide +kernel
theorem chunk_in_6656_64_ok : checkRange false 6656 64 = (true, (-57845440859)) := by decide +kernel
theorem chunk_out_21376_64_ok : checkRange true 21376 64 = (true, 131092510141) := by decide +kernel

end ZhangZagierC82a
