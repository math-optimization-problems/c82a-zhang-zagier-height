module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard16

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_512_ok : checkRange false 512 64 = (true, 31538173177) := by decide +kernel
theorem chunk_in_3200_ok : checkRange false 3200 64 = (true, (-126777998350)) := by decide +kernel
theorem chunk_out_4672_ok : checkRange true 4672 64 = (true, (-37805421841)) := by decide +kernel
theorem chunk_out_7296_ok : checkRange true 7296 64 = (true, 174226001436) := by decide +kernel
theorem chunk_out_8704_ok : checkRange true 8704 64 = (true, 221955243709) := by decide +kernel
theorem chunk_out_9856_ok : checkRange true 9856 64 = (true, 249202092525) := by decide +kernel
theorem chunk_out_10560_ok : checkRange true 10560 64 = (true, 260423442669) := by decide +kernel

end ZhangZagierC82a
