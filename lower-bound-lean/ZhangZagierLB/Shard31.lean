module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard23

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_960_ok : checkRange false 960 64 = (true, 24551730232) := by decide +kernel
theorem chunk_in_2624_ok : checkRange false 2624 64 = (true, (-119136795065)) := by decide +kernel
theorem chunk_out_5888_ok : checkRange true 5888 64 = (true, 102213738468) := by decide +kernel
theorem chunk_out_7232_ok : checkRange true 7232 64 = (true, 171907832753) := by decide +kernel
theorem chunk_out_8512_ok : checkRange true 8512 64 = (true, 216477536616) := by decide +kernel
theorem chunk_out_10944_ok : checkRange true 10944 64 = (true, 264875938271) := by decide +kernel
theorem chunk_out_11136_ok : checkRange true 11136 64 = (true, 266669806060) := by decide +kernel

end ZhangZagierC82a
