module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard6

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1600_ok : checkRange false 1600 64 = (true, (-485498918)) := by decide +kernel
theorem chunk_out_4160_s0_ok : checkRange true 4160 16 = (true, (-16712887350)) := by decide +kernel
theorem chunk_out_4160_s1_ok : checkRange true 4176 16 = (true, (-16678738105)) := by decide +kernel
theorem chunk_out_4160_s2_ok : checkRange true 4192 16 = (true, (-16640717040)) := by decide +kernel
theorem chunk_out_4160_s3_ok : checkRange true 4208 16 = (true, (-16597854562)) := by decide +kernel
theorem chunk_out_8640_ok : checkRange true 8640 64 = (true, 220157062806) := by decide +kernel
theorem chunk_out_8768_ok : checkRange true 8768 64 = (true, 223731908732) := by decide +kernel

end ZhangZagierC82a
