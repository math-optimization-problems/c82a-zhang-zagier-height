module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard20

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_320_ok : checkRange false 320 64 = (true, 33075984536) := by decide +kernel
theorem chunk_out_5952_ok : checkRange true 5952 64 = (true, 107200071455) := by decide +kernel
theorem chunk_out_8448_ok : checkRange true 8448 64 = (true, 214587242581) := by decide +kernel
theorem chunk_out_8896_ok : checkRange true 8896 64 = (true, 227221203964) := by decide +kernel
theorem chunk_out_10304_ok : checkRange true 10304 64 = (true, 256806710879) := by decide +kernel
theorem chunk_out_10880_ok : checkRange true 10880 64 = (true, 264214183121) := by decide +kernel
theorem chunk_out_11904_ok : checkRange true 11904 64 = (true, 270999513345) := by decide +kernel

end ZhangZagierC82a
