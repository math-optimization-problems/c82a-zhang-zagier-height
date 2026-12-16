module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard17

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1856_ok : checkRange false 1856 64 = (true, (-20552327927)) := by decide +kernel
theorem chunk_in_2240_ok : checkRange false 2240 64 = (true, (-66354913543)) := by decide +kernel
theorem chunk_out_4800_ok : checkRange true 4800 64 = (true, (-21841341416)) := by decide +kernel
theorem chunk_out_4992_ok : checkRange true 4992 64 = (true, 4800492307) := by decide +kernel
theorem chunk_out_6656_ok : checkRange true 6656 64 = (true, 149334412380) := by decide +kernel
theorem chunk_out_7744_ok : checkRange true 7744 64 = (true, 190989763362) := by decide +kernel
theorem chunk_out_10688_ok : checkRange true 10688 64 = (true, 262036479239) := by decide +kernel

end ZhangZagierC82a
