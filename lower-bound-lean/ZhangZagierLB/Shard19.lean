module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard15

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_1792_ok : checkRange false 1792 64 = (true, (-14742146225)) := by decide +kernel
theorem chunk_in_2432_ok : checkRange false 2432 64 = (true, (-93238884727)) := by decide +kernel
theorem chunk_out_4608_ok : checkRange true 4608 64 = (true, (-44699918665)) := by decide +kernel
theorem chunk_out_5056_ok : checkRange true 5056 64 = (true, 13711363655) := by decide +kernel
theorem chunk_out_7040_ok : checkRange true 7040 64 = (true, 165011600701) := by decide +kernel
theorem chunk_out_8320_ok : checkRange true 8320 64 = (true, 210690736946) := by decide +kernel
theorem chunk_out_10624_ok : checkRange true 10624 64 = (true, 261246146644) := by decide +kernel

end ZhangZagierC82a
