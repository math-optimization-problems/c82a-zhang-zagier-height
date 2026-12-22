module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard97

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_2368_64_ok : checkRange false 2368 64 = (true, 9535498431) := by decide +kernel
theorem chunk_in_5440_64_ok : checkRange false 5440 64 = (true, (-64032256028)) := by decide +kernel
theorem chunk_out_17664_64_ok : checkRange true 17664 64 = (true, 112674750544) := by decide +kernel
theorem chunk_out_23808_64_ok : checkRange true 23808 64 = (true, 135655114230) := by decide +kernel

end ZhangZagierC82a
