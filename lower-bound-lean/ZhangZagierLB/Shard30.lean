module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard22

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_832_ok : checkRange false 832 64 = (true, 27128195837) := by decide +kernel
theorem chunk_in_2752_ok : checkRange false 2752 64 = (true, (-132151739476)) := by decide +kernel
theorem chunk_out_5440_ok : checkRange true 5440 64 = (true, 60997557312) := by decide +kernel
theorem chunk_out_7168_ok : checkRange true 7168 64 = (true, 169605782372) := by decide +kernel
theorem chunk_out_8192_ok : checkRange true 8192 64 = (true, 206627408786) := by decide +kernel
theorem chunk_out_10752_ok : checkRange true 10752 64 = (true, 262794535764) := by decide +kernel
theorem chunk_out_11264_ok : checkRange true 11264 64 = (true, 267706849917) := by decide +kernel

end ZhangZagierC82a
