module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard9

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_576_ok : checkRange false 576 64 = (true, 30855699312) := by decide +kernel
theorem chunk_in_2176_ok : checkRange false 2176 64 = (true, (-57644060537)) := by decide +kernel
theorem chunk_in_2880_ok : checkRange false 2880 64 = (true, (-139289075642)) := by decide +kernel
theorem chunk_out_6400_ok : checkRange true 6400 64 = (true, 136295081525) := by decide +kernel
theorem chunk_out_9152_ok : checkRange true 9152 64 = (true, 233849444432) := by decide +kernel
theorem chunk_out_11520_ok : checkRange true 11520 64 = (true, 269401524411) := by decide +kernel
theorem chunk_out_12160_ok : checkRange true 12160 64 = (true, 271437759279) := by decide +kernel

end ZhangZagierC82a
