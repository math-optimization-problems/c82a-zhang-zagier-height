module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard36

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1216_64_ok : checkRange false 1216 64 = (true, 15358431413) := by decide +kernel
theorem chunk_in_4288_64_ok : checkRange false 4288 64 = (true, (-25685360519)) := by decide +kernel
theorem chunk_in_7360_64_ok : checkRange false 7360 64 = (true, (-40344335856)) := by decide +kernel
theorem chunk_out_19968_64_ok : checkRange true 19968 64 = (true, 125793771687) := by decide +kernel

end ZhangZagierC82a
