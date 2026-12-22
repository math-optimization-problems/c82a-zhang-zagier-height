module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard48

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_832_64_ok : checkRange false 832 64 = (true, 16286172823) := by decide +kernel
theorem chunk_in_3904_64_ok : checkRange false 3904 64 = (true, (-14312798156)) := by decide +kernel
theorem chunk_in_6976_64_ok : checkRange false 6976 64 = (true, (-49093487281)) := by decide +kernel
theorem chunk_out_20736_64_ok : checkRange true 20736 64 = (true, 128931226748) := by decide +kernel

end ZhangZagierC82a
