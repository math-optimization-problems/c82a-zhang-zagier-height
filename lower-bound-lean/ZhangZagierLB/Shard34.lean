module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard110

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_1536_64_ok : checkRange false 1536 64 = (true, 14261664748) := by decide +kernel
theorem chunk_in_4608_64_ok : checkRange false 4608 64 = (true, (-36558120064)) := by decide +kernel
theorem chunk_in_7680_64_ok : checkRange false 7680 64 = (true, (-35976985187)) := by decide +kernel
theorem chunk_out_19328_64_ok : checkRange true 19328 64 = (true, 122714603354) := by decide +kernel

end ZhangZagierC82a
