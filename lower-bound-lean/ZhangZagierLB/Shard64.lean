module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard56

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_576_64_ok : checkRange false 576 64 = (true, 16699449415) := by decide +kernel
theorem chunk_in_3648_64_ok : checkRange false 3648 64 = (true, (-8074178459)) := by decide +kernel
theorem chunk_in_6720_64_ok : checkRange false 6720 64 = (true, (-56100447676)) := by decide +kernel
theorem chunk_out_21248_64_ok : checkRange true 21248 64 = (true, 130692798229) := by decide +kernel

end ZhangZagierC82a
