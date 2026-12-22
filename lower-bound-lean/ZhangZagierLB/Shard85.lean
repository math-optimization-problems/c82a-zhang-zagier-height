module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard59

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_out_10240_64_ok : checkRange true 10240 64 = (true, 10151321333) := by decide +kernel
theorem chunk_out_13312_64_ok : checkRange true 13312 64 = (true, 74395812121) := by decide +kernel
theorem chunk_out_16448_64_ok : checkRange true 16448 64 = (true, 103710664453) := by decide +kernel
theorem chunk_out_22592_64_ok : checkRange true 22592 64 = (true, 134089141229) := by decide +kernel

end ZhangZagierC82a
