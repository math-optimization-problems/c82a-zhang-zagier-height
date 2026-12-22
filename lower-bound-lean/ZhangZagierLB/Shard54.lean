module

public import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard46

@[expose] public section

namespace ZhangZagierC82a

theorem chunk_in_896_64_ok : checkRange false 896 64 = (true, 16158205361) := by decide +kernel
theorem chunk_in_3968_64_ok : checkRange false 3968 64 = (true, (-16045744344)) := by decide +kernel
theorem chunk_in_7040_64_ok : checkRange false 7040 64 = (true, (-47427636337)) := by decide +kernel
theorem chunk_out_20608_64_ok : checkRange true 20608 64 = (true, 128449860649) := by decide +kernel

end ZhangZagierC82a
