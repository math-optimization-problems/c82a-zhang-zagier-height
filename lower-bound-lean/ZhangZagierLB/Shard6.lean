module

public import ZhangZagierLB.PanelCore

@[expose] public section

namespace ZhangZagierC82a


theorem chunk_in_64_ok : checkRange false 64 64 = (true, 34060746303) := by decide +kernel
theorem chunk_in_1920_ok : checkRange false 1920 64 = (true, (-26922844853)) := by decide +kernel
theorem chunk_in_3264_ok : checkRange false 3264 64 = (true, (-120565493344)) := by decide +kernel
theorem chunk_in_3904_s0_ok : checkRange false 3904 16 = (true, (-17518801694)) := by decide +kernel
theorem chunk_in_3904_s1_ok : checkRange false 3920 16 = (true, (-17418123958)) := by decide +kernel
theorem chunk_in_3904_s2_ok : checkRange false 3936 16 = (true, (-17327899790)) := by decide +kernel
theorem chunk_in_3904_s3_ok : checkRange false 3952 16 = (true, (-17247440147)) := by decide +kernel
theorem chunk_out_6720_ok : checkRange true 6720 64 = (true, 152235720128) := by decide +kernel
theorem chunk_out_9344_ok : checkRange true 9344 64 = (true, 238459099145) := by decide +kernel

end ZhangZagierC82a
