module

public import ZhangZagierLB.FftF3R0
public import ZhangZagierLB.FftF3R1
public import ZhangZagierLB.FftF3R2

@[expose] public section

namespace ZhangZagierC82a

def fftF3Lookup (j : Nat) : Int :=
  let q := j / 3
  match j % 3 with
  | 0 => DyadicVec.getRev 11 fftF3_r0 q
  | 1 => DyadicVec.getRev 11 fftF3_r1 q
  | _ => DyadicVec.getRev 11 fftF3_r2 q

end ZhangZagierC82a
