module

public import ZhangZagierLB.FftP1R0
public import ZhangZagierLB.FftP1R1
public import ZhangZagierLB.FftP1R2

@[expose] public section

namespace ZhangZagierC82a

def fftP1Lookup (j : Nat) : Int :=
  let q := j / 3
  match j % 3 with
  | 0 => DyadicVec.getRev 11 fftP1_r0 q
  | 1 => DyadicVec.getRev 11 fftP1_r1 q
  | _ => DyadicVec.getRev 11 fftP1_r2 q

end ZhangZagierC82a
