module

public import ZhangZagierLB.FftP1R0
public import ZhangZagierLB.FftP1R1
public import ZhangZagierLB.FftP1R2
public import ZhangZagierLB.FftP1R3
public import ZhangZagierLB.FftP1R4
public import ZhangZagierLB.FftP1R5

@[expose] public section

namespace ZhangZagierC82a

def fftP1Lookup (j : Nat) : Int :=
  let q := j / 6
  match j % 6 with
  | 0 => DyadicVec.getRev 12 fftP1_r0 q
  | 1 => DyadicVec.getRev 12 fftP1_r1 q
  | 2 => DyadicVec.getRev 12 fftP1_r2 q
  | 3 => DyadicVec.getRev 12 fftP1_r3 q
  | 4 => DyadicVec.getRev 12 fftP1_r4 q
  | _ => DyadicVec.getRev 12 fftP1_r5 q

end ZhangZagierC82a
