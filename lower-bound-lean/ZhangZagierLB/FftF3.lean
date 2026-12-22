module

public import ZhangZagierLB.FftF3R0
public import ZhangZagierLB.FftF3R1
public import ZhangZagierLB.FftF3R2
public import ZhangZagierLB.FftF3R3
public import ZhangZagierLB.FftF3R4
public import ZhangZagierLB.FftF3R5

@[expose] public section

namespace ZhangZagierC82a

def fftF3Lookup (j : Nat) : Int :=
  let q := j / 6
  match j % 6 with
  | 0 => DyadicVec.getRev 12 fftF3_r0 q
  | 1 => DyadicVec.getRev 12 fftF3_r1 q
  | 2 => DyadicVec.getRev 12 fftF3_r2 q
  | 3 => DyadicVec.getRev 12 fftF3_r3 q
  | 4 => DyadicVec.getRev 12 fftF3_r4 q
  | _ => DyadicVec.getRev 12 fftF3_r5 q

end ZhangZagierC82a
