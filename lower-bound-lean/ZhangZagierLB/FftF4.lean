module

public import ZhangZagierLB.FftF4R0
public import ZhangZagierLB.FftF4R1
public import ZhangZagierLB.FftF4R2
public import ZhangZagierLB.FftF4R3
public import ZhangZagierLB.FftF4R4
public import ZhangZagierLB.FftF4R5

@[expose] public section

namespace ZhangZagierC82a

def fftF4Lookup (j : Nat) : Int :=
  let q := j / 6
  match j % 6 with
  | 0 => DyadicVec.getRev 12 fftF4_r0 q
  | 1 => DyadicVec.getRev 12 fftF4_r1 q
  | 2 => DyadicVec.getRev 12 fftF4_r2 q
  | 3 => DyadicVec.getRev 12 fftF4_r3 q
  | 4 => DyadicVec.getRev 12 fftF4_r4 q
  | _ => DyadicVec.getRev 12 fftF4_r5 q

end ZhangZagierC82a
