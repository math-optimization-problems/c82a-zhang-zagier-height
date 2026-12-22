module

public import ZhangZagierLB.FftD1R0
public import ZhangZagierLB.FftD1R1
public import ZhangZagierLB.FftD1R2
public import ZhangZagierLB.FftD1R3
public import ZhangZagierLB.FftD1R4
public import ZhangZagierLB.FftD1R5

@[expose] public section

namespace ZhangZagierC82a

def fftD1Lookup (j : Nat) : Int :=
  let q := j / 6
  match j % 6 with
  | 0 => DyadicVec.getRev 12 fftD1_r0 q
  | 1 => DyadicVec.getRev 12 fftD1_r1 q
  | 2 => DyadicVec.getRev 12 fftD1_r2 q
  | 3 => DyadicVec.getRev 12 fftD1_r3 q
  | 4 => DyadicVec.getRev 12 fftD1_r4 q
  | _ => DyadicVec.getRev 12 fftD1_r5 q

end ZhangZagierC82a
