module

public import ZhangZagierLB.FftGrid

@[expose] public section

namespace ZhangZagierC82a

def F34_SCALE : Nat := 1048576

def aF3ScaledVec : DyadicVec Int 11 :=
  DyadicVec.mapIdx (fun m v => let k := m + 1; intDivFloor (v * Int.ofNat F34_SCALE * SCALE_INT) (certDenom * k * k * k)) 11 0 aShiftVec

def aF4ScaledVec : DyadicVec Int 11 :=
  DyadicVec.mapIdx (fun m v => let k := m + 1; intDivFloor (v * Int.ofNat F34_SCALE * SCALE_INT) (certDenom * k * k * k * k)) 11 0 aShiftVec

end ZhangZagierC82a
