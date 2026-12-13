module

public import ZhangZagierLB.FftP1
public import ZhangZagierLB.FftD1
public import ZhangZagierLB.FftF3
public import ZhangZagierLB.FftF4
public import ZhangZagierLB.CertValLit
public import ZhangZagierLB.CertDerLit

@[expose] public section

namespace ZhangZagierC82a


def N_PANELS : Nat := 6144
def N_IN : Nat := 2048

def subRot0 : Int × Int := (4503599590573944, 575702940492)
def subRot1 : Int × Int := (4503599618171358, 287851470834)
def subRot2 : Int × Int := (4503599625070711, 143925735490)

theorem subRot0_eq : subRot0 = scMidPiFrac 1 24576 := by rfl
theorem subRot1_eq : subRot1 = scMidPiFrac 1 49152 := by rfl
theorem subRot2_eq : subRot2 = scMidPiFrac 1 98304 := by rfl

def subRot (depth : Nat) : Int × Int :=
  match depth with
  | 0 => subRot0
  | 1 => subRot1
  | _ => subRot2

def p1AtPi52 : Int := (-84945885040631)
def f4AtPiScaled : Int := (-161929592588884108032)
def f2At0Sum : Int := (-114233537279672)
def f2AtPiSum : Int := 159262456555960
def f2AtP3Sum : Int := (-67694792147814)
def f1AtP3Raw : Int := 125501738067129

theorem p1AtPi52_eq :
    p1AtPi52 = DyadicVec.sumIdxInt (fun m v => if (m + 1) % 2 == 1 then -v else v) 11 0 aVal52Vec := by rfl

theorem f4AtPiScaled_eq :
    f4AtPiScaled = 2 * DyadicVec.sumIdxInt (fun m v => if (m + 1) % 2 == 1 then -v else v) 11 0 aF4ScaledVec := by rfl

def cos6Coeff (k : Nat) : Int :=
  match k % 6 with
  | 0 => 2 | 1 => 1 | 2 => (-1) | 3 => (-2) | 4 => (-1) | _ => 1

def sin6Coeff (k : Nat) : Int :=
  match k % 6 with
  | 1 => 1 | 2 => 1 | 4 => (-1) | 5 => (-1) | _ => 0

theorem f2At0Sum_eq :
    f2At0Sum = DyadicVec.sumIdxInt (fun m v => let k := m + 1; intDivFloor ((-2) * v * SCALE_INT) (certDenom * k * k)) 11 0 aShiftVec := by rfl
theorem f2AtPiSum_eq :
    f2AtPiSum = DyadicVec.sumIdxInt (fun m v => let k := m + 1; intDivFloor ((if k % 2 == 1 then 2 else (-2)) * v * SCALE_INT) (certDenom * k * k)) 11 0 aShiftVec := by rfl
theorem f2AtP3Sum_eq :
    f2AtP3Sum = DyadicVec.sumIdxInt (fun m v => let k := m + 1; intDivFloor ((-cos6Coeff k) * v * SCALE_INT) (certDenom * k * k)) 11 0 aShiftVec := by rfl
theorem f1AtP3Raw_eq :
    f1AtP3Raw = DyadicVec.sumIdxInt (fun m v => let k := m + 1; intDivFloor (sin6Coeff k * v * SCALE_INT) (certDenom * k)) 11 0 aShiftVec := by rfl

def p1Node (j : Nat) : Int := if j == N_PANELS then p1AtPi52 else fftP1Lookup j
def d1Node (j : Nat) : Int := if j == N_PANELS then 0 else -fftD1Lookup j
def f3Node (j : Nat) : Int := if j == N_PANELS then 0 else -2 * fftF3Lookup j
def f4Node (j : Nat) : Int := if j == N_PANELS then f4AtPiScaled else 2 * fftF4Lookup j

def a0Lo52 : Int := 391311213570509
def a0Hi52 : Int := 391311213570510
def oneMinusA0Lo52 : Int := 4112288413799986
def oneMinusA0Hi52 : Int := 4112288413799987
def hLo52 : Int := 2302811768238
def hHi52 : Int := 2302811768239
def hMid52 : Int := 2302811768238
def piIvl : FpInterval := ⟨piLo52, piHi52⟩
def pi2Ivl : FpInterval := ⟨44448746703040239, 44448746703040246⟩
def pi3Ivl : FpInterval := ⟨139639856103544752, 139639856103544785⟩
def facH2Ivl : FpInterval := ⟨5607137831686593939, 5607137831686594823⟩
def facH3Ivl : FpInterval := ⟨32897570089346822549227, 32897570089346830323655⟩

theorem a0Ivl_eq : a0Lo52 = intDivFloor (certA0Num * SCALE_INT) certDenom ∧
    a0Hi52 = intDivCeil (certA0Num * SCALE_INT) certDenom ∧
    oneMinusA0Lo52 = SCALE_INT - a0Hi52 ∧ oneMinusA0Hi52 = SCALE_INT - a0Lo52 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem hPiConsts_eq :
    hLo52 = intDivFloor piLo52 N_PANELS ∧ hHi52 = intDivCeil piHi52 N_PANELS ∧
    hMid52 = intDivFloor (hLo52 + hHi52) 2 ∧
    pi2Ivl = piIvl.mul piIvl ∧ pi3Ivl = pi2Ivl.mul piIvl ∧
    facH2Ivl = ⟨intDivFloor (2 * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT) pi2Ivl.hi.toNat,
                intDivCeil (2 * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT) pi2Ivl.lo.toNat⟩ ∧
    facH3Ivl = ⟨intDivFloor (6 * Int.ofNat N_PANELS * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT) pi3Ivl.hi.toNat,
                intDivCeil (6 * Int.ofNat N_PANELS * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT) pi3Ivl.lo.toNat⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def F3_ERR_SC : Int := 900000000
def F4_ERR_SC : Int := 900000000
def E_LO_52 : Int := 17132986365
def AV_THRESH : Int := 9007199254740
def REM_IN_52 : Int := 281600256
def REM_OUT_52 : Int := 283400256


def pow2SquaresStrictAux : Nat → Int → Int → List (Int × Int) → List (Int × Int)
  | 0, _, _, acc => acc
  | k + 1, px, py, acc =>
      evalStrictPair (fpComplexMul px py px py) fun qx qy =>
        pow2SquaresStrictAux k qx qy ((px, py) :: acc)

def pow2SquaresStrict (d : Nat) (ux uy : Int) : List (Int × Int) :=
  pow2SquaresStrictAux d ux uy []

def estrinEval : (d : Nat) → List (Int × Int) → DyadicVec Int d → Int × Int
  | 0, _, c => (c, 0)
  | 1, (ux, uy) :: _, (c0, c1) =>
      let c0' : Int := c0
      let c1' : Int := c1
      evalStrictInt (c0' + fpMulLo c1' ux) fun x =>
      evalStrictInt (fpMulLo c1' uy) fun y => (x, y)
  | d + 2, (px, py) :: rest, (l, r) =>
      evalStrictPair (estrinEval (d + 1) rest l) fun lx ly =>
      evalStrictPair (estrinEval (d + 1) rest r) fun rx ry =>
      evalStrictPair (fpComplexMul rx ry px py) fun mx my =>
      evalStrictInt (lx + mx) fun sx =>
      evalStrictInt (ly + my) fun sy => (sx, sy)
  | _ + 1, [], _ => (0, 0)

def powHi52Aux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, n, b, acc =>
      if n == 0 then acc
      else
        let acc' := if n &&& 1 == 1 then (acc * b) / SCALE_NAT + 1 else acc
        let b' := (b * b) / SCALE_NAT + 1
        powHi52Aux fuel (n >>> 1) b' acc'

def powHi52 (base n : Nat) : Nat := powHi52Aux 16 n base SCALE_NAT

def chooseDepthAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 11
  | fuel + 1, d, rHi =>
      if d ≥ 11 then 11
      else if rHi < SCALE_NAT - 10000 then
        let rp := powHi52 rHi (1 <<< d)
        let tv := (tailVal52 d * rp) / SCALE_NAT + 1
        let td := (tailDer52 d * rp) / SCALE_NAT + 1
        if tv ≤ 4000 && td ≤ 2000000 then d else chooseDepthAux fuel (d + 1) rHi
      else 11

structure NodeVals where
  gv : Int
  gd : Int
  uv : Int
  ud : Int
deriving Inhabited, BEq, DecidableEq

def evalNode (isOut : Bool) (j : Nat) : NodeVals :=
  let z := expHalfStep (2 * j)
  let zx := z.1; let zy := z.2
  let ux := if !isOut then SCALE_INT - zx else intDivFloor ((SCALE_INT - zx) * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat
  let uy := if !isOut then -zy else intDivFloor (zy * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat
  evalStrictInt ux fun ux =>
  evalStrictInt uy fun uy =>
  let rHi := normCeil52 ux uy + (if !isOut then 1600 else 3200)
  let d := chooseDepthAux 8 4 rHi
  let ps := pow2SquaresStrict d ux uy
  let vp := prefixFrom11 d aVal52Lit
  let dp := prefixFrom11 d aDer52Lit
  evalStrictPair (estrinEval vp.1 ps vp.2) fun vx vy =>
  evalStrictPair (estrinEval dp.1 ps dp.2) fun dx dy =>
  evalStrictInt (fpComplexMul ux uy vx vy).1 fun p2v =>
  let p1v := p1Node j; let d1v := d1Node j
  if !isOut then
    evalStrictInt (fpComplexMul zy (-zx) dx dy).1 fun p2d =>
      ⟨p1v + p2v + E_LO_52, d1v + p2d, -p2v, -p2d⟩
  else
    evalStrictPair (fpComplexMul ux uy ux uy) fun q2x q2y =>
    evalStrictPair (fpComplexMul (-zy) zx q2x q2y) fun izx izy =>
    evalStrictInt (fpComplexMul izx izy dx dy).1 fun p2d =>
    let hh := expHalfStep j
    let l2s := logNat52 (2 * hh.2.toNat)
    evalStrictInt (intDivFloor (l2s.lo + l2s.hi) 2) fun pl =>
    evalStrictInt (intDivFloor (hh.1 * SCALE_INT) (2 * hh.2).toNat) fun pld =>
      ⟨fpMulLo oneMinusA0Lo52 pl + p1v + p2v + E_LO_52,
       fpMulLo oneMinusA0Lo52 pld + d1v + p2d,
       fpMulLo a0Lo52 pl - p2v,
       fpMulLo a0Lo52 pld - p2d⟩


def ibpPanelLo (j : Nat) (y0 y1 d0 d1 : Int) : Int :=
  let a0I : FpInterval := ⟨a0Lo52, a0Hi52⟩
  evalStrictIvl (piIvl.mul ⟨y0 + y1, y0 + y1⟩) fun t1r =>
  evalStrictIvl ⟨intDivFloor t1r.lo (2 * N_PANELS), intDivCeil t1r.hi (2 * N_PANELS)⟩ fun t1 =>
  evalStrictIvl (pi2Ivl.mul ⟨d0 - d1, d0 - d1⟩) fun t2r =>
  evalStrictIvl ⟨intDivFloor t2r.lo (12 * N_PANELS * N_PANELS), intDivCeil t2r.hi (12 * N_PANELS * N_PANELS)⟩ fun t2 =>
  evalStrictIvl (a0I.mul (t1.add t2)) fun a0Part =>
  let nI : Int := Int.ofNat N_PANELS
  evalStrictIvl (FpInterval.sub ⟨3 * nI * (y1 - y0), 3 * nI * (y1 - y0)⟩ (piIvl.mul ⟨2 * d0 + d1, 2 * d0 + d1⟩)) fun numH2_0 =>
  evalStrictIvl (FpInterval.add ⟨3 * nI * (y0 - y1), 3 * nI * (y0 - y1)⟩ (piIvl.mul ⟨d0 + 2 * d1, d0 + 2 * d1⟩)) fun numH2_1 =>
  evalStrictIvl (FpInterval.add ⟨2 * nI * (y0 - y1), 2 * nI * (y0 - y1)⟩ (piIvl.mul ⟨d0 + d1, d0 + d1⟩)) fun numH3 =>
  evalStrictIvl (facH2Ivl.mul numH2_0) fun H2_0 =>
  evalStrictIvl (facH2Ivl.mul numH2_1) fun H2_1 =>
  evalStrictIvl (facH3Ivl.mul numH3) fun H3 =>
  let f3_0v := f3Node j; let f3_1v := f3Node (j + 1)
  let f4_dv := f4Node (j + 1) - f4Node j
  let f3_0 : FpInterval := ⟨f3_0v - F3_ERR_SC, f3_0v + F3_ERR_SC⟩
  let f3_1 : FpInterval := ⟨f3_1v - F3_ERR_SC, f3_1v + F3_ERR_SC⟩
  let f4_d : FpInterval := ⟨f4_dv - 2 * F4_ERR_SC, f4_dv + 2 * F4_ERR_SC⟩
  evalStrictIvl (FpInterval.sub (FpInterval.sub (f3_1.mul H2_1) (f3_0.mul H2_0)) (f4_d.mul H3)) fun scPart =>
  a0Part.lo + intDivFloor scPart.lo F34_SCALE


structure PolySpec where
  wLo : Int
  wHi : Int
  coeffs : List Int
  m3 : Nat
  m4 : Nat
  ev0 : Nat
  ev1 : Nat
  ev2 : Nat
  ev3 : Nat

def certPolySpecs : List PolySpec :=
  [ ⟨w52Lo1, w52Hi1, [0, 1, (-1)], rM3_1, rM4_1, 7512, 12516, 22524, 42540⟩,
    ⟨w52Lo2, w52Hi2, [(-1), 1, (-1)], rM3_2, rM4_2, 7512, 12516, 22524, 42540⟩,
    ⟨w52Lo3, w52Hi3, [1, (-3), 7, (-10), 11, (-10), 8, (-4), 1], rM3_3, rM4_3, 562968, 2739708, 14749308, 85215636⟩,
    ⟨w52Lo4, w52Hi4, [1, (-6), 23, (-61), 124, (-201), 271, (-315), 328, (-311), 269, (-209), 141, (-77), 31, (-8), 1],
      rM3_4, rM4_4, 48143518, 432015370, 4184069614, 43005747130⟩ ]

structure PolyDerivVals where
  v0x : Int
  v0y : Int
  v1x : Int
  v1y : Int
  v2x : Int
  v2y : Int
  v3x : Int
  v3y : Int

def evalPolyLoop (zx zy : Int) : List Int → Nat → Int → Int → PolyDerivVals → PolyDerivVals
  | [], _, _, _, acc => acc
  | rk :: rest, k, zpx, zpy, acc =>
      let kI : Int := Int.ofNat k
      let k2 : Int := kI * kI
      let k3 : Int := k2 * kI
      if rk == 0 then
        evalStrictPair (fpComplexMul zpx zpy zx zy) fun nx ny =>
          evalPolyLoop zx zy rest (k + 1) nx ny acc
      else
        let tx := rk * zpx; let ty := rk * zpy
        evalStrictInt (acc.v0x + tx) fun n0x => evalStrictInt (acc.v0y + ty) fun n0y =>
        evalStrictInt (acc.v1x - kI * ty) fun n1x => evalStrictInt (acc.v1y + kI * tx) fun n1y =>
        evalStrictInt (acc.v2x - k2 * tx) fun n2x => evalStrictInt (acc.v2y - k2 * ty) fun n2y =>
        evalStrictInt (acc.v3x + k3 * ty) fun n3x => evalStrictInt (acc.v3y - k3 * tx) fun n3y =>
        evalStrictPair (fpComplexMul zpx zpy zx zy) fun nx ny =>
          evalPolyLoop zx zy rest (k + 1) nx ny ⟨n0x, n0y, n1x, n1y, n2x, n2y, n3x, n3y⟩

structure CubicState where
  g0 : Int
  g1 : Int
  g2 : Int
  g3 : Int
  rem : Int

def applyOnePoly (zx zy _hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid : Int)
    (ps : PolySpec) (st : CubicState) : CubicState :=
  let v := evalPolyLoop zx zy ps.coeffs 0 SCALE_INT 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  let av0Lo : Int := Int.ofNat (normFloor52 v.v0x v.v0y) - Int.ofNat ps.ev0
  let av0Hi : Nat := normCeil52 v.v0x v.v0y + ps.ev0
  if av0Lo < AV_THRESH then
    let av1Hi : Int := Int.ofNat (normCeil52 v.v1x v.v1y + ps.ev1)
    let av2Hi : Int := Int.ofNat (normCeil52 v.v2x v.v2y + ps.ev2)
    let uHi : Int := Int.ofNat av0Hi + fpMulHi av1Hi radHi + intDivCeil (fpMulHi av2Hi rad2Hi) 2 +
      intDivCeil (Int.ofNat ps.m3 * rad3Hi) 6
    let lU := logNat52 (max uHi.toNat 1)
    let wLog := if lU.hi ≥ 0 then fpMulHi ps.wHi lU.hi else fpMulHi ps.wLo lU.hi
    evalStrictInt (st.g0 - wLog) fun ng0 => ⟨ng0, st.g1, st.g2, st.g3, st.rem⟩
  else
    let den : Nat := (v.v0x * v.v0x + v.v0y * v.v0y).toNat
    let av0LoN : Nat := av0Lo.toNat
    let a1x := fpMulLo v.v1x hMid; let a1y := fpMulLo v.v1y hMid
    let a2x := intDivFloor (fpMulLo v.v2x h2Mid) 2; let a2y := intDivFloor (fpMulLo v.v2y h2Mid) 2
    let a3x := intDivFloor (fpMulLo v.v3x h3Mid) 6; let a3y := intDivFloor (fpMulLo v.v3y h3Mid) 6
    let q1x := intDivFloor ((a1x * v.v0x + a1y * v.v0y) * SCALE_INT) den
    let q1y := intDivFloor ((a1y * v.v0x - a1x * v.v0y) * SCALE_INT) den
    let q2x := intDivFloor ((a2x * v.v0x + a2y * v.v0y) * SCALE_INT) den
    let q2y := intDivFloor ((a2y * v.v0x - a2x * v.v0y) * SCALE_INT) den
    let q3x := intDivFloor ((a3x * v.v0x + a3y * v.v0y) * SCALE_INT) den
    let q3y := intDivFloor ((a3y * v.v0x - a3x * v.v0y) * SCALE_INT) den
    let q1n : Int := Int.ofNat (normCeil52 q1x q1y)
    let q2n : Int := Int.ofNat (normCeil52 q2x q2y)
    let q3n : Int := Int.ofNat (normCeil52 q3x q3y)
    let errA1 := fpMulHi (Int.ofNat ps.ev1) hHi + intDivCeil (Int.ofNat (normCeil52 v.v1x v.v1y)) SCALE_NAT + 4
    let errA2 := intDivCeil (fpMulHi (Int.ofNat ps.ev2) h2Hi + 2 * intDivCeil (fpMulHi (Int.ofNat (normCeil52 v.v2x v.v2y)) hHi) SCALE_NAT) 2 + 4
    let errA3 := intDivCeil (fpMulHi (Int.ofNat ps.ev3) h3Hi + 3 * intDivCeil (fpMulHi (Int.ofNat (normCeil52 v.v3x v.v3y)) h2Hi) SCALE_NAT) 6 + 4
    let eq1 := intDivCeil ((errA1 + fpMulHi q1n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    let eq2 := intDivCeil ((errA2 + fpMulHi q2n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    let eq3 := intDivCeil ((errA3 + fpMulHi q3n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    let errQ := intDivCeil (Int.ofNat ps.m4 * rad4Hi * SCALE_INT) (24 * av0LoN) +
      intDivCeil eq1 2 + intDivCeil eq2 4 + intDivCeil eq3 8
    let u1 := 2 * q1x
    let u2 := 2 * q2x + fpMulLo q1x q1x + fpMulLo q1y q1y
    let u3 := 2 * q3x + 2 * (fpMulLo q1x q2x + fpMulLo q1y q2y)
    let qMax := intDivCeil q1n 2 + intDivCeil q2n 4 + intDivCeil q3n 8 + errQ
    let q23 := intDivCeil q2n 4 + intDivCeil q3n 8
    let remU := fpMulHi q23 q23 + intDivCeil (2 * fpMulHi q1n q3n) 16 + 2 * fpMulHi (SCALE_INT + qMax) errQ + 8
    let A := intDivCeil (intAbs u1) 2
    let B := intDivCeil (intAbs u2 + 2) 4 + intDivCeil (intAbs u3 + 4) 8
    let uMax := A + B + remU
    let l1 := u1
    let l2 := u2 - intDivFloor (fpMulLo u1 u1) 2
    let l3 := u3 - fpMulLo u1 u2 + intDivFloor (fpMulLo (fpMulLo u1 u1) u1) 3
    let AB := A + B
    let ab3mA3 := fpMulHi (fpMulHi AB AB) AB - fpMulLo (fpMulLo A A) A
    let uRound := intDivCeil (intAbs u1 * 4) SCALE_NAT + 32
    let remLog := fpMulHi (SCALE_INT + uMax + fpMulHi uMax uMax) remU +
      intDivCeil (fpMulHi (intAbs u1) (intAbs u3 + 4)) 16 + intDivCeil ab3mA3 3 + uRound
    let lav0 := logNat52 av0Hi
    let wLog0 := if lav0.hi ≥ 0 then fpMulHi ps.wHi lav0.hi else fpMulHi ps.wLo lav0.hi
    let dl1 := intDivFloor (fpMulLo ps.wLo l1) 2
    let dl2 := intDivFloor (fpMulLo ps.wLo l2) 2
    let dl3 := intDivFloor (fpMulLo ps.wLo l3) 2
    let wCoeffErr := intDivCeil (intAbs l1 + 4) 2 + intDivCeil (intAbs l2 + 4) 4 + intDivCeil (intAbs l3 + 4) 8
    let dRem := intDivCeil (fpMulHi ps.wHi remLog) 2 + intDivCeil wCoeffErr SCALE_NAT + 8
    evalStrictInt (st.g0 - wLog0) fun ng0 => evalStrictInt (st.g1 - dl1) fun ng1 =>
    evalStrictInt (st.g2 - dl2) fun ng2 => evalStrictInt (st.g3 - dl3) fun ng3 =>
    evalStrictInt (st.rem + dRem) fun nrem =>
      ⟨ng0, ng1, ng2, ng3, nrem⟩

def evalSub52 (zx zy hLo hHi : Int) (st0 : CubicState) : Bool :=
  let hMid := intDivFloor (hLo + hHi) 2
  let radHi := intDivCeil hHi 2
  let h2Hi := fpMulHi hHi hHi; let h3Hi := fpMulHi h2Hi hHi
  let rad2Hi := fpMulHi radHi radHi; let rad3Hi := fpMulHi rad2Hi radHi; let rad4Hi := fpMulHi rad2Hi rad2Hi
  let h2Mid := fpMulLo hMid hMid; let h3Mid := fpMulLo h2Mid hMid
  let st := certPolySpecs.foldl (fun s p => applyOnePoly zx zy hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid p s) st0
  checkCubicMin52 st.g0 st.g1 st.g2 st.g3 st.rem target52

def checkPanel52Aux (evalSub : Int → Int → Int → Int → CubicState → Bool) :
    Nat → Int → Int → Int → Int → CubicState → Bool
  | 0, zx, zy, hLo, hHi, st => evalSub zx zy hLo hHi st
  | d + 1, zx, zy, hLo, hHi, st =>
      if evalSub zx zy hLo hHi st then true
      else
        let rot := subRot (3 - (d + 1))
        let hLo2 := intDivFloor hLo 2; let hHi2 := intDivCeil hHi 2
        let checkHalf (sgn : Int) : Bool :=
          evalStrictPair (fpComplexMul zx zy rot.1 (sgn * rot.2)) fun z2x z2y =>
          let ng0 := st.g0 + intDivFloor (sgn * st.g1) 4 + intDivFloor st.g2 16 + intDivFloor (sgn * st.g3) 64
          let ng1 := intDivFloor st.g1 2 + intDivFloor (sgn * st.g2) 4 + intDivFloor (3 * st.g3) 32
          let ng2 := intDivFloor st.g2 4 + intDivFloor (3 * sgn * st.g3) 16
          let ng3 := intDivFloor st.g3 8
          checkPanel52Aux evalSub d z2x z2y hLo2 hHi2 ⟨ng0, ng1, ng2, ng3, st.rem + 8⟩
        checkHalf (-1) && checkHalf 1

def checkPanel52 (depth : Nat) (zx zy hLo hHi : Int) (st : CubicState) : Bool :=
  checkPanel52Aux evalSub52 depth zx zy hLo hHi st

def checkOnePanelAux (checkP : Nat → Int → Int → Int → Int → CubicState → Bool)
    (isOut : Bool) (j : Nat) (n0 n1 : NodeVals) : Bool × Int :=
  let g0 := intDivFloor (n0.gv + n1.gv) 2 + intDivFloor (fpMulLo hMid52 (n0.gd - n1.gd)) 8
  let g1 := intDivFloor (3 * (n1.gv - n0.gv)) 2 - intDivFloor (fpMulLo hMid52 (n0.gd + n1.gd)) 4
  let g2 := intDivFloor (fpMulLo hMid52 (n1.gd - n0.gd)) 2
  let g3 := 2 * (n0.gv - n1.gv) + fpMulLo hMid52 (n0.gd + n1.gd)
  let rem0 := if isOut then REM_OUT_52 else REM_IN_52
  let zm := expHalfStep (2 * j + 1)
  if !checkP 3 zm.1 zm.2 hLo52 hHi52 ⟨g0, g1, g2, g3, rem0⟩ then
    (false, 0)
  else
    evalStrictInt (ibpPanelLo j n0.uv n1.uv n0.ud n1.ud) fun v => (true, v)

def checkOnePanel (isOut : Bool) (j : Nat) (n0 n1 : NodeVals) : Bool × Int :=
  checkOnePanelAux checkPanel52 isOut j n0 n1

@[inline] def evalStrictNodeVals {α : Type} (n : NodeVals) (f : NodeVals → α) : α :=
  evalStrictInt n.gv fun gv => evalStrictInt n.gd fun gd =>
  evalStrictInt n.uv fun uv => evalStrictInt n.ud fun ud => f ⟨gv, gd, uv, ud⟩

def checkRangeSplit (isOut : Bool) : Nat → Nat → Nat → NodeVals → NodeVals → Bool × Int
  | 0, _, _, _, _ => (false, 0)
  | _ + 1, _, 0, _, _ => (true, 0)
  | _ + 1, jStart, 1, nL, nR => checkOnePanel isOut jStart nL nR
  | fuel + 1, jStart, count, nL, nR =>
      let mid := count / 2
      evalStrictNodeVals (evalNode isOut (jStart + mid)) fun nM =>
        let resL := checkRangeSplit isOut fuel jStart mid nL nM
        if !resL.1 then (false, 0)
        else
          let resR := checkRangeSplit isOut fuel (jStart + mid) (count - mid) nM nR
          if !resR.1 then (false, 0)
          else evalStrictInt (resL.2 + resR.2) fun tot => (true, tot)

def checkRange (isOut : Bool) (jStart count : Nat) : Bool × Int :=
  evalStrictNodeVals (evalNode isOut jStart) fun nL =>
  evalStrictNodeVals (evalNode isOut (jStart + count)) fun nR =>
    checkRangeSplit isOut 6 jStart count nL nR

end ZhangZagierC82a
