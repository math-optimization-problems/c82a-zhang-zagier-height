module

public import ZhangZagierLB.FftP1
public import ZhangZagierLB.FftD1
public import ZhangZagierLB.FftF3
public import ZhangZagierLB.FftF4
public import ZhangZagierLB.FastLog
public import ZhangZagierLB.BlockCertLit

@[expose] public section

namespace ZhangZagierC82a


def N_PANELS : Nat := 12288
def N_IN : Nat := 4096

def subRot0 : Int × Int := (4503599618171358, 287851470834)
def subRot1 : Int × Int := (4503599625070711, 143925735490)
def subRot2 : Int × Int := (4503599626795550, 71962867754)

theorem subRot0_eq : subRot0 = scMidPiFrac 1 49152 := by rfl
theorem subRot1_eq : subRot1 = scMidPiFrac 1 98304 := by rfl
theorem subRot2_eq : subRot2 = scMidPiFrac 1 196608 := by rfl

def subRot (depth : Nat) : Int × Int :=
  match depth with
  | 0 => subRot0
  | 1 => subRot1
  | _ => subRot2

def p1AtPi52 : Int := (-84797927121797)
def f4AtPiScaled : Int := (-161657319722814455826)
def f2At0Sum : Int := (-114046365372050)
def f2AtPiSum : Int := 158987451222718
def f2AtP3Sum : Int := (-67581437555285)
def f1AtP3Raw : Int := 125313348129744

theorem p1AtPi52_eq :
    p1AtPi52 = DyadicVec.sumIdxInt (fun m v => if (m + 1) % 2 == 1 then -v else v) 12 0 aVal52Vec := by rfl

theorem f4AtPiScaled_eq :
    f4AtPiScaled = 2 * DyadicVec.sumIdxInt (fun m v => if (m + 1) % 2 == 1 then -v else v) 12 0 aF4ScaledVec := by rfl

def cos6Coeff (k : Nat) : Int :=
  match k % 6 with
  | 0 => 2 | 1 => 1 | 2 => (-1) | 3 => (-2) | 4 => (-1) | _ => 1

def sin6Coeff (k : Nat) : Int :=
  match k % 6 with
  | 1 => 1 | 2 => 1 | 4 => (-1) | 5 => (-1) | _ => 0

theorem f2At0Sum_eq :
    f2At0Sum = DyadicVec.sumIdxInt (fun m v => let k := m + 1; intDivFloor ((-2) * v * SCALE_INT) (certDenom * k * k)) 12 0 aShiftVec := by rfl
theorem f2AtPiSum_eq :
    f2AtPiSum = DyadicVec.sumIdxInt (fun m v => let k := m + 1; intDivFloor ((if k % 2 == 1 then 2 else (-2)) * v * SCALE_INT) (certDenom * k * k)) 12 0 aShiftVec := by rfl
theorem f2AtP3Sum_eq :
    f2AtP3Sum = DyadicVec.sumIdxInt (fun m v => let k := m + 1; intDivFloor ((-cos6Coeff k) * v * SCALE_INT) (certDenom * k * k)) 12 0 aShiftVec := by rfl
theorem f1AtP3Raw_eq :
    f1AtP3Raw = DyadicVec.sumIdxInt (fun m v => let k := m + 1; intDivFloor (sin6Coeff k * v * SCALE_INT) (certDenom * k)) 12 0 aShiftVec := by rfl

def p1Node (j : Nat) : Int := if j == N_PANELS then p1AtPi52 else fftP1Lookup j
def d1Node (j : Nat) : Int := if j == N_PANELS then 0 else -fftD1Lookup j
def f3Node (j : Nat) : Int := if j == N_PANELS then 0 else -2 * fftF3Lookup j
def f4Node (j : Nat) : Int := if j == N_PANELS then f4AtPiScaled else 2 * fftF4Lookup j

def a0Lo52 : Int := 390656913412902
def a0Hi52 : Int := 390656913412903
def oneMinusA0Lo52 : Int := 4112942713957593
def oneMinusA0Hi52 : Int := 4112942713957594
def hLo52 : Int := 1151405884119
def hHi52 : Int := 1151405884120
def hMid52 : Int := 1151405884119
def piIvl : FpInterval := ⟨piLo52, piHi52⟩
def pi2Ivl : FpInterval := ⟨44448746703040239, 44448746703040246⟩
def pi3Ivl : FpInterval := ⟨139639856103544752, 139639856103544785⟩
def facH2Ivl : FpInterval := ⟨11214275663373187879, 11214275663373189646⟩
def facH3Ivl : FpInterval := ⟨131590280357387290196910, 131590280357387321294618⟩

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

def F3_ERR_SC : Int := 1000000000
def F4_ERR_SC : Int := 1000000000
def E_LO_52 : Int := 844484710
def AV_THRESH : Int := 9007199254740
def REM_IN_52 : Int := 32254173
def REM_OUT_52 : Int := 32630520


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
  | 0, _, _ => 12
  | fuel + 1, d, rHi =>
      if d ≥ 12 then 12
      else if rHi < SCALE_NAT - 10000 then
        let rp := powHi52 rHi (1 <<< d)
        let tv := (tailVal52 d * rp) / SCALE_NAT + 1
        let td := (tailDer52 d * rp) / SCALE_NAT + 1
        if tv ≤ 4000 && td ≤ 2000000 then d else chooseDepthAux fuel (d + 1) rHi
      else 12

structure NodeVals where
  gv : Int
  gd : Int
  uv : Int
  ud : Int
deriving Inhabited, BEq, DecidableEq

@[inline] def matchPair {α : Type} (p : Int × Int) (k : Int → Int → α) : α :=
  match p with
  | (a, b) => evalStrictInt a fun a => evalStrictInt b fun b => k a b

theorem matchPair_eq {α : Type} (p : Int × Int) (k : Int → Int → α) :
    matchPair p k = k p.1 p.2 := by
  rcases p with ⟨a, b⟩
  simp only [matchPair, evalStrictInt]
  cases a <;> cases b <;> rfl

@[inline] def evalStrictQuad {α : Type} (q : (Int × Int) × (Int × Int))
    (k : Int → Int → Int → Int → α) : α :=
  match q with
  | ((vx, vy), (dx, dy)) =>
      evalStrictInt vx fun vx => evalStrictInt vy fun vy =>
      evalStrictInt dx fun dx => evalStrictInt dy fun dy =>
        k vx vy dx dy

theorem evalStrictQuad_eq {α : Type} (q : (Int × Int) × (Int × Int))
    (k : Int → Int → Int → Int → α) :
    evalStrictQuad q k = k q.1.1 q.1.2 q.2.1 q.2.2 := by
  rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [evalStrictQuad, evalStrictInt]
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def evalNode (isOut : Bool) (j : Nat) : NodeVals :=
  matchPair (expHalfStep (2 * j)) fun zx zy =>
  let ux := if !isOut then SCALE_INT - zx else intDivFloor ((SCALE_INT - zx) * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat
  let uy := if !isOut then -zy else intDivFloor (zy * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat
  evalStrictInt ux fun ux =>
  evalStrictInt uy fun uy =>
  let rHi := normCeil52 ux uy + (if !isOut then 1600 else 3200)
  let d := chooseDepthAux 7 5 rHi
  evalStrictQuad (evalBlock32Pair d ux uy) fun vx vy dx dy =>
  evalStrictInt (fpComplexMul ux uy vx vy).1 fun p2v =>
  let p1v := p1Node j; let d1v := d1Node j
  if !isOut then
    evalStrictInt (fpComplexMul zy (-zx) dx dy).1 fun p2d =>
      ⟨p1v + p2v + E_LO_52, d1v + p2d, -p2v, -p2d⟩
  else
    matchPair (fpComplexMul ux uy ux uy) fun q2x q2y =>
    matchPair (fpComplexMul (-zy) zx q2x q2y) fun izx izy =>
    evalStrictInt (fpComplexMul izx izy dx dy).1 fun p2d =>
    matchPair (expHalfStep j) fun hhx hhy =>
    match fastLogNat52 (2 * hhy.toNat) with
    | ⟨lLo, lHi⟩ =>
      evalStrictInt (intDivFloor (lLo + lHi) 2) fun pl =>
      evalStrictInt (intDivFloor (hhx * SCALE_INT) (2 * hhy).toNat) fun pld =>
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

@[inline] def evalStrictPolyDeriv {α : Type} (v : PolyDerivVals) (k : PolyDerivVals → α) : α :=
  match v with
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩ =>
      evalStrictInt a0 fun a0 => evalStrictInt b0 fun b0 =>
      evalStrictInt a1 fun a1 => evalStrictInt b1 fun b1 =>
      evalStrictInt a2 fun a2 => evalStrictInt b2 fun b2 =>
      evalStrictInt a3 fun a3 => evalStrictInt b3 fun b3 =>
        k ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩

def buildZPows (zx zy : Int) : Nat → Int → Int → List (Int × Int)
  | 0, _, _ => []
  | n + 1, px, py =>
      matchPair (fpComplexMul px py zx zy) fun nx ny =>
        (px, py) :: buildZPows zx zy n nx ny

@[inline] def withZPows17 {α : Type} (zx zy : Int) (k : List (Int × Int) → α) : α :=
  matchPair (fpComplexMul SCALE_INT 0 zx zy) fun p1x p1y =>
  matchPair (fpComplexMul p1x p1y zx zy) fun p2x p2y =>
  matchPair (fpComplexMul p2x p2y zx zy) fun p3x p3y =>
  matchPair (fpComplexMul p3x p3y zx zy) fun p4x p4y =>
  matchPair (fpComplexMul p4x p4y zx zy) fun p5x p5y =>
  matchPair (fpComplexMul p5x p5y zx zy) fun p6x p6y =>
  matchPair (fpComplexMul p6x p6y zx zy) fun p7x p7y =>
  matchPair (fpComplexMul p7x p7y zx zy) fun p8x p8y =>
  matchPair (fpComplexMul p8x p8y zx zy) fun p9x p9y =>
  matchPair (fpComplexMul p9x p9y zx zy) fun p10x p10y =>
  matchPair (fpComplexMul p10x p10y zx zy) fun p11x p11y =>
  matchPair (fpComplexMul p11x p11y zx zy) fun p12x p12y =>
  matchPair (fpComplexMul p12x p12y zx zy) fun p13x p13y =>
  matchPair (fpComplexMul p13x p13y zx zy) fun p14x p14y =>
  matchPair (fpComplexMul p14x p14y zx zy) fun p15x p15y =>
  matchPair (fpComplexMul p15x p15y zx zy) fun p16x p16y =>
    k [(SCALE_INT, 0), (p1x, p1y), (p2x, p2y), (p3x, p3y), (p4x, p4y),
       (p5x, p5y), (p6x, p6y), (p7x, p7y), (p8x, p8y), (p9x, p9y),
       (p10x, p10y), (p11x, p11y), (p12x, p12y), (p13x, p13y),
       (p14x, p14y), (p15x, p15y), (p16x, p16y)]

def evalPolyFromPows : List Int → Nat → List (Int × Int) → PolyDerivVals → PolyDerivVals
  | [], _, _, acc => acc
  | _, _, [], acc => acc
  | rk :: rest, k, (zpx, zpy) :: zpRest, acc =>
      if rk == 0 then evalPolyFromPows rest (k + 1) zpRest acc
      else
        let kI : Int := Int.ofNat k
        let k2 : Int := kI * kI
        let k3 : Int := k2 * kI
        let tx := rk * zpx; let ty := rk * zpy
        evalStrictInt (acc.v0x + tx) fun n0x => evalStrictInt (acc.v0y + ty) fun n0y =>
        evalStrictInt (acc.v1x - kI * ty) fun n1x => evalStrictInt (acc.v1y + kI * tx) fun n1y =>
        evalStrictInt (acc.v2x - k2 * tx) fun n2x => evalStrictInt (acc.v2y - k2 * ty) fun n2y =>
        evalStrictInt (acc.v3x + k3 * ty) fun n3x => evalStrictInt (acc.v3y - k3 * tx) fun n3y =>
          evalPolyFromPows rest (k + 1) zpRest ⟨n0x, n0y, n1x, n1y, n2x, n2y, n3x, n3y⟩

def applyOnePolyFromVals (_hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid : Int)
    (ps : PolySpec) (v : PolyDerivVals) (st : CubicState) : CubicState :=
  match st with
  | ⟨sg0, sg1, sg2, sg3, srem⟩ =>
  evalStrictInt (Int.ofNat (normFloor52 v.v0x v.v0y) - Int.ofNat ps.ev0) fun av0Lo =>
  bNat (normCeil52 v.v0x v.v0y + ps.ev0) fun av0Hi =>
  if av0Lo < AV_THRESH then
    let av1Hi : Int := Int.ofNat (normCeil52 v.v1x v.v1y + ps.ev1)
    let av2Hi : Int := Int.ofNat (normCeil52 v.v2x v.v2y + ps.ev2)
    let uHi : Int := Int.ofNat av0Hi + fpMulHi av1Hi radHi + intDivCeil (fpMulHi av2Hi rad2Hi) 2 +
      intDivCeil (Int.ofNat ps.m3 * rad3Hi) 6
    evalStrictInt (fastLogNat52 (max uHi.toNat 1)).hi fun lUhi =>
    let wLog := if lUhi ≥ 0 then fpMulHi ps.wHi lUhi else fpMulHi ps.wLo lUhi
    evalStrictInt (sg0 - wLog) fun ng0 => ⟨ng0, sg1, sg2, sg3, srem⟩
  else
    bNat (v.v0x * v.v0x + v.v0y * v.v0y).toNat fun den =>
    bNat av0Lo.toNat fun av0LoN =>
    evalStrictInt (fpMulLo v.v1x hMid) fun a1x => evalStrictInt (fpMulLo v.v1y hMid) fun a1y =>
    evalStrictInt (intDivFloor (fpMulLo v.v2x h2Mid) 2) fun a2x => evalStrictInt (intDivFloor (fpMulLo v.v2y h2Mid) 2) fun a2y =>
    evalStrictInt (intDivFloor (fpMulLo v.v3x h3Mid) 6) fun a3x => evalStrictInt (intDivFloor (fpMulLo v.v3y h3Mid) 6) fun a3y =>
    evalStrictInt (intDivFloor ((a1x * v.v0x + a1y * v.v0y) * SCALE_INT) den) fun q1x =>
    evalStrictInt (intDivFloor ((a1y * v.v0x - a1x * v.v0y) * SCALE_INT) den) fun q1y =>
    evalStrictInt (intDivFloor ((a2x * v.v0x + a2y * v.v0y) * SCALE_INT) den) fun q2x =>
    evalStrictInt (intDivFloor ((a2y * v.v0x - a2x * v.v0y) * SCALE_INT) den) fun q2y =>
    evalStrictInt (intDivFloor ((a3x * v.v0x + a3y * v.v0y) * SCALE_INT) den) fun q3x =>
    evalStrictInt (intDivFloor ((a3y * v.v0x - a3x * v.v0y) * SCALE_INT) den) fun q3y =>
    evalStrictInt (Int.ofNat (normCeil52 q1x q1y)) fun q1n =>
    evalStrictInt (Int.ofNat (normCeil52 q2x q2y)) fun q2n =>
    evalStrictInt (Int.ofNat (normCeil52 q3x q3y)) fun q3n =>
    let errA1 := fpMulHi (Int.ofNat ps.ev1) hHi + intDivCeil (Int.ofNat (normCeil52 v.v1x v.v1y)) SCALE_NAT + 4
    let errA2 := intDivCeil (fpMulHi (Int.ofNat ps.ev2) h2Hi + 2 * intDivCeil (fpMulHi (Int.ofNat (normCeil52 v.v2x v.v2y)) hHi) SCALE_NAT) 2 + 4
    let errA3 := intDivCeil (fpMulHi (Int.ofNat ps.ev3) h3Hi + 3 * intDivCeil (fpMulHi (Int.ofNat (normCeil52 v.v3x v.v3y)) h2Hi) SCALE_NAT) 6 + 4
    let eq1 := intDivCeil ((errA1 + fpMulHi q1n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    let eq2 := intDivCeil ((errA2 + fpMulHi q2n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    let eq3 := intDivCeil ((errA3 + fpMulHi q3n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    evalStrictInt (intDivCeil (Int.ofNat ps.m4 * rad4Hi * SCALE_INT) (24 * av0LoN) +
      intDivCeil eq1 2 + intDivCeil eq2 4 + intDivCeil eq3 8) fun errQ =>
    evalStrictInt (2 * q1x) fun u1 =>
    evalStrictInt (2 * q2x + fpMulLo q1x q1x + fpMulLo q1y q1y) fun u2 =>
    evalStrictInt (2 * q3x + 2 * (fpMulLo q1x q2x + fpMulLo q1y q2y)) fun u3 =>
    let qMax := intDivCeil q1n 2 + intDivCeil q2n 4 + intDivCeil q3n 8 + errQ
    let q23 := intDivCeil q2n 4 + intDivCeil q3n 8
    evalStrictInt (fpMulHi q23 q23 + intDivCeil (2 * fpMulHi q1n q3n) 16 + 2 * fpMulHi (SCALE_INT + qMax) errQ + 8) fun remU =>
    evalStrictInt (intDivCeil (intAbs u1) 2) fun A =>
    evalStrictInt (intDivCeil (intAbs u2 + 2) 4 + intDivCeil (intAbs u3 + 4) 8) fun B =>
    evalStrictInt (A + B + remU) fun uMax =>
    let l1 := u1
    evalStrictInt (u2 - intDivFloor (fpMulLo u1 u1) 2) fun l2 =>
    evalStrictInt (u3 - fpMulLo u1 u2 + intDivFloor (fpMulLo (fpMulLo u1 u1) u1) 3) fun l3 =>
    evalStrictInt (A + B) fun AB =>
    let ab3mA3 := fpMulHi (fpMulHi AB AB) AB - fpMulLo (fpMulLo A A) A
    let uRound := intDivCeil (intAbs u1 * 4) SCALE_NAT + 32
    evalStrictInt (fpMulHi (SCALE_INT + uMax + fpMulHi uMax uMax) remU +
      intDivCeil (fpMulHi (intAbs u1) (intAbs u3 + 4)) 16 + intDivCeil ab3mA3 3 + uRound) fun remLog =>
    evalStrictInt (fastLogNat52 av0Hi).hi fun lav0hi =>
    let wLog0 := if lav0hi ≥ 0 then fpMulHi ps.wHi lav0hi else fpMulHi ps.wLo lav0hi
    let dl1 := intDivFloor (fpMulLo ps.wLo l1) 2
    let dl2 := intDivFloor (fpMulLo ps.wLo l2) 2
    let dl3 := intDivFloor (fpMulLo ps.wLo l3) 2
    let wCoeffErr := intDivCeil (intAbs l1 + 4) 2 + intDivCeil (intAbs l2 + 4) 4 + intDivCeil (intAbs l3 + 4) 8
    let dRem := intDivCeil (fpMulHi ps.wHi remLog) 2 + intDivCeil wCoeffErr SCALE_NAT + 8
    evalStrictInt (sg0 - wLog0) fun ng0 => evalStrictInt (sg1 - dl1) fun ng1 =>
    evalStrictInt (sg2 - dl2) fun ng2 => evalStrictInt (sg3 - dl3) fun ng3 =>
    evalStrictInt (srem + dRem) fun nrem =>
      ⟨ng0, ng1, ng2, ng3, nrem⟩

def applyOnePoly (zx zy hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid : Int)
    (ps : PolySpec) (st : CubicState) : CubicState :=
  evalStrictPolyDeriv (evalPolyLoop zx zy ps.coeffs 0 SCALE_INT 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) fun v =>
    applyOnePolyFromVals hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid ps v st

def applyOnePolyWithPows (zp : List (Int × Int))
    (hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid : Int)
    (ps : PolySpec) (st : CubicState) : CubicState :=
  evalStrictPolyDeriv (evalPolyFromPows ps.coeffs 0 zp ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) fun v =>
    applyOnePolyFromVals hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid ps v st

def evalSub52 (zx zy hLo hHi : Int) (st0 : CubicState) : Bool :=
  evalStrictInt (intDivFloor (hLo + hHi) 2) fun hMid =>
  evalStrictInt (intDivCeil hHi 2) fun radHi =>
  evalStrictInt (fpMulHi hHi hHi) fun h2Hi =>
  evalStrictInt (fpMulHi h2Hi hHi) fun h3Hi =>
  evalStrictInt (fpMulHi radHi radHi) fun rad2Hi =>
  evalStrictInt (fpMulHi rad2Hi radHi) fun rad3Hi =>
  evalStrictInt (fpMulHi rad2Hi rad2Hi) fun rad4Hi =>
  evalStrictInt (fpMulLo hMid hMid) fun h2Mid =>
  evalStrictInt (fpMulLo h2Mid hMid) fun h3Mid =>
  withZPows17 zx zy fun zp =>
  match certPolySpecs.foldl (fun s p => applyOnePolyWithPows zp hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid p s) st0 with
  | ⟨fg0, fg1, fg2, fg3, frem⟩ => checkCubicMin52 fg0 fg1 fg2 fg3 frem target52

def checkPanel52Aux (evalSub : Int → Int → Int → Int → CubicState → Bool) :
    Nat → Int → Int → Int → Int → CubicState → Bool
  | 0, zx, zy, hLo, hHi, st => evalSub zx zy hLo hHi st
  | d + 1, zx, zy, hLo, hHi, st =>
      if evalSub zx zy hLo hHi st then true
      else
        let rot := subRot (3 - (d + 1))
        evalStrictInt (intDivFloor hLo 2) fun hLo2 =>
        evalStrictInt (intDivCeil hHi 2) fun hHi2 =>
        let checkHalf (sgn : Int) : Bool :=
          matchPair (fpComplexMul zx zy rot.1 (sgn * rot.2)) fun z2x z2y =>
          evalStrictInt (st.g0 + intDivFloor (sgn * st.g1) 4 + intDivFloor st.g2 16 + intDivFloor (sgn * st.g3) 64) fun ng0 =>
          evalStrictInt (intDivFloor st.g1 2 + intDivFloor (sgn * st.g2) 4 + intDivFloor (3 * st.g3) 32) fun ng1 =>
          evalStrictInt (intDivFloor st.g2 4 + intDivFloor (3 * sgn * st.g3) 16) fun ng2 =>
          evalStrictInt (intDivFloor st.g3 8) fun ng3 =>
          checkPanel52Aux evalSub d z2x z2y hLo2 hHi2 ⟨ng0, ng1, ng2, ng3, st.rem + 8⟩
        checkHalf (-1) && checkHalf 1

def checkPanel52 (depth : Nat) (zx zy hLo hHi : Int) (st : CubicState) : Bool :=
  checkPanel52Aux evalSub52 depth zx zy hLo hHi st

def checkOnePanelAux (checkP : Nat → Int → Int → Int → Int → CubicState → Bool)
    (isOut : Bool) (j : Nat) (n0 n1 : NodeVals) : Bool × Int :=
  evalStrictInt (intDivFloor (n0.gv + n1.gv) 2 + intDivFloor (fpMulLo hMid52 (n0.gd - n1.gd)) 8) fun g0 =>
  evalStrictInt (intDivFloor (3 * (n1.gv - n0.gv)) 2 - intDivFloor (fpMulLo hMid52 (n0.gd + n1.gd)) 4) fun g1 =>
  evalStrictInt (intDivFloor (fpMulLo hMid52 (n1.gd - n0.gd)) 2) fun g2 =>
  evalStrictInt (2 * (n0.gv - n1.gv) + fpMulLo hMid52 (n0.gd + n1.gd)) fun g3 =>
  let rem0 := if isOut then REM_OUT_52 else REM_IN_52
  matchPair (expHalfStep (2 * j + 1)) fun zmx zmy =>
  if !checkP 3 zmx zmy hLo52 hHi52 ⟨g0, g1, g2, g3, rem0⟩ then
    (false, 0)
  else
    evalStrictInt (ibpPanelLo j n0.uv n1.uv n0.ud n1.ud) fun v => (true, v)

def checkOnePanel (isOut : Bool) (j : Nat) (n0 n1 : NodeVals) : Bool × Int :=
  checkOnePanelAux checkPanel52 isOut j n0 n1

@[inline] def evalStrictNodeVals {α : Type} (n : NodeVals) (f : NodeVals → α) : α :=
  match n with
  | ⟨gv, gd, uv, ud⟩ =>
      evalStrictInt gv fun gv => evalStrictInt gd fun gd =>
      evalStrictInt uv fun uv => evalStrictInt ud fun ud => f ⟨gv, gd, uv, ud⟩

def checkRangeSplit (isOut : Bool) : Nat → Nat → Nat → NodeVals → NodeVals → Bool × Int
  | 0, _, _, _, _ => (false, 0)
  | _ + 1, _, 0, _, _ => (true, 0)
  | _ + 1, jStart, 1, nL, nR => checkOnePanel isOut jStart nL nR
  | fuel + 1, jStart, count, nL, nR =>
      let mid := count / 2
      evalStrictNodeVals (evalNode isOut (jStart + mid)) fun nM =>
        match checkRangeSplit isOut fuel jStart mid nL nM with
        | (false, _) => (false, 0)
        | (true, vL) =>
          match checkRangeSplit isOut fuel (jStart + mid) (count - mid) nM nR with
          | (false, _) => (false, 0)
          | (true, vR) => evalStrictInt (vL + vR) fun tot => (true, tot)

def checkRange (isOut : Bool) (jStart count : Nat) : Bool × Int :=
  evalStrictNodeVals (evalNode isOut jStart) fun nL =>
  evalStrictNodeVals (evalNode isOut (jStart + count)) fun nR =>
    checkRangeSplit isOut 8 jStart count nL nR

end ZhangZagierC82a
