module

@[expose] public section

namespace ZhangZagierC82a


def SCALE_BITS : Nat := 52
def SCALE_NAT : Nat := 4503599627370496
def SCALE_INT : Int := 4503599627370496

@[inline] def evalStrictInt {α : Type} (x : Int) (k : Int → α) : α :=
  match x with
  | .ofNat n => k (.ofNat n)
  | .negSucc n => k (.negSucc n)

@[inline] def evalStrictPair {α : Type} (p : Int × Int) (k : Int → Int → α) : α :=
  evalStrictInt p.1 fun a => evalStrictInt p.2 fun b => k a b

def powTwoChunked : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, s =>
      if s ≤ 128 then 2 ^ s else 2 ^ 128 * powTwoChunked fuel (s - 128)

@[inline] def twoPowNat (s : Nat) : Nat :=
  if s ≤ 128 then 2 ^ s
  else if s ≤ 256 then 2 ^ 128 * 2 ^ (s - 128)
  else if s ≤ 384 then (2 ^ 128 * 2 ^ 128) * 2 ^ (s - 256)
  else powTwoChunked (s + 1) s

@[inline] def intDivFloor (a : Int) (b : Nat) : Int :=
  match a with
  | .ofNat n => .ofNat (n / b)
  | .negSucc n => .negSucc (n / b)

@[inline] def intDivCeil (a : Int) (b : Nat) : Int :=
  -intDivFloor (-a) b

@[inline] def shrFloor (x : Int) (s : Nat) : Int :=
  intDivFloor x (twoPowNat s)

@[inline] def shrCeil (x : Int) (s : Nat) : Int :=
  -shrFloor (-x) s

@[inline] def divScaleFloor (x : Int) : Int := intDivFloor x SCALE_NAT
@[inline] def divScaleCeil (x : Int) : Int := -divScaleFloor (-x)

@[inline] def fpMulLo (a b : Int) : Int := divScaleFloor (a * b)
@[inline] def fpMulHi (a b : Int) : Int := divScaleCeil (a * b)

@[inline] def fpComplexMul (ax ay bx by_ : Int) : Int × Int :=
  (divScaleFloor (ax * bx - ay * by_), divScaleFloor (ax * by_ + ay * bx))

@[inline] def intAbs (x : Int) : Int := Int.ofNat x.natAbs

@[inline] def newtonSqrtStep (n g : Nat) : Nat :=
  if g == 0 then 0 else (g + (n + g - 1) / g + 1) >>> 1

@[inline] def normCeil52 (x y : Int) : Nat :=
  let a := x.natAbs
  let b := y.natAbs
  if a == 0 && b == 0 then 0
  else
    let hi := max a b
    let lo := min a b
    let radSq := a * a + b * b
    let g0 := hi + (lo * lo) / (2 * hi) + 1
    let g1 := newtonSqrtStep radSq g0
    let g2 := newtonSqrtStep radSq g1
    let g3 := newtonSqrtStep radSq g2
    newtonSqrtStep radSq g3

@[inline] def normFloor52 (x y : Int) : Nat :=
  let c := normCeil52 x y
  if c == 0 then 0
  else
    let radSq := x.natAbs * x.natAbs + y.natAbs * y.natAbs
    if c * c ≤ radSq then c
    else if (c - 1) * (c - 1) ≤ radSq then c - 1
    else 0

structure FpInterval where
  lo : Int
  hi : Int
deriving Inhabited, BEq, DecidableEq

@[inline] def evalStrictIvl {α : Type} (v : FpInterval) (k : FpInterval → α) : α :=
  evalStrictInt v.lo fun a => evalStrictInt v.hi fun b => k ⟨a, b⟩

@[inline] def FpInterval.point (x : Int) : FpInterval := ⟨x, x⟩
@[inline] def FpInterval.ball (x r : Int) : FpInterval := ⟨x - r, x + r⟩
@[inline] def FpInterval.add (u v : FpInterval) : FpInterval := ⟨u.lo + v.lo, u.hi + v.hi⟩
@[inline] def FpInterval.sub (u v : FpInterval) : FpInterval := ⟨u.lo - v.hi, u.hi - v.lo⟩
@[inline] def FpInterval.neg (u : FpInterval) : FpInterval := ⟨-u.hi, -u.lo⟩
@[inline] def FpInterval.maxAbs (u : FpInterval) : Int := Int.ofNat (max u.lo.natAbs u.hi.natAbs)

@[inline] def FpInterval.mul (u v : FpInterval) : FpInterval :=
  let c00 := u.lo * v.lo
  let c01 := u.lo * v.hi
  let c10 := u.hi * v.lo
  let c11 := u.hi * v.hi
  ⟨divScaleFloor (min (min c00 c01) (min c10 c11)),
   divScaleCeil (max (max c00 c01) (max c10 c11))⟩

@[inline] def FpInterval.scaleNonneg (c : Int) (u : FpInterval) : FpInterval :=
  ⟨divScaleFloor (c * u.lo), divScaleCeil (c * u.hi)⟩


def ln2Lo52 : Int := 3121657384082679
def ln2Hi52 : Int := 3121657384082680

def piLo52 : Int := 14148475504056880
def piHi52 : Int := 14148475504056881

def binaryNormalize : Nat → Nat → Int → Nat × Int
  | 0, m, e => (m, e)
  | fuel + 1, m, e =>
      if m < (3 * SCALE_NAT) >>> 2 then binaryNormalize fuel (m <<< 1) (e - 1)
      else if m ≥ (3 * SCALE_NAT) >>> 1 then binaryNormalize fuel (m >>> 1) (e + 1)
      else (m, e)

def atanhSeriesLoop : Nat → Nat → FpInterval → FpInterval → FpInterval → FpInterval
  | 0, _, _, _, acc => acc
  | fuel + 1, k, ySq, yPow, acc =>
      let term : FpInterval := ⟨intDivFloor (2 * yPow.lo) k, intDivCeil (2 * yPow.hi) k⟩
      evalStrictIvl (yPow.mul ySq) fun yNext =>
      evalStrictIvl (acc.add term) fun accNext =>
        atanhSeriesLoop fuel (k + 2) ySq yNext accNext

def logNat52Opt (x : Nat) : Option FpInterval :=
  if x == 0 then none
  else
    let e := (binaryNormalize 64 x 0).2
    let pScale : Int := if e ≥ 0 then SCALE_INT <<< e.toNat else SCALE_INT
    let xScale : Int := if e ≥ 0 then Int.ofNat x else Int.ofNat x <<< (-e).toNat
    let num : Int := xScale - pScale
    let den : Nat := (xScale + pScale).toNat
    if den == 0 || 4 * num.natAbs > den then none
    else
      evalStrictIvl ⟨intDivFloor (num <<< SCALE_BITS) den, intDivCeil (num <<< SCALE_BITS) den⟩ fun yIvl =>
      evalStrictIvl (yIvl.mul yIvl) fun ySq =>
      evalStrictIvl (atanhSeriesLoop 12 1 ySq yIvl ⟨0, 0⟩) fun ser =>
      let shiftLog : FpInterval :=
        if e ≥ 0 then ⟨e * ln2Lo52, e * ln2Hi52⟩ else ⟨e * ln2Hi52, e * ln2Lo52⟩
      evalStrictIvl (shiftLog.add ser) fun total =>
        some ⟨total.lo - 4, total.hi + 4⟩

def logNat52 (x : Nat) : FpInterval :=
  (logNat52Opt x).getD ⟨-100 * SCALE_INT, -100 * SCALE_INT⟩

def trigHornerLoop (tSq : FpInterval) : Nat → Nat → FpInterval → FpInterval
  | 0, _, acc => acc
  | fuel + 1, m, acc =>
      let prod := tSq.mul acc
      let d := m * (m - 1)
      let term : FpInterval := ⟨intDivFloor prod.lo d, intDivCeil prod.hi d⟩
      evalStrictIvl (FpInterval.sub (FpInterval.point SCALE_INT) term) fun nxt =>
        trigHornerLoop tSq fuel (m - 2) nxt

def sinCosSmall52 (t : FpInterval) : FpInterval × FpInterval :=
  evalStrictIvl (t.mul t) fun tSq =>
  evalStrictIvl (trigHornerLoop tSq 10 20 (FpInterval.point SCALE_INT)) fun c =>
  evalStrictIvl (t.mul (trigHornerLoop tSq 10 21 (FpInterval.point SCALE_INT))) fun s =>
    (⟨c.lo - 32, c.hi + 32⟩, ⟨s.lo - 32, s.hi + 32⟩)


def checkCubicHalfSide (sgn g0 g1 g2 g3 rem target : Int) : Bool :=
  let b0 := 64 * g0 + 16 * sgn * g1 + 4 * g2 + sgn * g3
  let b1 := 16 * g1 + 8 * sgn * g2 + 3 * g3
  let b2 := 4 * g2 + 3 * sgn * g3
  let floor64 := 64 * (target + rem) + Int.ofNat g3.natAbs
  let endpointsOk := decide (floor64 ≤ b0 - b1 + b2 ∧ floor64 ≤ b0 + b1 + b2)
  if !endpointsOk then false
  else if b2 ≤ 0 then true
  else if Int.ofNat b1.natAbs ≥ 2 * b2 then true
  else decide (b1 * b1 ≤ 4 * b2 * (b0 - floor64))

def checkCubicMin52 (g0 g1 g2 g3 rem target : Int) : Bool :=
  checkCubicHalfSide (-1) g0 g1 g2 g3 rem target &&
  checkCubicHalfSide 1 g0 g1 g2 g3 rem target

end ZhangZagierC82a
