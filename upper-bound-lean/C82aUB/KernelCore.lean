module

@[expose] public section

namespace ZhangZagierC82aUB


def S_BITS : Nat := 52
def S_NAT : Nat := 4503599627370496
def S_INT : Int := 4503599627370496

def pow2NatFuel : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, s =>
      if s ≤ 128 then 2 ^ s else 2 ^ 128 * pow2NatFuel fuel (s - 128)

@[inline] def pow2Nat (s : Nat) : Nat :=
  if s ≤ 128 then 2 ^ s
  else if s ≤ 256 then 2 ^ 128 * 2 ^ (s - 128)
  else if s ≤ 384 then (2 ^ 128 * 2 ^ 128) * 2 ^ (s - 256)
  else pow2NatFuel (s + 1) s

@[inline] def floorDiv2Pow (x : Int) (s : Nat) : Int :=
  match x with
  | .ofNat n => .ofNat (n / pow2Nat s)
  | .negSucc n => .negSucc (n / pow2Nat s)

@[inline] def ceilDiv2Pow (x : Int) (s : Nat) : Int :=
  -floorDiv2Pow (-x) s

@[inline] def mulF (a b : Int) : Int :=
  match a * b with
  | .ofNat n => .ofNat (n / S_NAT)
  | .negSucc n => .negSucc (n / S_NAT)

@[inline] def mulC (a b : Int) : Int := ceilDiv2Pow (a * b) S_BITS

@[inline] def cMulS (ax ay bx by_ : Int) : Int × Int :=
  (floorDiv2Pow (ax * bx - ay * by_) S_BITS,
   floorDiv2Pow (ax * by_ + ay * bx) S_BITS)

@[inline] def absI (x : Int) : Int := Int.ofNat x.natAbs

@[inline] def sqrtStep (n g : Nat) : Nat :=
  if g == 0 then 0 else (g + (n + g - 1) / g + 1) >>> 1

@[inline] def hypotCeil (x y : Int) : Nat :=
  let a := x.natAbs
  let b := y.natAbs
  if a == 0 && b == 0 then 0
  else
    let big := if a ≥ b then a else b
    let sml := if a ≥ b then b else a
    let n := a * a + b * b
    let g0 := big + (sml * sml) / (2 * big) + 1
    let g1 := sqrtStep n g0
    let g2 := sqrtStep n g1
    let g3 := sqrtStep n g2
    sqrtStep n g3

@[inline] def hypotFloor (x y : Int) : Nat :=
  let h := hypotCeil x y
  if h == 0 then 0
  else
    let n := x.natAbs * x.natAbs + y.natAbs * y.natAbs
    if h * h ≤ n then h
    else if (h - 1) * (h - 1) ≤ n then h - 1
    else 0

@[inline] def ceilDivNat (a b : Nat) : Nat := (a + b - 1) / b

@[inline] def divFloorInt (a : Int) (b : Nat) : Int :=
  match a with
  | .ofNat n => .ofNat (n / b)
  | .negSucc n => .negSucc (n / b)

@[inline] def divCeilInt (a : Int) (b : Nat) : Int :=
  -divFloorInt (-a) b

structure Ivl where
  lo : Int
  hi : Int
deriving Inhabited, BEq, DecidableEq

@[inline] def Ivl.pt (x : Int) : Ivl := ⟨x, x⟩
@[inline] def Ivl.pm (x err : Int) : Ivl := ⟨x - err, x + err⟩
@[inline] def Ivl.add (a b : Ivl) : Ivl := ⟨a.lo + b.lo, a.hi + b.hi⟩
@[inline] def Ivl.sub (a b : Ivl) : Ivl := ⟨a.lo - b.hi, a.hi - b.lo⟩
@[inline] def Ivl.neg (a : Ivl) : Ivl := ⟨-a.hi, -a.lo⟩

@[inline] def Ivl.absMax (a : Ivl) : Int :=
  Int.ofNat (max a.lo.natAbs a.hi.natAbs)

@[inline] def Ivl.mul (a b : Ivl) : Ivl :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨floorDiv2Pow mn S_BITS, ceilDiv2Pow mx S_BITS⟩

@[inline] def Ivl.scaleNonneg (c : Int) (a : Ivl) : Ivl :=
  ⟨floorDiv2Pow (c * a.lo) S_BITS, ceilDiv2Pow (c * a.hi) S_BITS⟩


def ln2Lo52 : Int := 3121657384082679
def ln2Hi52 : Int := 3121657384082680

def piLo52 : Int := 14148475504056880
def piHi52 : Int := 14148475504056881

def log1pSeriesLoop : Nat → Nat → Int → Int → Int → Int → Ivl
  | 0, _, _, _, lo, hi => ⟨lo, hi⟩
  | fuel + 1, k, y2, ypow, lo, hi =>
      let tLo := divFloorInt (2 * ypow) k
      let tHi := divCeilInt (2 * ypow) k
      let ypowNext := mulF ypow y2
      log1pSeriesLoop fuel (k + 2) y2 ypowNext (lo + tLo) (hi + tHi)

def normShiftAux : Nat → Nat → Int → Nat × Int
  | 0, m, e => (m, e)
  | fuel + 1, m, e =>
      if m < (3 * S_NAT) >>> 2 then
        normShiftAux fuel (m <<< 1) (e - 1)
      else if m ≥ (3 * S_NAT) >>> 1 then
        normShiftAux fuel (m >>> 1) (e + 1)
      else (m, e)

def logNat52Opt (x : Nat) : Option Ivl :=
  if x == 0 then none
  else
    let e := (normShiftAux 64 x 0).2
    let pS : Int := if e ≥ 0 then S_INT <<< e.toNat else S_INT
    let xS : Int := if e ≥ 0 then Int.ofNat x else Int.ofNat x <<< (-e).toNat
    let num : Int := xS - pS
    let den : Nat := (xS + pS).toNat
    if den == 0 || 4 * num.natAbs > den then none
    else
      let yLo : Int := divFloorInt (num <<< S_BITS) den
      let yHi : Int := divCeilInt (num <<< S_BITS) den
      let yI : Ivl := ⟨yLo, yHi⟩
      let y2 : Ivl := yI.mul yI
      let rec go : Nat → Nat → Ivl → Ivl → Ivl
        | 0, _, _, acc => acc
        | fuel + 1, k, yp, acc =>
            let term : Ivl := ⟨divFloorInt (2 * yp.lo) k, divCeilInt (2 * yp.hi) k⟩
            go fuel (k + 2) (yp.mul y2) (acc.add term)
      let ser := go 12 1 yI ⟨0, 0⟩
      let eln : Ivl :=
        if e ≥ 0 then ⟨e * ln2Lo52, e * ln2Hi52⟩
        else ⟨e * ln2Hi52, e * ln2Lo52⟩
      let res := eln.add ser
      some ⟨res.lo - 4, res.hi + 4⟩

def logNat52 (x : Nat) : Ivl :=
  (logNat52Opt x).getD ⟨-100 * S_INT, -100 * S_INT⟩


def sinCosSmall52 (t : Ivl) : Ivl × Ivl :=
  let t2 := t.mul t
  let rec cosH : Nat → Nat → Ivl → Ivl
    | 0, _, acc => acc
    | fuel + 1, m, acc =>
        let prod := t2.mul acc
        let scaled : Ivl := ⟨divFloorInt prod.lo (m * (m - 1)), divCeilInt prod.hi (m * (m - 1))⟩
        cosH fuel (m - 2) (Ivl.sub (Ivl.pt S_INT) scaled)
  let rec sinH : Nat → Nat → Ivl → Ivl
    | 0, _, acc => t.mul acc
    | fuel + 1, m, acc =>
        let prod := t2.mul acc
        let scaled : Ivl := ⟨divFloorInt prod.lo (m * (m - 1)), divCeilInt prod.hi (m * (m - 1))⟩
        sinH fuel (m - 2) (Ivl.sub (Ivl.pt S_INT) scaled)
  let c := cosH 10 20 (Ivl.pt S_INT)
  let s := sinH 10 21 (Ivl.pt S_INT)
  (⟨c.lo - 32, c.hi + 32⟩, ⟨s.lo - 32, s.hi + 32⟩)


def checkCubicHalfMin (g0 g1 g2 g3 rem target : Int) : Bool :=
  let checkHalf (sgn : Int) : Bool :=
    let b0_64 := 64 * g0 + 16 * sgn * g1 + 4 * g2 + sgn * g3
    let b1_16 := 16 * g1 + 8 * sgn * g2 + 3 * g3
    let b2_4  := 4 * g2 + 3 * sgn * g3
    let err64 := Int.ofNat g3.natAbs
    let rhs64 := 64 * (target + rem) + err64
    let endOk := decide (rhs64 ≤ b0_64 - b1_16 + b2_4 ∧ rhs64 ≤ b0_64 + b1_16 + b2_4)
    if !endOk then false
    else if b2_4 ≤ 0 then true
    else if Int.ofNat b1_16.natAbs ≥ 2 * b2_4 then true
    else
      decide (b1_16 * b1_16 ≤ 4 * b2_4 * (b0_64 - rhs64))
  checkHalf (-1) && checkHalf 1

end ZhangZagierC82aUB
