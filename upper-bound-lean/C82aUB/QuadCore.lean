module

public import C82aUB.KernelCore

@[expose] public section

namespace ZhangZagierC82aUB


@[inline] def modP (p : Nat) (x : Int) : Nat :=
  let r := x % (Int.ofNat p)
  (if r < 0 then r + Int.ofNat p else r).toNat

def polyAddMod (p : Nat) : List Nat → List Nat → List Nat
  | [], bs => bs.map (· % p)
  | as, [] => as.map (· % p)
  | a :: as, b :: bs => ((a + b) % p) :: polyAddMod p as bs

def polyScaleShiftAddMod (p : Nat) (c : Nat) : List Nat → List Nat → List Nat
  | [], ys => ys
  | b0 :: b1 :: bss, y0 :: y1 :: ys =>
      ((y0 + c * b0) % p) :: ((y1 + c * b1) % p) :: polyScaleShiftAddMod p c bss ys
  | b :: bss, [] => ((c * b) % p) :: polyScaleShiftAddMod p c bss []
  | b :: bss, y :: ys => ((y + c * b) % p) :: polyScaleShiftAddMod p c bss ys

def polyMulModAux (p : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, bs =>
      let rest := polyMulModAux p as bs
      polyScaleShiftAddMod p a bs (0 :: rest)

def polyMulModNat (p : Nat) (a b : List Nat) : List Nat :=
  polyMulModAux p a b

def isOnePolyMod : List Nat → Bool
  | 1 :: rest => rest.all (· == 0)
  | _ => false

def polyScaleShiftAddModInt (p : Nat) (c : Nat) : List Int → List Nat → List Nat
  | [], ys => ys
  | b0 :: b1 :: bss, y0 :: y1 :: ys =>
      ((y0 + c * modP p b0) % p) :: ((y1 + c * modP p b1) % p) :: polyScaleShiftAddModInt p c bss ys
  | b :: bss, [] => ((c * modP p b) % p) :: polyScaleShiftAddModInt p c bss []
  | b :: bss, y :: ys => ((y + c * modP p b) % p) :: polyScaleShiftAddModInt p c bss ys

def polyMulModNatInt (p : Nat) : List Nat → List Int → List Nat
  | [], _ => []
  | a :: as, bs =>
      let rest := polyMulModNatInt p as bs
      polyScaleShiftAddModInt p a bs (0 :: rest)

def polyMulModIntNat (p : Nat) : List Int → List Nat → List Nat
  | [], _ => []
  | a :: as, bs =>
      let rest := polyMulModIntNat p as bs
      polyScaleShiftAddMod p (modP p a) bs (0 :: rest)

def allZeroListMod (p : Nat) : List Nat → Bool
  | [] => true
  | x0 :: x1 :: x2 :: x3 :: xs =>
      (x0 % p == 0) && (x1 % p == 0) && (x2 % p == 0) && (x3 % p == 0) && allZeroListMod p xs
  | x :: xs => (x % p == 0) && allZeroListMod p xs

def allZeroMod (p : Nat) : List Nat → List Nat → Bool
  | [], bs => allZeroListMod p bs
  | a0 :: a1 :: a2 :: a3 :: as, b0 :: b1 :: b2 :: b3 :: bs =>
      ((a0 + b0) % p == 0) && ((a1 + b1) % p == 0) && ((a2 + b2) % p == 0) && ((a3 + b3) % p == 0) &&
      allZeroMod p as bs
  | a :: as, [] => (a % p == 0) && allZeroListMod p as
  | a :: as, b :: bs => ((a + b) % p == 0) && allZeroMod p as bs

def checkSumIsOneMod (p : Nat) : List Nat → List Nat → Bool
  | [], [] => false
  | [], b :: bs => (b % p == 1) && allZeroListMod p bs
  | a :: as, [] => (a % p == 1) && allZeroListMod p as
  | a :: as, b :: bs => ((a + b) % p == 1) && allZeroMod p as bs

def checkPolyLast (cs : List Int) (deg : Nat) (lc : Int) : Bool :=
  (cs.length == deg + 1) && (cs.getLast? == some lc) && (lc != 0)

def checkBezoutMod (p : Nat) (s r : List Int) (u v : List Nat) : Bool :=
  if p ≤ 1 then false
  else checkSumIsOneMod p (polyMulModIntNat p s u) (polyMulModNatInt p v r)


def F_BITS : Nat := 320
def F_NAT : Nat := 1 <<< 320
def F_INT : Int := Int.ofNat F_NAT

def l1Norm2Asc : List Int → Nat
  | [] => 0
  | c :: rest => c.natAbs + 2 * l1Norm2Asc rest

def polyAddAsc : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: polyAddAsc as bs

def polySubAsc : List Int → List Int → List Int
  | [], bs => bs.map (fun b => -b)
  | as, [] => as
  | a :: as, b :: bs => (a - b) :: polySubAsc as bs

def mulQuadFusedAux (u v : Int) : List Int → Int → Int → List Int
  | [], add0, add1 => [add0, add1]
  | c :: rest, add0, add1 =>
      (floorDiv2Pow (c * v) F_BITS + add0) ::
      mulQuadFusedAux u v rest (floorDiv2Pow (c * u) F_BITS + add1) c

def mulQuadAsc320 (P : List Int) (u v : Int) : List Int :=
  mulQuadFusedAux u v P 0 0

def mulLinAsc320 (P : List Int) (a : Int) : List Int :=
  let tA := P.map (fun c => floorDiv2Pow (c * a) F_BITS)
  let tW := 0 :: P
  polyAddAsc tA tW

def alphaToUV320 (ar ai : Int) : Option (Int × Int) :=
  let rRe := floorDiv2Pow (ar * F_INT - ar * ar + ai * ai) F_BITS
  let rIm := floorDiv2Pow (ai * F_INT - 2 * ar * ai) F_BITS
  if rRe.natAbs > 3 * F_NAT || rIm.natAbs > 3 * F_NAT then none
  else
    let u := -2 * rRe
    let v := floorDiv2Pow (rRe * rRe + rIm * rIm) F_BITS
    some (u, v)

def expandDenAlphas320 : List (Int × Int) → List Int → Nat → Option (List Int × Nat)
  | [], P, E => some (P, E)
  | (ar, ai) :: rest, P, E =>
      match alphaToUV320 ar ai with
      | none => none
      | some (u, v) =>
          let qNorm := 4 * F_NAT + 2 * u.natAbs + v.natAbs + 19
          let pNorm := l1Norm2Asc P
          let P' := mulQuadAsc320 P u v
          let E' := ceilDivNat (qNorm * E) F_NAT + ceilDivNat (19 * pNorm) F_NAT + 3 * (1 <<< P.length)
          expandDenAlphas320 rest P' E'

def checkDenFactor320 (coeffs_asc : List Int) (alphas : List (Int × Int)) (tol : Nat) : Bool :=
  match expandDenAlphas320 alphas [F_INT] 0 with
  | none => false
  | some (P, E) =>
      let disc := l1Norm2Asc (polySubAsc P (coeffs_asc.map (· * F_INT)))
      decide (disc + E ≤ tol)

def expandNumQuads320 : List (Int × Int) → List Int → Nat → List Int × Nat
  | [], P, E => (P, E)
  | (u, v) :: rest, P, E =>
      let qNorm := 4 * F_NAT + 2 * u.natAbs + v.natAbs
      let P' := mulQuadAsc320 P u v
      let E' := ceilDivNat (qNorm * E) F_NAT + 3 * (1 <<< P.length)
      expandNumQuads320 rest P' E'

def expandNumLins320 : List Int → List Int → Nat → List Int × Nat
  | [], P, E => (P, E)
  | a :: rest, P, E =>
      let lNorm := 2 * F_NAT + a.natAbs
      let P' := mulLinAsc320 P a
      let E' := ceilDivNat (lNorm * E) F_NAT + (1 <<< P.length)
      expandNumLins320 rest P' E'

def checkNumFactor320 (coeffs_asc : List Int) (lc : Int) (quads : List (Int × Int))
    (lins : List Int) (tol : Nat) : Bool :=
  if lc ≤ 0 then false
  else
    let (P1, E1) := expandNumQuads320 quads [lc * F_INT] 0
    let (P2, E2) := expandNumLins320 lins P1 E1
    let disc := l1Norm2Asc (polySubAsc P2 (coeffs_asc.map (· * F_INT)))
    decide (disc + E2 ≤ tol)

def polyMulAsc320 : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B =>
      let head := B.map (fun b => floorDiv2Pow (a * b) F_BITS)
      let tail := 0 :: polyMulAsc320 as B
      polyAddAsc head tail

def shiftZeros : Nat → List Int → List Int
  | 0, xs => xs
  | k + 1, xs => 0 :: shiftZeros k xs

def polyMulDiv320 : Nat → List Int → List Int → List Int
  | 0, A, B => polyMulAsc320 A B
  | fuel + 1, A, B =>
      if A.length ≤ 8 then polyMulAsc320 A B
      else
        let m := A.length / 2
        polyAddAsc (polyMulDiv320 fuel (A.take m) B)
          (shiftZeros m (polyMulDiv320 fuel (A.drop m) B))

def l1Norm2Div : Nat → List Int → Nat
  | 0, cs => l1Norm2Asc cs
  | fuel + 1, cs =>
      if cs.length ≤ 16 then l1Norm2Asc cs
      else
        let m := cs.length / 2
        l1Norm2Div fuel (cs.take m) + (l1Norm2Div fuel (cs.drop m) <<< m)

def polyMulStep320 (PA : List Int) (EA : Nat) (PB : List Int) (EB : Nat) : List Int × Nat :=
  let P := polyMulDiv320 4 PA PB
  let nA := l1Norm2Div 4 PA
  let nB := l1Norm2Div 4 PB
  let E_prop := ceilDivNat (nA * EB + nB * EA + EA * EB) F_NAT
  let E_round := 1 <<< (PA.length + PB.length)
  (P, E_prop + E_round)

def checkPolyProd320 (coeffs_asc PA : List Int) (EA : Nat) (PB : List Int) (EB : Nat) (tol : Nat) : Bool :=
  let (P, E_tot) := polyMulStep320 PA EA PB EB
  let disc := l1Norm2Div 4 (polySubAsc P (coeffs_asc.map (· * F_INT)))
  decide (disc + E_tot ≤ tol)

def TOL_320 : Nat := F_NAT / 100000000000000000000000000000000000000


def POW2_128 : Nat := 340282366920938463463374607431768211456
def POW2_64  : Nat := 18446744073709551616
def POW2_32  : Nat := 4294967296
def POW2_16  : Nat := 65536
def POW2_8   : Nat := 256
def POW2_4   : Nat := 16
def POW2_2   : Nat := 4

@[inline] def fl2Step (x r pw k : Nat) (cont : Nat → Nat → Nat) : Nat :=
  if x ≥ pw then cont (x / pw) (r + k) else cont x r

@[inline] def fastLog2 (x : Nat) : Nat :=
  fl2Step x 0 POW2_128 128 fun x r =>
  fl2Step x r POW2_64 64 fun x r =>
  fl2Step x r POW2_32 32 fun x r =>
  fl2Step x r POW2_16 16 fun x r =>
  fl2Step x r POW2_8 8 fun x r =>
  fl2Step x r POW2_4 4 fun x r =>
  fl2Step x r POW2_2 2 fun x r =>
  if x ≥ 2 then r + 1 else r

@[inline] def normSqLo52 (x : Nat) : Nat × Int :=
  let b := fastLog2 x
  if b ≥ S_BITS then
    let sh := b - S_BITS
    (x / 2 ^ sh, Int.ofNat sh - Int.ofNat S_BITS)
  else
    let sh := S_BITS - b
    (x * 2 ^ sh, -(Int.ofNat (sh + S_BITS)))

@[inline] def normSqHi52 (x : Nat) : Nat × Int :=
  let b := fastLog2 x
  if b ≥ S_BITS then
    let sh := b - S_BITS
    let pw := 2 ^ sh
    ((x + (pw - 1)) / pw, Int.ofNat sh - Int.ofNat S_BITS)
  else
    let sh := S_BITS - b
    (x * 2 ^ sh, -(Int.ofNat (sh + S_BITS)))

@[inline] def mulNormPairLo52 (m1 : Nat) (e1 : Int) (m2 : Nat) (e2 : Int) : Nat × Int :=
  let p := (m1 * m2) / S_NAT
  let e := e1 + e2
  if p ≥ 2 * S_NAT then (p / 2, e + 1) else (p, e)

@[inline] def mulNormPairHi52 (m1 : Nat) (e1 : Int) (m2 : Nat) (e2 : Int) : Nat × Int :=
  let p := (m1 * m2 + S_NAT - 1) / S_NAT
  let e := e1 + e2
  if p ≥ 2 * S_NAT then ((p + 1) / 2, e + 1) else (p, e)

@[inline] def mulNormSqLo52 (mant : Nat) (exp : Int) (x : Nat) : Nat × Int :=
  let (mx, ex) := normSqLo52 x
  mulNormPairLo52 mant exp mx ex

@[inline] def mulNormSqHi52 (mant : Nat) (exp : Int) (x : Nat) : Nat × Int :=
  let (mx, ex) := normSqHi52 x
  mulNormPairHi52 mant exp mx ex

def logNatFast52Go : Nat → Nat → Int → Int → Int → Int
  | 0, _, _, _, acc => acc
  | fuel + 1, k, y2, yp, acc =>
      logNatFast52Go fuel (k + 2) y2 (mulF yp y2) (acc + divFloorInt (2 * yp) k)

def logNatFast52At (x : Nat) (e : Int) : Option Ivl :=
  let pS : Int := if e ≥ 0 then S_INT * Int.ofNat (2 ^ e.toNat) else S_INT
  let xS : Int := if e ≥ 0 then Int.ofNat x else Int.ofNat x * Int.ofNat (2 ^ (-e).toNat)
  let num : Int := xS - pS
  let den : Nat := (xS + pS).toNat
  if den == 0 || 4 * num.natAbs > den then none
  else
    let y0 : Int := divFloorInt (num * S_INT) den
    let y2 : Int := mulF y0 y0
    let ser := logNatFast52Go 11 1 y2 y0 0
    let elnLo := if e ≥ 0 then e * ln2Lo52 else e * ln2Hi52
    let elnHi := if e ≥ 0 then e * ln2Hi52 else e * ln2Lo52
    some ⟨elnLo + ser - 64, elnHi + ser + 64⟩

def logNatFast52 (x : Nat) : Option Ivl :=
  if x == 0 then none
  else
    let b := fastLog2 x
    let e : Int :=
      if b ≥ S_BITS then
        let sh := b - S_BITS
        if (x / 2 ^ sh) ≥ (3 * S_NAT) / 2 then Int.ofNat (sh + 1) else Int.ofNat sh
      else
        let sh := S_BITS - b
        if (x * 2 ^ sh) ≥ (3 * S_NAT) / 2 then (1 : Int) - Int.ofNat sh else -(Int.ofNat sh)
    logNatFast52At x e

@[inline] def halfLogNormLo52 (mant : Nat) (exp : Int) : Option Int :=
  (logNatFast52 mant).map (fun iv =>
    let eln := if exp ≥ 0 then exp * ln2Lo52 else exp * ln2Hi52
    floorDiv2Pow (eln + iv.lo) 1)

@[inline] def halfLogNormHi52 (mant : Nat) (exp : Int) : Option Int :=
  (logNatFast52 mant).map (fun iv =>
    let eln := if exp ≥ 0 then exp * ln2Hi52 else exp * ln2Lo52
    ceilDiv2Pow (eln + iv.hi) 1)


def denMahlerProd52 : List (Int × Int) → Nat → Int → Nat × Int
  | [], mant, exp => (mant, exp)
  | (ar, ai) :: rest, mant, exp =>
      let ax := floorDiv2Pow ar 268
      let ay := floorDiv2Pow ai 268
      let r1x := ax.natAbs + 1
      let r1y := ay.natAbs + 1
      let nsq1 := r1x * r1x + r1y * r1y
      let r2x := (S_INT - ax).natAbs + 1
      let nsq2 := r2x * r2x + r1y * r1y
      let s2 := S_NAT * S_NAT
      let (m1, e1) := if nsq1 ≤ s2 then (mant, exp) else mulNormSqHi52 mant exp nsq1
      let (m2, e2) := if nsq2 ≤ s2 then (m1, e1) else mulNormSqHi52 m1 e1 nsq2
      denMahlerProd52 rest m2 e2

def denMahlerHi52 (alphas : List (Int × Int)) : Option Int :=
  let me := denMahlerProd52 alphas S_NAT 0
  (logNatFast52 me.1).map (fun iv =>
    let eln := if me.2 ≥ 0 then me.2 * ln2Hi52 else me.2 * ln2Lo52
    eln + iv.hi + 100000)


@[inline] def uv320To52 (u v : Int) : Int × Int :=
  (floorDiv2Pow u 268, floorDiv2Pow v 268)

def alphaToUV52 (ar ai : Int) : Option (Int × Int) :=
  (alphaToUV320 ar ai).map (fun p => uv320To52 p.1 p.2)

def checkDenAlign52 : List (Int × Int) → List (Int × Int) → Bool
  | [], [] => true
  | (ar, ai) :: rs, (u52, v52) :: qs =>
      match alphaToUV52 ar ai with
      | some (u', v') => (u' == u52) && (v' == v52) && checkDenAlign52 rs qs
      | none => false
  | _, _ => false

def checkNumQuadsAlign52 : List (Int × Int) → List (Int × Int) → Bool
  | [], [] => true
  | (u, v) :: rs, (u52, v52) :: qs =>
      let (u', v') := uv320To52 u v
      (u' == u52) && (v' == v52) && checkNumQuadsAlign52 rs qs
  | _, _ => false

def checkNumLinsAlign52 : List Int → List Int → Bool
  | [], [] => true
  | a :: rs, a52 :: ls =>
      (floorDiv2Pow a 268 == a52) && checkNumLinsAlign52 rs ls
  | _, _ => false

structure FactorPoly52 where
  weight : Nat
  logLcIvl : Ivl
  quads : List (List (Int × Int))
  lins : List Int
deriving Inhabited

def cosHorner52 : Nat → Nat → Int → Int → Int
  | 0, _, _, acc => acc
  | fuel + 1, m, t2, acc =>
      cosHorner52 fuel (m - 2) t2 (S_INT - divFloorInt (mulF t2 acc) (m * (m - 1)))

def sinCosMidFast52 (k d : Nat) : Int × Int :=
  let num := 2 * k + 1
  let halfDen := 2 ^ d
  let isLeft := num ≤ halfDen
  let n := if isLeft then num else 2 * halfDen - num
  let t0 : Int := divFloorInt (Int.ofNat n * piLo52) (2 * halfDen)
  let t2 : Int := mulF t0 t0
  let c0 : Int := cosHorner52 10 20 t2 S_INT
  let s0 : Int := mulF t0 (cosHorner52 10 21 t2 S_INT)
  (if isLeft then c0 else -c0, s0)

structure ZPowers52 where
  z1x : Int
  z1y : Int
  e1 : Nat
  z2x : Int
  z2y : Int
  e2 : Nat
  z3x : Int
  z3y : Int
  e3 : Nat
  z4x : Int
  z4y : Int
  e4 : Nat

def buildZPowers52 (k d : Nat) : ZPowers52 :=
  let (z1x, z1y) := sinCosMidFast52 k d
  let e1 : Nat := 64
  let (z2x, z2y) := cMulS z1x z1y z1x z1y
  let e2 : Nat := 132
  let (z3x, z3y) := cMulS z2x z2y z1x z1y
  let e3 : Nat := 200
  let (z4x, z4y) := cMulS z2x z2y z2x z2y
  let e4 : Nat := 268
  ⟨z1x, z1y, e1, z2x, z2y, e2, z3x, z3y, e3, z4x, z4y, e4⟩

@[inline] def quadDenStep52 (zp : ZPowers52) (rHi : Nat) (u v : Int) : Option (Nat × Nat × Int × Nat) :=
  let omU := S_INT - u
  let ux := mulF u zp.z1x
  let uy := mulF u zp.z1y
  let ox := mulF omU zp.z2x
  let oy := mulF omU zp.z2y
  let f0x := v + ux + ox - 2 * zp.z3x + zp.z4x
  let f0y := uy + oy - 2 * zp.z3y + zp.z4y
  let g1x := ux + 2 * ox - 6 * zp.z3x + 4 * zp.z4x
  let g1y := uy + 2 * oy - 6 * zp.z3y + 4 * zp.z4y
  let f1x := -g1y
  let f1y := g1x
  let uMag : Nat := (u.natAbs + S_NAT - 1) / S_NAT + 1
  let omMag : Nat := (omU.natAbs + S_NAT - 1) / S_NAT + 1
  let ef0 : Nat := 8 + uMag * zp.e1 + omMag * zp.e2 + 2 * zp.e3 + zp.e4
  let ef1 : Nat := 16 + uMag * zp.e1 + 2 * omMag * zp.e2 + 6 * zp.e3 + 4 * zp.e4
  let m2S : Nat := u.natAbs + 4 * omU.natAbs + 34 * S_NAT + 16
  let a0Linf : Nat := max f0x.natAbs f0y.natAbs
  if a0Linf ≤ ef0 + 64 then none
  else
    let nsq : Nat := f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs
    let f1L1 : Nat := f1x.natAbs + f1y.natAbs
    let r2S : Nat := ceilDivNat (rHi * rHi) S_NAT
    let tail0 : Nat := ceilDivNat (m2S * r2S) (2 * S_NAT)
    let errNum : Nat := ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0
    let eHat : Nat := ceilDivNat (errNum * S_NAT) a0Linf
    let q1HatMax : Nat := ceilDivNat (f1L1 * S_NAT) a0Linf
    let q1r : Nat := ceilDivNat (q1HatMax * rHi) S_NAT
    let dlm : Nat := ceilDivNat (2 * (S_NAT + q1r) * eHat) S_NAT
    let dot : Int := f0x * f1x + f0y * f1y
    let rq1 : Int := divFloorInt (dot * S_INT) nsq
    let rq1r : Nat := ceilDivNat ((rq1.natAbs + 1) * rHi) S_NAT
    let cS : Nat := 2 * rq1r + dlm
    if cS < (85 * S_NAT) / 100 then
      let c2S : Nat := ceilDivNat (cS * cS) S_NAT
      let quadPen : Nat := ceilDivNat (c2S * S_NAT) (4 * (S_NAT - cS))
      let linSlack : Nat := ceilDivNat rHi S_NAT + 1
      let deltaLo : Nat := ceilDivNat dlm 2 + quadPen + linSlack
      some (nsq, deltaLo, rq1, deltaLo + rq1r)
    else
      let a0Min := a0Linf - ef0
      let f1r := ceilDivNat ((f1L1 + ef1) * rHi) S_NAT
      if a0Min ≤ f1r + tail0 then none
      else
        let ptMin := a0Min - f1r - tail0
        some (ptMin * ptMin, 0, 0, 0)

@[inline] def quadNumStep52 (zp : ZPowers52) (rHi : Nat) (u v : Int) : Nat × Nat × Int :=
  let omU := S_INT - u
  let ux := mulF u zp.z1x
  let uy := mulF u zp.z1y
  let ox := mulF omU zp.z2x
  let oy := mulF omU zp.z2y
  let f0x := v + ux + ox - 2 * zp.z3x + zp.z4x
  let f0y := uy + oy - 2 * zp.z3y + zp.z4y
  let g1x := ux + 2 * ox - 6 * zp.z3x + 4 * zp.z4x
  let g1y := uy + 2 * oy - 6 * zp.z3y + 4 * zp.z4y
  let f1x := -g1y
  let f1y := g1x
  let uMag : Nat := (u.natAbs + S_NAT - 1) / S_NAT + 1
  let omMag : Nat := (omU.natAbs + S_NAT - 1) / S_NAT + 1
  let ef0 : Nat := 8 + uMag * zp.e1 + omMag * zp.e2 + 2 * zp.e3 + zp.e4
  let ef1 : Nat := 16 + uMag * zp.e1 + 2 * omMag * zp.e2 + 6 * zp.e3 + 4 * zp.e4
  let m2S : Nat := u.natAbs + 4 * omU.natAbs + 34 * S_NAT + 16
  let r2S : Nat := ceilDivNat (rHi * rHi) S_NAT
  let tail0 : Nat := ceilDivNat (m2S * r2S) (2 * S_NAT)
  let a0Linf : Nat := max f0x.natAbs f0y.natAbs
  let f1L1 : Nat := f1x.natAbs + f1y.natAbs
  let nsq : Nat := f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs
  if a0Linf > 64 then
    let errNum : Nat := ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0
    let eHat : Nat := ceilDivNat (errNum * S_NAT) a0Linf
    let q1HatMax : Nat := ceilDivNat (f1L1 * S_NAT) a0Linf
    let q1r : Nat := ceilDivNat (q1HatMax * rHi) S_NAT
    let sumQE : Nat := q1r + eHat
    let dhi : Nat := ceilDivNat (sumQE * sumQE) S_NAT + 2 * eHat
    if dhi < (80 * S_NAT) / 100 then
      let dot : Int := f0x * f1x + f0y * f1y
      let rq1 : Int := divFloorInt (dot * S_INT) nsq
      let linSlack : Nat := ceilDivNat rHi S_NAT + 1
      (nsq, ceilDivNat dhi 2 + linSlack, rq1)
    else
      let ptMax : Nat := f0x.natAbs + f0y.natAbs + ef0 + ceilDivNat ((f1L1 + ef1) * rHi) S_NAT + tail0 + 1
      (ptMax * ptMax, 0, 0)
  else
    let ptMax : Nat := f0x.natAbs + f0y.natAbs + ef0 + ceilDivNat ((f1L1 + ef1) * rHi) S_NAT + tail0 + 1
    (ptMax * ptMax, 0, 0)

@[inline] def linNumStep52 (zp : ZPowers52) (rHi : Nat) (a : Int) : Nat × Nat × Int :=
  let f0x := a + zp.z1x - zp.z2x
  let f0y := zp.z1y - zp.z2y
  let f1x := -(zp.z1y - 2 * zp.z2y)
  let f1y := zp.z1x - 2 * zp.z2x
  let ef0 : Nat := 4 + zp.e1 + zp.e2
  let ef1 : Nat := 4 + zp.e1 + 2 * zp.e2
  let m2S : Nat := 5 * S_NAT
  let r2S : Nat := ceilDivNat (rHi * rHi) S_NAT
  let tail0 : Nat := ceilDivNat (m2S * r2S) (2 * S_NAT)
  let a0Linf : Nat := max f0x.natAbs f0y.natAbs
  let f1L1 : Nat := f1x.natAbs + f1y.natAbs
  let nsq : Nat := f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs
  if a0Linf > 64 then
    let errNum : Nat := ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0
    let eHat : Nat := ceilDivNat (errNum * S_NAT) a0Linf
    let q1HatMax : Nat := ceilDivNat (f1L1 * S_NAT) a0Linf
    let q1r : Nat := ceilDivNat (q1HatMax * rHi) S_NAT
    let sumQE : Nat := q1r + eHat
    let dhi : Nat := ceilDivNat (sumQE * sumQE) S_NAT + 2 * eHat
    if dhi < (80 * S_NAT) / 100 then
      let dot : Int := f0x * f1x + f0y * f1y
      let rq1 : Int := divFloorInt (dot * S_INT) nsq
      let linSlack : Nat := ceilDivNat rHi S_NAT + 1
      (nsq, ceilDivNat dhi 2 + linSlack, rq1)
    else
      let ptMax : Nat := f0x.natAbs + f0y.natAbs + ef0 + ceilDivNat ((f1L1 + ef1) * rHi) S_NAT + tail0 + 1
      (ptMax * ptMax, 0, 0)
  else
    let ptMax : Nat := f0x.natAbs + f0y.natAbs + ef0 + ceilDivNat ((f1L1 + ef1) * rHi) S_NAT + tail0 + 1
    (ptMax * ptMax, 0, 0)

def evalDenQuadsChunk (zp : ZPowers52) (rHi : Nat) :
    List (Int × Int) → Option (Nat × Int × Nat × Int × Nat)
  | [] => some (S_NAT, 0, 0, 0, 0)
  | (u, v) :: rest =>
      match quadDenStep52 zp rHi u v with
      | none => none
      | some (nsq, dLo, rq1, ptS) =>
          match evalDenQuadsChunk zp rHi rest with
          | none => none
          | some (m2, e2, d2, b2, pt2) =>
              let me := normSqLo52 nsq
              let mp := mulNormPairLo52 me.1 me.2 m2 e2
              some (mp.1, mp.2, dLo + d2, rq1 + b2, ptS + pt2)

def evalDenQuads (zp : ZPowers52) (rHi : Nat) :
    List (List (Int × Int)) → Option (Nat × Int × Nat × Int × Nat)
  | [] => some (S_NAT, 0, 0, 0, 0)
  | c :: cs =>
      match evalDenQuadsChunk zp rHi c with
      | none => none
      | some (m1, e1, d1, b1, pt1) =>
          match evalDenQuads zp rHi cs with
          | none => none
          | some (m2, e2, d2, b2, pt2) =>
              let mp := mulNormPairLo52 m1 e1 m2 e2
              some (mp.1, mp.2, d1 + d2, b1 + b2, pt1 + pt2)

def evalDenPolyLower52 (zp : ZPowers52) (rHi : Nat) (p : FactorPoly52) : Option (Int × Int) :=
  match evalDenQuads zp rHi p.quads with
  | none => none
  | some (mant, exp, dSum, b1, ptSum) =>
      match halfLogNormLo52 mant exp with
      | none => none
      | some baseLog =>
          let mlog := p.logLcIvl.lo + baseLog - Int.ofNat ptSum
          if mlog < -60 * S_INT then none
          else some (p.logLcIvl.lo + baseLog - Int.ofNat dSum - 100000, b1)

def quadNumNorm52 (zp : ZPowers52) (rHi : Nat) (u v : Int) : Option (Nat × Int × Nat × Int) :=
  let st := quadNumStep52 zp rHi u v
  let me := normSqHi52 st.1
  some (me.1, me.2, st.2.1, st.2.2)

def linNumNorm52 (zp : ZPowers52) (rHi : Nat) (a : Int) : Option (Nat × Int × Nat × Int) :=
  let st := linNumStep52 zp rHi a
  let me := normSqHi52 st.1
  some (me.1, me.2, st.2.1, st.2.2)

def evalNumCombine52 (m1 : Nat) (e1 : Int) (m2 : Nat) (e2 : Int) : Option Int :=
  let mp := mulNormPairHi52 m1 e1 m2 e2
  halfLogNormHi52 mp.1 mp.2

def finalizeNumPoly52 (logLcHi baseLog : Int) (dSum : Nat) (a1tot : Int) (rHi : Nat) : Int × Int :=
  let a0' := logLcHi + baseLog + Int.ofNat dSum
  let a1r := ceilDivNat (a1tot.natAbs * rHi) S_NAT
  if a0' - Int.ofNat a1r ≥ -59 * S_INT then
    (a0' + 100000, a1tot)
  else
    let c1 := a0' + Int.ofNat a1r + 100000
    let c2 := -59 * S_INT
    let hiConst := if c1 ≥ c2 then c1 else c2
    (hiConst, 0)

def evalNumQuadsChunk (zp : ZPowers52) (rHi : Nat) :
    List (Int × Int) → Option (Nat × Int × Nat × Int)
  | [] => some (S_NAT, 0, 0, 0)
  | (u, v) :: rest =>
      (quadNumNorm52 zp rHi u v).bind fun (m1, e1, d1, a1) =>
      (evalNumQuadsChunk zp rHi rest).map fun (m2, e2, d2, a2) =>
        let mp := mulNormPairHi52 m1 e1 m2 e2
        (mp.1, mp.2, d1 + d2, a1 + a2)

def evalNumQuads (zp : ZPowers52) (rHi : Nat) :
    List (List (Int × Int)) → Option (Nat × Int × Nat × Int)
  | [] => some (S_NAT, 0, 0, 0)
  | c :: cs =>
      (evalNumQuadsChunk zp rHi c).bind fun (m1, e1, d1, a1) =>
      (evalNumQuads zp rHi cs).map fun (m2, e2, d2, a2) =>
        let mp := mulNormPairHi52 m1 e1 m2 e2
        (mp.1, mp.2, d1 + d2, a1 + a2)

def evalNumLins (zp : ZPowers52) (rHi : Nat) :
    List Int → Option (Nat × Int × Nat × Int)
  | [] => some (S_NAT, 0, 0, 0)
  | a :: rest =>
      (linNumNorm52 zp rHi a).bind fun (m1, e1, d1, a1) =>
      (evalNumLins zp rHi rest).map fun (m2, e2, d2, a2) =>
        let mp := mulNormPairHi52 m1 e1 m2 e2
        (mp.1, mp.2, d1 + d2, a1 + a2)

def evalNumPolyUpper52 (zp : ZPowers52) (rHi : Nat) (p : FactorPoly52) : Option (Int × Int) :=
  (evalNumQuads zp rHi p.quads).bind fun (m1, e1, d1, a1) =>
  (evalNumLins zp rHi p.lins).bind fun (m2, e2, d2, a2) =>
  (evalNumCombine52 m1 e1 m2 e2).map fun baseLog =>
    finalizeNumPoly52 p.logLcIvl.hi baseLog (d1 + d2) (a1 + a2) rHi

def sumDensList (zp : ZPowers52) (rHi : Nat) : List FactorPoly52 → Option (Int × Int)
  | [] => some (0, 0)
  | p :: rest =>
      match evalDenPolyLower52 zp rHi p with
      | none => none
      | some (b0, b1) =>
          match sumDensList zp rHi rest with
          | none => none
          | some (b0r, b1r) =>
              some (Int.ofNat p.weight * b0 + b0r, Int.ofNat p.weight * b1 + b1r)

def sumNumsChunk (zp : ZPowers52) (rHi : Nat) : List FactorPoly52 → Option (Int × Int)
  | [] => some (0, 0)
  | p :: rest =>
      (evalNumPolyUpper52 zp rHi p).bind fun (a0, a1) =>
      (sumNumsChunk zp rHi rest).map fun (a0r, a1r) =>
        (Int.ofNat p.weight * a0 + a0r, Int.ofNat p.weight * a1 + a1r)

def sumNumsList (zp : ZPowers52) (rHi : Nat) : List (List FactorPoly52) → Option (Int × Int)
  | [] => some (0, 0)
  | c :: cs =>
      (sumNumsChunk zp rHi c).bind fun (a0l, a1l) =>
      (sumNumsList zp rHi cs).map fun (a0r, a1r) =>
        (a0l + a0r, a1l + a1r)

def avgMaxLinHi52Aux (d0 : Int) (d1rN : Nat) : Int :=
  if d0 + Int.ofNat d1rN ≤ 0 then 0
  else if d0 - Int.ofNat d1rN ≥ 0 then d0
  else
    let num : Nat := (d0 + Int.ofNat d1rN).toNat
    Int.ofNat (ceilDivNat (num * num) (4 * d1rN))

def avgMaxLinHi52 (d0 d1 : Int) (rHi : Nat) : Int :=
  avgMaxLinHi52Aux d0 (ceilDivNat (d1.natAbs * rHi) S_NAT)

def checkLeaf52 (Q D : Nat) (dens : List FactorPoly52) (nums : List (List FactorPoly52)) (k d : Nat) : Option Int :=
  if Q == 0 || D == 0 then none
  else
    let zp := buildZPowers52 k d
    let rHi : Nat := ceilDivNat piHi52.toNat (2 ^ (d + 1))
    match sumDensList zp rHi dens, sumNumsList zp rHi nums with
    | some (b0Sum, b1Sum), some (a0Sum, a1Sum) =>
        let qd : Nat := Q * D
        let num0 : Int := a0Sum - Int.ofNat Q * b0Sum
        let num1 : Int := a1Sum - Int.ofNat Q * b1Sum
        let d0 : Int := divCeilInt num0 qd + Int.ofNat (ceilDivNat rHi S_NAT + 1)
        let d1 : Int := divFloorInt num1 qd
        some (avgMaxLinHi52 d0 d1 rHi)
    | _, _ => none

def checkPanelListAux (Q D : Nat) (dens : List FactorPoly52) (nums : List (List FactorPoly52)) (dMax : Nat) :
    List (Nat × Nat) → Nat → Int → Option (Nat × Int)
  | [], pos, acc => some (pos, acc)
  | (j, dep) :: rest, pos, acc =>
      if dep > dMax then none
      else
        let w : Nat := 2 ^ (dMax - dep)
        if pos != j * w then none
        else
          match checkLeaf52 Q D dens nums j dep with
          | none => none
          | some u =>
              checkPanelListAux Q D dens nums dMax rest (pos + w) (acc + Int.ofNat w * u)

def checkPanelList52 (Q D : Nat) (dens : List FactorPoly52) (nums : List (List FactorPoly52))
    (ps : List (Nat × Nat)) (k d dMax : Nat) : Option Int :=
  if d > dMax || k ≥ 2 ^ d then none
  else
    let shift := dMax - d
    let startPos := k * 2 ^ shift
    let endPos := (k + 1) * 2 ^ shift
    match checkPanelListAux Q D dens nums dMax ps startPos 0 with
    | none => none
    | some (finPos, acc) =>
        if finPos != endPos then none
        else some (ceilDiv2Pow acc shift)

end ZhangZagierC82aUB
