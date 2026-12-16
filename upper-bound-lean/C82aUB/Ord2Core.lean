module

public import C82aUB.QuadCore
import C82aUB.CertData

@[expose] public section

namespace ZhangZagierC82aUB


@[inline] def bNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[inline] def bInt {α : Type} (x : Int) (k : Int → α) : α :=
  match x with
  | .ofNat 0 => k 0
  | .ofNat (n + 1) => k (.ofNat (n + 1))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (n + 1) => k (.negSucc (n + 1))


def TWO_S_NAT : Nat := 9007199254740992
def TWO_S_INT : Int := 9007199254740992
def FOUR_S_NAT : Nat := 18014398509481984
def SIX_S_NAT : Nat := 27021597764222976
def S2_NAT : Nat := 20282409603651670423947251286016
def THREE_S_NAT : Nat := 13510798882111488
def RHO_MAX : Nat := 2702159776422297

def U_MULT : Nat := 8
def V_MULT : Nat := 10
def A_MULT : Nat := 8
def U_OFF : Nat := 36028797018963968
def V_OFF : Nat := 45035996273704960
def A_OFF : Nat := 36028797018963968
def MUL_BASE : Nat := 108086391056891904
def F0_OFF : Nat := 126100789566373888
def F1_OFF : Nat := 198158383604301824
def F2_OFF : Nat := 486388759756013568
def F01_C2 : Nat := 49975857263397715924606027168743424
def F02_C2 : Nat := 122668013282885302724032975777824768
def LIN_F0_OFF : Nat := 54043195528445952
def LIN_F1_OFF : Nat := 27021597764222976
def LIN_F2_OFF : Nat := 45035996273704960
def LIN_F01_C2 : Nat := 2920666982925840541048404185186304
def LIN_F02_C2 : Nat := 4867778304876400901747340308643840

def POW2_256 : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639936
def POW2_512 : Nat := 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096

@[inline] def fl2StepS (x r pw k : Nat) (cont : Nat → Nat → Nat) : Nat :=
  bNat x fun x => bNat r fun r =>
  if x ≥ pw then cont (x / pw) (r + k) else cont x r

def fastLog2Wide (x : Nat) : Nat :=
  fl2StepS x 0 POW2_512 512 fun x r =>
  fl2StepS x r POW2_256 256 fun x r =>
  fl2StepS x r POW2_128 128 fun x r =>
  fl2StepS x r POW2_64 64 fun x r =>
  fl2StepS x r POW2_32 32 fun x r =>
  fl2StepS x r POW2_16 16 fun x r =>
  fl2StepS x r POW2_8 8 fun x r =>
  fl2StepS x r POW2_4 4 fun x r =>
  fl2StepS x r POW2_2 2 fun x r =>
  if x ≥ 2 then r + 1 else r

def normWideLo52 (x : Nat) (k : Nat) : Nat × Int :=
  bNat x fun x =>
  bNat (fastLog2Wide x) fun b =>
  let baseExp : Int := Int.ofNat (2 * k * S_BITS)
  if b ≥ S_BITS then
    bNat (b - S_BITS) fun sh =>
    bNat (pow2Nat sh) fun pw =>
      (x / pw, Int.ofNat sh - baseExp + Int.ofNat S_BITS)
  else
    bNat (S_BITS - b) fun sh =>
    bNat (pow2Nat sh) fun pw =>
      (x * pw, Int.ofNat S_BITS - Int.ofNat sh - baseExp)

def normWideHi52 (x : Nat) (k : Nat) : Nat × Int :=
  bNat x fun x =>
  bNat (fastLog2Wide x) fun b =>
  let baseExp : Int := Int.ofNat (2 * k * S_BITS)
  if b ≥ S_BITS then
    bNat (b - S_BITS) fun sh =>
    bNat (pow2Nat sh) fun pw =>
      ((x + (pw - 1)) / pw, Int.ofNat sh - baseExp + Int.ofNat S_BITS)
  else
    bNat (S_BITS - b) fun sh =>
    bNat (pow2Nat sh) fun pw =>
      (x * pw, Int.ofNat S_BITS - Int.ofNat sh - baseExp)

@[inline] def mulNormPairLoS (m1 : Nat) (e1 : Int) (m2 : Nat) (e2 : Int) : Nat × Int :=
  bNat ((m1 * m2) / S_NAT) fun p =>
  bInt (e1 + e2) fun e =>
  if p ≥ TWO_S_NAT then (p / 2, e + 1) else (p, e)

@[inline] def mulNormPairHiS (m1 : Nat) (e1 : Int) (m2 : Nat) (e2 : Int) : Nat × Int :=
  bNat ((m1 * m2 + S_NAT - 1) / S_NAT) fun p =>
  bInt (e1 + e2) fun e =>
  if p ≥ TWO_S_NAT then ((p + 1) / 2, e + 1) else (p, e)


structure QFactorNat where
  uOff : Nat
  vOff : Nat
  omOff : Nat
  ef0 : Nat
  ef1 : Nat
  ef2 : Nat
  m2S : Nat
  m3S : Nat
deriving Inhabited, DecidableEq

def mkQFactorNat (p : Int × Int) : QFactorNat :=
  let u := p.1
  let v := p.2
  let omU := S_INT - u
  let uMag := (u.natAbs + S_NAT - 1) / S_NAT + 1
  let omMag := (omU.natAbs + S_NAT - 1) / S_NAT + 1
  ⟨(u + Int.ofNat U_OFF).toNat,
   (v + Int.ofNat V_OFF).toNat,
   (omU + Int.ofNat U_OFF).toNat,
   8 + uMag * 64 + omMag * 132 + 668,
   16 + uMag * 64 + 2 * omMag * 132 + 2272,
   32 + uMag * 64 + 4 * omMag * 132 + 7888,
   u.natAbs + 4 * omU.natAbs + 34 * S_NAT + 16,
   u.natAbs + 8 * omU.natAbs + 118 * S_NAT + 32⟩

structure FactorPolyNat52 where
  weight : Nat
  logLcIvl : Ivl
  quads : List (List QFactorNat)
  lins : List Nat
deriving Inhabited, DecidableEq

def toFactorPolyNat52 (p : FactorPoly52) : FactorPolyNat52 :=
  ⟨p.weight, p.logLcIvl, p.quads.map (·.map mkQFactorNat), p.lins.map (fun a => (a + Int.ofNat A_OFF).toNat)⟩

def factorPolyBoundsOk (p : FactorPoly52) : Bool :=
  p.quads.all (·.all fun uv => uv.1.natAbs ≤ 6 * S_NAT && uv.2.natAbs ≤ 8 * S_NAT) &&
  p.lins.all fun a => a.natAbs ≤ 6 * S_NAT


def evalDenChunkO1Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S : Nat) :
    List QFactorNat → Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat × Nat × Nat)
  | [], prod, cnt, dSum, q1p, q1n, ptS => some (prod, cnt, dSum, q1p, q1n, ptS)
  | q :: rest, prod, cnt, dSum, q1p, q1n, ptS =>
      bNat ((q.uOff * z1x) / S_NAT + MUL_BASE - 2 * q.uOff - z1xU) fun ux =>
      bNat ((q.uOff * z1y) / S_NAT + MUL_BASE - 2 * q.uOff - z1yU) fun uy =>
      bNat ((q.omOff * z2x) / S_NAT + MUL_BASE - 2 * q.omOff - z2xU) fun ox =>
      bNat ((q.omOff * z2y) / S_NAT + MUL_BASE - 2 * q.omOff - z2yU) fun oy =>
      bNat (q.vOff + ux + ox + z4x + FOUR_S_NAT - 2 * z3x) fun f0x =>
      bNat (V_OFF + uy + oy + z4y + FOUR_S_NAT - 2 * z3y) fun f0y =>
      bNat (if f0x ≥ F0_OFF then f0x - F0_OFF else F0_OFF - f0x) fun ax =>
      bNat (if f0y ≥ F0_OFF then f0y - F0_OFF else F0_OFF - f0y) fun ay =>
      bNat (if ax ≥ ay then ax else ay) fun a0Linf =>
      if a0Linf ≤ q.ef0 + 64 then none
      else
        bNat (uy + 2 * oy + 4 * z4y + 24 * S_NAT - 6 * z3y) fun g1x =>
        bNat (ux + 2 * ox + 4 * z4x + 24 * S_NAT - 6 * z3x) fun g1y =>
        bNat (ax * ax + ay * ay) fun nsq =>
        bNat ((12 * a0Linf + 5 * (if ax ≥ ay then ay else ax)) / 13) fun a0Norm =>
        let af1x := if g1x ≥ F1_OFF then g1x - F1_OFF else F1_OFF - g1x
        let af1y := if g1y ≥ F1_OFF then g1y - F1_OFF else F1_OFF - g1y
        let f1N := if af1x ≥ af1y then af1x + (af1y + 1) / 2 else af1y + (af1x + 1) / 2
        let errNum := q.ef0 + (2 * q.ef1 * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT
        bNat ((errNum * S_NAT + a0Norm - 1) / a0Norm) fun eU =>
        bNat ((f1N * rHi + a0Norm - 1) / a0Norm + eU + 4) fun rho =>
        if rho < RHO_MAX then
          let dl := (rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho)) + eU + 4
          let p1x := g1y * f0y + g1x * F0_OFF + f0x * F1_OFF
          let n1x := g1x * f0x + g1y * F0_OFF + f0y * F1_OFF
          if p1x ≥ n1x then
            bNat (((p1x - n1x) * S_NAT) / nsq) fun q1m =>
            evalDenChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S rest
              (prod * nsq) (cnt + 1) (dSum + dl) (q1p + q1m) q1n (ptS + dl + rho)
          else
            bNat (((n1x - p1x) * S_NAT + nsq - 1) / nsq) fun q1m =>
            evalDenChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S rest
              (prod * nsq) (cnt + 1) (dSum + dl) q1p (q1n + q1m) (ptS + dl + rho)
        else
          let a0Min := a0Norm - q.ef0
          let drop := (2 * (f1N + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT
          if a0Min ≤ drop then none
          else
            bNat (a0Min - drop) fun ptMin =>
            evalDenChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S rest
              (prod * (ptMin * ptMin)) (cnt + 1) dSum q1p q1n ptS

def evalDenQuadsO1Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S : Nat) :
    List (List QFactorNat) → Nat → Int → Nat → Nat → Nat → Nat → Option (Nat × Int × Nat × Nat × Nat × Nat)
  | [], m, e, dSum, q1p, q1n, ptS => some (m, e, dSum, q1p, q1n, ptS)
  | c :: cs, m, e, dSum, q1p, q1n, ptS =>
      match evalDenChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S c 1 0 dSum q1p q1n ptS with
      | none => none
      | some (prod, cnt, dSum', q1p', q1n', ptS') =>
          let ne := normWideLo52 prod cnt
          let mp := mulNormPairLoS m e ne.1 ne.2
          bNat mp.1 fun m' => bInt mp.2 fun e' =>
          evalDenQuadsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S cs m' e' dSum' q1p' q1n' ptS'

def evalNumChunkO1Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S : Nat) :
    List QFactorNat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat
  | [], prod, cnt, dSum, q1p, q1n => (prod, cnt, dSum, q1p, q1n)
  | q :: rest, prod, cnt, dSum, q1p, q1n =>
      bNat ((q.uOff * z1x) / S_NAT + MUL_BASE - 2 * q.uOff - z1xU) fun ux =>
      bNat ((q.uOff * z1y) / S_NAT + MUL_BASE - 2 * q.uOff - z1yU) fun uy =>
      bNat ((q.omOff * z2x) / S_NAT + MUL_BASE - 2 * q.omOff - z2xU) fun ox =>
      bNat ((q.omOff * z2y) / S_NAT + MUL_BASE - 2 * q.omOff - z2yU) fun oy =>
      bNat (q.vOff + ux + ox + z4x + FOUR_S_NAT - 2 * z3x) fun f0x =>
      bNat (V_OFF + uy + oy + z4y + FOUR_S_NAT - 2 * z3y) fun f0y =>
      bNat (if f0x ≥ F0_OFF then f0x - F0_OFF else F0_OFF - f0x) fun ax =>
      bNat (if f0y ≥ F0_OFF then f0y - F0_OFF else F0_OFF - f0y) fun ay =>
      bNat (if ax ≥ ay then ax else ay) fun a0Linf =>
      bNat (uy + 2 * oy + 4 * z4y + 24 * S_NAT - 6 * z3y) fun g1x =>
      bNat (ux + 2 * ox + 4 * z4x + 24 * S_NAT - 6 * z3x) fun g1y =>
      let af1x := if g1x ≥ F1_OFF then g1x - F1_OFF else F1_OFF - g1x
      let af1y := if g1y ≥ F1_OFF then g1y - F1_OFF else F1_OFF - g1y
      let f1N := if af1x ≥ af1y then af1x + (af1y + 1) / 2 else af1y + (af1x + 1) / 2
      if a0Linf ≤ q.ef0 + 64 then
        let a0Hi := if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2
        bNat (a0Hi + q.ef0 + (2 * (f1N + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1) fun ptMax =>
        evalNumChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n
      else
        bNat (ax * ax + ay * ay) fun nsq =>
        bNat ((12 * a0Linf + 5 * (if ax ≥ ay then ay else ax)) / 13) fun a0Norm =>
        let errNum := q.ef0 + (2 * q.ef1 * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT
        bNat ((errNum * S_NAT + a0Norm - 1) / a0Norm) fun eU =>
        bNat ((f1N * rHi + a0Norm - 1) / a0Norm + eU + 4) fun rho =>
        if rho < RHO_MAX then
          let dl := (rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho)) + eU + 4
          let p1x := g1y * f0y + g1x * F0_OFF + f0x * F1_OFF
          let n1x := g1x * f0x + g1y * F0_OFF + f0y * F1_OFF
          if p1x ≥ n1x then
            bNat (((p1x - n1x) * S_NAT) / nsq) fun q1m =>
            evalNumChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S rest (prod * nsq) (cnt + 1) (dSum + dl) (q1p + q1m) q1n
          else
            bNat (((n1x - p1x) * S_NAT + nsq - 1) / nsq) fun q1m =>
            evalNumChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S rest (prod * nsq) (cnt + 1) (dSum + dl) q1p (q1n + q1m)
        else
          let a0Hi := if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2
          bNat (a0Hi + q.ef0 + (2 * (f1N + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1) fun ptMax =>
          evalNumChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n

def evalNumQuadsO1Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S : Nat) :
    List (List QFactorNat) → Nat → Int → Nat → Nat → Nat → Nat × Int × Nat × Nat × Nat
  | [], m, e, dSum, q1p, q1n => (m, e, dSum, q1p, q1n)
  | c :: cs, m, e, dSum, q1p, q1n =>
      let res := evalNumChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S c 1 0 dSum q1p q1n
      let ne := normWideHi52 res.1 res.2.1
      let mp := mulNormPairHiS m e ne.1 ne.2
      bNat mp.1 fun m' => bInt mp.2 fun e' =>
      evalNumQuadsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S cs m' e' res.2.2.1 res.2.2.2.1 res.2.2.2.2

def evalNumLinsO1Nat (z1x z1y z2x z2y rHi r2S : Nat) :
    List Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat
  | [], prod, cnt, dSum, q1p, q1n => (prod, cnt, dSum, q1p, q1n)
  | aOff :: rest, prod, cnt, dSum, q1p, q1n =>
      bNat (aOff + z1x + FOUR_S_NAT - z2x) fun f0x =>
      bNat (A_OFF + z1y + FOUR_S_NAT - z2y) fun f0y =>
      bNat (if f0x ≥ LIN_F0_OFF then f0x - LIN_F0_OFF else LIN_F0_OFF - f0x) fun ax =>
      bNat (if f0y ≥ LIN_F0_OFF then f0y - LIN_F0_OFF else LIN_F0_OFF - f0y) fun ay =>
      bNat (if ax ≥ ay then ax else ay) fun a0Linf =>
      bNat (z1y + 8 * S_NAT - 2 * z2y) fun g1x =>
      bNat (z1x + 8 * S_NAT - 2 * z2x) fun g1y =>
      let af1x := if g1x ≥ LIN_F1_OFF then g1x - LIN_F1_OFF else LIN_F1_OFF - g1x
      let af1y := if g1y ≥ LIN_F1_OFF then g1y - LIN_F1_OFF else LIN_F1_OFF - g1y
      let f1N := if af1x ≥ af1y then af1x + (af1y + 1) / 2 else af1y + (af1x + 1) / 2
      if a0Linf ≤ 264 then
        let a0Hi := if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2
        bNat (a0Hi + 200 + (2 * (f1N + 332) * rHi + 5 * S_NAT * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1) fun ptMax =>
        evalNumLinsO1Nat z1x z1y z2x z2y rHi r2S rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n
      else
        bNat (ax * ax + ay * ay) fun nsq =>
        bNat ((12 * a0Linf + 5 * (if ax ≥ ay then ay else ax)) / 13) fun a0Norm =>
        let errNum := 200 + (664 * rHi + 5 * S_NAT * r2S + TWO_S_NAT - 1) / TWO_S_NAT
        bNat ((errNum * S_NAT + a0Norm - 1) / a0Norm) fun eU =>
        bNat ((f1N * rHi + a0Norm - 1) / a0Norm + eU + 4) fun rho =>
        if rho < RHO_MAX then
          let dl := (rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho)) + eU + 4
          let p1x := g1y * f0y + g1x * LIN_F0_OFF + f0x * LIN_F1_OFF
          let n1x := g1x * f0x + g1y * LIN_F0_OFF + f0y * LIN_F1_OFF
          if p1x ≥ n1x then
            bNat (((p1x - n1x) * S_NAT) / nsq) fun q1m =>
            evalNumLinsO1Nat z1x z1y z2x z2y rHi r2S rest (prod * nsq) (cnt + 1) (dSum + dl) (q1p + q1m) q1n
          else
            bNat (((n1x - p1x) * S_NAT + nsq - 1) / nsq) fun q1m =>
            evalNumLinsO1Nat z1x z1y z2x z2y rHi r2S rest (prod * nsq) (cnt + 1) (dSum + dl) q1p (q1n + q1m)
        else
          let a0Hi := if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2
          bNat (a0Hi + 200 + (2 * (f1N + 332) * rHi + 5 * S_NAT * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1) fun ptMax =>
          evalNumLinsO1Nat z1x z1y z2x z2y rHi r2S rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n


def evalDenChunkO2Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S : Nat) :
    List QFactorNat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
      Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  | [], prod, cnt, dSum, q1p, q1n, c2p, c2n, ptS => some (prod, cnt, dSum, q1p, q1n, c2p, c2n, ptS)
  | q :: rest, prod, cnt, dSum, q1p, q1n, c2p, c2n, ptS =>
      bNat ((q.uOff * z1x) / S_NAT + MUL_BASE - 2 * q.uOff - z1xU) fun ux =>
      bNat ((q.uOff * z1y) / S_NAT + MUL_BASE - 2 * q.uOff - z1yU) fun uy =>
      bNat ((q.omOff * z2x) / S_NAT + MUL_BASE - 2 * q.omOff - z2xU) fun ox =>
      bNat ((q.omOff * z2y) / S_NAT + MUL_BASE - 2 * q.omOff - z2yU) fun oy =>
      bNat (q.vOff + ux + ox + z4x + FOUR_S_NAT - 2 * z3x) fun f0x =>
      bNat (V_OFF + uy + oy + z4y + FOUR_S_NAT - 2 * z3y) fun f0y =>
      bNat (if f0x ≥ F0_OFF then f0x - F0_OFF else F0_OFF - f0x) fun ax =>
      bNat (if f0y ≥ F0_OFF then f0y - F0_OFF else F0_OFF - f0y) fun ay =>
      bNat (if ax ≥ ay then ax else ay) fun a0Linf =>
      if a0Linf ≤ q.ef0 + 64 then none
      else
        bNat (uy + 2 * oy + 4 * z4y + 24 * S_NAT - 6 * z3y) fun g1x =>
        bNat (ux + 2 * ox + 4 * z4x + 24 * S_NAT - 6 * z3x) fun g1y =>
        bNat (ux + 4 * ox + 16 * z4x + 72 * S_NAT - 18 * z3x) fun g2x =>
        bNat (uy + 4 * oy + 16 * z4y + 72 * S_NAT - 18 * z3y) fun g2y =>
        bNat (ax * ax + ay * ay) fun nsq =>
        bNat ((12 * a0Linf + 5 * (if ax ≥ ay then ay else ax)) / 13) fun a0Norm =>
        let af1x := if g1x ≥ F1_OFF then g1x - F1_OFF else F1_OFF - g1x
        let af1y := if g1y ≥ F1_OFF then g1y - F1_OFF else F1_OFF - g1y
        let af2x := if g2x ≥ F2_OFF then g2x - F2_OFF else F2_OFF - g2x
        let af2y := if g2y ≥ F2_OFF then g2y - F2_OFF else F2_OFF - g2y
        let f1N := if af1x ≥ af1y then af1x + (af1y + 1) / 2 else af1y + (af1x + 1) / 2
        let f2N := if af2x ≥ af2y then af2x + (af2y + 1) / 2 else af2y + (af2x + 1) / 2
        let errNum := q.ef0 + (6 * q.ef1 * rHi + 3 * q.ef2 * r2S + q.m3S * r3S + SIX_S_NAT - 1) / SIX_S_NAT
        bNat ((2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT + 2 * a0Norm - 1) / (2 * a0Norm) + 8) fun rho =>
        if rho < RHO_MAX then
          let eU := (errNum * S_NAT + a0Norm - 1) / a0Norm + 8
          let q2r2 := (f2N * r2S + 2 * a0Norm - 1) / (2 * a0Norm) + 4
          let logTail := (rho * rho * rho + THREE_S_NAT * (S_NAT - rho) - 1) / (THREE_S_NAT * (S_NAT - rho))
          let polyTail := (eU * (S_NAT + rho) + rho * q2r2 + S_NAT - 1) / S_NAT + 16
          let dl := logTail + polyTail
          let p1x := g1y * f0y + g1x * F0_OFF + f0x * F1_OFF
          let n1x := g1x * f0x + g1y * F0_OFF + f0y * F1_OFF
          let q1xPos := p1x ≥ n1x
          bNat (if q1xPos then ((p1x - n1x) * S_NAT) / nsq else ((n1x - p1x) * S_NAT + nsq - 1) / nsq) fun q1xMag =>
          let p1y := g1y * f0x + g1x * f0y + F01_C2
          let n1y := (g1y + g1x) * F0_OFF + (f0x + f0y) * F1_OFF
          let q1yMag := if p1y ≥ n1y then ((p1y - n1y) * S_NAT) / nsq else ((n1y - p1y) * S_NAT + nsq - 1) / nsq
          let p2x := (g2x + g2y) * F0_OFF + (f0x + f0y) * F2_OFF
          let n2x := g2x * f0x + g2y * f0y + F02_C2
          let q2xPos := p2x ≥ n2x
          let q2xMag := if q2xPos then ((p2x - n2x) * S_NAT) / nsq else ((n2x - p2x) * S_NAT + nsq - 1) / nsq
          let q1x2 := (q1xMag * q1xMag) / S_NAT
          let q1y2 := (q1yMag * q1yMag) / S_NAT
          let c2PosNum := (if q2xPos then q2xMag else 0) + q1y2
          let c2NegNum := (if q2xPos then 0 else q2xMag) + q1x2 + 2
          let c2IsPos := c2PosNum ≥ c2NegNum
          bNat (if c2IsPos then (c2PosNum - c2NegNum) / 2 else (c2NegNum - c2PosNum + 1) / 2) fun c2Mag =>
          evalDenChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S rest
            (prod * nsq) (cnt + 1) (dSum + dl)
            (if q1xPos then q1p + q1xMag else q1p) (if q1xPos then q1n else q1n + q1xMag)
            (if c2IsPos then c2p + c2Mag else c2p) (if c2IsPos then c2n else c2n + c2Mag)
            (ptS + dl + rho + (rho * rho + S_NAT - 1) / S_NAT)
        else
          let a0Min := a0Norm - q.ef0
          let drop := (2 * (f1N + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT
          if a0Min ≤ drop then none
          else
            bNat (a0Min - drop) fun ptMin =>
            evalDenChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S rest
              (prod * (ptMin * ptMin)) (cnt + 1) dSum q1p q1n c2p c2n ptS

def evalDenQuadsO2Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S : Nat) :
    List (List QFactorNat) → Nat → Int → Nat → Nat → Nat → Nat → Nat → Nat →
      Option (Nat × Int × Nat × Nat × Nat × Nat × Nat × Nat)
  | [], m, e, dSum, q1p, q1n, c2p, c2n, ptS => some (m, e, dSum, q1p, q1n, c2p, c2n, ptS)
  | c :: cs, m, e, dSum, q1p, q1n, c2p, c2n, ptS =>
      match evalDenChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S c 1 0 dSum q1p q1n c2p c2n ptS with
      | none => none
      | some (prod, cnt, dSum', q1p', q1n', c2p', c2n', ptS') =>
          let ne := normWideLo52 prod cnt
          let mp := mulNormPairLoS m e ne.1 ne.2
          bNat mp.1 fun m' => bInt mp.2 fun e' =>
          evalDenQuadsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S cs m' e' dSum' q1p' q1n' c2p' c2n' ptS'

def evalNumChunkO2Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S : Nat) :
    List QFactorNat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
      Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | [], prod, cnt, dSum, q1p, q1n, c2p, c2n => (prod, cnt, dSum, q1p, q1n, c2p, c2n)
  | q :: rest, prod, cnt, dSum, q1p, q1n, c2p, c2n =>
      bNat ((q.uOff * z1x) / S_NAT + MUL_BASE - 2 * q.uOff - z1xU) fun ux =>
      bNat ((q.uOff * z1y) / S_NAT + MUL_BASE - 2 * q.uOff - z1yU) fun uy =>
      bNat ((q.omOff * z2x) / S_NAT + MUL_BASE - 2 * q.omOff - z2xU) fun ox =>
      bNat ((q.omOff * z2y) / S_NAT + MUL_BASE - 2 * q.omOff - z2yU) fun oy =>
      bNat (q.vOff + ux + ox + z4x + FOUR_S_NAT - 2 * z3x) fun f0x =>
      bNat (V_OFF + uy + oy + z4y + FOUR_S_NAT - 2 * z3y) fun f0y =>
      bNat (if f0x ≥ F0_OFF then f0x - F0_OFF else F0_OFF - f0x) fun ax =>
      bNat (if f0y ≥ F0_OFF then f0y - F0_OFF else F0_OFF - f0y) fun ay =>
      bNat (if ax ≥ ay then ax else ay) fun a0Linf =>
      bNat (uy + 2 * oy + 4 * z4y + 24 * S_NAT - 6 * z3y) fun g1x =>
      bNat (ux + 2 * ox + 4 * z4x + 24 * S_NAT - 6 * z3x) fun g1y =>
      let af1x := if g1x ≥ F1_OFF then g1x - F1_OFF else F1_OFF - g1x
      let af1y := if g1y ≥ F1_OFF then g1y - F1_OFF else F1_OFF - g1y
      let f1N := if af1x ≥ af1y then af1x + (af1y + 1) / 2 else af1y + (af1x + 1) / 2
      if a0Linf ≤ q.ef0 + 64 then
        let a0Hi := if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2
        bNat (a0Hi + q.ef0 + (2 * (f1N + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1) fun ptMax =>
        evalNumChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n c2p c2n
      else
        bNat (ux + 4 * ox + 16 * z4x + 72 * S_NAT - 18 * z3x) fun g2x =>
        bNat (uy + 4 * oy + 16 * z4y + 72 * S_NAT - 18 * z3y) fun g2y =>
        bNat (ax * ax + ay * ay) fun nsq =>
        bNat ((12 * a0Linf + 5 * (if ax ≥ ay then ay else ax)) / 13) fun a0Norm =>
        let af2x := if g2x ≥ F2_OFF then g2x - F2_OFF else F2_OFF - g2x
        let af2y := if g2y ≥ F2_OFF then g2y - F2_OFF else F2_OFF - g2y
        let f2N := if af2x ≥ af2y then af2x + (af2y + 1) / 2 else af2y + (af2x + 1) / 2
        let errNum := q.ef0 + (6 * q.ef1 * rHi + 3 * q.ef2 * r2S + q.m3S * r3S + SIX_S_NAT - 1) / SIX_S_NAT
        bNat ((2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT + 2 * a0Norm - 1) / (2 * a0Norm) + 8) fun rho =>
        if rho < RHO_MAX then
          let eU := (errNum * S_NAT + a0Norm - 1) / a0Norm + 8
          let q2r2 := (f2N * r2S + 2 * a0Norm - 1) / (2 * a0Norm) + 4
          let logTail := (rho * rho * rho + THREE_S_NAT * (S_NAT - rho) - 1) / (THREE_S_NAT * (S_NAT - rho))
          let polyTail := (eU * (S_NAT + rho) + rho * q2r2 + S_NAT - 1) / S_NAT + 16
          let dl := logTail + polyTail
          let p1x := g1y * f0y + g1x * F0_OFF + f0x * F1_OFF
          let n1x := g1x * f0x + g1y * F0_OFF + f0y * F1_OFF
          let q1xPos := p1x ≥ n1x
          bNat (if q1xPos then ((p1x - n1x) * S_NAT) / nsq else ((n1x - p1x) * S_NAT + nsq - 1) / nsq) fun q1xMag =>
          let p1y := g1y * f0x + g1x * f0y + F01_C2
          let n1y := (g1y + g1x) * F0_OFF + (f0x + f0y) * F1_OFF
          let q1yMag := if p1y ≥ n1y then ((p1y - n1y) * S_NAT) / nsq else ((n1y - p1y) * S_NAT + nsq - 1) / nsq
          let p2x := (g2x + g2y) * F0_OFF + (f0x + f0y) * F2_OFF
          let n2x := g2x * f0x + g2y * f0y + F02_C2
          let q2xPos := p2x ≥ n2x
          let q2xMag := if q2xPos then ((p2x - n2x) * S_NAT) / nsq else ((n2x - p2x) * S_NAT + nsq - 1) / nsq
          let q1x2 := (q1xMag * q1xMag) / S_NAT
          let q1y2 := (q1yMag * q1yMag) / S_NAT
          let c2PosNum := (if q2xPos then q2xMag else 0) + q1y2 + 2
          let c2NegNum := (if q2xPos then 0 else q2xMag) + q1x2
          let c2IsPos := c2PosNum ≥ c2NegNum
          bNat (if c2IsPos then (c2PosNum - c2NegNum + 1) / 2 else (c2NegNum - c2PosNum) / 2) fun c2Mag =>
          evalNumChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S rest
            (prod * nsq) (cnt + 1) (dSum + dl)
            (if q1xPos then q1p + q1xMag else q1p) (if q1xPos then q1n else q1n + q1xMag)
            (if c2IsPos then c2p + c2Mag else c2p) (if c2IsPos then c2n else c2n + c2Mag)
        else
          let a0Hi := if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2
          bNat (a0Hi + q.ef0 + (2 * (f1N + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1) fun ptMax =>
          evalNumChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n c2p c2n

def evalNumQuadsO2Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S : Nat) :
    List (List QFactorNat) → Nat → Int → Nat → Nat → Nat → Nat → Nat →
      Nat × Int × Nat × Nat × Nat × Nat × Nat
  | [], m, e, dSum, q1p, q1n, c2p, c2n => (m, e, dSum, q1p, q1n, c2p, c2n)
  | c :: cs, m, e, dSum, q1p, q1n, c2p, c2n =>
      let res := evalNumChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S c 1 0 dSum q1p q1n c2p c2n
      let ne := normWideHi52 res.1 res.2.1
      let mp := mulNormPairHiS m e ne.1 ne.2
      bNat mp.1 fun m' => bInt mp.2 fun e' =>
      evalNumQuadsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S cs m' e'
        res.2.2.1 res.2.2.2.1 res.2.2.2.2.1 res.2.2.2.2.2.1 res.2.2.2.2.2.2

def evalNumLinsO2Nat (z1x z1y z2x z2y rHi r2S r3S : Nat) :
    List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
      Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | [], prod, cnt, dSum, q1p, q1n, c2p, c2n => (prod, cnt, dSum, q1p, q1n, c2p, c2n)
  | aOff :: rest, prod, cnt, dSum, q1p, q1n, c2p, c2n =>
      bNat (aOff + z1x + FOUR_S_NAT - z2x) fun f0x =>
      bNat (A_OFF + z1y + FOUR_S_NAT - z2y) fun f0y =>
      bNat (if f0x ≥ LIN_F0_OFF then f0x - LIN_F0_OFF else LIN_F0_OFF - f0x) fun ax =>
      bNat (if f0y ≥ LIN_F0_OFF then f0y - LIN_F0_OFF else LIN_F0_OFF - f0y) fun ay =>
      bNat (if ax ≥ ay then ax else ay) fun a0Linf =>
      bNat (z1y + 8 * S_NAT - 2 * z2y) fun g1x =>
      bNat (z1x + 8 * S_NAT - 2 * z2x) fun g1y =>
      let af1x := if g1x ≥ LIN_F1_OFF then g1x - LIN_F1_OFF else LIN_F1_OFF - g1x
      let af1y := if g1y ≥ LIN_F1_OFF then g1y - LIN_F1_OFF else LIN_F1_OFF - g1y
      let f1N := if af1x ≥ af1y then af1x + (af1y + 1) / 2 else af1y + (af1x + 1) / 2
      if a0Linf ≤ 264 then
        let a0Hi := if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2
        bNat (a0Hi + 200 + (2 * (f1N + 332) * rHi + 5 * S_NAT * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1) fun ptMax =>
        evalNumLinsO2Nat z1x z1y z2x z2y rHi r2S r3S rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n c2p c2n
      else
        bNat (z1x + 16 * S_NAT - 4 * z2x) fun g2x =>
        bNat (z1y + 16 * S_NAT - 4 * z2y) fun g2y =>
        bNat (ax * ax + ay * ay) fun nsq =>
        bNat ((12 * a0Linf + 5 * (if ax ≥ ay then ay else ax)) / 13) fun a0Norm =>
        let af2x := if g2x ≥ LIN_F2_OFF then g2x - LIN_F2_OFF else LIN_F2_OFF - g2x
        let af2y := if g2y ≥ LIN_F2_OFF then g2y - LIN_F2_OFF else LIN_F2_OFF - g2y
        let f2N := if af2x ≥ af2y then af2x + (af2y + 1) / 2 else af2y + (af2x + 1) / 2
        let errNum := 200 + (1992 * rHi + 1800 * r2S + 9 * S_NAT * r3S + SIX_S_NAT - 1) / SIX_S_NAT
        bNat ((2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT + 2 * a0Norm - 1) / (2 * a0Norm) + 8) fun rho =>
        if rho < RHO_MAX then
          let eU := (errNum * S_NAT + a0Norm - 1) / a0Norm + 8
          let q2r2 := (f2N * r2S + 2 * a0Norm - 1) / (2 * a0Norm) + 4
          let logTail := (rho * rho * rho + THREE_S_NAT * (S_NAT - rho) - 1) / (THREE_S_NAT * (S_NAT - rho))
          let polyTail := (eU * (S_NAT + rho) + rho * q2r2 + S_NAT - 1) / S_NAT + 16
          let dl := logTail + polyTail
          let p1x := g1y * f0y + g1x * LIN_F0_OFF + f0x * LIN_F1_OFF
          let n1x := g1x * f0x + g1y * LIN_F0_OFF + f0y * LIN_F1_OFF
          let q1xPos := p1x ≥ n1x
          bNat (if q1xPos then ((p1x - n1x) * S_NAT) / nsq else ((n1x - p1x) * S_NAT + nsq - 1) / nsq) fun q1xMag =>
          let p1y := g1y * f0x + g1x * f0y + LIN_F01_C2
          let n1y := (g1y + g1x) * LIN_F0_OFF + (f0x + f0y) * LIN_F1_OFF
          let q1yMag := if p1y ≥ n1y then ((p1y - n1y) * S_NAT) / nsq else ((n1y - p1y) * S_NAT + nsq - 1) / nsq
          let p2x := (g2x + g2y) * LIN_F0_OFF + (f0x + f0y) * LIN_F2_OFF
          let n2x := g2x * f0x + g2y * f0y + LIN_F02_C2
          let q2xPos := p2x ≥ n2x
          let q2xMag := if q2xPos then ((p2x - n2x) * S_NAT) / nsq else ((n2x - p2x) * S_NAT + nsq - 1) / nsq
          let q1x2 := (q1xMag * q1xMag) / S_NAT
          let q1y2 := (q1yMag * q1yMag) / S_NAT
          let c2PosNum := (if q2xPos then q2xMag else 0) + q1y2 + 2
          let c2NegNum := (if q2xPos then 0 else q2xMag) + q1x2
          let c2IsPos := c2PosNum ≥ c2NegNum
          bNat (if c2IsPos then (c2PosNum - c2NegNum + 1) / 2 else (c2NegNum - c2PosNum) / 2) fun c2Mag =>
          evalNumLinsO2Nat z1x z1y z2x z2y rHi r2S r3S rest
            (prod * nsq) (cnt + 1) (dSum + dl)
            (if q1xPos then q1p + q1xMag else q1p) (if q1xPos then q1n else q1n + q1xMag)
            (if c2IsPos then c2p + c2Mag else c2p) (if c2IsPos then c2n else c2n + c2Mag)
        else
          let a0Hi := if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2
          bNat (a0Hi + 200 + (2 * (f1N + 332) * rHi + 5 * S_NAT * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1) fun ptMax =>
          evalNumLinsO2Nat z1x z1y z2x z2y rHi r2S r3S rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n c2p c2n


def sumDensO1Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S : Nat) :
    List FactorPolyNat52 → Int → Int → Option (Int × Int)
  | [], b0, b1 => some (b0, b1)
  | p :: rest, b0, b1 =>
      match evalDenQuadsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S p.quads S_NAT 0 0 0 0 0 with
      | none => none
      | some (mant, exp, dSum, q1p, q1n, ptS) =>
          match halfLogNormLo52 mant exp with
          | none => none
          | some baseLog =>
              bInt (p.logLcIvl.lo + baseLog) fun lbase =>
              if lbase - Int.ofNat ptS < -60 * S_INT then none
              else
                bInt (b0 + Int.ofNat p.weight * (lbase - Int.ofNat dSum - 100000)) fun b0' =>
                bInt (b1 + Int.ofNat p.weight * (Int.ofNat q1p - Int.ofNat q1n)) fun b1' =>
                sumDensO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S rest b0' b1'

@[inline] def sumNumO1Finalize (rHi weight : Nat) (logLcHi a0 a1 : Int) (dSum q1p q1n : Nat) (baseLog : Int) : Int × Int :=
  bInt (Int.ofNat q1p - Int.ofNat q1n) fun q1s =>
  bInt (logLcHi + baseLog + Int.ofNat dSum) fun a0p =>
  bNat ((q1s.natAbs * rHi + S_NAT - 1) / S_NAT) fun span =>
  if a0p - Int.ofNat span ≥ -59 * S_INT then
    bInt (a0 + Int.ofNat weight * (a0p + 100000)) fun a0' =>
    bInt (a1 + Int.ofNat weight * q1s) fun a1' => (a0', a1')
  else
    bInt (a0p + Int.ofNat span + 100000) fun c1 =>
    bInt (if c1 ≥ -59 * S_INT then c1 else -59 * S_INT) fun hiC =>
    bInt (a0 + Int.ofNat weight * hiC) fun a0' => (a0', a1)

@[inline] def sumNumO1WithRL (rHi weight : Nat) (logLcHi a0 a1 : Int)
    (rq : Nat × Int × Nat × Nat × Nat) (rl : Nat × Nat × Nat × Nat × Nat) : Option (Int × Int) :=
  let npl := normWideHi52 rl.1 rl.2.1
  let mp := mulNormPairHiS rq.1 rq.2.1 npl.1 npl.2
  (halfLogNormHi52 mp.1 mp.2).map (sumNumO1Finalize rHi weight logLcHi a0 a1 rl.2.2.1 rl.2.2.2.1 rl.2.2.2.2)

@[inline] def sumNumO1Step (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S : Nat)
    (p : FactorPolyNat52) (a0 a1 : Int) : Option (Int × Int) :=
  let rq := evalNumQuadsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S p.quads S_NAT 0 0 0 0
  sumNumO1WithRL rHi p.weight p.logLcIvl.hi a0 a1 rq
    (evalNumLinsO1Nat z1x z1y z2x z2y rHi r2S p.lins 1 0 rq.2.2.1 rq.2.2.2.1 rq.2.2.2.2)

def sumNumsO1NatChunk (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S : Nat) :
    List FactorPolyNat52 → Int → Int → Option (Int × Int)
  | [], a0, a1 => some (a0, a1)
  | p :: rest, a0, a1 =>
      (sumNumO1Step z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S p a0 a1).bind fun r =>
        sumNumsO1NatChunk z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S rest r.1 r.2

def sumNumsO1Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S : Nat) :
    List (List FactorPolyNat52) → Int → Int → Option (Int × Int)
  | [], a0, a1 => some (a0, a1)
  | c :: cs, a0, a1 =>
      match sumNumsO1NatChunk z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S c a0 a1 with
      | none => none
      | some (a0', a1') => sumNumsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S cs a0' a1'

def sumDensO2Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S : Nat) :
    List FactorPolyNat52 → Int → Int → Int → Option (Int × Int × Int)
  | [], b0, b1, b2 => some (b0, b1, b2)
  | p :: rest, b0, b1, b2 =>
      match evalDenQuadsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S p.quads S_NAT 0 0 0 0 0 0 0 with
      | none => none
      | some (mant, exp, dSum, q1p, q1n, c2p, c2n, ptS) =>
          match halfLogNormLo52 mant exp with
          | none => none
          | some baseLog =>
              bInt (p.logLcIvl.lo + baseLog) fun lbase =>
              if lbase - Int.ofNat ptS < -60 * S_INT then none
              else
                bInt (b0 + Int.ofNat p.weight * (lbase - Int.ofNat dSum - 100000)) fun b0' =>
                bInt (b1 + Int.ofNat p.weight * (Int.ofNat q1p - Int.ofNat q1n)) fun b1' =>
                bInt (b2 + Int.ofNat p.weight * (Int.ofNat c2p - Int.ofNat c2n)) fun b2' =>
                sumDensO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S rest b0' b1' b2'

@[inline] def sumNumO2Finalize (rHi r2S weight : Nat) (logLcHi a0 a1 a2 : Int) (dSum q1p q1n c2p c2n : Nat) (baseLog : Int) : Int × Int × Int :=
  bInt (Int.ofNat q1p - Int.ofNat q1n) fun q1s =>
  bInt (Int.ofNat c2p - Int.ofNat c2n) fun c2s =>
  bInt (logLcHi + baseLog + Int.ofNat dSum) fun a0p =>
  bNat ((q1s.natAbs * rHi + S_NAT - 1) / S_NAT + (c2s.natAbs * r2S + S_NAT - 1) / S_NAT) fun span =>
  if a0p - Int.ofNat span ≥ -59 * S_INT then
    bInt (a0 + Int.ofNat weight * (a0p + 100000)) fun a0' =>
    bInt (a1 + Int.ofNat weight * q1s) fun a1' =>
    bInt (a2 + Int.ofNat weight * c2s) fun a2' => (a0', a1', a2')
  else
    bInt (a0p + Int.ofNat span + 100000) fun c1 =>
    bInt (if c1 ≥ -59 * S_INT then c1 else -59 * S_INT) fun hiC =>
    bInt (a0 + Int.ofNat weight * hiC) fun a0' => (a0', a1, a2)

@[inline] def sumNumO2WithRL (rHi r2S weight : Nat) (logLcHi a0 a1 a2 : Int)
    (rq : Nat × Int × Nat × Nat × Nat × Nat × Nat) (rl : Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Option (Int × Int × Int) :=
  let npl := normWideHi52 rl.1 rl.2.1
  let mp := mulNormPairHiS rq.1 rq.2.1 npl.1 npl.2
  (halfLogNormHi52 mp.1 mp.2).map (sumNumO2Finalize rHi r2S weight logLcHi a0 a1 a2 rl.2.2.1 rl.2.2.2.1 rl.2.2.2.2.1 rl.2.2.2.2.2.1 rl.2.2.2.2.2.2)

@[inline] def sumNumO2Step (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S : Nat)
    (p : FactorPolyNat52) (a0 a1 a2 : Int) : Option (Int × Int × Int) :=
  let rq := evalNumQuadsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S p.quads S_NAT 0 0 0 0 0 0
  sumNumO2WithRL rHi r2S p.weight p.logLcIvl.hi a0 a1 a2 rq
    (evalNumLinsO2Nat z1x z1y z2x z2y rHi r2S r3S p.lins 1 0
      rq.2.2.1 rq.2.2.2.1 rq.2.2.2.2.1 rq.2.2.2.2.2.1 rq.2.2.2.2.2.2)

def sumNumsO2NatChunk (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S : Nat) :
    List FactorPolyNat52 → Int → Int → Int → Option (Int × Int × Int)
  | [], a0, a1, a2 => some (a0, a1, a2)
  | p :: rest, a0, a1, a2 =>
      (sumNumO2Step z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S p a0 a1 a2).bind fun r =>
        sumNumsO2NatChunk z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S rest r.1 r.2.1 r.2.2

def sumNumsO2Nat (z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S : Nat) :
    List (List FactorPolyNat52) → Int → Int → Int → Option (Int × Int × Int)
  | [], a0, a1, a2 => some (a0, a1, a2)
  | c :: cs, a0, a1, a2 =>
      match sumNumsO2NatChunk z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S c a0 a1 a2 with
      | none => none
      | some (a0', a1', a2') => sumNumsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S cs a0' a1' a2'

def avgMaxQuadHi52 (d0 d1 d2 : Int) (rHi r2Lo r2S : Nat) : Int :=
  bNat ((d1.natAbs * rHi + S_NAT - 1) / S_NAT + (rHi + S_NAT - 1) / S_NAT + 1) fun d1r =>
  bNat (if d2 ≥ 0 then (d2.natAbs * r2S + S_NAT - 1) / S_NAT else 0) fun d2Pos =>
  bNat (if d2 < 0 then (d2.natAbs * r2S + S_NAT - 1) / S_NAT else 0) fun d2Neg =>
  if d0 + Int.ofNat d1r + Int.ofNat d2Pos ≤ 0 then 0
  else if d0 - Int.ofNat d1r - Int.ofNat d2Neg ≥ 0 then
    bInt (if d2 ≥ 0 then divCeilInt (d2 * Int.ofNat r2S) (3 * S_NAT)
          else -(Int.ofNat ((d2.natAbs * r2Lo) / (3 * S_NAT)))) fun qAvg =>
    bInt (d0 + qAvg) fun val =>
    if val ≥ 0 then val else 0
  else
    avgMaxLinHi52Aux (d0 + Int.ofNat d2Pos) d1r

def checkLeafNat (Q D : Nat) (dens : List FactorPolyNat52) (nums : List (List FactorPolyNat52))
    (mode k d : Nat) : Option Int :=
  if Q == 0 || D == 0 || d < 2 then none
  else
    let zp := buildZPowers52 k d
    bNat (zp.z1x + TWO_S_INT).toNat fun z1x => bNat (zp.z1y + TWO_S_INT).toNat fun z1y =>
    bNat (zp.z2x + TWO_S_INT).toNat fun z2x => bNat (zp.z2y + TWO_S_INT).toNat fun z2y =>
    bNat (zp.z3x + TWO_S_INT).toNat fun z3x => bNat (zp.z3y + TWO_S_INT).toNat fun z3y =>
    bNat (zp.z4x + TWO_S_INT).toNat fun z4x => bNat (zp.z4y + TWO_S_INT).toNat fun z4y =>
    bNat (U_MULT * z1x) fun z1xU => bNat (U_MULT * z1y) fun z1yU =>
    bNat (U_MULT * z2x) fun z2xU => bNat (U_MULT * z2y) fun z2yU =>
    bNat (2 ^ (d + 1)) fun den2 =>
    bNat ((piHi52.toNat + den2 - 1) / den2) fun rHi =>
    bNat ((rHi * rHi + S_NAT - 1) / S_NAT) fun r2S =>
    if mode == 0 then
      match sumDensO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S dens 0 0,
            sumNumsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S nums 0 0 with
      | some (b0, b1), some (a0, a1) =>
          bNat (Q * D) fun qd =>
          bInt (divCeilInt (a0 - Int.ofNat Q * b0) qd + 2) fun d0 =>
          bInt (divFloorInt (a1 - Int.ofNat Q * b1) qd) fun d1 =>
          bNat ((d1.natAbs * rHi + S_NAT - 1) / S_NAT + (rHi + S_NAT - 1) / S_NAT + 1) fun d1r =>
          some (avgMaxLinHi52Aux d0 d1r)
      | _, _ => none
    else
      bNat (piLo52.toNat / den2) fun rLo =>
      bNat ((rLo * rLo) / S_NAT) fun r2Lo =>
      bNat ((r2S * rHi + S_NAT - 1) / S_NAT) fun r3S =>
      match sumDensO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S dens 0 0 0,
            sumNumsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y z1xU z1yU z2xU z2yU rHi r2S r3S nums 0 0 0 with
      | some (b0, b1, b2), some (a0, a1, a2) =>
          bNat (Q * D) fun qd =>
          bInt (divCeilInt (a0 - Int.ofNat Q * b0) qd + 2) fun d0 =>
          bInt (divFloorInt (a1 - Int.ofNat Q * b1) qd) fun d1 =>
          bInt (divCeilInt (a2 - Int.ofNat Q * b2) qd) fun d2 =>
          some (avgMaxQuadHi52 d0 d1 d2 rHi r2Lo r2S)
      | _, _ => none

def checkPanelListNatAux (Q D : Nat) (dens : List FactorPolyNat52) (nums : List (List FactorPolyNat52))
    (dMax : Nat) : List (Nat × Nat × Nat) → Nat → Int → Option (Nat × Int)
  | [], pos, acc => some (pos, acc)
  | (mode, j, dep) :: rest, pos, acc =>
      if dep > dMax then none
      else
        bNat (2 ^ (dMax - dep)) fun w =>
        if pos != j * w then none
        else
          match checkLeafNat Q D dens nums mode j dep with
          | none => none
          | some u =>
              bNat (pos + w) fun pos' =>
              bInt (acc + Int.ofNat w * u) fun acc' =>
              checkPanelListNatAux Q D dens nums dMax rest pos' acc'

def checkPanelListNat (Q D : Nat) (dens : List FactorPolyNat52) (nums : List (List FactorPolyNat52))
    (ps : List (Nat × Nat × Nat)) (k d dMax : Nat) : Option Int :=
  if d > dMax || k ≥ 2 ^ d then none
  else
    bNat (dMax - d) fun shift =>
    bNat (k * 2 ^ shift) fun startPos =>
    bNat ((k + 1) * 2 ^ shift) fun endPos =>
    match checkPanelListNatAux Q D dens nums dMax ps startPos 0 with
    | none => none
    | some (finPos, acc) =>
        if finPos != endPos then none
        else some (ceilDiv2Pow acc shift)

end ZhangZagierC82aUB
