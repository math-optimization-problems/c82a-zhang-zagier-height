module

public import ZhangZagierLB.CertTable

@[expose] public section

namespace ZhangZagierC82a


def scMidPiFrac (num den : Nat) : Int × Int :=
  let t : FpInterval := ⟨intDivFloor (Int.ofNat num * piLo52) den, intDivCeil (Int.ofNat num * piHi52) den⟩
  let cs := sinCosSmall52 t
  (intDivFloor (cs.1.lo + cs.1.hi) 2, intDivFloor (cs.2.lo + cs.2.hi) 2)

def halfStepSq11 : List (Int × Int) :=
  [
    (4350143191342986, 1165617355080100),
    (4465070708241485, 587837710644314),
    (4493957074865699, 294549508429737),
    (4501188343728567, 147353649204056),
    (4502996766109879, 73686688456182),
    (4503448909533374, 36844577271757),
    (4503561947753591, 18422442768271),
    (4503590207456418, 9211240650745),
    (4503597272391361, 4605622733700),
    (4503599038625673, 2302811667891),
    (4503599480184288, 1151405871576) ]

theorem halfStepSq11_eq :
    halfStepSq11 =
    [ scMidPiFrac 1024 12288, scMidPiFrac 512 12288, scMidPiFrac 256 12288, scMidPiFrac 128 12288,
      scMidPiFrac 64 12288, scMidPiFrac 32 12288, scMidPiFrac 16 12288, scMidPiFrac 8 12288,
      scMidPiFrac 4 12288, scMidPiFrac 2 12288, scMidPiFrac 1 12288 ] := by rfl

def sectorP6 : Int × Int := (3900231685776981, 2251799813685247)
def sectorP3 : Int × Int := (2251799813685248, 3900231685776981)

theorem sectorP6_eq : sectorP6 = scMidPiFrac 1 6 := by rfl
theorem sectorP3_eq : sectorP3 = scMidPiFrac 1 3 := by rfl

def sectorRot (q : Nat) : Int × Int :=
  match q with
  | 0 => (SCALE_INT, 0)
  | 1 => sectorP6
  | 2 => sectorP3
  | 3 => (0, SCALE_INT)
  | 4 => (-sectorP3.1, sectorP3.2)
  | _ => (-sectorP6.1, sectorP6.2)

def halfStepVec : DyadicVec (Int × Int) 11 :=
  powVecFromSquares 11 halfStepSq11 SCALE_INT 0

def expHalfStep (m : Nat) : Int × Int :=
  if m == 12288 then (-SCALE_INT, 0)
  else
    let q := m / 2048
    let r := m % 2048
    let h := DyadicVec.get 11 halfStepVec r
    if q == 0 then h
    else
      let w := sectorRot q
      fpComplexMul w.1 w.2 h.1 h.2

def cosetSq1 : List (Int × Int) := sectorP6 :: halfStepSq11.take 10
def cosetSq2 : List (Int × Int) := sectorP3 :: sectorP6 :: halfStepSq11.take 9

def cosetModVec (r : Nat) : DyadicVec (Int × Int) 11 :=
  match r with
  | 1 => powVecFromSquares 11 cosetSq1 SCALE_INT 0
  | 2 => powVecFromSquares 11 cosetSq2 SCALE_INT 0
  | _ => powVecFromSquares 11 [] SCALE_INT 0

def zetaSq11 : List (Int × Int) :=
  [
    (0, 4503599627370496),
    (3184525836262886, 3184525836262886),
    (4160783518353059, 1723452963400281),
    (4417064223354456, 878608701535426),
    (4481913564205715, 441429956664131),
    (4498174844384959, 220981159816896),
    (4502243227362950, 110523867631002),
    (4503260514601325, 55266095250831),
    (4503514848380233, 27633567819521),
    (4503578432573056, 13816848934482),
    (4503594328668019, 6908432595346) ]

theorem zetaSq11_eq :
    zetaSq11 =
    [ (0, SCALE_INT), scMidPiFrac 512 2048, scMidPiFrac 256 2048, scMidPiFrac 128 2048,
      scMidPiFrac 64 2048, scMidPiFrac 32 2048, scMidPiFrac 16 2048, scMidPiFrac 8 2048,
      scMidPiFrac 4 2048, scMidPiFrac 2 2048, scMidPiFrac 1 2048 ] := by rfl

def fftTw0 : DyadicVec (Int × Int) 11 := powVecFromSquares 11 (zetaSq11.take 11) SCALE_INT 0
def fftTw1 : DyadicVec (Int × Int) 10 := powVecFromSquares 10 (zetaSq11.take 10) SCALE_INT 0

def fftTws10 : DyadicTower (Int × Int) 10 :=
  ( powVecFromSquares 9 (zetaSq11.take 9) SCALE_INT 0,
    powVecFromSquares 8 (zetaSq11.take 8) SCALE_INT 0,
    powVecFromSquares 7 (zetaSq11.take 7) SCALE_INT 0,
    powVecFromSquares 6 (zetaSq11.take 6) SCALE_INT 0,
    powVecFromSquares 5 (zetaSq11.take 5) SCALE_INT 0,
    powVecFromSquares 4 (zetaSq11.take 4) SCALE_INT 0,
    powVecFromSquares 3 (zetaSq11.take 3) SCALE_INT 0,
    powVecFromSquares 2 (zetaSq11.take 2) SCALE_INT 0,
    powVecFromSquares 1 (zetaSq11.take 1) SCALE_INT 0,
    (SCALE_INT, 0),
    () )

def fftTws12 : DyadicTower (Int × Int) 12 := (fftTw0, (fftTw1, fftTws10))

def zeroPairVec : (d : Nat) → DyadicVec (Int × Int) d
  | 0 => (0, 0)
  | d + 1 => let z := zeroPairVec d; (z, z)

def shiftRight1Vec (cVec : DyadicVec Int 11) : (d : Nat) → Nat → DyadicVec Int d
  | 0, k =>
      if k == 0 then (0 : Int)
      else evalStrictInt (DyadicVec.get 11 cVec (k - 1)) fun v => v
  | d + 1, base =>
      (shiftRight1Vec cVec d base, shiftRight1Vec cVec d (base + (1 <<< d)))

def embedRealVec : (d : Nat) → DyadicVec Int d → DyadicVec (Int × Int) d
  | 0, v => evalStrictInt v fun x => (x, 0)
  | d + 1, (l, r) => (embedRealVec d l, embedRealVec d r)

def scaleByModVec : (d : Nat) → DyadicVec Int d → DyadicVec (Int × Int) d → DyadicVec (Int × Int) d
  | 0, (c : Int), (mx, my) =>
      if c == (0 : Int) then (0, 0)
      else evalStrictInt (fpMulLo c mx) fun x => evalStrictInt (fpMulLo c my) fun y => (x, y)
  | d + 1, (lc, rc), (lm, rm) => (scaleByModVec d lc lm, scaleByModVec d rc rm)

def buildCosetLeft (r : Nat) (cVec : DyadicVec Int 11) : DyadicVec (Int × Int) 11 :=
  let sh := shiftRight1Vec cVec 11 0
  if r == 0 then embedRealVec 11 sh
  else scaleByModVec 11 sh (cosetModVec r)

def buildCosetInput (r : Nat) (cVec : DyadicVec Int 11) : DyadicVec (Int × Int) 12 :=
  (buildCosetLeft r cVec, zeroPairVec 11)

def addPairVec : (d : Nat) → DyadicVec (Int × Int) d → DyadicVec (Int × Int) d → DyadicVec (Int × Int) d
  | 0, (ax, ay), (bx, by_) =>
      evalStrictInt (ax + bx) fun x => evalStrictInt (ay + by_) fun y => (x, y)
  | d + 1, (l1, r1), (l2, r2) => (addPairVec d l1 l2, addPairVec d r1 r2)

def mulPairVec : (d : Nat) → DyadicVec (Int × Int) d → DyadicVec (Int × Int) d → DyadicVec (Int × Int) d
  | 0, (ax, ay), (wx, wy) =>
      evalStrictPair (fpComplexMul ax ay wx wy) fun x y => (x, y)
  | d + 1, (l1, r1), (l2, r2) => (mulPairVec d l1 l2, mulPairVec d r1 r2)

def subMulPairVec : (d : Nat) →
    DyadicVec (Int × Int) d → DyadicVec (Int × Int) d → DyadicVec (Int × Int) d → DyadicVec (Int × Int) d
  | 0, (ax, ay), (bx, by_), (wx, wy) =>
      evalStrictPair (fpComplexMul (ax - bx) (ay - by_) wx wy) fun x y => (x, y)
  | d + 1, (l1, r1), (l2, r2), (lw, rw) => (subMulPairVec d l1 l2 lw, subMulPairVec d r1 r2 rw)

def quarterInput (q : Nat) (r : Nat) (cVec : DyadicVec Int 11) : DyadicVec (Int × Int) 10 :=
  let (l10, r10) := buildCosetLeft r cVec
  let (tw0L, tw0R) := fftTw0
  match q with
  | 0 => addPairVec 10 l10 r10
  | 1 => subMulPairVec 10 l10 r10 fftTw1
  | 2 => addPairVec 10 (mulPairVec 10 l10 tw0L) (mulPairVec 10 r10 tw0R)
  | _ => subMulPairVec 10 (mulPairVec 10 l10 tw0L) (mulPairVec 10 r10 tw0R) fftTw1

end ZhangZagierC82a
