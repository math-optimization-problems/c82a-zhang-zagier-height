module

public import ZhangZagierLB.CertTable

@[expose] public section

namespace ZhangZagierC82a


def scMidPiFrac (num den : Nat) : Int × Int :=
  let t : FpInterval := ⟨intDivFloor (Int.ofNat num * piLo52) den, intDivCeil (Int.ofNat num * piHi52) den⟩
  let cs := sinCosSmall52 t
  (intDivFloor (cs.1.lo + cs.1.hi) 2, intDivFloor (cs.2.lo + cs.2.hi) 2)

def halfStepSq13 : List (Int × Int) :=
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
    (4503599480184288, 1151405871576),
    (4503599590573944, 575702940492),
    (4503599618171358, 287851470834) ]

theorem halfStepSq13_eq :
    halfStepSq13 =
    [ scMidPiFrac 4096 49152, scMidPiFrac 2048 49152, scMidPiFrac 1024 49152, scMidPiFrac 512 49152, scMidPiFrac 256 49152, scMidPiFrac 128 49152, scMidPiFrac 64 49152, scMidPiFrac 32 49152, scMidPiFrac 16 49152, scMidPiFrac 8 49152, scMidPiFrac 4 49152, scMidPiFrac 2 49152, scMidPiFrac 1 49152 ] := by rfl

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

def halfStepVec : DyadicVec (Int × Int) 13 :=
  powVecFromSquares 13 halfStepSq13 SCALE_INT 0

def expHalfStep (m : Nat) : Int × Int :=
  if m == 49152 then (-SCALE_INT, 0)
  else
    let q := m / 8192
    let r := m % 8192
    let h := DyadicVec.get 13 halfStepVec r
    if q == 0 then h
    else
      let w := sectorRot q
      fpComplexMul w.1 w.2 h.1 h.2

def cosetSq1 : List (Int × Int) :=
  [ (4350143191342986, 1165617355080100), (4465070708241485, 587837710644314), (4493957074865699, 294549508429737), (4501188343728567, 147353649204056), (4502996766109879, 73686688456182), (4503448909533374, 36844577271757), (4503561947753591, 18422442768271), (4503590207456418, 9211240650745), (4503597272391361, 4605622733700), (4503599038625673, 2302811667891), (4503599480184288, 1151405871576), (4503599590573944, 575702940492) ]
theorem cosetSq1_eq : cosetSq1 = [ scMidPiFrac 2048 24576, scMidPiFrac 1024 24576, scMidPiFrac 512 24576, scMidPiFrac 256 24576, scMidPiFrac 128 24576, scMidPiFrac 64 24576, scMidPiFrac 32 24576, scMidPiFrac 16 24576, scMidPiFrac 8 24576, scMidPiFrac 4 24576, scMidPiFrac 2 24576, scMidPiFrac 1 24576 ] := by rfl
def cosetSq2 : List (Int × Int) :=
  [ (3900231685776981, 2251799813685247), (4350143191342986, 1165617355080100), (4465070708241485, 587837710644314), (4493957074865699, 294549508429737), (4501188343728567, 147353649204056), (4502996766109879, 73686688456182), (4503448909533374, 36844577271757), (4503561947753591, 18422442768271), (4503590207456418, 9211240650745), (4503597272391361, 4605622733700), (4503599038625673, 2302811667891), (4503599480184288, 1151405871576) ]
theorem cosetSq2_eq : cosetSq2 = [ scMidPiFrac 4096 24576, scMidPiFrac 2048 24576, scMidPiFrac 1024 24576, scMidPiFrac 512 24576, scMidPiFrac 256 24576, scMidPiFrac 128 24576, scMidPiFrac 64 24576, scMidPiFrac 32 24576, scMidPiFrac 16 24576, scMidPiFrac 8 24576, scMidPiFrac 4 24576, scMidPiFrac 2 24576 ] := by rfl
def cosetSq3 : List (Int × Int) :=
  [ (3184525836262886, 3184525836262886), (4160783518353059, 1723452963400281), (4417064223354456, 878608701535426), (4481913564205715, 441429956664131), (4498174844384959, 220981159816896), (4502243227362950, 110523867631002), (4503260514601325, 55266095250831), (4503514848380233, 27633567819521), (4503578432573056, 13816848934482), (4503594328668019, 6908432595346), (4503598302694682, 3454217313686), (4503599296201530, 1727108783845) ]
theorem cosetSq3_eq : cosetSq3 = [ scMidPiFrac 6144 24576, scMidPiFrac 3072 24576, scMidPiFrac 1536 24576, scMidPiFrac 768 24576, scMidPiFrac 384 24576, scMidPiFrac 192 24576, scMidPiFrac 96 24576, scMidPiFrac 48 24576, scMidPiFrac 24 24576, scMidPiFrac 12 24576, scMidPiFrac 6 24576, scMidPiFrac 3 24576 ] := by rfl
def cosetSq4 : List (Int × Int) :=
  [ (2251799813685248, 3900231685776981), (3900231685776981, 2251799813685247), (4350143191342986, 1165617355080100), (4465070708241485, 587837710644314), (4493957074865699, 294549508429737), (4501188343728567, 147353649204056), (4502996766109879, 73686688456182), (4503448909533374, 36844577271757), (4503561947753591, 18422442768271), (4503590207456418, 9211240650745), (4503597272391361, 4605622733700), (4503599038625673, 2302811667891) ]
theorem cosetSq4_eq : cosetSq4 = [ scMidPiFrac 8192 24576, scMidPiFrac 4096 24576, scMidPiFrac 2048 24576, scMidPiFrac 1024 24576, scMidPiFrac 512 24576, scMidPiFrac 256 24576, scMidPiFrac 128 24576, scMidPiFrac 64 24576, scMidPiFrac 32 24576, scMidPiFrac 16 24576, scMidPiFrac 8 24576, scMidPiFrac 4 24576 ] := by rfl
def cosetSq5 : List (Int × Int) :=
  [ (1165617355080100, 4350143191342986), (3572945807708745, 2741617744841205), (4264594178340053, 1447634656161490), (4443446542725046, 733615993280210), (4488536164369677, 368038999016704), (4499832185812374, 184173568078317), (4502657668472368, 92106048653973), (4503364131488854, 46055432592730), (4503540753015261, 23028017335486), (4503584908757636, 11514046297818), (4503595947715778, 5757027852674), (4503598707456722, 2878514514308) ]
theorem cosetSq5_eq : cosetSq5 = [ scMidPiFrac 10240 24576, scMidPiFrac 5120 24576, scMidPiFrac 2560 24576, scMidPiFrac 1280 24576, scMidPiFrac 640 24576, scMidPiFrac 320 24576, scMidPiFrac 160 24576, scMidPiFrac 80 24576, scMidPiFrac 40 24576, scMidPiFrac 20 24576, scMidPiFrac 10 24576, scMidPiFrac 5 24576 ] := by rfl

def cosetModVec (r : Nat) : DyadicVec (Int × Int) 12 :=
  match r with
  | 1 => powVecFromSquares 12 cosetSq1 SCALE_INT 0
  | 2 => powVecFromSquares 12 cosetSq2 SCALE_INT 0
  | 3 => powVecFromSquares 12 cosetSq3 SCALE_INT 0
  | 4 => powVecFromSquares 12 cosetSq4 SCALE_INT 0
  | 5 => powVecFromSquares 12 cosetSq5 SCALE_INT 0
  | _ => powVecFromSquares 12 [] SCALE_INT 0

def zetaSq12 : List (Int × Int) :=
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
    (4503594328668019, 6908432595346),
    (4503598302694682, 3454217313686) ]

theorem zetaSq12_eq :
    zetaSq12 =
    [ (0, SCALE_INT), scMidPiFrac 1024 4096, scMidPiFrac 512 4096, scMidPiFrac 256 4096, scMidPiFrac 128 4096, scMidPiFrac 64 4096, scMidPiFrac 32 4096, scMidPiFrac 16 4096, scMidPiFrac 8 4096, scMidPiFrac 4 4096, scMidPiFrac 2 4096, scMidPiFrac 1 4096 ] := by rfl

def fftTw0 : DyadicVec (Int × Int) 12 := powVecFromSquares 12 (zetaSq12.take 12) SCALE_INT 0
def fftTw1 : DyadicVec (Int × Int) 11 := powVecFromSquares 11 (zetaSq12.take 11) SCALE_INT 0

def fftTws11 : DyadicTower (Int × Int) 11 :=
  ( powVecFromSquares 10 (zetaSq12.take 10) SCALE_INT 0,
    powVecFromSquares 9 (zetaSq12.take 9) SCALE_INT 0,
    powVecFromSquares 8 (zetaSq12.take 8) SCALE_INT 0,
    powVecFromSquares 7 (zetaSq12.take 7) SCALE_INT 0,
    powVecFromSquares 6 (zetaSq12.take 6) SCALE_INT 0,
    powVecFromSquares 5 (zetaSq12.take 5) SCALE_INT 0,
    powVecFromSquares 4 (zetaSq12.take 4) SCALE_INT 0,
    powVecFromSquares 3 (zetaSq12.take 3) SCALE_INT 0,
    powVecFromSquares 2 (zetaSq12.take 2) SCALE_INT 0,
    powVecFromSquares 1 (zetaSq12.take 1) SCALE_INT 0,
    (SCALE_INT, 0),
    () )

def fftTws13 : DyadicTower (Int × Int) 13 := (fftTw0, (fftTw1, fftTws11))

def zeroPairVec : (d : Nat) → DyadicVec (Int × Int) d
  | 0 => (0, 0)
  | d + 1 => let z := zeroPairVec d; (z, z)

def shiftRight1Vec (cVec : DyadicVec Int 12) : (d : Nat) → Nat → DyadicVec Int d
  | 0, k =>
      if k == 0 then (0 : Int)
      else evalStrictInt (DyadicVec.get 12 cVec (k - 1)) fun v => v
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

def buildCosetLeft (r : Nat) (cVec : DyadicVec Int 12) : DyadicVec (Int × Int) 12 :=
  let sh := shiftRight1Vec cVec 12 0
  if r == 0 then embedRealVec 12 sh
  else scaleByModVec 12 sh (cosetModVec r)

def buildCosetInput (r : Nat) (cVec : DyadicVec Int 12) : DyadicVec (Int × Int) 13 :=
  (buildCosetLeft r cVec, zeroPairVec 12)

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

def quarterInput (q : Nat) (r : Nat) (cVec : DyadicVec Int 12) : DyadicVec (Int × Int) 11 :=
  let (l11, r11) := buildCosetLeft r cVec
  let (tw0L, tw0R) := fftTw0
  match q with
  | 0 => addPairVec 11 l11 r11
  | 1 => subMulPairVec 11 l11 r11 fftTw1
  | 2 => addPairVec 11 (mulPairVec 11 l11 tw0L) (mulPairVec 11 r11 tw0R)
  | _ => subMulPairVec 11 (mulPairVec 11 l11 tw0L) (mulPairVec 11 r11 tw0R) fftTw1

end ZhangZagierC82a
