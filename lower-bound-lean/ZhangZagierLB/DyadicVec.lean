module

public import ZhangZagierLB.FixedPoint

@[expose] public section

namespace ZhangZagierC82a


def DyadicVec (α : Type) : Nat → Type
  | 0 => α
  | d + 1 => DyadicVec α d × DyadicVec α d

def DyadicTower (α : Type) : Nat → Type
  | 0 => Unit
  | d + 1 => DyadicVec α d × DyadicTower α d

@[inline] def mkPair {α : Type} {d : Nat} (l r : DyadicVec α d) : DyadicVec α (d + 1) := (l, r)

@[inline] def mkBlock4 {α : Type} (x0 x1 x2 x3 : α) : DyadicVec α 2 := ((x0, x1), (x2, x3))

@[inline] def mkBlock16 {α : Type} (q0 q1 q2 q3 : DyadicVec α 2) : DyadicVec α 4 :=
  ((q0, q1), (q2, q3))

@[inline] def mkBlock64 {α : Type} (q0 q1 q2 q3 : DyadicVec α 4) : DyadicVec α 6 :=
  ((q0, q1), (q2, q3))

@[inline] def mkBlock256 {α : Type} (q0 q1 q2 q3 : DyadicVec α 6) : DyadicVec α 8 :=
  ((q0, q1), (q2, q3))

def DyadicVec.get {α : Type} : (d : Nat) → DyadicVec α d → Nat → α
  | 0, v, _ => v
  | d + 1, p, idx =>
      if (idx >>> d) &&& 1 == 0 then DyadicVec.get d p.1 idx else DyadicVec.get d p.2 idx

def DyadicVec.getRev {α : Type} : (d : Nat) → DyadicVec α d → Nat → α
  | 0, v, _ => v
  | d + 1, p, idx =>
      if idx &&& 1 == 0 then DyadicVec.getRev d p.1 (idx >>> 1) else DyadicVec.getRev d p.2 (idx >>> 1)

def DyadicVec.mapIdx {α β : Type} (f : Nat → α → β) : (d : Nat) → Nat → DyadicVec α d → DyadicVec β d
  | 0, base, v => f base v
  | d + 1, base, p =>
      (DyadicVec.mapIdx f d base p.1, DyadicVec.mapIdx f d (base + (1 <<< d)) p.2)

def DyadicVec.sumIdxInt {α : Type} (f : Nat → α → Int) : (d : Nat) → Nat → DyadicVec α d → Int
  | 0, base, v => f base v
  | d + 1, base, p =>
      evalStrictInt (DyadicVec.sumIdxInt f d base p.1) fun sl =>
      evalStrictInt (DyadicVec.sumIdxInt f d (base + (1 <<< d)) p.2) fun sr =>
        sl + sr

def prefixFrom12 {α : Type} (k : Nat) (v : DyadicVec α 12) : (d : Nat) × DyadicVec α d :=
  match k with
  | 4 => ⟨4, v.1.1.1.1.1.1.1.1⟩
  | 5 => ⟨5, v.1.1.1.1.1.1.1⟩
  | 6 => ⟨6, v.1.1.1.1.1.1⟩
  | 7 => ⟨7, v.1.1.1.1.1⟩
  | 8 => ⟨8, v.1.1.1.1⟩
  | 9 => ⟨9, v.1.1.1⟩
  | 10 => ⟨10, v.1.1⟩
  | 11 => ⟨11, v.1⟩
  | _ => ⟨12, v⟩

def radix2Butterfly : (d : Nat) →
    DyadicVec (Int × Int) d → DyadicVec (Int × Int) d → DyadicVec (Int × Int) d →
    DyadicVec (Int × Int) d × DyadicVec (Int × Int) d
  | 0, (ax, ay), (bx, by_), (wx, wy) =>
      evalStrictInt (ax + bx) fun ex =>
      evalStrictInt (ay + by_) fun ey =>
      evalStrictPair (fpComplexMul (ax - bx) (ay - by_) wx wy) fun ox oy =>
        ((ex, ey), (ox, oy))
  | d + 1, l, r, tw =>
      let (el, ol) := radix2Butterfly d l.1 r.1 tw.1
      let (er, or_) := radix2Butterfly d l.2 r.2 tw.2
      ((el, er), (ol, or_))

def radix2FftDIF : (d : Nat) → DyadicTower (Int × Int) d → DyadicVec (Int × Int) d → DyadicVec (Int × Int) d
  | 0, (), v => v
  | d + 1, (tw, tws), v =>
      let (ev, od) := radix2Butterfly d v.1 v.2 tw
      (radix2FftDIF d tws ev, radix2FftDIF d tws od)

def powVecFromSquares : (d : Nat) → List (Int × Int) → Int → Int → DyadicVec (Int × Int) d
  | 0, _, cx, cy => (cx, cy)
  | d + 1, (px, py) :: rest, cx, cy =>
      evalStrictPair (fpComplexMul cx cy px py) fun nx ny =>
        (powVecFromSquares d rest cx cy, powVecFromSquares d rest nx ny)
  | d + 1, [], cx, cy =>
      (powVecFromSquares d [] cx cy, powVecFromSquares d [] cx cy)

def vecMatchHalfRe : (d : Nat) → DyadicVec (Int × Int) (d + 1) → DyadicVec Int d → Bool
  | 0, (p, _), v => p.1 == v
  | d + 1, (a, b), (va, vb) =>
      vecMatchHalfRe d a va && vecMatchHalfRe d b vb

def vecMatchHalfIm : (d : Nat) → DyadicVec (Int × Int) (d + 1) → DyadicVec Int d → Bool
  | 0, (p, _), v => p.2 == v
  | d + 1, (a, b), (va, vb) =>
      vecMatchHalfIm d a va && vecMatchHalfIm d b vb

end ZhangZagierC82a
