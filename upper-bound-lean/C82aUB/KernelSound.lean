module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import C82aUB.KernelCore
import C82aUB.Doche


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex

noncomputable def S_REAL : ℝ := (S_NAT : ℝ)

theorem S_REAL_eq : S_REAL = (4503599627370496 : ℝ) := by
  unfold S_REAL S_NAT; norm_num

theorem S_REAL_eq_pow : S_REAL = (2 : ℝ) ^ S_BITS := by
  unfold S_REAL S_NAT S_BITS; norm_num

theorem S_REAL_pos : (0 : ℝ) < S_REAL := by
  rw [S_REAL_eq]; norm_num

theorem S_INT_cast : (S_INT : ℝ) = S_REAL := by
  unfold S_INT S_REAL S_NAT; norm_num


theorem pow2NatFuel_eq : ∀ (fuel s : Nat), s < fuel → pow2NatFuel fuel s = 2 ^ s
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | fuel + 1, s, h => by
    unfold pow2NatFuel
    split_ifs with hle
    · rfl
    · rw [pow2NatFuel_eq fuel (s - 128) (by omega), ← pow_add, Nat.add_sub_of_le (by omega)]

theorem pow2Nat_eq (s : Nat) : pow2Nat s = 2 ^ s := by
  unfold pow2Nat
  split_ifs with h1 h2 h3
  · rfl
  · rw [← pow_add, Nat.add_sub_of_le (by omega)]
  · rw [← pow_add, ← pow_add]
    have hsum : 128 + 128 + (s - 256) = s := by omega
    rw [hsum]
  · exact pow2NatFuel_eq (s + 1) s (Nat.lt_succ_self s)

theorem floorDiv2Pow_spec (x : Int) (s : Nat) :
    floorDiv2Pow x s * (2 ^ s : Int) ≤ x ∧ x < (floorDiv2Pow x s + 1) * (2 ^ s : Int) := by
  cases x with
  | ofNat n =>
    simp only [floorDiv2Pow, pow2Nat_eq]
    have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide : 0 < 2)
    have h1 : (n / 2 ^ s) * 2 ^ s ≤ n := Nat.div_mul_le_self n (2 ^ s)
    have h2 : n < (n / 2 ^ s + 1) * 2 ^ s := by
      have := Nat.lt_div_mul_add (a := n) hpos
      linarith
    exact ⟨show ((n / 2 ^ s : Nat) : Int) * (2 ^ s : Int) ≤ (n : Int) by exact_mod_cast h1,
      show (n : Int) < (((n / 2 ^ s : Nat) : Int) + 1) * (2 ^ s : Int) by exact_mod_cast h2⟩
  | negSucc n =>
    simp only [floorDiv2Pow, pow2Nat_eq]
    have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide : 0 < 2)
    have h1 : (n / 2 ^ s) * 2 ^ s ≤ n := Nat.div_mul_le_self n (2 ^ s)
    have h2 : n < (n / 2 ^ s + 1) * 2 ^ s := by
      have := Nat.lt_div_mul_add (a := n) hpos
      linarith
    have h1Z : ((n / 2 ^ s : Nat) : Int) * (2 ^ s : Int) ≤ (n : Int) := by exact_mod_cast h1
    have h2Z : (n : Int) < (((n / 2 ^ s : Nat) : Int) + 1) * (2 ^ s : Int) := by exact_mod_cast h2
    have hns : ∀ k : Nat, Int.negSucc k = -((k : Int) + 1) := fun _ => rfl
    rw [hns, hns]
    constructor <;> linarith

theorem floorDiv2Pow_le_real (x : Int) (s : Nat) :
    (floorDiv2Pow x s : ℝ) ≤ (x : ℝ) / (2 : ℝ) ^ s := by
  have hR : (floorDiv2Pow x s : ℝ) * (2 : ℝ) ^ s ≤ (x : ℝ) := by
    exact_mod_cast (floorDiv2Pow_spec x s).1
  rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)]
  exact hR

theorem real_lt_floorDiv2Pow_add_one (x : Int) (s : Nat) :
    (x : ℝ) / (2 : ℝ) ^ s < (floorDiv2Pow x s : ℝ) + 1 := by
  have hR : (x : ℝ) < ((floorDiv2Pow x s : ℝ) + 1) * (2 : ℝ) ^ s := by
    exact_mod_cast (floorDiv2Pow_spec x s).2
  rw [div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)]
  exact hR

theorem ceilDiv2Pow_spec (x : Int) (s : Nat) :
    x ≤ ceilDiv2Pow x s * (2 ^ s : Int) ∧ (ceilDiv2Pow x s - 1) * (2 ^ s : Int) < x := by
  unfold ceilDiv2Pow
  have h := floorDiv2Pow_spec (-x) s
  constructor <;> linarith

theorem real_le_ceilDiv2Pow (x : Int) (s : Nat) :
    (x : ℝ) / (2 : ℝ) ^ s ≤ (ceilDiv2Pow x s : ℝ) := by
  have hR : (x : ℝ) ≤ (ceilDiv2Pow x s : ℝ) * (2 : ℝ) ^ s := by
    exact_mod_cast (ceilDiv2Pow_spec x s).1
  rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)]
  exact hR

theorem divFloorInt_spec (a : Int) {b : Nat} (hb : 0 < b) :
    divFloorInt a b * (b : Int) ≤ a ∧ a < (divFloorInt a b + 1) * (b : Int) := by
  cases a with
  | ofNat n =>
    simp only [divFloorInt]
    have h1 : (n / b) * b ≤ n := Nat.div_mul_le_self n b
    have h2 : n < (n / b + 1) * b := by
      have := Nat.lt_div_mul_add (a := n) hb
      linarith
    exact ⟨show ((n / b : Nat) : Int) * (b : Int) ≤ (n : Int) by exact_mod_cast h1,
      show (n : Int) < (((n / b : Nat) : Int) + 1) * (b : Int) by exact_mod_cast h2⟩
  | negSucc n =>
    simp only [divFloorInt]
    have h1 : (n / b) * b ≤ n := Nat.div_mul_le_self n b
    have h2 : n < (n / b + 1) * b := by
      have := Nat.lt_div_mul_add (a := n) hb
      linarith
    have h1Z : ((n / b : Nat) : Int) * (b : Int) ≤ (n : Int) := by exact_mod_cast h1
    have h2Z : (n : Int) < (((n / b : Nat) : Int) + 1) * (b : Int) := by exact_mod_cast h2
    have hns : ∀ k : Nat, Int.negSucc k = -((k : Int) + 1) := fun _ => rfl
    rw [hns, hns]
    constructor <;> linarith

theorem divFloorInt_le_real (a : Int) {b : Nat} (hb : 0 < b) :
    (divFloorInt a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hR : (divFloorInt a b : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast (divFloorInt_spec a hb).1
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact hR

theorem real_le_divCeilInt (a : Int) {b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (divCeilInt a b : ℝ) := by
  unfold divCeilInt
  have hR : (divFloorInt (-a) b : ℝ) * (b : ℝ) ≤ ((-a : Int) : ℝ) := by
    exact_mod_cast (divFloorInt_spec (-a) hb).1
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  push_cast at hR ⊢
  linarith

noncomputable def toC (p : Int × Int) : ℂ :=
  (((p.1 : ℝ) / S_REAL : ℝ) : ℂ) + (((p.2 : ℝ) / S_REAL : ℝ) : ℂ) * Complex.I

theorem toC_re (p : Int × Int) : (toC p).re = (p.1 : ℝ) / S_REAL := by
  simp [toC]

theorem toC_im (p : Int × Int) : (toC p).im = (p.2 : ℝ) / S_REAL := by
  simp [toC]

theorem toC_add (p q : Int × Int) : toC (p.1 + q.1, p.2 + q.2) = toC p + toC q := by
  apply Complex.ext <;> simp [toC, add_div]

theorem toC_sub (p q : Int × Int) : toC (p.1 - q.1, p.2 - q.2) = toC p - toC q := by
  apply Complex.ext <;> simp [toC, sub_div]

theorem norm_toC_cMulS_sub (ax ay bx by_ : Int) :
    ‖toC (cMulS ax ay bx by_) - toC (ax, ay) * toC (bx, by_)‖ ≤ 2 / S_REAL := by
  have hS := S_REAL_pos
  have hre : |(toC (cMulS ax ay bx by_) - toC (ax, ay) * toC (bx, by_)).re| ≤ 1 / S_REAL := by
    simp only [Complex.sub_re, Complex.mul_re, toC_re, toC_im, cMulS]
    have hle := floorDiv2Pow_le_real (ax * bx - ay * by_) S_BITS
    have hlt := real_lt_floorDiv2Pow_add_one (ax * bx - ay * by_) S_BITS
    rw [← S_REAL_eq_pow] at hle hlt
    push_cast at hle hlt
    have heq : (ax : ℝ) / S_REAL * ((bx : ℝ) / S_REAL) - (ay : ℝ) / S_REAL * ((by_ : ℝ) / S_REAL) =
        (((ax : ℝ) * (bx : ℝ) - (ay : ℝ) * (by_ : ℝ)) / S_REAL) / S_REAL := by
      field_simp [hS.ne']
    rw [heq, abs_le]
    constructor
    · have : (((ax : ℝ) * (bx : ℝ) - (ay : ℝ) * (by_ : ℝ)) / S_REAL - 1) / S_REAL <
          (floorDiv2Pow (ax * bx - ay * by_) S_BITS : ℝ) / S_REAL := by
        rw [div_lt_div_iff_of_pos_right hS]; linarith
      rw [sub_div] at this; linarith
    · have hle' : (floorDiv2Pow (ax * bx - ay * by_) S_BITS : ℝ) / S_REAL ≤
          (((ax : ℝ) * (bx : ℝ) - (ay : ℝ) * (by_ : ℝ)) / S_REAL) / S_REAL :=
        (div_le_div_iff_of_pos_right hS).mpr hle
      have h1S : 0 < 1 / S_REAL := by positivity
      linarith
  have him : |(toC (cMulS ax ay bx by_) - toC (ax, ay) * toC (bx, by_)).im| ≤ 1 / S_REAL := by
    simp only [Complex.sub_im, Complex.mul_im, toC_re, toC_im, cMulS]
    have hle := floorDiv2Pow_le_real (ax * by_ + ay * bx) S_BITS
    have hlt := real_lt_floorDiv2Pow_add_one (ax * by_ + ay * bx) S_BITS
    rw [← S_REAL_eq_pow] at hle hlt
    push_cast at hle hlt
    have heq : (ax : ℝ) / S_REAL * ((by_ : ℝ) / S_REAL) + (ay : ℝ) / S_REAL * ((bx : ℝ) / S_REAL) =
        (((ax : ℝ) * (by_ : ℝ) + (ay : ℝ) * (bx : ℝ)) / S_REAL) / S_REAL := by
      field_simp [hS.ne']
    rw [heq, abs_le]
    constructor
    · have : (((ax : ℝ) * (by_ : ℝ) + (ay : ℝ) * (bx : ℝ)) / S_REAL - 1) / S_REAL <
          (floorDiv2Pow (ax * by_ + ay * bx) S_BITS : ℝ) / S_REAL := by
        rw [div_lt_div_iff_of_pos_right hS]; linarith
      rw [sub_div] at this; linarith
    · have hle' : (floorDiv2Pow (ax * by_ + ay * bx) S_BITS : ℝ) / S_REAL ≤
          (((ax : ℝ) * (by_ : ℝ) + (ay : ℝ) * (bx : ℝ)) / S_REAL) / S_REAL :=
        (div_le_div_iff_of_pos_right hS).mpr hle
      have h1S : 0 < 1 / S_REAL := by positivity
      linarith
  calc
    ‖toC (cMulS ax ay bx by_) - toC (ax, ay) * toC (bx, by_)‖
      ≤ |(toC (cMulS ax ay bx by_) - toC (ax, ay) * toC (bx, by_)).re| +
        |(toC (cMulS ax ay bx by_) - toC (ax, ay) * toC (bx, by_)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / S_REAL + 1 / S_REAL := add_le_add hre him
    _ = 2 / S_REAL := by ring


theorem sqrtStep_sq_ge (n g : Nat) (hg : 0 < g) : n ≤ sqrtStep n g * sqrtStep n g := by
  unfold sqrtStep
  have hg_ne : (g == 0) = false := by cases g with | zero => omega | succ _ => rfl
  rw [hg_ne]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  set q := (n + g - 1) / g
  have hq : n ≤ g * q := by
    have h1 : n + g - 1 < q * g + g := Nat.lt_div_mul_add (a := n + g - 1) hg
    have h2 : n ≤ q * g := by omega
    rwa [mul_comm] at h2
  set s := (g + q + 1) / 2
  have hs : g + q ≤ 2 * s := by omega
  have hsq : 4 * (g * q) ≤ (g + q) * (g + q) := by
    have hZ : 4 * ((g : Int) * (q : Int)) ≤ ((g : Int) + (q : Int)) * ((g : Int) + (q : Int)) := by
      nlinarith [sq_nonneg ((g : Int) - (q : Int))]
    exact_mod_cast hZ
  have h4 : 4 * n ≤ 4 * (s * s) := by
    calc
      4 * n ≤ 4 * (g * q) := Nat.mul_le_mul_left 4 hq
      _ ≤ (g + q) * (g + q) := hsq
      _ ≤ (2 * s) * (2 * s) := Nat.mul_le_mul hs hs
      _ = 4 * (s * s) := by ring
  omega

theorem sqrtStep_pos {n g : Nat} (hg : 0 < g) : 0 < sqrtStep n g := by
  unfold sqrtStep
  have hg_ne : (g == 0) = false := by cases g with | zero => omega | succ _ => rfl
  rw [hg_ne]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have h0 : 0 ≤ (n + g - 1) / g := Nat.zero_le _
  exact Nat.div_pos (by omega) (by decide)

private theorem natAbs_cast_real (x : Int) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.cast_negSucc]
    rw [abs_of_neg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])]
    push_cast; ring

theorem hypotCeil_sq_ge (x y : Int) :
    x.natAbs * x.natAbs + y.natAbs * y.natAbs ≤ hypotCeil x y * hypotCeil x y := by
  unfold hypotCeil
  dsimp only
  split_ifs with h0
  · simp only [Bool.and_eq_true, beq_iff_eq] at h0
    simp [h0.1, h0.2]
  all_goals exact sqrtStep_sq_ge _ _ (sqrtStep_pos (sqrtStep_pos (sqrtStep_pos (Nat.succ_pos _))))

theorem hypotFloor_sq_le (x y : Int) :
    hypotFloor x y * hypotFloor x y ≤ x.natAbs * x.natAbs + y.natAbs * y.natAbs := by
  unfold hypotFloor
  dsimp only
  split_ifs with h0 h1 h2
  · simp
  · exact h1
  · exact h2
  · simp

theorem norm_toC_le_hypotCeil (x y : Int) :
    ‖toC (x, y)‖ ≤ (hypotCeil x y : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have hsqR : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ (hypotCeil x y : ℝ) ^ 2 := by
    have h1 : ((x.natAbs * x.natAbs + y.natAbs * y.natAbs : Nat) : ℝ) ≤
        ((hypotCeil x y * hypotCeil x y : Nat) : ℝ) := by exact_mod_cast hypotCeil_sq_ge x y
    push_cast at h1
    have hx : ((x.natAbs : ℝ)) ^ 2 = (x : ℝ) ^ 2 := by rw [natAbs_cast_real, sq_abs]
    have hy : ((y.natAbs : ℝ)) ^ 2 = (y : ℝ) ^ 2 := by rw [natAbs_cast_real, sq_abs]
    nlinarith
  have hnorm_sq : ‖toC (x, y)‖ ^ 2 ≤ ((hypotCeil x y : ℝ) / S_REAL) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toC_re, toC_im]
    have hlhs : (x : ℝ) / S_REAL * ((x : ℝ) / S_REAL) + (y : ℝ) / S_REAL * ((y : ℝ) / S_REAL) =
        ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / S_REAL ^ 2 := by ring
    rw [hlhs, div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hS)]
    exact hsqR
  nlinarith [norm_nonneg (toC (x, y)), show (0 : ℝ) ≤ (hypotCeil x y : ℝ) / S_REAL by positivity]

theorem hypotFloor_le_norm_toC (x y : Int) :
    (hypotFloor x y : ℝ) / S_REAL ≤ ‖toC (x, y)‖ := by
  have hS := S_REAL_pos
  have hsqR : (hypotFloor x y : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    have h1 : ((hypotFloor x y * hypotFloor x y : Nat) : ℝ) ≤
        ((x.natAbs * x.natAbs + y.natAbs * y.natAbs : Nat) : ℝ) := by exact_mod_cast hypotFloor_sq_le x y
    push_cast at h1
    have hx : ((x.natAbs : ℝ)) ^ 2 = (x : ℝ) ^ 2 := by rw [natAbs_cast_real, sq_abs]
    have hy : ((y.natAbs : ℝ)) ^ 2 = (y : ℝ) ^ 2 := by rw [natAbs_cast_real, sq_abs]
    nlinarith
  have hnorm_sq : ((hypotFloor x y : ℝ) / S_REAL) ^ 2 ≤ ‖toC (x, y)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toC_re, toC_im]
    have hlhs : (x : ℝ) / S_REAL * ((x : ℝ) / S_REAL) + (y : ℝ) / S_REAL * ((y : ℝ) / S_REAL) =
        ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / S_REAL ^ 2 := by ring
    rw [hlhs, div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hS)]
    exact hsqR
  nlinarith [norm_nonneg (toC (x, y)), show (0 : ℝ) ≤ (hypotFloor x y : ℝ) / S_REAL by positivity]


def Ivl.mem (x : ℝ) (ivl : Ivl) : Prop :=
  (ivl.lo : ℝ) / S_REAL ≤ x ∧ x ≤ (ivl.hi : ℝ) / S_REAL

theorem Ivl.pt_mem (x : Int) : Ivl.mem ((x : ℝ) / S_REAL) (Ivl.pt x) := ⟨le_rfl, le_rfl⟩

theorem Ivl.pm_mem {x : ℝ} {c e : Int} (h : |x - (c : ℝ) / S_REAL| ≤ (e : ℝ) / S_REAL) :
    Ivl.mem x (Ivl.pm c e) := by
  unfold Ivl.mem Ivl.pm
  rw [abs_le] at h
  push_cast
  constructor
  · rw [sub_div]; linarith
  · rw [add_div]; linarith

theorem Ivl.add_mem {x y : ℝ} {a b : Ivl} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  unfold Ivl.mem Ivl.add at *
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Ivl.sub_mem {x y : ℝ} {a b : Ivl} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by
  unfold Ivl.mem Ivl.sub at *
  push_cast
  rw [sub_div, sub_div]
  exact ⟨by linarith, by linarith⟩

theorem Ivl.neg_mem {x : ℝ} {a : Ivl} (hx : a.mem x) : (a.neg).mem (-x) := by
  unfold Ivl.mem Ivl.neg at *
  push_cast
  rw [neg_div, neg_div]
  exact ⟨by linarith, by linarith⟩

theorem Ivl.absMax_sound {x : ℝ} {a : Ivl} (hx : a.mem x) :
    |x| ≤ (a.absMax : ℝ) / S_REAL := by
  unfold Ivl.mem Ivl.absMax at *
  have hS := S_REAL_pos
  have hlo : -((a.lo.natAbs : ℝ)) ≤ (a.lo : ℝ) := by rw [natAbs_cast_real]; exact neg_abs_le _
  have hhi : (a.hi : ℝ) ≤ (a.hi.natAbs : ℝ) := by rw [natAbs_cast_real]; exact le_abs_self _
  have hm1 : (a.lo.natAbs : ℝ) ≤ (max a.lo.natAbs a.hi.natAbs : Nat) := by
    exact_mod_cast le_max_left a.lo.natAbs a.hi.natAbs
  have hm2 : (a.hi.natAbs : ℝ) ≤ (max a.lo.natAbs a.hi.natAbs : Nat) := by
    exact_mod_cast le_max_right a.lo.natAbs a.hi.natAbs
  rw [abs_le]
  have h1 : -((max a.lo.natAbs a.hi.natAbs : Nat) : ℝ) / S_REAL ≤ (a.lo : ℝ) / S_REAL := by
    rw [div_le_div_iff_of_pos_right hS]; linarith
  have h2 : (a.hi : ℝ) / S_REAL ≤ ((max a.lo.natAbs a.hi.natAbs : Nat) : ℝ) / S_REAL := by
    rw [div_le_div_iff_of_pos_right hS]; linarith
  have hcast : ((Int.ofNat (max a.lo.natAbs a.hi.natAbs) : Int) : ℝ) = ((max a.lo.natAbs a.hi.natAbs : Nat) : ℝ) := by
    norm_cast
  rw [hcast]
  rw [neg_div] at h1
  exact ⟨by linarith, by linarith⟩

private theorem mul_mem_corners {x y l₁ h₁ l₂ h₂ : ℝ}
    (hx1 : l₁ ≤ x) (hx2 : x ≤ h₁) (hy1 : l₂ ≤ y) (hy2 : y ≤ h₂) :
    min (min (l₁ * l₂) (l₁ * h₂)) (min (h₁ * l₂) (h₁ * h₂)) ≤ x * y ∧
    x * y ≤ max (max (l₁ * l₂) (l₁ * h₂)) (max (h₁ * l₂) (h₁ * h₂)) := by
  have hx_between : ∀ z : ℝ, min (l₁ * z) (h₁ * z) ≤ x * z ∧ x * z ≤ max (l₁ * z) (h₁ * z) := by
    intro z
    rcases le_total 0 z with hz | hz
    · constructor
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 hz)
      · exact le_trans (mul_le_mul_of_nonneg_right hx2 hz) (le_max_right _ _)
    · constructor
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 hz)
      · exact le_trans (mul_le_mul_of_nonpos_right hx1 hz) (le_max_left _ _)
  have h1 := hx_between y
  have hy_between : ∀ w : ℝ, min (w * l₂) (w * h₂) ≤ w * y ∧ w * y ≤ max (w * l₂) (w * h₂) := by
    intro w
    rcases le_total 0 w with hw | hw
    · constructor
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 hw)
      · exact le_trans (mul_le_mul_of_nonneg_left hy2 hw) (le_max_right _ _)
    · constructor
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 hw)
      · exact le_trans (mul_le_mul_of_nonpos_left hy1 hw) (le_max_left _ _)
  have hl := hy_between l₁
  have hh := hy_between h₁
  constructor
  · exact le_trans (min_le_min hl.1 hh.1) h1.1
  · exact le_trans h1.2 (max_le_max hl.2 hh.2)

theorem Ivl.mul_mem {x y : ℝ} {a b : Ivl} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  unfold Ivl.mem Ivl.mul at *
  have hS := S_REAL_pos
  have hc := mul_mem_corners hx.1 hx.2 hy.1 hy.2
  have hdiv_eq : ∀ p q : Int, ((p : ℝ) / S_REAL) * ((q : ℝ) / S_REAL) = (((p * q : Int) : ℝ) / S_REAL) / S_REAL := by
    intro p q; push_cast; field_simp [hS.ne']
  rw [hdiv_eq, hdiv_eq, hdiv_eq, hdiv_eq] at hc
  have hS2 : 0 < S_REAL * S_REAL := mul_pos hS hS
  have hmin_cast : (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) =
      min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) := rfl
  have hmin_div2 : ∀ p q : ℝ, min p q / S_REAL = min (p / S_REAL) (q / S_REAL) := by
    intro p q
    rcases le_total p q with h | h
    · rw [min_eq_left h, min_eq_left ((div_le_div_iff_of_pos_right hS).mpr h)]
    · rw [min_eq_right h, min_eq_right ((div_le_div_iff_of_pos_right hS).mpr h)]
  have hmax_div2 : ∀ p q : ℝ, max p q / S_REAL = max (p / S_REAL) (q / S_REAL) := by
    intro p q
    rcases le_total p q with h | h
    · rw [max_eq_right h, max_eq_right ((div_le_div_iff_of_pos_right hS).mpr h)]
    · rw [max_eq_left h, max_eq_left ((div_le_div_iff_of_pos_right hS).mpr h)]
  constructor
  · have hfl := floorDiv2Pow_le_real (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) S_BITS
    rw [← S_REAL_eq_pow] at hfl
    have hfl' : (floorDiv2Pow (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) S_BITS : ℝ) / S_REAL ≤
        (((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) / S_REAL) / S_REAL :=
      (div_le_div_iff_of_pos_right hS).mpr hfl
    have hmin_div : (((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) / S_REAL) / S_REAL =
        min (min (((a.lo * b.lo : Int) : ℝ) / S_REAL / S_REAL) (((a.lo * b.hi : Int) : ℝ) / S_REAL / S_REAL))
            (min (((a.hi * b.lo : Int) : ℝ) / S_REAL / S_REAL) (((a.hi * b.hi : Int) : ℝ) / S_REAL / S_REAL)) := by
      push_cast; simp only [hmin_div2]
    exact le_trans hfl' (by rw [hmin_div]; exact hc.1)
  · have hcl := real_le_ceilDiv2Pow (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) S_BITS
    rw [← S_REAL_eq_pow] at hcl
    have hcl' : (((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) / S_REAL) / S_REAL ≤
        (ceilDiv2Pow (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) S_BITS : ℝ) / S_REAL :=
      (div_le_div_iff_of_pos_right hS).mpr hcl
    have hmax_div : (((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) / S_REAL) / S_REAL =
        max (max (((a.lo * b.lo : Int) : ℝ) / S_REAL / S_REAL) (((a.lo * b.hi : Int) : ℝ) / S_REAL / S_REAL))
            (max (((a.hi * b.lo : Int) : ℝ) / S_REAL / S_REAL) (((a.hi * b.hi : Int) : ℝ) / S_REAL / S_REAL)) := by
      push_cast; simp only [hmax_div2]
    exact le_trans (by rw [← hmax_div] at hc; exact hc.2) hcl'

theorem Ivl.scaleNonneg_mem {c : Int} (hc : 0 ≤ c) {x : ℝ} {a : Ivl} (hx : a.mem x) :
    (a.scaleNonneg c).mem (((c : ℝ) / S_REAL) * x) := by
  unfold Ivl.mem Ivl.scaleNonneg at *
  have hS := S_REAL_pos
  have hcR : (0 : ℝ) ≤ (c : ℝ) / S_REAL := div_nonneg (by exact_mod_cast hc) hS.le
  constructor
  · have hfl := floorDiv2Pow_le_real (c * a.lo) S_BITS
    rw [← S_REAL_eq_pow] at hfl
    have h1 := (div_le_div_iff_of_pos_right hS).mpr hfl
    have h2 : ((c * a.lo : Int) : ℝ) / S_REAL / S_REAL = ((c : ℝ) / S_REAL) * ((a.lo : ℝ) / S_REAL) := by
      push_cast; field_simp [hS.ne']
    exact le_trans h1 (by rw [h2]; exact mul_le_mul_of_nonneg_left hx.1 hcR)
  · have hcl := real_le_ceilDiv2Pow (c * a.hi) S_BITS
    rw [← S_REAL_eq_pow] at hcl
    have h1 := (div_le_div_iff_of_pos_right hS).mpr hcl
    have h2 : ((c * a.hi : Int) : ℝ) / S_REAL / S_REAL = ((c : ℝ) / S_REAL) * ((a.hi : ℝ) / S_REAL) := by
      push_cast; field_simp [hS.ne']
    exact le_trans (mul_le_mul_of_nonneg_left hx.2 hcR) (by rw [← h2]; exact h1)


theorem pi_mem_52 : (piLo52 : ℝ) / S_REAL < π ∧ π < (piHi52 : ℝ) / S_REAL := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  unfold piLo52 piHi52
  rw [S_REAL_eq]
  constructor <;> linarith

theorem abs_log_ratio_sub_partial_sum {y : ℝ} (hy : |y| < 1) (N : ℕ) :
    |Real.log ((1 + y) / (1 - y)) - 2 * ∑ j ∈ Finset.range N, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)| ≤
      2 * |y| ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2)) := by
  let g : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) - 2 * ∑ j ∈ Finset.range N, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)
  have h1my2 : 0 < 1 - y ^ 2 := by
    have : y ^ 2 < 1 := by nlinarith [abs_lt.mp hy]
    linarith
  have hg_deriv : ∀ t : ℝ, |t| < 1 →
      HasDerivAt g (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
    have h1mt : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have hd_log : HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
      have hd_rat : HasDerivAt (fun u => (1 + u) / (1 - u)) (2 / (1 - t) ^ 2) t := by
        have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
        have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
          have := (hasDerivAt_id t).const_sub (1 : ℝ)
          simpa using this
        convert h1.div h2 h1mt.ne' using 1
        ring
      have hpos : (1 + t) / (1 - t) ≠ 0 := (div_pos h1pt h1mt).ne'
      have h1mt2_ne : 1 - t ^ 2 ≠ 0 := by nlinarith [abs_lt.mp ht]
      convert hd_rat.log hpos using 1
      field_simp [h1pt.ne', h1mt.ne', h1mt2_ne]; ring
    have hd_sum : HasDerivAt (fun u => 2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
        (2 * ∑ j ∈ Finset.range N, t ^ (2 * j)) t := by
      have hs : HasDerivAt (fun u => ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
          (∑ j ∈ Finset.range N, t ^ (2 * j)) t := by
        have hterm : ∀ j ∈ Finset.range N,
            HasDerivAt (fun u : ℝ => u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) (t ^ (2 * j)) t := by
          intro j _
          have hp := hasDerivAt_pow (2 * j + 1) t
          have hdiv := hp.div_const ((2 * j + 1 : ℕ) : ℝ)
          convert hdiv using 1
          have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hsub : 2 * j + 1 - 1 = 2 * j := by omega
          rw [hsub]
          field_simp [hne]
        exact HasDerivAt.fun_sum hterm
      exact hs.const_mul 2
    convert hd_log.sub hd_sum using 1
    have hgeom : (∑ j ∈ Finset.range N, t ^ (2 * j)) * (1 - t ^ 2) = 1 - t ^ (2 * N) := by
      have hrew : (∑ j ∈ Finset.range N, t ^ (2 * j)) = ∑ j ∈ Finset.range N, (t ^ 2) ^ j :=
        Finset.sum_congr rfl (fun j _ => by rw [← pow_mul])
      rw [hrew, geom_sum_mul_neg (t ^ 2) N, ← pow_mul]
    have h1mt2_ne : 1 - t ^ 2 ≠ 0 := by nlinarith [abs_lt.mp ht]
    field_simp [h1mt2_ne]
    linear_combination hgeom
  let B : ℝ → ℝ := fun t => 2 * t ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2))
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (2 * t ^ (2 * N) / (1 - y ^ 2)) t := by
    intro t
    have hp := (hasDerivAt_pow (2 * N + 1) t).const_mul 2 |>.div_const (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2))
    convert hp using 1
    have hne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsub : 2 * N + 1 - 1 = 2 * N := by omega
    rw [hsub]
    field_simp [hne, h1my2.ne']
  have hg0 : g 0 = 0 := by simp [g]
  have hB0 : B 0 = 0 := by simp [B]
  have hmono_g : MonotoneOn g (Set.Icc (-|y|) |y|) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro t ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1, hy], by linarith [ht.2, hy]⟩
      exact (hg_deriv t hlt).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1, hy], by linarith [ht.2, hy]⟩
      exact (hg_deriv t hlt).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1, hy], by linarith [ht.2, hy]⟩
      rw [(hg_deriv t hlt).deriv]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp hlt]
      have hpow_nn : 0 ≤ t ^ (2 * N) := by rw [pow_mul]; positivity
      positivity
  have hmono_diff : MonotoneOn (B - g) (Set.Icc (-|y|) |y|) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro t ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1, hy], by linarith [ht.2, hy]⟩
      exact ((hB_deriv t).sub (hg_deriv t hlt)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1, hy], by linarith [ht.2, hy]⟩
      exact ((hB_deriv t).sub (hg_deriv t hlt)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1, hy], by linarith [ht.2, hy]⟩
      rw [((hB_deriv t).sub (hg_deriv t hlt)).deriv]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp hlt]
      have ht2_le : t ^ 2 ≤ y ^ 2 := by
        have habs : |t| ≤ |y| := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
        nlinarith [sq_abs t, sq_abs y, abs_nonneg t, abs_nonneg y]
      have hpow_nn : 0 ≤ t ^ (2 * N) := by rw [pow_mul]; positivity
      have hinv : 1 / (1 - t ^ 2) ≤ 1 / (1 - y ^ 2) :=
        one_div_le_one_div_of_le h1my2 (by linarith)
      have : 2 * t ^ (2 * N) / (1 - t ^ 2) ≤ 2 * t ^ (2 * N) / (1 - y ^ 2) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2 * t ^ (2 * N))
      linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-|y|) |y| := ⟨neg_nonpos.mpr (abs_nonneg y), abs_nonneg y⟩
  have hy_mem : y ∈ Set.Icc (-|y|) |y| := ⟨neg_abs_le y, le_abs_self y⟩
  rcases le_total 0 y with hy0 | hy0
  · have hge0 : 0 ≤ g y := by simpa [hg0] using hmono_g h0_mem hy_mem hy0
    have hleB : g y ≤ B y := by
      have := hmono_diff h0_mem hy_mem hy0
      simp only [Pi.sub_apply, hg0, hB0, sub_zero] at this
      linarith
    rw [abs_of_nonneg hge0]
    simpa [B, abs_of_nonneg hy0] using hleB
  · have hle0 : g y ≤ 0 := by simpa [hg0] using hmono_g hy_mem h0_mem hy0
    have hgeB : B y ≤ g y := by
      have := hmono_diff hy_mem h0_mem hy0
      simp only [Pi.sub_apply, hg0, hB0, sub_zero] at this
      linarith
    rw [abs_of_nonpos hle0]
    have hBneg : -B y = 2 * |y| ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2)) := by
      simp only [B, abs_of_nonpos hy0]
      rw [Odd.neg_pow ⟨N, rfl⟩ y]
      ring
    linarith

theorem log_two_mem_52 : (ln2Lo52 : ℝ) / S_REAL < Real.log 2 ∧ Real.log 2 < (ln2Hi52 : ℝ) / S_REAL := by
  have h := abs_log_ratio_sub_partial_sum (y := (1 / 3 : ℝ)) (by norm_num) 18
  have hrat : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  rw [hrat] at h
  have hsum_eq : 2 * ∑ j ∈ Finset.range 18, (1 / 3 : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) =
      (2 * ∑ j ∈ Finset.range 18, ((1 / 3 : ℚ) ^ (2 * j + 1) / (2 * j + 1 : ℚ)) : ℚ) := by
    push_cast; rfl
  have htail : 2 * |(1 / 3 : ℝ)| ^ (2 * 18 + 1) / (((2 * 18 + 1 : ℕ) : ℝ) * (1 - (1 / 3 : ℝ) ^ 2)) <
      1 / (10 : ℝ) ^ 17 := by
    norm_num
  have hloQ : (ln2Lo52 : ℚ) / (S_NAT : ℚ) + (1 / (10 : ℚ) ^ 17) <
      2 * ∑ j ∈ Finset.range 18, ((1 / 3 : ℚ) ^ (2 * j + 1) / (2 * j + 1 : ℚ)) := by
    norm_num [ln2Lo52, S_NAT, Finset.sum_range_succ]
  have hhiQ : 2 * ∑ j ∈ Finset.range 18, ((1 / 3 : ℚ) ^ (2 * j + 1) / (2 * j + 1 : ℚ)) + (1 / (10 : ℚ) ^ 17) <
      (ln2Hi52 : ℚ) / (S_NAT : ℚ) := by
    norm_num [ln2Hi52, S_NAT, Finset.sum_range_succ]
  have hloR : (ln2Lo52 : ℝ) / S_REAL + 1 / (10 : ℝ) ^ 17 <
      2 * ∑ j ∈ Finset.range 18, (1 / 3 : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
    rw [hsum_eq]
    have hlt := Rat.cast_lt (K := ℝ).mpr hloQ
    simpa [S_REAL] using hlt
  have hhiR : 2 * ∑ j ∈ Finset.range 18, (1 / 3 : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) + 1 / (10 : ℝ) ^ 17 <
      (ln2Hi52 : ℝ) / S_REAL := by
    rw [hsum_eq]
    have hlt := Rat.cast_lt (K := ℝ).mpr hhiQ
    simpa [S_REAL] using hlt
  rw [abs_le] at h
  constructor <;> linarith

theorem logNat52Opt_sound {x : Nat} {ivl : Ivl} (h : logNat52Opt x = some ivl) :
    ivl.mem (Real.log ((x : ℝ) / S_REAL)) := by
  unfold logNat52Opt at h
  by_cases hx0 : (x == 0) = true
  · simp [hx0] at h
  simp only [hx0, Bool.false_eq_true, ↓reduceIte] at h
  have hx_pos : 0 < x := by
    cases x with
    | zero => simp at hx0
    | succ _ => omega
  set e : Int := (normShiftAux 64 x 0).2
  set pS : Int := if e ≥ 0 then S_INT <<< e.toNat else S_INT
  set xS : Int := if e ≥ 0 then Int.ofNat x else Int.ofNat x <<< (-e).toNat
  set num : Int := xS - pS
  set den : Nat := (xS + pS).toNat
  by_cases hbad : (den == 0 || decide (4 * num.natAbs > den)) = true
  · simp [hbad] at h
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
  have hden_pos : 0 < den := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
    omega
  have hnum_le : 4 * num.natAbs ≤ den := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
    omega
  have hS := S_REAL_pos
  have hxS_pos : 0 < xS := by
    dsimp only [xS]
    split_ifs with he
    · exact Int.ofNat_lt.mpr hx_pos
    · simp only [Int.shiftLeft_eq]
      exact Int.mul_pos (Int.ofNat_lt.mpr hx_pos) (Int.pow_pos (by omega : (0 : Int) < 2))
  have hpS_pos : 0 < pS := by
    dsimp only [pS]
    split_ifs with he
    · simp only [Int.shiftLeft_eq]
      have : (0 : Int) < S_INT := by unfold S_INT; omega
      exact Int.mul_pos this (Int.pow_pos (by omega : (0 : Int) < 2))
    · unfold S_INT; omega
  have hden_eq : (den : Int) = xS + pS := by
    dsimp only [den]; omega
  have hlog_split : Real.log ((x : ℝ) / S_REAL) =
      (e : ℝ) * Real.log 2 + Real.log ((xS : ℝ) / (pS : ℝ)) := by
    have hxR_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
    have hxSR_pos : (0 : ℝ) < (xS : ℝ) := by exact_mod_cast hxS_pos
    have hpSR_pos : (0 : ℝ) < (pS : ℝ) := by exact_mod_cast hpS_pos
    have hpow_eq : (x : ℝ) / S_REAL = (2 : ℝ) ^ e * ((xS : ℝ) / (pS : ℝ)) := by
      dsimp only [pS, xS]
      split_ifs with he
      · have hzpow : (2 : ℝ) ^ e = (2 : ℝ) ^ e.toNat := by
          conv_lhs => rw [show e = (e.toNat : ℤ) by omega]
          exact zpow_natCast 2 e.toNat
        have hpS_cast : ((S_INT <<< e.toNat : Int) : ℝ) = S_REAL * (2 : ℝ) ^ e.toNat := by
          rw [Int.shiftLeft_eq]; push_cast; rw [S_INT_cast]
        have hx_cast : ((Int.ofNat x : Int) : ℝ) = (x : ℝ) := by norm_cast
        rw [hzpow, hpS_cast, hx_cast]
        have h2ne : (2 : ℝ) ^ e.toNat ≠ 0 := by positivity
        field_simp [hS.ne', h2ne]
      · have hzpow : (2 : ℝ) ^ e = ((2 : ℝ) ^ (-e).toNat)⁻¹ := by
          conv_lhs => rw [show e = -((-e).toNat : ℤ) by omega]
          rw [zpow_neg, zpow_natCast]
        have hxS_cast : ((Int.ofNat x <<< (-e).toNat : Int) : ℝ) = (x : ℝ) * (2 : ℝ) ^ (-e).toNat := by
          rw [Int.shiftLeft_eq]; push_cast; norm_cast
        rw [hzpow, hxS_cast, S_INT_cast]
        have h2ne : (2 : ℝ) ^ (-e).toNat ≠ 0 := by positivity
        field_simp [hS.ne', h2ne]
    rw [hpow_eq, Real.log_mul (zpow_pos (by norm_num : (0 : ℝ) < 2) e).ne' (div_pos hxSR_pos hpSR_pos).ne',
      Real.log_zpow]
  set y : ℝ := (num : ℝ) / (den : ℝ)
  have hy_abs : |y| ≤ 1 / 4 := by
    have hnumR : |(num : ℝ)| = (num.natAbs : ℝ) := (natAbs_cast_real num).symm
    have h4 : 4 * |(num : ℝ)| ≤ (den : ℝ) := by
      rw [hnumR]; exact_mod_cast hnum_le
    have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
    rw [abs_div, abs_of_pos hdenR, div_le_iff₀ hdenR]
    linarith
  have hy_lt1 : |y| < 1 := lt_of_le_of_lt hy_abs (by norm_num)
  have hratio_eq : (1 + y) / (1 - y) = (xS : ℝ) / (pS : ℝ) := by
    have hdenR_eq : (den : ℝ) = (xS : ℝ) + (pS : ℝ) := by exact_mod_cast hden_eq
    have hnumR_eq : (num : ℝ) = (xS : ℝ) - (pS : ℝ) := by push_cast [num]; ring
    have hden_ne : (den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hden_pos).ne'
    have hpS_ne : (pS : ℝ) ≠ 0 := (show (0 : ℝ) < (pS : ℝ) by exact_mod_cast hpS_pos).ne'
    dsimp only [y]
    rw [hnumR_eq, hdenR_eq]
    field_simp [hpS_ne, (show (xS : ℝ) + (pS : ℝ) ≠ 0 by linarith [show (0 : ℝ) < (xS : ℝ) by exact_mod_cast hxS_pos, show (0 : ℝ) < (pS : ℝ) by exact_mod_cast hpS_pos])]
    ring
  set yLo : Int := divFloorInt (num <<< S_BITS) den
  set yHi : Int := divCeilInt (num <<< S_BITS) den
  set yI : Ivl := ⟨yLo, yHi⟩
  have hyI_mem : yI.mem y := by
    unfold Ivl.mem
    have hshift : ((num <<< S_BITS : Int) : ℝ) = (num : ℝ) * S_REAL := by
      rw [Int.shiftLeft_eq]; push_cast; rw [← S_REAL_eq_pow]
    have hfl := divFloorInt_le_real (num <<< S_BITS) hden_pos
    have hcl := real_le_divCeilInt (num <<< S_BITS) hden_pos
    rw [hshift] at hfl hcl
    have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
    constructor
    · rw [div_le_iff₀ hS]
      have : (num : ℝ) * S_REAL / (den : ℝ) = y * S_REAL := by dsimp only [y]; ring
      linarith
    · rw [le_div_iff₀ hS]
      have : (num : ℝ) * S_REAL / (den : ℝ) = y * S_REAL := by dsimp only [y]; ring
      linarith
  have hy2_mem : (yI.mul yI).mem (y * y) := Ivl.mul_mem hyI_mem hyI_mem
  have hgo_mem : ∀ (fuel : Nat) (m : Nat) (yp acc : Ivl) (s_acc : ℝ),
      yp.mem (y ^ (2 * m + 1)) → acc.mem s_acc →
      (logNat52Opt.go (yI.mul yI) fuel (2 * m + 1) yp acc).mem
        (s_acc + 2 * ∑ j ∈ Finset.range fuel, y ^ (2 * (m + j) + 1) / ((2 * (m + j) + 1 : ℕ) : ℝ)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro m yp acc s_acc _ hacc
      simpa [logNat52Opt.go] using hacc
    | succ fuel ih =>
      intro m yp acc s_acc hyp hacc
      simp only [logNat52Opt.go]
      have hk_pos : 0 < 2 * m + 1 := by omega
      have hterm : Ivl.mem (2 * y ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ))
          ⟨divFloorInt (2 * yp.lo) (2 * m + 1), divCeilInt (2 * yp.hi) (2 * m + 1)⟩ := by
        unfold Ivl.mem at hyp ⊢
        have hkR : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk_pos
        constructor
        · have hfl := divFloorInt_le_real (2 * yp.lo) hk_pos
          have h1 := (div_le_div_iff_of_pos_right hS).mpr hfl
          have h2 : ((2 * yp.lo : Int) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) / S_REAL =
              2 * ((yp.lo : ℝ) / S_REAL) / ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
          exact le_trans h1 (by rw [h2]; exact div_le_div_of_nonneg_right (by linarith [hyp.1]) hkR.le)
        · have hcl := real_le_divCeilInt (2 * yp.hi) hk_pos
          have h1 := (div_le_div_iff_of_pos_right hS).mpr hcl
          have h2 : ((2 * yp.hi : Int) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) / S_REAL =
              2 * ((yp.hi : ℝ) / S_REAL) / ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [h2] at h1
          exact le_trans (div_le_div_of_nonneg_right (by linarith [hyp.2]) hkR.le) h1
      have hyp_next : (yp.mul (yI.mul yI)).mem (y ^ (2 * (m + 1) + 1)) := by
        have hp : y ^ (2 * (m + 1) + 1) = y ^ (2 * m + 1) * (y * y) := by ring
        rw [hp]; exact Ivl.mul_mem hyp hy2_mem
      have hstep := ih (m + 1) (yp.mul (yI.mul yI))
        (acc.add ⟨divFloorInt (2 * yp.lo) (2 * m + 1), divCeilInt (2 * yp.hi) (2 * m + 1)⟩)
        (s_acc + 2 * y ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ))
        hyp_next (Ivl.add_mem hacc hterm)
      have hsum_shift :
          s_acc + 2 * y ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) +
            2 * ∑ j ∈ Finset.range fuel, y ^ (2 * (m + 1 + j) + 1) / ((2 * (m + 1 + j) + 1 : ℕ) : ℝ) =
          s_acc + 2 * ∑ j ∈ Finset.range (fuel + 1), y ^ (2 * (m + j) + 1) / ((2 * (m + j) + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ']
        have : ∀ j, m + 1 + j = m + (j + 1) := fun j => by omega
        simp_rw [this]
        simp only [Nat.add_zero]
        ring
      have h2m : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
      rw [h2m]
      rwa [hsum_shift] at hstep
  have hser_mem : (logNat52Opt.go (yI.mul yI) 12 1 yI ⟨0, 0⟩).mem
      (2 * ∑ j ∈ Finset.range 12, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
    have h0 := hgo_mem 12 0 yI ⟨0, 0⟩ 0 (by simpa using hyI_mem) ⟨by simp, by simp⟩
    simpa using h0
  have heln_mem : (if e ≥ 0 then Ivl.mk (e * ln2Lo52) (e * ln2Hi52) else Ivl.mk (e * ln2Hi52) (e * ln2Lo52)).mem
      ((e : ℝ) * Real.log 2) := by
    have hln2 := log_two_mem_52
    split_ifs with he
    · have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      unfold Ivl.mem; push_cast
      rw [mul_div_assoc, mul_div_assoc]
      exact ⟨mul_le_mul_of_nonneg_left hln2.1.le heR, mul_le_mul_of_nonneg_left hln2.2.le heR⟩
    · have heR : (e : ℝ) ≤ 0 := by exact_mod_cast (show e ≤ 0 by omega)
      unfold Ivl.mem; push_cast
      rw [mul_div_assoc, mul_div_assoc]
      exact ⟨mul_le_mul_of_nonpos_left hln2.2.le heR, mul_le_mul_of_nonpos_left hln2.1.le heR⟩
  have hres_mem := Ivl.add_mem heln_mem hser_mem
  have htail_le : |Real.log ((1 + y) / (1 - y)) - 2 * ∑ j ∈ Finset.range 12, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)| ≤
      4 / S_REAL := by
    have h1 := abs_log_ratio_sub_partial_sum hy_lt1 12
    have hy2_le : y ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    have h1my2_ge : (15 / 16 : ℝ) ≤ 1 - y ^ 2 := by linarith
    have hpow_le : |y| ^ 25 ≤ (1 / 4 : ℝ) ^ 25 := pow_le_pow_left₀ (abs_nonneg y) hy_abs 25
    have hnum_le' : 2 * |y| ^ 25 ≤ 2 * (1 / 4 : ℝ) ^ 25 := by linarith
    have hden_ge : ((25 : ℝ) * (15 / 16 : ℝ)) ≤ (((2 * 12 + 1 : ℕ) : ℝ) * (1 - y ^ 2)) := by
      push_cast; linarith
    have hfrac : 2 * |y| ^ (2 * 12 + 1) / (((2 * 12 + 1 : ℕ) : ℝ) * (1 - y ^ 2)) ≤
        (2 * (1 / 4 : ℝ) ^ 25) / (25 * (15 / 16 : ℝ)) := by
      exact div_le_div₀ (by positivity) hnum_le' (by positivity) hden_ge
    have hnum_tiny : (2 * (1 / 4 : ℝ) ^ 25) / (25 * (15 / 16 : ℝ)) ≤ 4 / S_REAL := by
      rw [S_REAL_eq]; norm_num
    exact le_trans h1 (le_trans hfrac hnum_tiny)
  injection h with hivl
  rw [← hivl, hlog_split, ← hratio_eq]
  unfold Ivl.mem at hres_mem ⊢
  rw [abs_le] at htail_le
  simp only [Ivl.add] at hres_mem ⊢
  have h4 : ((4 : Int) : ℝ) = 4 := by norm_num
  constructor
  · have hsub : (((((if e ≥ 0 then Ivl.mk (e * ln2Lo52) (e * ln2Hi52) else Ivl.mk (e * ln2Hi52) (e * ln2Lo52)).lo +
        (logNat52Opt.go (yI.mul yI) 12 1 yI ⟨0, 0⟩).lo) - 4 : Int) : ℝ)) / S_REAL =
        ((((if e ≥ 0 then Ivl.mk (e * ln2Lo52) (e * ln2Hi52) else Ivl.mk (e * ln2Hi52) (e * ln2Lo52)).lo +
        (logNat52Opt.go (yI.mul yI) 12 1 yI ⟨0, 0⟩).lo : Int) : ℝ)) / S_REAL - 4 / S_REAL := by
      rw [Int.cast_sub, h4, sub_div]
    rw [hsub]
    linarith [hres_mem.1, htail_le.1]
  · have hadd : (((((if e ≥ 0 then Ivl.mk (e * ln2Lo52) (e * ln2Hi52) else Ivl.mk (e * ln2Hi52) (e * ln2Lo52)).hi +
        (logNat52Opt.go (yI.mul yI) 12 1 yI ⟨0, 0⟩).hi) + 4 : Int) : ℝ)) / S_REAL =
        ((((if e ≥ 0 then Ivl.mk (e * ln2Lo52) (e * ln2Hi52) else Ivl.mk (e * ln2Hi52) (e * ln2Lo52)).hi +
        (logNat52Opt.go (yI.mul yI) 12 1 yI ⟨0, 0⟩).hi : Int) : ℝ)) / S_REAL + 4 / S_REAL := by
      rw [Int.cast_add, h4, add_div]
    rw [hadd]
    linarith [hres_mem.2, htail_le.2]

private theorem abs_cos_sub_taylor20 {θ : ℝ} (hθ : |θ| ≤ 8 / 5) :
    |Real.cos θ - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
      32 / S_REAL := by
  have hnorm : ‖(θ : ℂ) * Complex.I‖ ≤ 8 / 5 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hθ
  have hexp := Complex.exp_bound' (x := (θ : ℂ) * Complex.I) (n := 22)
    (show ‖(θ : ℂ) * Complex.I‖ / ((Nat.succ 22 : ℕ) : ℝ) ≤ 1 / 2 by
      have : ((Nat.succ 22 : ℕ) : ℝ) = 23 := by norm_num
      rw [this]; linarith)
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) - ∑ m ∈ Finset.range 22, ((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      Real.cos θ - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    rw [Complex.sub_re, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    congr 1
    rw [Complex.re_sum]
    have hsplit : ∑ m ∈ Finset.range 22, (((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
        ∑ k ∈ Finset.range 11, ((((θ : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)).re +
          (((θ : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).re) := by
      norm_num [Finset.sum_range_succ]; ring
    rw [hsplit]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hev : (((θ : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)).re =
        (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ) := by
      rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
      have hcast : ((θ : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k) / ((2 * k).factorial : ℂ) =
          ((((-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    have hodd : (((θ : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).re = 0 := by
      rw [mul_pow, pow_succ Complex.I (2 * k), pow_mul Complex.I 2 k, Complex.I_sq]
      have hcast : ((θ : ℂ) ^ (2 * k + 1) * ((-1 : ℂ) ^ k * Complex.I)) / ((2 * k + 1).factorial : ℂ) =
          ((((-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcast, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [hev, hodd, add_zero]
  have hpow_le : ‖(θ : ℂ) * Complex.I‖ ^ 22 ≤ (8 / 5 : ℝ) ^ 22 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 22
  have hbound : (8 / 5 : ℝ) ^ 22 * ((22 : ℕ).succ / ((22 : ℕ).factorial * 22 : ℝ)) ≤ 32 / S_REAL := by
    rw [S_REAL_eq]; norm_num [Nat.factorial]
  have hbound2 : (8 / 5 : ℝ) ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 ≤ 32 / S_REAL := by
    rw [S_REAL_eq]; norm_num [Nat.factorial]
  calc
    |Real.cos θ - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ)|
      = |(Complex.exp ((θ : ℂ) * Complex.I) - ∑ m ∈ Finset.range 22, ((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re| := by
        rw [hre]
    _ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - ∑ m ∈ Finset.range 22, ((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖(θ : ℂ) * Complex.I‖ ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 := by
        have := hexp; linarith
    _ ≤ (8 / 5 : ℝ) ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 := by
        have : 0 ≤ (2 : ℝ) / ((22 : ℕ).factorial : ℝ) := by positivity
        nlinarith [div_le_div_of_nonneg_right hpow_le (show (0 : ℝ) ≤ ((22 : ℕ).factorial : ℝ) by positivity)]
    _ ≤ 32 / S_REAL := hbound2

private theorem abs_sin_sub_taylor21 {θ : ℝ} (hθ : |θ| ≤ 8 / 5) :
    |Real.sin θ - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
      32 / S_REAL := by
  have hnorm : ‖(θ : ℂ) * Complex.I‖ ≤ 8 / 5 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hθ
  have hexp := Complex.exp_bound' (x := (θ : ℂ) * Complex.I) (n := 22)
    (show ‖(θ : ℂ) * Complex.I‖ / ((Nat.succ 22 : ℕ) : ℝ) ≤ 1 / 2 by
      have : ((Nat.succ 22 : ℕ) : ℝ) = 23 := by norm_num
      rw [this]; linarith)
  have him : (Complex.exp ((θ : ℂ) * Complex.I) - ∑ m ∈ Finset.range 22, ((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im =
      Real.sin θ - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    rw [Complex.sub_im, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]
    congr 1
    rw [Complex.im_sum]
    have hsplit : ∑ m ∈ Finset.range 22, (((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im =
        ∑ k ∈ Finset.range 11, ((((θ : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)).im +
          (((θ : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).im) := by
      norm_num [Finset.sum_range_succ]; ring
    rw [hsplit]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hev : (((θ : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)).im = 0 := by
      rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
      have hcast : ((θ : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k) / ((2 * k).factorial : ℂ) =
          ((((-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_im]
    have hodd : (((θ : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).im =
        (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
      rw [mul_pow, pow_succ Complex.I (2 * k), pow_mul Complex.I 2 k, Complex.I_sq]
      have hcast : ((θ : ℂ) ^ (2 * k + 1) * ((-1 : ℂ) ^ k * Complex.I)) / ((2 * k + 1).factorial : ℂ) =
          ((((-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcast, Complex.mul_I_im, Complex.ofReal_re]
    rw [hev, hodd, zero_add]
  have hpow_le : ‖(θ : ℂ) * Complex.I‖ ^ 22 ≤ (8 / 5 : ℝ) ^ 22 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 22
  have hbound2 : (8 / 5 : ℝ) ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 ≤ 32 / S_REAL := by
    rw [S_REAL_eq]; norm_num [Nat.factorial]
  calc
    |Real.sin θ - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)|
      = |(Complex.exp ((θ : ℂ) * Complex.I) - ∑ m ∈ Finset.range 22, ((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im| := by
        rw [him]
    _ ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - ∑ m ∈ Finset.range 22, ((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ :=
        Complex.abs_im_le_norm _
    _ ≤ ‖(θ : ℂ) * Complex.I‖ ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 := by
        have := hexp; linarith
    _ ≤ (8 / 5 : ℝ) ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 := by
        nlinarith [div_le_div_of_nonneg_right hpow_le (show (0 : ℝ) ≤ ((22 : ℕ).factorial : ℝ) by positivity)]
    _ ≤ 32 / S_REAL := hbound2

theorem sinCosSmall52_sound {θ : ℝ} {t : Ivl} (ht : t.mem θ) (hθ : |θ| ≤ 8 / 5) :
    (sinCosSmall52 t).1.mem (Real.cos θ) ∧ (sinCosSmall52 t).2.mem (Real.sin θ) := by
  have hS := S_REAL_pos
  have ht2 : (t.mul t).mem (θ * θ) := Ivl.mul_mem ht ht
  have h1 : (Ivl.pt S_INT).mem 1 := by
    unfold Ivl.mem Ivl.pt; rw [S_INT_cast, div_self hS.ne']; exact ⟨le_rfl, le_rfl⟩
  have hstep : ∀ (m : Nat) (acc : Ivl) (v : ℝ), 2 ≤ m → acc.mem v →
      (Ivl.sub (Ivl.pt S_INT)
        ⟨divFloorInt ((t.mul t).mul acc).lo (m * (m - 1)),
         divCeilInt ((t.mul t).mul acc).hi (m * (m - 1))⟩).mem
        (1 - θ * θ * v / ((m * (m - 1) : Nat) : ℝ)) := by
    intro m acc v hm hacc
    have hd_pos : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
    have hdR : (0 : ℝ) < ((m * (m - 1) : Nat) : ℝ) := Nat.cast_pos.mpr hd_pos
    have hprod := Ivl.mul_mem ht2 hacc
    have hsc : Ivl.mem (θ * θ * v / ((m * (m - 1) : Nat) : ℝ))
        ⟨divFloorInt ((t.mul t).mul acc).lo (m * (m - 1)),
         divCeilInt ((t.mul t).mul acc).hi (m * (m - 1))⟩ := by
      unfold Ivl.mem at hprod ⊢
      constructor
      · have hfl := divFloorInt_le_real ((t.mul t).mul acc).lo hd_pos
        have h1' := (div_le_div_iff_of_pos_right hS).mpr hfl
        have h2' : (((t.mul t).mul acc).lo : ℝ) / ((m * (m - 1) : Nat) : ℝ) / S_REAL =
            (((t.mul t).mul acc).lo : ℝ) / S_REAL / ((m * (m - 1) : Nat) : ℝ) := by ring
        exact le_trans h1' (by rw [h2']; exact div_le_div_of_nonneg_right hprod.1 hdR.le)
      · have hcl := real_le_divCeilInt ((t.mul t).mul acc).hi hd_pos
        have h1' := (div_le_div_iff_of_pos_right hS).mpr hcl
        have h2' : (((t.mul t).mul acc).hi : ℝ) / ((m * (m - 1) : Nat) : ℝ) / S_REAL =
            (((t.mul t).mul acc).hi : ℝ) / S_REAL / ((m * (m - 1) : Nat) : ℝ) := by ring
        exact le_trans (div_le_div_of_nonneg_right hprod.2 hdR.le) (by rw [← h2']; exact h1')
    exact Ivl.sub_mem h1 hsc
  have hcos_horner : (sinCosSmall52.cosH (t.mul t) 10 20 (Ivl.pt S_INT)).mem
      (∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    have h0 := hstep 20 _ 1 (by omega) h1
    have h1' := hstep 18 _ _ (by omega) h0
    have h2' := hstep 16 _ _ (by omega) h1'
    have h3' := hstep 14 _ _ (by omega) h2'
    have h4' := hstep 12 _ _ (by omega) h3'
    have h5' := hstep 10 _ _ (by omega) h4'
    have h6' := hstep 8 _ _ (by omega) h5'
    have h7' := hstep 6 _ _ (by omega) h6'
    have h8' := hstep 4 _ _ (by omega) h7'
    have h9' := hstep 2 _ _ (by omega) h8'
    have hval : 1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ *
        (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * 1 / ((20 * (20 - 1) : Nat) : ℝ)) /
          ((18 * (18 - 1) : Nat) : ℝ)) / ((16 * (16 - 1) : Nat) : ℝ)) / ((14 * (14 - 1) : Nat) : ℝ)) /
          ((12 * (12 - 1) : Nat) : ℝ)) / ((10 * (10 - 1) : Nat) : ℝ)) / ((8 * (8 - 1) : Nat) : ℝ)) /
          ((6 * (6 - 1) : Nat) : ℝ)) / ((4 * (4 - 1) : Nat) : ℝ)) / ((2 * (2 - 1) : Nat) : ℝ) =
        ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    simpa only [sinCosSmall52.cosH, hval] using h9'
  have hsin_horner : (sinCosSmall52.sinH t (t.mul t) 10 21 (Ivl.pt S_INT)).mem
      (∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
    have h0 := hstep 21 _ 1 (by omega) h1
    have h1' := hstep 19 _ _ (by omega) h0
    have h2' := hstep 17 _ _ (by omega) h1'
    have h3' := hstep 15 _ _ (by omega) h2'
    have h4' := hstep 13 _ _ (by omega) h3'
    have h5' := hstep 11 _ _ (by omega) h4'
    have h6' := hstep 9 _ _ (by omega) h5'
    have h7' := hstep 7 _ _ (by omega) h6'
    have h8' := hstep 5 _ _ (by omega) h7'
    have h9' := hstep 3 _ _ (by omega) h8'
    have h10' := Ivl.mul_mem ht h9'
    have hval : θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ *
        (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * 1 / ((21 * (21 - 1) : Nat) : ℝ)) /
          ((19 * (19 - 1) : Nat) : ℝ)) / ((17 * (17 - 1) : Nat) : ℝ)) / ((15 * (15 - 1) : Nat) : ℝ)) /
          ((13 * (13 - 1) : Nat) : ℝ)) / ((11 * (11 - 1) : Nat) : ℝ)) / ((9 * (9 - 1) : Nat) : ℝ)) /
          ((7 * (7 - 1) : Nat) : ℝ)) / ((5 * (5 - 1) : Nat) : ℝ)) / ((3 * (3 - 1) : Nat) : ℝ)) =
        ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    simpa only [sinCosSmall52.sinH, hval] using h10'
  have hc_err := abs_le.mp (abs_cos_sub_taylor20 hθ)
  have hs_err := abs_le.mp (abs_sin_sub_taylor21 hθ)
  unfold sinCosSmall52
  dsimp only
  unfold Ivl.mem at hcos_horner hsin_horner ⊢
  constructor
  · push_cast; rw [sub_div, add_div]; exact ⟨by linarith, by linarith⟩
  · push_cast; rw [sub_div, add_div]; exact ⟨by linarith, by linarith⟩


noncomputable def cubicLog (x : ℝ) : ℝ := x - x ^ 2 / 2 + x ^ 3 / 3

theorem cubicLog_mono {x y : ℝ} (hxy : x ≤ y) : cubicLog x ≤ cubicLog y := by
  unfold cubicLog
  have hdiff : (y - y ^ 2 / 2 + y ^ 3 / 3) - (x - x ^ 2 / 2 + x ^ 3 / 3) =
      (y - x) * (((y + x) / 2 - 1 / 2) ^ 2 + (y - x) ^ 2 / 12 + 3 / 4) := by
    ring
  have hpos : 0 ≤ ((y + x) / 2 - 1 / 2) ^ 2 + (y - x) ^ 2 / 12 + 3 / 4 := by positivity
  nlinarith

theorem log_one_add_le_cubicLog {u : ℝ} (hu : -1 < u) :
    Real.log (1 + u) ≤ cubicLog u := by
  let h : ℝ → ℝ := fun x => cubicLog x - Real.log (1 + x)
  have hderiv : ∀ x : ℝ, -1 < x → HasDerivAt h (x ^ 3 / (1 + x)) x := by
    intro x hx
    have h1px : 0 < 1 + x := by linarith
    have hc : HasDerivAt cubicLog (1 - x + x ^ 2) x := by
      unfold cubicLog
      have d1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have d2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      have d3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).div_const 3 using 1; ring
      exact (d1.sub d2).add d3
    have hl : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      simpa using h1.log h1px.ne'
    convert hc.sub hl using 1
    field_simp [h1px.ne']; ring
  have h0 : h 0 = 0 := by simp [h, cubicLog]
  rcases le_total 0 u with hu0 | hu0
  · have hmono : MonotoneOn h (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro x hx; exact (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
      · intro x hx; rw [interior_Icc] at hx
        exact (hderiv x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hderiv x (by linarith [hx.1])).deriv]
        exact div_nonneg (pow_nonneg hx.1.le 3) (by linarith [hx.1])
    have := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rw [h0] at this; dsimp only [h] at this; linarith
  · have hanti : AntitoneOn h (Set.Icc u 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · intro x hx; exact (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt
      · intro x hx; rw [interior_Icc] at hx
        exact (hderiv x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hderiv x (by linarith [hx.1])).deriv]
        have hx3 : x ^ 3 ≤ 0 := by nlinarith [hx.2, sq_nonneg x]
        exact div_nonpos_of_nonpos_of_nonneg hx3 (by linarith [hx.1])
    have := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rw [h0] at this; dsimp only [h] at this; linarith


theorem checkCubicHalfMin_sound {g0 g1 g2 g3 rem target : Int}
    (hok : checkCubicHalfMin g0 g1 g2 g3 rem target = true)
    {u : ℝ} (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2) :
    (target : ℝ) / S_REAL ≤
      ((g0 : ℝ) + (g1 : ℝ) * u + (g2 : ℝ) * u ^ 2 + (g3 : ℝ) * u ^ 3 - (rem : ℝ)) / S_REAL := by
  have hS := S_REAL_pos
  rw [div_le_div_iff_of_pos_right hS]
  unfold checkCubicHalfMin at hok
  simp only [Bool.and_eq_true] at hok
  have hhalf : ∀ (sgn : Int), (sgn = -1 ∨ sgn = 1) →
      (let b0_64 := 64 * g0 + 16 * sgn * g1 + 4 * g2 + sgn * g3
       let b1_16 := 16 * g1 + 8 * sgn * g2 + 3 * g3
       let b2_4 := 4 * g2 + 3 * sgn * g3
       let err64 := Int.ofNat g3.natAbs
       let rhs64 := 64 * (target + rem) + err64
       let endOk := decide (rhs64 ≤ b0_64 - b1_16 + b2_4 ∧ rhs64 ≤ b0_64 + b1_16 + b2_4)
       if !endOk then false
       else if b2_4 ≤ 0 then true
       else if Int.ofNat b1_16.natAbs ≥ 2 * b2_4 then true
       else decide (b1_16 * b1_16 ≤ 4 * b2_4 * (b0_64 - rhs64))) = true →
      ∀ w : ℝ, -1 ≤ w → w ≤ 1 →
        (target : ℝ) + (rem : ℝ) ≤
          (g0 : ℝ) + (g1 : ℝ) * (((sgn : ℝ) + w) / 4) +
          (g2 : ℝ) * (((sgn : ℝ) + w) / 4) ^ 2 +
          (g3 : ℝ) * (((sgn : ℝ) + w) / 4) ^ 3 := by
    intro sgn hsgn hchk w hw1 hw2
    set b0_64 : Int := 64 * g0 + 16 * sgn * g1 + 4 * g2 + sgn * g3
    set b1_16 : Int := 16 * g1 + 8 * sgn * g2 + 3 * g3
    set b2_4 : Int := 4 * g2 + 3 * sgn * g3
    set err64 : Int := Int.ofNat g3.natAbs
    set rhs64 : Int := 64 * (target + rem) + err64
    have hsgn2 : (sgn : ℝ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsgn3 : (sgn : ℝ) ^ 3 = (sgn : ℝ) := by rcases hsgn with rfl | rfl <;> norm_num
    have hexp : 64 * ((g0 : ℝ) + (g1 : ℝ) * (((sgn : ℝ) + w) / 4) +
        (g2 : ℝ) * (((sgn : ℝ) + w) / 4) ^ 2 + (g3 : ℝ) * (((sgn : ℝ) + w) / 4) ^ 3) =
        (b0_64 : ℝ) + (b1_16 : ℝ) * w + (b2_4 : ℝ) * w ^ 2 + (g3 : ℝ) * w ^ 3 := by
      simp only [b0_64, b1_16, b2_4]
      push_cast
      linear_combination ((g2 : ℝ) * 4 + (g3 : ℝ) * 3 * w) * hsgn2 + (g3 : ℝ) * hsgn3
    have herr : -(err64 : ℝ) ≤ (g3 : ℝ) * w ^ 3 := by
      have hw3 : |w ^ 3| ≤ 1 := by
        rw [abs_pow]; have : |w| ≤ 1 := abs_le.mpr ⟨hw1, hw2⟩
        nlinarith [sq_nonneg |w|, abs_nonneg w]
      have hg3 : |(g3 : ℝ)| = (err64 : ℝ) := by
        simp only [err64]; exact (natAbs_cast_real g3).symm
      have hmul : |(g3 : ℝ) * w ^ 3| ≤ (err64 : ℝ) := by
        rw [abs_mul, hg3]; nlinarith [abs_nonneg (g3 : ℝ)]
      exact (abs_le.mp hmul).1
    have hq_ge : (rhs64 : ℝ) ≤ (b0_64 : ℝ) + (b1_16 : ℝ) * w + (b2_4 : ℝ) * w ^ 2 := by
      dsimp only at hchk
      by_cases hend : rhs64 ≤ b0_64 - b1_16 + b2_4 ∧ rhs64 ≤ b0_64 + b1_16 + b2_4
      · have hend_b : decide (rhs64 ≤ b0_64 - b1_16 + b2_4 ∧ rhs64 ≤ b0_64 + b1_16 + b2_4) = true :=
          decide_eq_true hend
        rw [hend_b] at hchk
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hL : (rhs64 : ℝ) ≤ (b0_64 : ℝ) - (b1_16 : ℝ) + (b2_4 : ℝ) := by exact_mod_cast hend.1
        have hR : (rhs64 : ℝ) ≤ (b0_64 : ℝ) + (b1_16 : ℝ) + (b2_4 : ℝ) := by exact_mod_cast hend.2
        by_cases hb2 : b2_4 ≤ 0
        ·
          have hb2R : (b2_4 : ℝ) ≤ 0 := by exact_mod_cast hb2
          have hw2_le : w ^ 2 ≤ 1 := by nlinarith
          have hlin : (rhs64 : ℝ) ≤ (b0_64 : ℝ) + (b1_16 : ℝ) * w + (b2_4 : ℝ) := by
            have := add_le_add (mul_le_mul_of_nonneg_left hL (show 0 ≤ (1 - w) / 2 by linarith))
                               (mul_le_mul_of_nonneg_left hR (show 0 ≤ (1 + w) / 2 by linarith))
            linarith
          nlinarith
        · simp only [hb2, ↓reduceIte] at hchk
          have hb2_pos : (0 : ℝ) < (b2_4 : ℝ) := by exact_mod_cast (show 0 < b2_4 by omega)
          by_cases hvert : Int.ofNat b1_16.natAbs ≥ 2 * b2_4
          ·
            have habs : 2 * (b2_4 : ℝ) ≤ |(b1_16 : ℝ)| := by
              have : (Int.ofNat b1_16.natAbs : ℝ) = |(b1_16 : ℝ)| := by
                simp
              rw [← this]; exact_mod_cast hvert
            rcases le_total 0 (b1_16 : ℝ) with hb1 | hb1
            · rw [abs_of_nonneg hb1] at habs
              have hdiff : ((b0_64 : ℝ) + (b1_16 : ℝ) * w + (b2_4 : ℝ) * w ^ 2) -
                  ((b0_64 : ℝ) - (b1_16 : ℝ) + (b2_4 : ℝ)) =
                  (w + 1) * ((b1_16 : ℝ) + (b2_4 : ℝ) * (w - 1)) := by ring
              have hpos : 0 ≤ (w + 1) * ((b1_16 : ℝ) + (b2_4 : ℝ) * (w - 1)) :=
                mul_nonneg (by linarith) (by nlinarith)
              linarith
            · rw [abs_of_nonpos hb1] at habs
              have hdiff : ((b0_64 : ℝ) + (b1_16 : ℝ) * w + (b2_4 : ℝ) * w ^ 2) -
                  ((b0_64 : ℝ) + (b1_16 : ℝ) + (b2_4 : ℝ)) =
                  (1 - w) * (-(b1_16 : ℝ) - (b2_4 : ℝ) * (w + 1)) := by ring
              have hpos : 0 ≤ (1 - w) * (-(b1_16 : ℝ) - (b2_4 : ℝ) * (w + 1)) :=
                mul_nonneg (by linarith) (by nlinarith)
              linarith
          · simp only [hvert, ↓reduceIte] at hchk
            have hdisc : b1_16 * b1_16 ≤ 4 * b2_4 * (b0_64 - rhs64) := of_decide_eq_true hchk
            have hdiscR : (b1_16 : ℝ) ^ 2 ≤ 4 * (b2_4 : ℝ) * ((b0_64 : ℝ) - (rhs64 : ℝ)) := by
              have : ((b1_16 * b1_16 : Int) : ℝ) ≤ ((4 * b2_4 * (b0_64 - rhs64) : Int) : ℝ) := by
                exact_mod_cast hdisc
              push_cast at this; linarith
            have hsq : 0 ≤ (2 * (b2_4 : ℝ) * w + (b1_16 : ℝ)) ^ 2 := sq_nonneg _
            nlinarith
      · have hend_b : decide (rhs64 ≤ b0_64 - b1_16 + b2_4 ∧ rhs64 ≤ b0_64 + b1_16 + b2_4) = false :=
          decide_eq_false hend
        rw [hend_b] at hchk; simp at hchk
    have hrhs_cast : (rhs64 : ℝ) = 64 * ((target : ℝ) + (rem : ℝ)) + (err64 : ℝ) := by
      simp only [rhs64]; push_cast; ring
    linarith
  rcases le_total u 0 with hu0 | hu0
  · have h := hhalf (-1) (Or.inl rfl) hok.1 (4 * u + 1) (by linarith) (by linarith)
    have hu_eq : (((-1 : Int) : ℝ) + (4 * u + 1)) / 4 = u := by push_cast; ring
    rw [hu_eq] at h; linarith
  · have h := hhalf 1 (Or.inr rfl) hok.2 (4 * u - 1) (by linarith) (by linarith)
    have hu_eq : (((1 : Int) : ℝ) + (4 * u - 1)) / 4 = u := by push_cast; ring
    rw [hu_eq] at h; linarith

end ZhangZagierC82aUB
