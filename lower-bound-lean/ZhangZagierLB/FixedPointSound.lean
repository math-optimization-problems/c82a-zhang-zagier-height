module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Real.Basic
public import ZhangZagierLB.FixedPoint
import ZhangZagierLB.PanelCore
import ZhangZagierLB.Shard27
import ZhangZagierLB.Shard28
import ZhangZagierLB.Shard25
import ZhangZagierLB.Shard2


@[expose] public section

namespace ZhangZagierC82a

open Real Complex

noncomputable def S_REAL : ℝ := (SCALE_NAT : ℝ)

theorem S_REAL_eq : S_REAL = (4503599627370496 : ℝ) := by unfold S_REAL SCALE_NAT; norm_num
theorem S_REAL_eq_pow : S_REAL = (2 : ℝ) ^ SCALE_BITS := by unfold S_REAL SCALE_NAT SCALE_BITS; norm_num
theorem S_REAL_pos : (0 : ℝ) < S_REAL := by rw [S_REAL_eq]; norm_num
theorem SCALE_INT_cast : (SCALE_INT : ℝ) = S_REAL := by unfold SCALE_INT S_REAL SCALE_NAT; norm_num

theorem evalStrictInt_eq {α : Type} (x : Int) (k : Int → α) : evalStrictInt x k = k x := by
  cases x <;> rfl

theorem evalStrictPair_eq {α : Type} (p : Int × Int) (k : Int → Int → α) :
    evalStrictPair p k = k p.1 p.2 := by
  rcases p with ⟨a, b⟩; simp [evalStrictPair, evalStrictInt_eq]

theorem evalStrictIvl_eq {α : Type} (v : FpInterval) (k : FpInterval → α) :
    evalStrictIvl v k = k v := by
  rcases v with ⟨a, b⟩; simp [evalStrictIvl, evalStrictInt_eq]


theorem powTwoChunked_eq : ∀ (fuel s : Nat), s < fuel → powTwoChunked fuel s = 2 ^ s
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | fuel + 1, s, h => by
    unfold powTwoChunked
    split_ifs with hle
    · rfl
    · rw [powTwoChunked_eq fuel (s - 128) (by omega), ← pow_add, Nat.add_sub_of_le (by omega)]

theorem twoPowNat_eq (s : Nat) : twoPowNat s = 2 ^ s := by
  unfold twoPowNat
  split_ifs with h1 h2 h3
  · rfl
  · rw [← pow_add, Nat.add_sub_of_le (by omega)]
  · rw [← pow_add, ← pow_add, show 128 + 128 + (s - 256) = s by omega]
  · exact powTwoChunked_eq (s + 1) s (Nat.lt_succ_self s)

theorem intDivFloor_bounds (a : Int) {b : Nat} (hb : 0 < b) :
    intDivFloor a b * (b : Int) ≤ a ∧ a < (intDivFloor a b + 1) * (b : Int) := by
  cases a with
  | ofNat n =>
    simp only [intDivFloor]
    have h1 : (n / b) * b ≤ n := Nat.div_mul_le_self n b
    have h2 : n < (n / b + 1) * b := by linarith [Nat.lt_div_mul_add (a := n) hb]
    exact ⟨show ((n / b : Nat) : Int) * (b : Int) ≤ (n : Int) by exact_mod_cast h1,
           show (n : Int) < (((n / b : Nat) : Int) + 1) * (b : Int) by exact_mod_cast h2⟩
  | negSucc n =>
    simp only [intDivFloor]
    have h1 : ((n / b : Nat) : Int) * (b : Int) ≤ (n : Int) := by exact_mod_cast Nat.div_mul_le_self n b
    have h2 : (n : Int) < (((n / b : Nat) : Int) + 1) * (b : Int) := by
      exact_mod_cast (show n < (n / b + 1) * b by linarith [Nat.lt_div_mul_add (a := n) hb])
    have hns : ∀ k : Nat, Int.negSucc k = -((k : Int) + 1) := fun _ => rfl
    rw [hns, hns]
    constructor <;> linarith

theorem intDivFloor_le_real (a : Int) {b : Nat} (hb : 0 < b) :
    (intDivFloor a b : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  (le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast (intDivFloor_bounds a hb).1)

theorem real_lt_intDivFloor_add_one (a : Int) {b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) < (intDivFloor a b : ℝ) + 1 :=
  (div_lt_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast (intDivFloor_bounds a hb).2)

theorem real_le_intDivCeil (a : Int) {b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (intDivCeil a b : ℝ) := by
  unfold intDivCeil
  have h := intDivFloor_le_real (-a) hb
  push_cast at h ⊢; rw [neg_div] at h; linarith

theorem divScaleFloor_le_real (x : Int) : (divScaleFloor x : ℝ) ≤ (x : ℝ) / S_REAL :=
  intDivFloor_le_real x (by unfold SCALE_NAT; decide)

theorem real_lt_divScaleFloor_add_one (x : Int) : (x : ℝ) / S_REAL < (divScaleFloor x : ℝ) + 1 :=
  real_lt_intDivFloor_add_one x (by unfold SCALE_NAT; decide)

theorem real_le_divScaleCeil (x : Int) : (x : ℝ) / S_REAL ≤ (divScaleCeil x : ℝ) :=
  real_le_intDivCeil x (by unfold SCALE_NAT; decide)

theorem shrFloor_le_real (x : Int) (s : Nat) : (shrFloor x s : ℝ) ≤ (x : ℝ) / (2 : ℝ) ^ s := by
  unfold shrFloor
  have hpos : 0 < twoPowNat s := by rw [twoPowNat_eq]; exact Nat.pow_pos (by decide : 0 < 2)
  have h := intDivFloor_le_real x hpos
  simpa [twoPowNat_eq] using h

theorem real_le_shrCeil (x : Int) (s : Nat) : (x : ℝ) / (2 : ℝ) ^ s ≤ (shrCeil x s : ℝ) := by
  unfold shrCeil
  have h := shrFloor_le_real (-x) s
  push_cast at h ⊢; rw [neg_div] at h; linarith


noncomputable def toC (p : Int × Int) : ℂ :=
  (((p.1 : ℝ) / S_REAL : ℝ) : ℂ) + (((p.2 : ℝ) / S_REAL : ℝ) : ℂ) * Complex.I

@[simp] theorem toC_re (p : Int × Int) : (toC p).re = (p.1 : ℝ) / S_REAL := by simp [toC]
@[simp] theorem toC_im (p : Int × Int) : (toC p).im = (p.2 : ℝ) / S_REAL := by simp [toC]

theorem toC_add (p q : Int × Int) : toC (p.1 + q.1, p.2 + q.2) = toC p + toC q :=
  Complex.ext (by simp [add_div]) (by simp [add_div])

theorem toC_sub (p q : Int × Int) : toC (p.1 - q.1, p.2 - q.2) = toC p - toC q :=
  Complex.ext (by simp [sub_div]) (by simp [sub_div])

private theorem abs_divScaleFloor_sub_le (m : Int) :
    |(divScaleFloor m : ℝ) / S_REAL - (m : ℝ) / S_REAL / S_REAL| ≤ 1 / S_REAL := by
  have hS := S_REAL_pos
  have hlo := divScaleFloor_le_real m
  have hhi := real_lt_divScaleFloor_add_one m
  rw [abs_le]
  constructor
  · have h1 : ((m : ℝ) / S_REAL - 1) / S_REAL < (divScaleFloor m : ℝ) / S_REAL :=
      (div_lt_div_iff_of_pos_right hS).mpr (by linarith)
    rw [sub_div] at h1; linarith
  · have h2 : (divScaleFloor m : ℝ) / S_REAL ≤ ((m : ℝ) / S_REAL) / S_REAL :=
      (div_le_div_iff_of_pos_right hS).mpr hlo
    have hpos : (0 : ℝ) < 1 / S_REAL := by positivity
    linarith

theorem norm_toC_fpComplexMul_sub (ax ay bx by_ : Int) :
    ‖toC (fpComplexMul ax ay bx by_) - toC (ax, ay) * toC (bx, by_)‖ ≤ 2 / S_REAL := by
  have hS := S_REAL_pos
  have hre : |(toC (fpComplexMul ax ay bx by_) - toC (ax, ay) * toC (bx, by_)).re| ≤ 1 / S_REAL := by
    have halg : (ax : ℝ) / S_REAL * ((bx : ℝ) / S_REAL) - (ay : ℝ) / S_REAL * ((by_ : ℝ) / S_REAL) =
        ((ax * bx - ay * by_ : Int) : ℝ) / S_REAL / S_REAL := by push_cast; field_simp [hS.ne']
    simpa [fpComplexMul, halg] using abs_divScaleFloor_sub_le (ax * bx - ay * by_)
  have him : |(toC (fpComplexMul ax ay bx by_) - toC (ax, ay) * toC (bx, by_)).im| ≤ 1 / S_REAL := by
    have halg : (ax : ℝ) / S_REAL * ((by_ : ℝ) / S_REAL) + (ay : ℝ) / S_REAL * ((bx : ℝ) / S_REAL) =
        ((ax * by_ + ay * bx : Int) : ℝ) / S_REAL / S_REAL := by push_cast; field_simp [hS.ne']
    simpa [fpComplexMul, halg] using abs_divScaleFloor_sub_le (ax * by_ + ay * bx)
  calc ‖toC (fpComplexMul ax ay bx by_) - toC (ax, ay) * toC (bx, by_)‖
      ≤ |(toC (fpComplexMul ax ay bx by_) - toC (ax, ay) * toC (bx, by_)).re| +
        |(toC (fpComplexMul ax ay bx by_) - toC (ax, ay) * toC (bx, by_)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / S_REAL + 1 / S_REAL := add_le_add hre him
    _ = 2 / S_REAL := by ring


theorem newtonSqrtStep_pos {n g : Nat} (hg : 0 < g) : 0 < newtonSqrtStep n g := by
  unfold newtonSqrtStep
  have hne : (g == 0) = false := by cases g with | zero => omega | succ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have h0 : 0 ≤ (n + g - 1) / g := Nat.zero_le _
  exact Nat.div_pos (by omega) (by decide)

theorem newtonSqrtStep_sq_ge (n g : Nat) (hg : 0 < g) :
    n ≤ newtonSqrtStep n g * newtonSqrtStep n g := by
  unfold newtonSqrtStep
  have hne : (g == 0) = false := by cases g with | zero => omega | succ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  set q := (n + g - 1) / g
  have hq : n ≤ g * q := by
    have h1 : n + g - 1 < q * g + g := Nat.lt_div_mul_add (a := n + g - 1) hg
    have h2 : n ≤ q * g := by omega
    rwa [mul_comm] at h2
  set s := (g + q + 1) / 2
  have hs : g + q ≤ 2 * s := by omega
  have hamgm : 4 * (g * q) ≤ (g + q) * (g + q) := by
    have hZ : 4 * ((g : Int) * (q : Int)) ≤ ((g : Int) + (q : Int)) * ((g : Int) + (q : Int)) := by
      nlinarith [sq_nonneg ((g : Int) - (q : Int))]
    exact_mod_cast hZ
  have h4 : 4 * n ≤ 4 * (s * s) :=
    calc 4 * n ≤ 4 * (g * q) := Nat.mul_le_mul_left 4 hq
      _ ≤ (g + q) * (g + q) := hamgm
      _ ≤ (2 * s) * (2 * s) := Nat.mul_le_mul hs hs
      _ = 4 * (s * s) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 4)

theorem natAbs_cast_real (x : Int) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.cast_negSucc]
    rw [abs_of_neg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])]; push_cast; ring

theorem normCeil52_sq_ge (x y : Int) :
    x.natAbs * x.natAbs + y.natAbs * y.natAbs ≤ normCeil52 x y * normCeil52 x y := by
  unfold normCeil52; dsimp only
  split_ifs with h0
  · simp only [Bool.and_eq_true, beq_iff_eq] at h0; simp [h0.1, h0.2]
  · exact newtonSqrtStep_sq_ge _ _ (newtonSqrtStep_pos (newtonSqrtStep_pos (newtonSqrtStep_pos (Nat.succ_pos _))))

theorem normFloor52_sq_le (x y : Int) :
    normFloor52 x y * normFloor52 x y ≤ x.natAbs * x.natAbs + y.natAbs * y.natAbs := by
  unfold normFloor52; dsimp only
  split_ifs with h0 h1 h2 <;> simp_all

theorem norm_toC_le_normCeil52 (x y : Int) :
    ‖toC (x, y)‖ ≤ (normCeil52 x y : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have hsq : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ (normCeil52 x y : ℝ) ^ 2 := by
    have hN : ((x.natAbs * x.natAbs + y.natAbs * y.natAbs : Nat) : ℝ) ≤
        ((normCeil52 x y * normCeil52 x y : Nat) : ℝ) := by exact_mod_cast normCeil52_sq_ge x y
    push_cast at hN
    nlinarith [show (x.natAbs : ℝ) ^ 2 = (x : ℝ) ^ 2 by rw [natAbs_cast_real, sq_abs],
               show (y.natAbs : ℝ) ^ 2 = (y : ℝ) ^ 2 by rw [natAbs_cast_real, sq_abs]]
  have hnsq : ‖toC (x, y)‖ ^ 2 ≤ ((normCeil52 x y : ℝ) / S_REAL) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toC_re, toC_im,
      show (x : ℝ) / S_REAL * ((x : ℝ) / S_REAL) + (y : ℝ) / S_REAL * ((y : ℝ) / S_REAL) =
        ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / S_REAL ^ 2 by ring,
      div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hS)]
    exact hsq
  nlinarith [norm_nonneg (toC (x, y)), show (0 : ℝ) ≤ (normCeil52 x y : ℝ) / S_REAL by positivity]

theorem normFloor52_le_norm_toC (x y : Int) :
    (normFloor52 x y : ℝ) / S_REAL ≤ ‖toC (x, y)‖ := by
  have hS := S_REAL_pos
  have hsq : (normFloor52 x y : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    have hN : ((normFloor52 x y * normFloor52 x y : Nat) : ℝ) ≤
        ((x.natAbs * x.natAbs + y.natAbs * y.natAbs : Nat) : ℝ) := by exact_mod_cast normFloor52_sq_le x y
    push_cast at hN
    nlinarith [show (x.natAbs : ℝ) ^ 2 = (x : ℝ) ^ 2 by rw [natAbs_cast_real, sq_abs],
               show (y.natAbs : ℝ) ^ 2 = (y : ℝ) ^ 2 by rw [natAbs_cast_real, sq_abs]]
  have hnsq : ((normFloor52 x y : ℝ) / S_REAL) ^ 2 ≤ ‖toC (x, y)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, toC_re, toC_im,
      show (x : ℝ) / S_REAL * ((x : ℝ) / S_REAL) + (y : ℝ) / S_REAL * ((y : ℝ) / S_REAL) =
        ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / S_REAL ^ 2 by ring,
      div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hS)]
    exact hsq
  nlinarith [norm_nonneg (toC (x, y)), show (0 : ℝ) ≤ (normFloor52 x y : ℝ) / S_REAL by positivity]

end ZhangZagierC82a
