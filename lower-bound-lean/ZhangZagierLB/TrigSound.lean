module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import ZhangZagierLB.LogSound
import ZhangZagierLB.CirclePotential


@[expose] public section

namespace ZhangZagierC82a

open Real Complex


private theorem exp_mul_I_taylor22_bound {θ : ℝ} (hθ : |θ| ≤ 8 / 5) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) -
      (((∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) +
       ((∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) *
         Complex.I)‖ ≤ 1 / S_REAL := by
  have hnorm : ‖(θ : ℂ) * Complex.I‖ ≤ 8 / 5 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hθ
  have hexp := Complex.exp_bound' (x := (θ : ℂ) * Complex.I) (n := 22)
    (show ‖(θ : ℂ) * Complex.I‖ / ((Nat.succ 22 : ℕ) : ℝ) ≤ 1 / 2 by
      rw [show ((Nat.succ 22 : ℕ) : ℝ) = 23 by norm_num]; linarith)
  have hsumEq :
      ∑ m ∈ Finset.range 22, ((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      (((∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) +
       ((∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) *
         Complex.I) := by
    have hpair : ∑ m ∈ Finset.range 22, ((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
        ∑ k ∈ Finset.range 11,
          (((θ : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ) +
           ((θ : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)) := by
      norm_num [Finset.sum_range_succ]; ring
    rw [hpair, Finset.sum_add_distrib, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]; push_cast; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, pow_succ Complex.I (2 * k), pow_mul Complex.I 2 k, Complex.I_sq]; push_cast; ring
  rw [← hsumEq]
  have hpow : ‖(θ : ℂ) * Complex.I‖ ^ 22 ≤ (8 / 5 : ℝ) ^ 22 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 22
  have hnum : (8 / 5 : ℝ) ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 ≤ 1 / S_REAL := by
    rw [S_REAL_eq]; norm_num [Nat.factorial]
  calc ‖Complex.exp ((θ : ℂ) * Complex.I) - ∑ m ∈ Finset.range 22, ((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖
      ≤ ‖(θ : ℂ) * Complex.I‖ ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 := hexp
    _ ≤ (8 / 5 : ℝ) ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 := by
        nlinarith [div_le_div_of_nonneg_right hpow (show (0 : ℝ) ≤ ((22 : ℕ).factorial : ℝ) by positivity)]
    _ ≤ 1 / S_REAL := hnum

theorem sinCosSmall52_tight_sound {θ : ℝ} {t : FpInterval} (ht : t.contains θ) (hθ : |θ| ≤ 8 / 5) :
    let cs := sinCosSmall52 t
    (⟨cs.1.lo + 31, cs.1.hi - 31⟩ : FpInterval).contains (Real.cos θ) ∧
    (⟨cs.2.lo + 31, cs.2.hi - 31⟩ : FpInterval).contains (Real.sin θ) := by
  have hS := S_REAL_pos
  have ht2 : (t.mul t).contains (θ * θ) := FpInterval.mul_contains ht ht
  have hone : (FpInterval.point SCALE_INT).contains 1 := by
    simp only [FpInterval.contains, FpInterval.point, SCALE_INT_cast, div_self hS.ne']; exact ⟨le_rfl, le_rfl⟩
  have hstep : ∀ (m : Nat) (acc : FpInterval) (v : ℝ), 2 ≤ m → acc.contains v →
      (FpInterval.sub (FpInterval.point SCALE_INT)
        ⟨intDivFloor ((t.mul t).mul acc).lo (m * (m - 1)),
         intDivCeil ((t.mul t).mul acc).hi (m * (m - 1))⟩).contains
        (1 - θ * θ * v / ((m * (m - 1) : Nat) : ℝ)) := fun m acc v hm hacc => by
    have hdPos : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
    have hdR : (0 : ℝ) < ((m * (m - 1) : Nat) : ℝ) := Nat.cast_pos.mpr hdPos
    have hprod := FpInterval.mul_contains ht2 hacc
    refine FpInterval.sub_contains hone ⟨?_, ?_⟩
    · have hfl := (div_le_div_iff_of_pos_right hS).mpr (intDivFloor_le_real ((t.mul t).mul acc).lo hdPos)
      rw [show (((t.mul t).mul acc).lo : ℝ) / ((m * (m - 1) : Nat) : ℝ) / S_REAL =
          (((t.mul t).mul acc).lo : ℝ) / S_REAL / ((m * (m - 1) : Nat) : ℝ) by ring] at hfl
      exact le_trans hfl (div_le_div_of_nonneg_right hprod.1 hdR.le)
    · have hcl := (div_le_div_iff_of_pos_right hS).mpr (real_le_intDivCeil ((t.mul t).mul acc).hi hdPos)
      rw [show (((t.mul t).mul acc).hi : ℝ) / ((m * (m - 1) : Nat) : ℝ) / S_REAL =
          (((t.mul t).mul acc).hi : ℝ) / S_REAL / ((m * (m - 1) : Nat) : ℝ) by ring] at hcl
      exact le_trans (div_le_div_of_nonneg_right hprod.2 hdR.le) hcl
  have hcosHorner : (trigHornerLoop (t.mul t) 10 20 (FpInterval.point SCALE_INT)).contains
      (∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    have h0 := hstep 20 _ 1 (by omega) hone
    have h1 := hstep 18 _ _ (by omega) h0
    have h2 := hstep 16 _ _ (by omega) h1
    have h3 := hstep 14 _ _ (by omega) h2
    have h4 := hstep 12 _ _ (by omega) h3
    have h5 := hstep 10 _ _ (by omega) h4
    have h6 := hstep 8 _ _ (by omega) h5
    have h7 := hstep 6 _ _ (by omega) h6
    have h8 := hstep 4 _ _ (by omega) h7
    have h9 := hstep 2 _ _ (by omega) h8
    have hval : 1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ *
        (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * 1 / ((20 * (20 - 1) : Nat) : ℝ)) /
          ((18 * (18 - 1) : Nat) : ℝ)) / ((16 * (16 - 1) : Nat) : ℝ)) / ((14 * (14 - 1) : Nat) : ℝ)) /
          ((12 * (12 - 1) : Nat) : ℝ)) / ((10 * (10 - 1) : Nat) : ℝ)) / ((8 * (8 - 1) : Nat) : ℝ)) /
          ((6 * (6 - 1) : Nat) : ℝ)) / ((4 * (4 - 1) : Nat) : ℝ)) / ((2 * (2 - 1) : Nat) : ℝ) =
        ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    simpa only [trigHornerLoop, evalStrictIvl_eq, hval] using h9
  have hsinHorner : (t.mul (trigHornerLoop (t.mul t) 10 21 (FpInterval.point SCALE_INT))).contains
      (∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
    have h0 := hstep 21 _ 1 (by omega) hone
    have h1 := hstep 19 _ _ (by omega) h0
    have h2 := hstep 17 _ _ (by omega) h1
    have h3 := hstep 15 _ _ (by omega) h2
    have h4 := hstep 13 _ _ (by omega) h3
    have h5 := hstep 11 _ _ (by omega) h4
    have h6 := hstep 9 _ _ (by omega) h5
    have h7 := hstep 7 _ _ (by omega) h6
    have h8 := hstep 5 _ _ (by omega) h7
    have h9 := hstep 3 _ _ (by omega) h8
    have h10 := FpInterval.mul_contains ht h9
    have hval : θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ *
        (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * (1 - θ * θ * 1 / ((21 * (21 - 1) : Nat) : ℝ)) /
          ((19 * (19 - 1) : Nat) : ℝ)) / ((17 * (17 - 1) : Nat) : ℝ)) / ((15 * (15 - 1) : Nat) : ℝ)) /
          ((13 * (13 - 1) : Nat) : ℝ)) / ((11 * (11 - 1) : Nat) : ℝ)) / ((9 * (9 - 1) : Nat) : ℝ)) /
          ((7 * (7 - 1) : Nat) : ℝ)) / ((5 * (5 - 1) : Nat) : ℝ)) / ((3 * (3 - 1) : Nat) : ℝ)) =
        ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]; ring
    simpa only [trigHornerLoop, evalStrictIvl_eq, hval] using h10
  have hexpB := exp_mul_I_taylor22_bound hθ
  have hcosErr : |Real.cos θ - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤
      1 / S_REAL := by
    have h := le_trans (Complex.abs_re_le_norm _) hexpB
    rw [Complex.sub_re, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero,
      Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero] at h
    exact h
  have hsinErr : |Real.sin θ - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * θ ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤
      1 / S_REAL := by
    have h := le_trans (Complex.abs_im_le_norm _) hexpB
    rw [Complex.sub_im, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_I_im, Complex.sin_ofReal_re, zero_add,
      Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at h
    exact h
  rcases abs_le.mp hcosErr with ⟨hc1, hc2⟩
  rcases abs_le.mp hsinErr with ⟨hs1, hs2⟩
  unfold sinCosSmall52; simp only [evalStrictIvl_eq]
  have h31_32 : (31 : ℝ) / S_REAL - 32 / S_REAL = -(1 / S_REAL) := by ring
  constructor
  · refine ⟨?_, ?_⟩ <;> simp only [FpInterval.contains] at hcosHorner ⊢ <;> push_cast
    · rw [add_div, sub_div]; linarith [hcosHorner.1, h31_32]
    · rw [sub_div, add_div]; linarith [hcosHorner.2, h31_32]
  · refine ⟨?_, ?_⟩ <;> simp only [FpInterval.contains] at hsinHorner ⊢ <;> push_cast
    · rw [add_div, sub_div]; linarith [hsinHorner.1, h31_32]
    · rw [sub_div, add_div]; linarith [hsinHorner.2, h31_32]

theorem sinCosSmall52_sound {θ : ℝ} {t : FpInterval} (ht : t.contains θ) (hθ : |θ| ≤ 8 / 5) :
    (sinCosSmall52 t).1.contains (Real.cos θ) ∧ (sinCosSmall52 t).2.contains (Real.sin θ) := by
  have hS := S_REAL_pos
  rcases sinCosSmall52_tight_sound ht hθ with ⟨hc, hs⟩
  unfold FpInterval.contains at hc hs ⊢
  constructor <;> constructor <;> push_cast at hc hs ⊢
  · rw [add_div] at hc; linarith [hc.1, show (0 : ℝ) ≤ 31 / S_REAL by positivity]
  · rw [sub_div] at hc; linarith [hc.2, show (0 : ℝ) ≤ 31 / S_REAL by positivity]
  · rw [add_div] at hs; linarith [hs.1, show (0 : ℝ) ≤ 31 / S_REAL by positivity]
  · rw [sub_div] at hs; linarith [hs.2, show (0 : ℝ) ≤ 31 / S_REAL by positivity]


noncomputable def cubicLog (x : ℝ) : ℝ := x - x ^ 2 / 2 + x ^ 3 / 3

theorem cubicLog_mono {x y : ℝ} (hxy : x ≤ y) : cubicLog x ≤ cubicLog y := by
  unfold cubicLog
  have hfac : (y - y ^ 2 / 2 + y ^ 3 / 3) - (x - x ^ 2 / 2 + x ^ 3 / 3) =
      (y - x) * (((y + x) / 2 - 1 / 2) ^ 2 + (y - x) ^ 2 / 12 + 3 / 4) := by ring
  nlinarith [show (0 : ℝ) ≤ ((y + x) / 2 - 1 / 2) ^ 2 + (y - x) ^ 2 / 12 + 3 / 4 by positivity]

theorem log_one_add_le_cubicLog {u : ℝ} (hu : -1 < u) : Real.log (1 + u) ≤ cubicLog u := by
  let h : ℝ → ℝ := fun x => cubicLog x - Real.log (1 + x)
  have hderiv : ∀ x : ℝ, -1 < x → HasDerivAt h (x ^ 3 / (1 + x)) x := fun x hx => by
    have h1px : 0 < 1 + x := by linarith
    have hc : HasDerivAt cubicLog (1 - x + x ^ 2) x := by
      unfold cubicLog
      exact ((hasDerivAt_id x).sub (by convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring)).add
        (by convert (hasDerivAt_pow 3 x).div_const 3 using 1; ring)
    have hl : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1px.ne'
    convert hc.sub hl using 1; field_simp [h1px.ne']; ring
  have h0 : h 0 = 0 := by simp [h, cubicLog]
  rcases le_total 0 u with hu0 | hu0
  · have hm : MonotoneOn h (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x (by linarith [(interior_subset hx).1])).deriv]
          exact div_nonneg (pow_nonneg (interior_subset hx).1 3) (by linarith [(interior_subset hx).1]))
    have := hm ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0; rw [h0] at this; dsimp only [h] at this; linarith
  · have ha : AntitoneOn h (Set.Icc u 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx => (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x (by linarith [(interior_subset hx).1])).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [(interior_subset hx).2, sq_nonneg x])
            (by linarith [(interior_subset hx).1]))
    have := ha ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0; rw [h0] at this; dsimp only [h] at this; linarith


theorem checkCubicHalfSide_sound {sgn g0 g1 g2 g3 rem target : Int}
    (hsgn : sgn = -1 ∨ sgn = 1)
    (hok : checkCubicHalfSide sgn g0 g1 g2 g3 rem target = true)
    {w : ℝ} (hw1 : -1 ≤ w) (hw2 : w ≤ 1) :
    (target : ℝ) + (rem : ℝ) ≤
      (g0 : ℝ) + (g1 : ℝ) * (((sgn : ℝ) + w) / 4) +
      (g2 : ℝ) * (((sgn : ℝ) + w) / 4) ^ 2 +
      (g3 : ℝ) * (((sgn : ℝ) + w) / 4) ^ 3 := by
  unfold checkCubicHalfSide at hok; dsimp only at hok
  set b0 : Int := 64 * g0 + 16 * sgn * g1 + 4 * g2 + sgn * g3
  set b1 : Int := 16 * g1 + 8 * sgn * g2 + 3 * g3
  set b2 : Int := 4 * g2 + 3 * sgn * g3
  set err64 : Int := Int.ofNat g3.natAbs
  set floor64 : Int := 64 * (target + rem) + err64
  have hsgn2 : (sgn : ℝ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn3 : (sgn : ℝ) ^ 3 = (sgn : ℝ) := by rcases hsgn with rfl | rfl <;> norm_num
  have hexp : 64 * ((g0 : ℝ) + (g1 : ℝ) * (((sgn : ℝ) + w) / 4) +
      (g2 : ℝ) * (((sgn : ℝ) + w) / 4) ^ 2 + (g3 : ℝ) * (((sgn : ℝ) + w) / 4) ^ 3) =
      (b0 : ℝ) + (b1 : ℝ) * w + (b2 : ℝ) * w ^ 2 + (g3 : ℝ) * w ^ 3 := by
    dsimp only [b0, b1, b2]; push_cast
    linear_combination ((g2 : ℝ) * 4 + (g3 : ℝ) * 3 * w) * hsgn2 + (g3 : ℝ) * hsgn3
  have herr : -(err64 : ℝ) ≤ (g3 : ℝ) * w ^ 3 := by
    have hw3 : |w ^ 3| ≤ 1 := by
      rw [abs_pow]; nlinarith [abs_le.mpr ⟨hw1, hw2⟩, sq_nonneg |w|, abs_nonneg w]
    have hg3 : |(g3 : ℝ)| = (err64 : ℝ) := by simp only [err64]; exact (natAbs_cast_real g3).symm
    exact (abs_le.mp (by rw [abs_mul, hg3]; nlinarith [abs_nonneg (g3 : ℝ)])).1
  have hqGe : (floor64 : ℝ) ≤ (b0 : ℝ) + (b1 : ℝ) * w + (b2 : ℝ) * w ^ 2 := by
    by_cases hend : floor64 ≤ b0 - b1 + b2 ∧ floor64 ≤ b0 + b1 + b2
    · rw [decide_eq_true hend] at hok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hL : (floor64 : ℝ) ≤ (b0 : ℝ) - (b1 : ℝ) + (b2 : ℝ) := by exact_mod_cast hend.1
      have hR : (floor64 : ℝ) ≤ (b0 : ℝ) + (b1 : ℝ) + (b2 : ℝ) := by exact_mod_cast hend.2
      by_cases hb2 : b2 ≤ 0
      · have hb2R : (b2 : ℝ) ≤ 0 := Int.cast_nonpos.mpr hb2
        have hlin := add_le_add
          (mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ (1 - w) / 2 by linarith))
          (mul_le_mul_of_nonneg_left hR (show (0 : ℝ) ≤ (1 + w) / 2 by linarith))
        nlinarith [show w ^ 2 ≤ 1 by nlinarith]
      · simp only [hb2, ↓reduceIte] at hok
        have hb2Pos : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast (show 0 < b2 by omega)
        by_cases hvert : Int.ofNat b1.natAbs ≥ 2 * b2
        · have habs : 2 * (b2 : ℝ) ≤ |(b1 : ℝ)| := by
            have hc : (Int.ofNat b1.natAbs : ℝ) = |(b1 : ℝ)| := by simp
            rw [← hc]; exact_mod_cast hvert
          rcases le_total 0 (b1 : ℝ) with hb1 | hb1
          · rw [abs_of_nonneg hb1] at habs
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ w + 1 by linarith)
              (show (0 : ℝ) ≤ (b1 : ℝ) + (b2 : ℝ) * (w - 1) by nlinarith)]
          · rw [abs_of_nonpos hb1] at habs
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - w by linarith)
              (show (0 : ℝ) ≤ -(b1 : ℝ) - (b2 : ℝ) * (w + 1) by nlinarith)]
        · simp only [hvert, ↓reduceIte] at hok
          have hdisc : (b1 : ℝ) ^ 2 ≤ 4 * (b2 : ℝ) * ((b0 : ℝ) - (floor64 : ℝ)) := by
            have hZ : ((b1 * b1 : Int) : ℝ) ≤ ((4 * b2 * (b0 - floor64) : Int) : ℝ) := by
              exact_mod_cast of_decide_eq_true hok
            push_cast at hZ; linarith
          nlinarith [sq_nonneg (2 * (b2 : ℝ) * w + (b1 : ℝ))]
    · rw [decide_eq_false hend] at hok; simp at hok
  have hcast : (floor64 : ℝ) = 64 * ((target : ℝ) + (rem : ℝ)) + (err64 : ℝ) := by
    dsimp only [floor64]; push_cast; ring
  linarith

theorem checkCubicMin52_sound {g0 g1 g2 g3 rem target : Int}
    (hok : checkCubicMin52 g0 g1 g2 g3 rem target = true)
    {u : ℝ} (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2) :
    (target : ℝ) / S_REAL ≤
      ((g0 : ℝ) + (g1 : ℝ) * u + (g2 : ℝ) * u ^ 2 + (g3 : ℝ) * u ^ 3 - (rem : ℝ)) / S_REAL := by
  rw [div_le_div_iff_of_pos_right S_REAL_pos]
  rcases Bool.and_eq_true_iff.mp hok with ⟨hL, hR⟩
  rcases le_total u 0 with hu0 | hu0
  · have h := checkCubicHalfSide_sound (Or.inl rfl) hL (w := 4 * u + 1) (by linarith) (by linarith)
    rw [show (((-1 : Int) : ℝ) + (4 * u + 1)) / 4 = u by push_cast; ring] at h; linarith
  · have h := checkCubicHalfSide_sound (Or.inr rfl) hR (w := 4 * u - 1) (by linarith) (by linarith)
    rw [show (((1 : Int) : ℝ) + (4 * u - 1)) / 4 = u by push_cast; ring] at h; linarith

end ZhangZagierC82a
