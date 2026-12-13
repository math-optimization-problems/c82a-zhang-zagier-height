module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import ZhangZagierLB.LogEnergySign


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory

noncomputable def circleReflect (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else z / ((‖z‖ ^ 2 : ℝ) : ℂ)

noncomputable def trigPoly (a : ℕ → ℝ) (K : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 K, ((a k / (k : ℝ) : ℝ) : ℂ) * z ^ k

noncomputable def unitCirclePot (a : ℕ → ℝ) (K : ℕ) (z : ℂ) : ℝ :=
  a 0 * Real.posLog ‖z‖ - (trigPoly a K (circleReflect z)).re

noncomputable def cosineDensity (a : ℕ → ℝ) (K : ℕ) (θ : ℝ) : ℝ :=
  a 0 + 2 * ∑ k ∈ Finset.Icc 1 K, a k * Real.cos ((k : ℝ) * θ)

theorem continuous_cosineDensity (a : ℕ → ℝ) (K : ℕ) : Continuous (cosineDensity a K) := by
  unfold cosineDensity; fun_prop

noncomputable def scaleCircle (c : ℝ) (wc : WeightedCircle) : WeightedCircle where
  center := wc.center
  radius := wc.radius
  radius_pos := wc.radius_pos
  density := fun θ => c * wc.density θ
  cont := continuous_const.mul wc.cont

theorem evalWC_scaleCircle (c : ℝ) (wc : WeightedCircle) (f : ℂ → ℝ) :
    evalWC (scaleCircle c wc) f = c * evalWC wc f := by
  simp only [evalWC, scaleCircle, mul_assoc, intervalIntegral.integral_const_mul]
  ring

noncomputable def unitCircleWC (a : ℕ → ℝ) (K : ℕ) : WeightedCircle where
  center := 0
  radius := 1
  radius_pos := zero_lt_one
  density := cosineDensity a K
  cont := continuous_cosineDensity a K

noncomputable def shiftedCircleWC (a : ℕ → ℝ) (K : ℕ) : WeightedCircle where
  center := 1
  radius := 1
  radius_pos := zero_lt_one
  density := fun θ => cosineDensity a K (θ + π)
  cont := (continuous_cosineDensity a K).comp (continuous_id.add continuous_const)

noncomputable def signedNu (a : ℕ → ℝ) (K : ℕ) : List WeightedCircle :=
  [scaleCircle (2 * a 0)⁻¹ (unitCircleWC a K), scaleCircle (2 * a 0)⁻¹ (shiftedCircleWC a K)]

noncomputable def selfEnergy (a : ℕ → ℝ) (K : ℕ) : ℝ :=
  (-(∑ k ∈ Finset.Icc 1 K, a k ^ 2 / (k : ℝ)) +
    π⁻¹ * ∫ t in (0 : ℝ)..π, cosineDensity a K t * unitCirclePot a K (1 - circleMap 0 1 t)) / (2 * a 0)


theorem norm_circleReflect_le_one (z : ℂ) : ‖circleReflect z‖ ≤ 1 := by
  unfold circleReflect
  split_ifs with h
  · exact h
  · push Not at h
    have hz : 0 < ‖z‖ := lt_trans zero_lt_one h
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖),
      div_le_one (sq_pos_of_pos hz)]
    nlinarith

theorem circleReflect_eq_conj_inv {z : ℂ} (hz : 1 < ‖z‖) :
    circleReflect z = (starRingEnd ℂ z)⁻¹ := by
  unfold circleReflect
  simp only [not_le.mpr hz, ↓reduceIte]
  have hzc : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
  have hconj : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hzc
  have hmul : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hnormNe : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (lt_trans zero_lt_one hz)).ne'
  rw [div_eq_iff hnormNe, ← hmul]; field_simp [hconj]

theorem re_pow_circleReflect_eq_inv {z : ℂ} (hz : 1 < ‖z‖) (k : ℕ) :
    ((circleReflect z) ^ k).re = ((z⁻¹) ^ k).re := by
  rw [circleReflect_eq_conj_inv hz, ← map_inv₀ (starRingEnd ℂ), ← map_pow (starRingEnd ℂ),
    Complex.conj_re]

theorem circleReflect_conj (z : ℂ) : circleReflect (starRingEnd ℂ z) = starRingEnd ℂ (circleReflect z) := by
  unfold circleReflect; rw [Complex.norm_conj]; split_ifs <;> simp [map_div₀]

theorem trigPoly_conj (a : ℕ → ℝ) (K : ℕ) (z : ℂ) :
    trigPoly a K (starRingEnd ℂ z) = starRingEnd ℂ (trigPoly a K z) := by
  unfold trigPoly; rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, Complex.conj_ofReal, map_pow]

theorem unitCirclePot_conj (a : ℕ → ℝ) (K : ℕ) (z : ℂ) :
    unitCirclePot a K (starRingEnd ℂ z) = unitCirclePot a K z := by
  unfold unitCirclePot
  rw [Complex.norm_conj, circleReflect_conj, trigPoly_conj, Complex.conj_re]

private theorem norm_sub_sq_expand (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (u.re * v.re + u.im * v.im) + ‖v‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]; ring

private theorem dot_le_norm_mul (u v : ℂ) : u.re * v.re + u.im * v.im ≤ ‖u‖ * ‖v‖ := by
  have hsq : (u.re * v.re + u.im * v.im) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
  nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private theorem norm_reflect_mixed {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : 1 < ‖v‖) :
    ‖u - v / ((‖v‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖u - v‖ := by
  set nv : ℝ := ‖v‖ ^ 2
  have hvPos : 0 < ‖v‖ := lt_trans zero_lt_one hv
  have hnvPos : 0 < nv := sq_pos_of_pos hvPos
  set w : ℂ := v / (nv : ℂ)
  have hwNorm : ‖w‖ ^ 2 = nv⁻¹ := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnvPos.le, div_pow]
    dsimp only [nv]; field_simp [hvPos.ne']
  have hdotW : u.re * w.re + u.im * w.im = (u.re * v.re + u.im * v.im) / nv := by
    dsimp only [w]; rw [Complex.div_ofReal_re, Complex.div_ofReal_im]; ring
  have hdotLe : u.re * v.re + u.im * v.im ≤ ‖v‖ :=
    le_trans (dot_le_norm_mul u v) (mul_le_of_le_one_left hvPos.le hu)
  have hdiff : ‖u - v‖ ^ 2 - ‖u - w‖ ^ 2 =
      (nv - 1) * (nv - 2 * (u.re * v.re + u.im * v.im) + 1) / nv := by
    rw [norm_sub_sq_expand u v, norm_sub_sq_expand u w, hwNorm, hdotW]
    change (‖u‖ ^ 2 - 2 * (u.re * v.re + u.im * v.im) + nv) -
        (‖u‖ ^ 2 - 2 * ((u.re * v.re + u.im * v.im) / nv) + nv⁻¹) = _
    field_simp [hnvPos.ne']; ring
  have hnum1 : 0 ≤ nv - 1 := by dsimp only [nv]; nlinarith
  have hnum2 : 0 ≤ nv - 2 * (u.re * v.re + u.im * v.im) + 1 := by
    dsimp only [nv]; nlinarith [sq_nonneg (‖v‖ - 1)]
  have hsqLe : ‖u - w‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    have hnn := div_nonneg (mul_nonneg hnum1 hnum2) hnvPos.le
    linarith
  nlinarith [norm_nonneg (u - w), norm_nonneg (u - v)]

theorem norm_circleReflect_sub_le (w z : ℂ) : ‖circleReflect w - circleReflect z‖ ≤ ‖w - z‖ := by
  by_cases hw : ‖w‖ ≤ 1
  · by_cases hz : ‖z‖ ≤ 1
    · simp [circleReflect, hw, hz]
    · push Not at hz
      simpa [circleReflect, hw, not_le.mpr hz] using norm_reflect_mixed hw hz
  · push Not at hw
    by_cases hz : ‖z‖ ≤ 1
    · rw [norm_sub_rev (circleReflect w), norm_sub_rev w]
      simpa [circleReflect, hz, not_le.mpr hw] using norm_reflect_mixed hz hw
    · push Not at hz
      rw [circleReflect_eq_conj_inv hw, circleReflect_eq_conj_inv hz]
      have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hw)
      have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
      have hcw0 : starRingEnd ℂ w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw0
      have hcz0 : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
      have hsub : (starRingEnd ℂ w)⁻¹ - (starRingEnd ℂ z)⁻¹ =
          starRingEnd ℂ ((z - w) / (w * z)) := by
        rw [map_div₀, map_sub, map_mul]; field_simp [hcw0, hcz0]
      rw [hsub, Complex.norm_conj, norm_div, norm_mul, norm_sub_rev]
      exact div_le_self (norm_nonneg _) (by nlinarith)

private theorem posLog_diff_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.posLog y - Real.posLog x ≤ y - x := by
  change max 0 (Real.log y) - max 0 (Real.log x) ≤ y - x
  by_cases hy1 : y ≤ 1
  · rw [max_eq_left (Real.log_nonpos (le_trans hx hxy) hy1),
      max_eq_left (Real.log_nonpos hx (le_trans hxy hy1))]
    linarith
  · push Not at hy1
    have hyPos : 0 < y := lt_trans zero_lt_one hy1
    rw [max_eq_right (Real.log_nonneg hy1.le)]
    by_cases hx1 : x ≤ 1
    · rw [max_eq_left (Real.log_nonpos hx hx1), sub_zero]
      linarith [Real.log_le_sub_one_of_pos hyPos]
    · push Not at hx1
      have hxPos : 0 < x := lt_trans zero_lt_one hx1
      rw [max_eq_right (Real.log_nonneg hx1.le), ← Real.log_div hyPos.ne' hxPos.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hyPos hxPos)
      have hdiv : y / x - 1 ≤ y - x := by
        rw [show y / x - 1 = (y - x) / x by field_simp [hxPos.ne']]
        exact div_le_self (by linarith) hx1.le
      linarith

theorem abs_posLog_norm_sub_le (w z : ℂ) :
    |Real.posLog ‖w‖ - Real.posLog ‖z‖| ≤ ‖w - z‖ := by
  have hmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Real.posLog a ≤ Real.posLog b := by
    intro a b ha hab
    change max 0 (Real.log a) ≤ max 0 (Real.log b)
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact max_le_max_left 0 (Real.log_le_log (lt_of_le_of_ne ha (Ne.symm ha0)) hab)
  have hreal : |Real.posLog ‖w‖ - Real.posLog ‖z‖| ≤ |‖w‖ - ‖z‖| := by
    rcases le_total ‖w‖ ‖z‖ with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono (norm_nonneg w) hle)),
        abs_sub_comm ‖w‖ ‖z‖, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact posLog_diff_le_of_le (norm_nonneg w) hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono (norm_nonneg z) hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact posLog_diff_le_of_le (norm_nonneg z) hle
  exact le_trans hreal (abs_norm_sub_norm_le w z)

private theorem norm_pow_sub_le_unit {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ∀ k : ℕ, ‖u ^ k - v ^ k‖ ≤ (k : ℝ) * ‖u - v‖
  | 0 => by simp
  | n + 1 => by
      have ih := norm_pow_sub_le_unit hu hv n
      rw [show u ^ (n + 1) - v ^ (n + 1) = u * (u ^ n - v ^ n) + (u - v) * v ^ n by ring]
      calc ‖u * (u ^ n - v ^ n) + (u - v) * v ^ n‖
          ≤ ‖u‖ * ‖u ^ n - v ^ n‖ + ‖u - v‖ * ‖v‖ ^ n := by
            simpa [norm_mul, norm_pow] using norm_add_le (u * (u ^ n - v ^ n)) ((u - v) * v ^ n)
        _ ≤ 1 * ((n : ℝ) * ‖u - v‖) + ‖u - v‖ * 1 :=
            add_le_add (mul_le_mul hu ih (norm_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv) (norm_nonneg _))
        _ = ((n + 1 : ℕ) : ℝ) * ‖u - v‖ := by push_cast; ring

theorem unitCirclePot_lipschitz (a : ℕ → ℝ) (K : ℕ) (w z : ℂ) :
    |unitCirclePot a K w - unitCirclePot a K z| ≤
      (|a 0| + ∑ k ∈ Finset.Icc 1 K, |a k|) * ‖w - z‖ := by
  have hpLip : |(trigPoly a K (circleReflect w)).re - (trigPoly a K (circleReflect z)).re| ≤
      (∑ k ∈ Finset.Icc 1 K, |a k|) * ‖w - z‖ := by
    have habs : |(trigPoly a K (circleReflect w)).re - (trigPoly a K (circleReflect z)).re| ≤
        ‖trigPoly a K (circleReflect w) - trigPoly a K (circleReflect z)‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    refine le_trans habs ?_
    unfold trigPoly
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
    have hkPos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hk).1
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hkPos]
    calc |a k| / (k : ℝ) * ‖circleReflect w ^ k - circleReflect z ^ k‖
        ≤ |a k| / (k : ℝ) * ((k : ℝ) * ‖circleReflect w - circleReflect z‖) :=
          mul_le_mul_of_nonneg_left
            (norm_pow_sub_le_unit (norm_circleReflect_le_one w) (norm_circleReflect_le_one z) k)
            (by positivity)
      _ = |a k| * ‖circleReflect w - circleReflect z‖ := by field_simp [hkPos.ne']
      _ ≤ |a k| * ‖w - z‖ := mul_le_mul_of_nonneg_left (norm_circleReflect_sub_le w z) (abs_nonneg _)
  unfold unitCirclePot
  rw [show (a 0 * Real.posLog ‖w‖ - (trigPoly a K (circleReflect w)).re) -
        (a 0 * Real.posLog ‖z‖ - (trigPoly a K (circleReflect z)).re) =
      a 0 * (Real.posLog ‖w‖ - Real.posLog ‖z‖) -
        ((trigPoly a K (circleReflect w)).re - (trigPoly a K (circleReflect z)).re) by ring]
  calc |a 0 * (Real.posLog ‖w‖ - Real.posLog ‖z‖) -
          ((trigPoly a K (circleReflect w)).re - (trigPoly a K (circleReflect z)).re)|
      ≤ |a 0| * |Real.posLog ‖w‖ - Real.posLog ‖z‖| +
          |(trigPoly a K (circleReflect w)).re - (trigPoly a K (circleReflect z)).re| := by
        simpa [abs_mul] using abs_sub (a 0 * (Real.posLog ‖w‖ - Real.posLog ‖z‖))
          ((trigPoly a K (circleReflect w)).re - (trigPoly a K (circleReflect z)).re)
    _ ≤ |a 0| * ‖w - z‖ + (∑ k ∈ Finset.Icc 1 K, |a k|) * ‖w - z‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_posLog_norm_sub_le w z) (abs_nonneg _)) hpLip
    _ = (|a 0| + ∑ k ∈ Finset.Icc 1 K, |a k|) * ‖w - z‖ := by ring

theorem continuous_unitCirclePot (a : ℕ → ℝ) (K : ℕ) : Continuous (unitCirclePot a K) := by
  refine continuous_iff_continuousAt.mpr fun z => Metric.continuousAt_iff.mpr fun ε hε => ?_
  set M : ℝ := |a 0| + ∑ k ∈ Finset.Icc 1 K, |a k| + 1
  have hM : 0 < M := by
    have : 0 ≤ ∑ k ∈ Finset.Icc 1 K, |a k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [abs_nonneg (a 0)]
  refine ⟨ε / M, div_pos hε hM, fun w hw => ?_⟩
  rw [Real.dist_eq]; rw [Complex.dist_eq] at hw
  calc |unitCirclePot a K w - unitCirclePot a K z|
      ≤ (|a 0| + ∑ k ∈ Finset.Icc 1 K, |a k|) * ‖w - z‖ := unitCirclePot_lipschitz a K w z
    _ ≤ M * ‖w - z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hw hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

end ZhangZagierC82a
