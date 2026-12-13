module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import ZhangZagierLB.InversionPotential


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory Filter Topology

theorem integral_cos_int (m : ℤ) (hm : m ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * θ) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * π) (f := Real.cos) hmR
  rw [smul_eq_mul, mul_zero, integral_cos] at h
  have hsin : Real.sin ((m : ℝ) * (2 * π)) = 0 := by
    rw [show (m : ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring]
    exact Real.sin_int_mul_pi (2 * m)
  rw [h, hsin, Real.sin_zero, sub_self, mul_zero]

theorem integral_sin_int (m : ℤ) (hm : m ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.sin ((m : ℝ) * θ) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * π) (f := Real.sin) hmR
  rw [smul_eq_mul, mul_zero, integral_sin] at h
  have hcos : Real.cos ((m : ℝ) * (2 * π)) = 1 := by
    rw [show (m : ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring,
      Real.cos_int_mul_pi, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  rw [h, hcos, Real.cos_zero, sub_self, mul_zero]

theorem integral_cos_cos (k m : ℕ) (hk : 0 < k) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ) =
      if k = m then π else 0 := by
  have hprod : ∀ θ : ℝ, Real.cos ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos (((k : ℤ) - (m : ℤ) : ℤ) * θ) +
        Real.cos (((k : ℤ) + (m : ℤ) : ℤ) * θ)) := fun θ => by
    push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [hprod, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun θ => Real.cos (((k : ℤ) - (m : ℤ) : ℤ) * θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => Real.cos (((k : ℤ) + (m : ℤ) : ℤ) * θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, integral_cos_int ((k : ℤ) + (m : ℤ)) (by omega), add_zero]
  split_ifs with heq
  · subst heq; simp [intervalIntegral.integral_const, smul_eq_mul]
  · rw [integral_cos_int _ (by omega), mul_zero]

theorem integral_cos_sin (k m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ) = 0 := by
  have hprod : ∀ θ : ℝ, Real.cos ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.sin (((m : ℤ) + (k : ℤ) : ℤ) * θ) +
        Real.sin (((m : ℤ) - (k : ℤ) : ℤ) * θ)) := fun θ => by
    push_cast; rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring
  simp_rw [hprod, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun θ => Real.sin (((m : ℤ) + (k : ℤ) : ℤ) * θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => Real.sin (((m : ℤ) - (k : ℤ) : ℤ) * θ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2]
  have hz : ∀ n : ℤ, ∫ θ in (0 : ℝ)..(2 * π), Real.sin ((n : ℝ) * θ) = 0 := fun n => by
    by_cases hn : n = 0
    · simp [hn]
    · exact integral_sin_int n hn
  rw [hz, hz, add_zero, mul_zero]

private theorem poisson_cos_log_interior {k : ℕ} (hk : 0 < k) {w : ℂ} (hw : ‖w‖ < 1) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
      (2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖w - circleMap 0 1 θ‖ =
      -(w ^ k).re / (k : ℝ) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  let F : ℕ → ℝ → ℝ := fun n θ =>
    (2 * Real.cos ((k : ℝ) * θ)) * ((w * Complex.exp (-(θ : ℂ) * Complex.I)) ^ n / (n : ℂ)).re
  let f : ℝ → ℝ := fun θ => -(2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖w - circleMap 0 1 θ‖
  let bound : ℕ → ℝ → ℝ := fun n _ => 2 * ‖w‖ ^ n
  have hexpNorm : ∀ θ : ℝ, ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := fun θ => by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hFMeas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n =>
    (by dsimp only [F]; fun_prop : Continuous (F n)).aestronglyMeasurable
  have hBound : ∀ n : ℕ, ∀ᵐ θ ∂μ, ‖F n θ‖ ≤ bound n θ := fun n =>
    Filter.Eventually.of_forall fun θ => by
      dsimp only [F, bound]; rw [Real.norm_eq_abs, abs_mul]
      have h1 : |2 * Real.cos ((k : ℝ) * θ)| ≤ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        linarith [Real.abs_cos_le_one ((k : ℝ) * θ)]
      have h2 : |((w * Complex.exp (-(θ : ℂ) * Complex.I)) ^ n / (n : ℂ)).re| ≤ ‖w‖ ^ n := by
        refine le_trans (Complex.abs_re_le_norm _) ?_
        rw [norm_div, norm_pow, norm_mul, hexpNorm, mul_one, Complex.norm_natCast]
        by_cases hn0 : n = 0
        · simp [hn0]
        · exact div_le_self (pow_nonneg (norm_nonneg w) n)
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0)
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hGeom : Summable (fun n : ℕ => 2 * ‖w‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left 2
  have hLim : ∀ᵐ θ ∂μ, HasSum (fun n : ℕ => F n θ) (f θ) :=
    Filter.Eventually.of_forall fun θ => by
      set u : ℂ := w * Complex.exp (-(θ : ℂ) * Complex.I)
      have huLt : ‖u‖ < 1 := by dsimp only [u]; rw [norm_mul, hexpNorm θ, mul_one]; exact hw
      have hsR := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log huLt)
      simp only [Complex.reCLM_apply] at hsR
      have hlogEq : (-Complex.log (1 - u)).re = -Real.log ‖w - circleMap 0 1 θ‖ := by
        rw [Complex.neg_re, Complex.log_re]; congr 2
        have hcm : w - circleMap 0 1 θ = -(Complex.exp ((θ : ℂ) * Complex.I) * (1 - u)) := by
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, u]
          have hinv : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
            rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring,
              Complex.exp_zero]
          calc w - Complex.exp ((θ : ℂ) * Complex.I)
              = -(Complex.exp ((θ : ℂ) * Complex.I) -
                  (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) * w) := by
                rw [hinv, one_mul]; ring
            _ = -(Complex.exp ((θ : ℂ) * Complex.I) * (1 - w * Complex.exp (-(θ : ℂ) * Complex.I))) := by ring
        rw [hcm, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [hlogEq] at hsR
      convert hsR.mul_left (2 * Real.cos ((k : ℝ) * θ)) using 1
      dsimp only [f]; ring
  have hSumInt := MeasureTheory.hasSum_integral_of_dominated_convergence bound hFMeas hBound
    (Eventually.of_forall fun _ => hGeom) (integrable_const (μ := μ) (∑' n : ℕ, 2 * ‖w‖ ^ n)) hLim
  have hTerm : ∀ n : ℕ, ∫ θ : ℝ, F n θ ∂μ = if n = k then 2 * π * ((w ^ k).re / (k : ℝ)) else 0 := by
    intro n
    rw [show ∫ θ : ℝ, F n θ ∂μ = ∫ θ in (0 : ℝ)..(2 * π), F n θ from
      (intervalIntegral.integral_of_le h2pi.le).symm]
    by_cases hn0 : n = 0
    · subst hn0; simp [F, hk.ne]
    · have hRe : ∀ θ : ℝ, ((w * Complex.exp (-(θ : ℂ) * Complex.I)) ^ n / (n : ℂ)).re =
          ((w ^ n).re * Real.cos ((n : ℝ) * θ) + (w ^ n).im * Real.sin ((n : ℝ) * θ)) / (n : ℝ) := fun θ => by
        rw [mul_pow, ← Complex.exp_nat_mul,
          show (n : ℂ) * (-(θ : ℂ) * Complex.I) = ((-(n * θ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, show ((n : ℂ) : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
          Complex.div_ofReal_re, Complex.mul_re]
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg]
        ring
      have hRew : ∀ θ : ℝ, F n θ =
          (2 * (w ^ n).re / (n : ℝ)) * (Real.cos ((k : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) +
          (2 * (w ^ n).im / (n : ℝ)) * (Real.cos ((k : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) := fun θ => by
        dsimp only [F]; rw [hRe θ]; ring
      simp_rw [hRew]
      have hi1 : IntervalIntegrable (fun θ => (2 * (w ^ n).re / (n : ℝ)) *
          (Real.cos ((k : ℝ) * θ) * Real.cos ((n : ℝ) * θ))) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ => (2 * (w ^ n).im / (n : ℝ)) *
          (Real.cos ((k : ℝ) * θ) * Real.sin ((n : ℝ) * θ))) volume 0 (2 * π) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_sin, mul_zero, add_zero,
        integral_cos_cos k n hk]
      by_cases hnk : n = k
      · subst hnk; simp; ring
      · simp [hnk, Ne.symm hnk]
  have hEq : ∫ θ : ℝ, f θ ∂μ = 2 * π * ((w ^ k).re / (k : ℝ)) :=
    hSumInt.unique (by simp_rw [hTerm]; exact hasSum_ite_eq k _)
  rw [show ∫ θ : ℝ, f θ ∂μ = ∫ θ in (0 : ℝ)..(2 * π), f θ from
    (intervalIntegral.integral_of_le h2pi.le).symm] at hEq
  have hfNeg : ∫ θ in (0 : ℝ)..(2 * π), f θ =
      -∫ θ in (0 : ℝ)..(2 * π), (2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖w - circleMap 0 1 θ‖ := by
    simp_rw [show ∀ θ, f θ = -((2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖w - circleMap 0 1 θ‖) from
      fun _ => by dsimp only [f]; ring, intervalIntegral.integral_neg]
  rw [hfNeg] at hEq
  have hNeg : ∫ θ in (0 : ℝ)..(2 * π), (2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖w - circleMap 0 1 θ‖ =
      -(2 * π * ((w ^ k).re / (k : ℝ))) := by linarith
  rw [hNeg]; field_simp [h2pi.ne']

private theorem radial_circle_dist_ge {z : ℂ} (hz1 : ‖z‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    Real.sqrt r * ‖z - circleMap 0 1 θ‖ ≤ ‖(r : ℂ) * z - circleMap 0 1 θ‖ := by
  set e := circleMap 0 1 θ
  have he1 : ‖e‖ = 1 := by simp [e, circleMap]
  have hsq : r * ‖z - e‖ ^ 2 ≤ ‖(r : ℂ) * z - e‖ ^ 2 := by
    have hexp : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a.re * b.re + a.im * b.im) := fun a b => by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    have h1 := hexp z e
    have h2 := hexp ((r : ℂ) * z) e
    have hrz : ‖(r : ℂ) * z‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hz1, mul_one]
    have hdot : ((r : ℂ) * z).re * e.re + ((r : ℂ) * z).im * e.im =
        r * (z.re * e.re + z.im * e.im) := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hz1, he1] at h1
    rw [hrz, he1, hdot] at h2
    nlinarith [sq_nonneg (1 - r)]
  have hLHS : (Real.sqrt r * ‖z - e‖) ^ 2 = r * ‖z - e‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hr0]
  nlinarith [mul_nonneg (Real.sqrt_nonneg r) (norm_nonneg (z - e)), norm_nonneg ((r : ℂ) * z - e)]

theorem poisson_cos_log_circle {k : ℕ} (hk : 0 < k) (z : ℂ) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
      (2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖ =
      -((circleReflect z) ^ k).re / (k : ℝ) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · rw [show circleReflect z = z by simp [circleReflect, hlt.le]]
    exact poisson_cos_log_interior hk hlt
  · rw [show circleReflect z = z by simp [circleReflect, heq.le]]
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
    have : IsFiniteMeasure μ :=
      isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    let rn : ℕ → ℝ := fun n => 1 - ((n + 2 : ℝ))⁻¹
    have hrnLo : ∀ n : ℕ, (1 / 2 : ℝ) ≤ rn n := fun n => by
      dsimp only [rn]
      have := inv_anti₀ (by positivity : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ n + 2)
      linarith
    have hrnLt : ∀ n : ℕ, rn n < 1 := fun n => by
      dsimp only [rn]; linarith [show (0 : ℝ) < ((n + 2 : ℝ))⁻¹ by positivity]
    have hrnTend : Tendsto rn atTop (𝓝 1) := by
      have htop : Tendsto (fun n : ℕ => (n + 2 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp htop)
    let Gn : ℕ → ℝ → ℝ := fun n θ =>
      (2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖((rn n : ℂ) * z) - circleMap 0 1 θ‖
    let G0 : ℝ → ℝ := fun θ => (2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖
    let dom : ℝ → ℝ := fun θ => 2 * (Real.log 2 + |Real.log ‖z - circleMap 0 1 θ‖|)
    have hDomInt : Integrable dom μ := by
      have hlog : Integrable (fun θ => Real.log ‖circleMap 0 1 θ - z‖) μ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mp
          (by simpa [CircleIntegrable] using circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (r := 1) (a := z))
      have hrev : Integrable (fun θ => |Real.log ‖z - circleMap 0 1 θ‖|) μ := by
        simpa [Real.norm_eq_abs, norm_sub_rev] using hlog.norm
      exact ((integrable_const (Real.log 2)).add hrev).const_mul 2
    have hGnMeas : ∀ n : ℕ, AEStronglyMeasurable (Gn n) μ := fun n => by
      refine Measurable.aestronglyMeasurable ?_
      have hc : Continuous (fun θ : ℝ => ((rn n : ℂ) * z) - circleMap 0 1 θ) :=
        continuous_const.sub (continuous_circleMap 0 1)
      exact (by fun_prop : Continuous fun θ => 2 * Real.cos ((k : ℝ) * θ)).measurable.mul
        (Real.measurable_log.comp hc.norm.measurable)
    have hGnBound : ∀ n : ℕ, ∀ᵐ θ ∂μ, ‖Gn n θ‖ ≤ dom θ := fun n => by
      have hae := ae_circleMap_ne z
      rw [Set.uIoc_of_le h2pi.le] at hae
      filter_upwards [hae] with θ hne
      have hdPos : 0 < ‖z - circleMap 0 1 θ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
      have hr0 : 0 < rn n := lt_of_lt_of_le (by positivity) (hrnLo n)
      have hloHalf : Real.sqrt (1 / 2) * ‖z - circleMap 0 1 θ‖ ≤ ‖((rn n : ℂ) * z) - circleMap 0 1 θ‖ :=
        le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hrnLo n)) (norm_nonneg _))
          (radial_circle_dist_ge heq hr0.le θ)
      have hhi2 : ‖((rn n : ℂ) * z) - circleMap 0 1 θ‖ ≤ 2 := by
        calc ‖((rn n : ℂ) * z) - circleMap 0 1 θ‖
            ≤ ‖(rn n : ℂ) * z‖ + ‖circleMap 0 1 θ‖ := norm_sub_le _ _
          _ = rn n * ‖z‖ + 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]; simp [circleMap]
          _ ≤ 2 := by rw [heq]; linarith [hrnLt n]
      have hposLhs : 0 < Real.sqrt (1 / 2) * ‖z - circleMap 0 1 θ‖ := by positivity
      have hlogHi : Real.log ‖((rn n : ℂ) * z) - circleMap 0 1 θ‖ ≤ Real.log 2 :=
        Real.log_le_log (lt_of_lt_of_le hposLhs hloHalf) hhi2
      have hlogLo : -Real.log 2 + Real.log ‖z - circleMap 0 1 θ‖ ≤
          Real.log ‖((rn n : ℂ) * z) - circleMap 0 1 θ‖ := by
        have hl := Real.log_le_log hposLhs hloHalf
        rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' hdPos.ne',
          Real.log_sqrt (by positivity), one_div, Real.log_inv] at hl
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      have habsLog : |Real.log ‖((rn n : ℂ) * z) - circleMap 0 1 θ‖| ≤
          Real.log 2 + |Real.log ‖z - circleMap 0 1 θ‖| :=
        abs_le.mpr ⟨by linarith [neg_abs_le (Real.log ‖z - circleMap 0 1 θ‖)],
          by linarith [abs_nonneg (Real.log ‖z - circleMap 0 1 θ‖)]⟩
      have hcos : |2 * Real.cos ((k : ℝ) * θ)| ≤ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
        linarith [Real.abs_cos_le_one ((k : ℝ) * θ)]
      dsimp only [Gn, dom]; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hcos habsLog (abs_nonneg _) (by positivity)
    have hGnLim : ∀ᵐ θ ∂μ, Tendsto (fun n => Gn n θ) atTop (𝓝 (G0 θ)) := by
      have hae := ae_circleMap_ne z
      rw [Set.uIoc_of_le h2pi.le] at hae
      filter_upwards [hae] with θ hne
      have hdNe : ‖z - circleMap 0 1 θ‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)).ne'
      have ht : Tendsto (fun n => ‖((rn n : ℂ) * z) - circleMap 0 1 θ‖) atTop (𝓝 ‖z - circleMap 0 1 θ‖) := by
        simpa using ((((Complex.continuous_ofReal.tendsto 1 |>.comp hrnTend).mul_const z).sub
          tendsto_const_nhds).norm)
      exact (Real.continuousAt_log hdNe |>.tendsto.comp ht).const_mul _
    have hLHS := (MeasureTheory.tendsto_integral_of_dominated_convergence dom hGnMeas hDomInt
      hGnBound hGnLim).const_mul (2 * π)⁻¹
    have hRHS : Tendsto (fun n => -(((rn n : ℂ) * z) ^ k).re / (k : ℝ)) atTop (𝓝 (-(z ^ k).re / (k : ℝ))) := by
      simpa using (Complex.continuous_re.tendsto _ |>.comp
        ((((Complex.continuous_ofReal.tendsto 1 |>.comp hrnTend).mul_const z).pow k))).neg.div_const (k : ℝ)
    have hEqN : ∀ n : ℕ, (2 * π)⁻¹ * ∫ θ : ℝ, Gn n θ ∂μ = -(((rn n : ℂ) * z) ^ k).re / (k : ℝ) := fun n => by
      rw [show ∫ θ : ℝ, Gn n θ ∂μ = ∫ θ in (0 : ℝ)..(2 * π), Gn n θ from
        (intervalIntegral.integral_of_le h2pi.le).symm]
      refine poisson_cos_log_interior hk ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_trans (by positivity) (hrnLo n)),
        heq, mul_one]
      exact hrnLt n
    simpa [G0, intervalIntegral.integral_of_le h2pi.le] using tendsto_nhds_unique (hLHS.congr hEqN) hRHS
  · rw [re_pow_circleReflect_eq_inv hgt k]
    have hzPos : 0 < ‖z‖ := lt_trans zero_lt_one hgt
    have hzNe : z ≠ 0 := norm_pos_iff.mp hzPos
    have hinvLt : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    have hinvNe : ∀ θ : ℝ, ‖z⁻¹ - circleMap 0 1 (2 * π - θ)‖ ≠ 0 := fun θ h0 => by
      have heqW : z⁻¹ = circleMap 0 1 (2 * π - θ) := sub_eq_zero.mp (norm_eq_zero.mp h0)
      have : ‖z⁻¹‖ = 1 := by rw [heqW, norm_circleMap_zero, abs_one]
      linarith
    have hsplit : ∀ θ : ℝ, Real.log ‖z - circleMap 0 1 θ‖ =
        Real.log ‖z‖ + Real.log ‖z⁻¹ - circleMap 0 1 (2 * π - θ)‖ := fun θ => by
      have hcm : z - circleMap 0 1 θ =
          z * (-(circleMap 0 1 θ) * (z⁻¹ - circleMap 0 1 (2 * π - θ))) := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
        have h2p : Complex.exp (((2 * π - θ : ℝ) : ℂ) * Complex.I) =
            (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
          rw [← Complex.exp_neg, show (((2 * π - θ : ℝ) : ℂ) * Complex.I) =
              (2 * π * Complex.I) + (-((θ : ℂ) * Complex.I)) by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
        rw [h2p]; field_simp [hzNe, Complex.exp_ne_zero _]; ring
      have hnorm : ‖z - circleMap 0 1 θ‖ = ‖z‖ * ‖z⁻¹ - circleMap 0 1 (2 * π - θ)‖ := by
        rw [hcm, norm_mul, norm_mul, norm_neg, show ‖circleMap 0 1 θ‖ = 1 by simp [circleMap], one_mul]
      rw [hnorm, Real.log_mul hzPos.ne' (hinvNe θ)]
    have hrew : ∀ θ : ℝ, (2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖ =
        (2 * Real.log ‖z‖) * Real.cos ((k : ℝ) * θ) +
        (2 * Real.cos ((k : ℝ) * (2 * π - θ))) * Real.log ‖z⁻¹ - circleMap 0 1 (2 * π - θ)‖ := fun θ => by
      have hcosEq : Real.cos ((k : ℝ) * (2 * π - θ)) = Real.cos ((k : ℝ) * θ) := by
        rw [show (k : ℝ) * (2 * π - θ) = -((k : ℝ) * θ) + (k : ℕ) * (2 * π) by ring,
          Real.cos_add_nat_mul_two_pi, Real.cos_neg]
      rw [hsplit θ, hcosEq]; ring
    simp_rw [hrew]
    have hi1 : IntervalIntegrable (fun θ => (2 * Real.log ‖z‖) * Real.cos ((k : ℝ) * θ)) volume 0 (2 * π) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ =>
        (2 * Real.cos ((k : ℝ) * (2 * π - θ))) * Real.log ‖z⁻¹ - circleMap 0 1 (2 * π - θ)‖) volume 0 (2 * π) := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine (by fun_prop : Continuous fun θ => 2 * Real.cos ((k : ℝ) * (2 * π - θ))).mul ?_
      exact Continuous.log (continuous_const.sub ((continuous_circleMap 0 1).comp
        (continuous_const.sub continuous_id))).norm hinvNe
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    have hzero : ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * θ) = 0 := by
      simpa using integral_cos_int (k : ℤ) (by omega)
    rw [hzero, mul_zero, zero_add]
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun u => (2 * Real.cos ((k : ℝ) * u)) * Real.log ‖z⁻¹ - circleMap 0 1 u‖)
      (a := (0 : ℝ)) (b := 2 * π) (2 * π)
    rw [sub_self, sub_zero] at hsub
    rw [hsub]
    exact poisson_cos_log_interior hk hinvLt

end ZhangZagierC82a
