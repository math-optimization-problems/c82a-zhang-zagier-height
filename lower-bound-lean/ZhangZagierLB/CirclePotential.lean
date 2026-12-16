module

public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import ZhangZagierLB.DiscriminantNorthcott
import ZhangZagierLB.LogSound


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory

private theorem circleMap_fiber_subsingleton (a : ℂ) :
    ({θ ∈ Set.uIoc 0 (2 * π) | circleMap 0 1 θ = a}).Subsingleton := by
  intro θ₁ h₁ θ₂ h₂
  rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at h₁ h₂
  have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := by
    simpa [circleMap] using h₁.2.trans h₂.2.symm
  rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨k, hk⟩
  have hdiff : θ₁ = θ₂ + (k : ℝ) * (2 * π) := by
    have him := congrArg Complex.im hk
    simp at him; linarith
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2]
  subst hk0; simpa using hdiff

theorem ae_circleMap_ne (a : ℂ) :
    ∀ᵐ θ ∂(volume.restrict (Set.uIoc 0 (2 * π))), circleMap 0 1 θ ≠ a := by
  rw [ae_restrict_iff' measurableSet_uIoc, MeasureTheory.ae_iff]
  refine measure_mono_null (fun θ hθ => ?_) ((circleMap_fiber_subsingleton a).countable.measure_zero volume)
  simpa using hθ

private theorem log_add_posLog_div {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    Real.log r + Real.posLog (a / r) = Real.log (max a r) := by
  change Real.log r + max 0 (Real.log (a / r)) = Real.log (max a r)
  by_cases h : a ≤ r
  · rw [max_eq_left (Real.log_nonpos (div_nonneg ha hr.le) ((div_le_one hr).mpr h)),
      max_eq_right h, add_zero]
  · push Not at h
    rw [max_eq_right (Real.log_nonneg ((one_lt_div hr).mpr h).le),
      max_eq_left h.le, Real.log_div (lt_trans hr h).ne' hr.ne']
    ring

theorem circleAverage_log_norm_sub_eq (c y : ℂ) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun z : ℂ => Real.log ‖z - y‖) c r = Real.log (max ‖c - y‖ r) := by
  let a : ℂ := (y - c) / (r : ℂ)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hae : ∀ᵐ θ ∂(volume.restrict (Set.uIoc 0 (2 * π))),
      Real.log ‖circleMap c r θ - y‖ = Real.log r + Real.log ‖circleMap 0 1 θ - a‖ := by
    filter_upwards [ae_circleMap_ne a] with θ hθ
    have hfac : circleMap c r θ - y = (r : ℂ) * (circleMap 0 1 θ - a) := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, a]
      field_simp [hrC]; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact Real.log_mul hr.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hθ))
  have hintLog : IntervalIntegrable (fun θ => Real.log ‖circleMap 0 1 θ - a‖) volume 0 (2 * π) := by
    simpa [CircleIntegrable] using circleIntegrable_log_norm_sub_const (c := 0) (r := 1) (a := a)
  calc Real.circleAverage (fun z => Real.log ‖z - y‖) c r
      = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), (Real.log r + Real.log ‖circleMap 0 1 θ - a‖) := by
        rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)]
    _ = Real.log r + Real.circleAverage (fun z => Real.log ‖z - a‖) 0 1 := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hintLog,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, Real.circleAverage_def, smul_eq_mul]
        have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
        field_simp [h2pi]
    _ = Real.log r + Real.posLog (‖c - y‖ / r) := by
        rw [circleAverage_log_norm_sub_const_eq_posLog]
        simp only [a, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_sub_rev]
    _ = Real.log (max ‖c - y‖ r) := log_add_posLog_div (norm_nonneg _) hr

theorem circleAverage_norm_sq (c : ℂ) (r : ℝ) :
    Real.circleAverage (fun z : ℂ => ‖z‖ ^ 2) c r = ‖c‖ ^ 2 + r ^ 2 := by
  have hexp : ∀ θ : ℝ, ‖circleMap c r θ‖ ^ 2 =
      (‖c‖ ^ 2 + r ^ 2) + 2 * r * (c.re * Real.cos θ + c.im * Real.sin θ) := fun θ => by
    rw [circleMap, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hintOsc : IntervalIntegrable (fun θ => 2 * r * (c.re * Real.cos θ + c.im * Real.sin θ))
      volume 0 (2 * π) :=
    (((Real.continuous_cos.const_mul c.re).add (Real.continuous_sin.const_mul c.im)).const_mul
      (2 * r)).intervalIntegrable _ _
  have hoscZero : ∫ θ in (0 : ℝ)..(2 * π), 2 * r * (c.re * Real.cos θ + c.im * Real.sin θ) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((Real.continuous_cos.const_mul c.re).intervalIntegrable _ _)
        ((Real.continuous_sin.const_mul c.im).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin]
    simp [Real.sin_two_pi, Real.cos_two_pi]
  rw [Real.circleAverage_def, smul_eq_mul]
  simp_rw [hexp]
  rw [intervalIntegral.integral_add intervalIntegrable_const hintOsc, hoscZero, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp [h2pi]

theorem minimum_principle_superharmonic_disk
    {F : ℂ → ℝ} {S : Set ℂ} {R m : ℝ} (hR : 0 < R)
    (hlsc : LowerSemicontinuousOn F (Metric.closedBall 0 R))
    (hbdry : ∀ z ∈ Metric.closedBall 0 R, z ∈ S ∨ ‖z‖ = R → m ≤ F z)
    (hsuper : ∀ w ∈ Metric.ball 0 R, w ∉ S →
      ∃ r > 0, Metric.sphere w r ⊆ Metric.closedBall 0 R ∧
        CircleIntegrable F w r ∧ Real.circleAverage F w r ≤ F w) :
    ∀ z ∈ Metric.closedBall 0 R, m ≤ F z := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨z₀, hz₀Mem, hz₀Lt⟩
  let δ : ℝ := (m - F z₀) / (2 * R ^ 2)
  have hδPos : 0 < δ := div_pos (sub_pos.mpr hz₀Lt) (by positivity)
  let G : ℂ → ℝ := fun z => F z - δ * ‖z‖ ^ 2
  have hG_lsc : LowerSemicontinuousOn G (Metric.closedBall 0 R) := by
    have hcont : ContinuousOn (fun z : ℂ => -(δ * ‖z‖ ^ 2)) (Metric.closedBall 0 R) :=
      ((continuous_norm.pow 2).const_mul δ).neg.continuousOn
    simpa [G, sub_eq_add_neg] using hlsc.add hcont.lowerSemicontinuousOn
  rcases hG_lsc.exists_isMinOn ⟨z₀, hz₀Mem⟩ (isCompact_closedBall 0 R) with ⟨w, hwMem, hwMin⟩
  have hGz0 : G z₀ < m - δ * R ^ 2 := by
    have hδR : δ * R ^ 2 = (m - F z₀) / 2 := by dsimp only [δ]; field_simp [hR.ne']
    have hnn : 0 ≤ δ * ‖z₀‖ ^ 2 := by positivity
    dsimp only [G]; linarith
  have hwNotBdry : ¬ (w ∈ S ∨ ‖w‖ = R) := fun hwb => by
    have hwNorm : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hwMem
    have hsq : ‖w‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hwNorm
    have hGw : m - δ * R ^ 2 ≤ G w := by dsimp only [G]; nlinarith [hbdry w hwMem hwb]
    have hmin : G w ≤ G z₀ := hwMin hz₀Mem
    linarith
  have hwBall : w ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    have hwLe : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hwMem
    exact lt_of_le_of_ne hwLe fun h => hwNotBdry (Or.inr h)
  rcases hsuper w hwBall (fun h => hwNotBdry (Or.inl h)) with ⟨r, hrPos, hsub, hFint, hFavg⟩
  have hsqInt : CircleIntegrable (fun z : ℂ => δ * ‖z‖ ^ 2) w r :=
    (((continuous_norm.pow 2).const_mul δ).comp (continuous_circleMap w r)).intervalIntegrable _ _
  have hGavg : G w ≤ Real.circleAverage G w r := by
    have hmono := Real.circleAverage_mono (circleIntegrable_const _ _ _) (hFint.sub hsqInt)
      fun x hx => hwMin (hsub (by rwa [abs_of_pos hrPos] at hx))
    rwa [Real.circleAverage_const] at hmono
  have hGsplit : Real.circleAverage G w r = Real.circleAverage F w r - δ * (‖w‖ ^ 2 + r ^ 2) := by
    change Real.circleAverage (F - fun z => δ * ‖z‖ ^ 2) w r = _
    rw [Real.circleAverage_sub hFint hsqInt]
    have hsm : Real.circleAverage (fun z : ℂ => δ * ‖z‖ ^ 2) w r =
        δ * Real.circleAverage (fun z : ℂ => ‖z‖ ^ 2) w r := by
      change Real.circleAverage (δ • fun z : ℂ => ‖z‖ ^ 2) w r = _
      rw [Real.circleAverage_smul, smul_eq_mul]
    rw [hsm, circleAverage_norm_sq]
  rw [hGsplit] at hGavg
  dsimp only [G] at hGavg
  nlinarith [sq_pos_of_pos hrPos]

end ZhangZagierC82a
