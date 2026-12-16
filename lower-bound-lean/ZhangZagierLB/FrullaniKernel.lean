module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import ZhangZagierLB.GaussianEnergy
import ZhangZagierLB.FftSoundBridge


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory Filter Topology

noncomputable def frullaniKern (a b u : ℝ) : ℝ :=
  ∫ t in a..b, (Real.exp (-t) - Real.exp (-u ^ 2 * t)) / t

theorem frullaniKern_continuous {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Continuous (fun u : ℝ => frullaniKern a b u) := by
  have heq : ∀ u : ℝ, frullaniKern a b u =
      ∫ t in a..b, (Real.exp (-t) - Real.exp (-u ^ 2 * t)) * (max a t)⁻¹ := fun u =>
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hab] at ht; rw [max_eq_right ht.1, div_eq_mul_inv]
  simp_rw [heq]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_const
  refine Continuous.mul ?_ (Continuous.inv₀ (continuous_const.max continuous_snd)
    fun p => (lt_of_lt_of_le ha (le_max_left _ _)).ne')
  fun_prop

private theorem expDiv_interval_bounds {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    Real.exp (-(c * r)) * Real.log c ≤ ∫ t in r..(c * r), Real.exp (-t) / t ∧
    ∫ t in r..(c * r), Real.exp (-t) / t ≤ Real.exp (-r) * Real.log c := by
  have hintInv : ∀ {p q : ℝ}, 0 < p → p ≤ q → ∫ t in p..q, (1 : ℝ) / t = Real.log (q / p) :=
    fun hp hpq => by simpa [one_div] using integral_inv_of_pos hp (lt_of_lt_of_le hp hpq)
  have hcontDiv : ∀ {p q : ℝ}, 0 < p → p ≤ q →
      IntervalIntegrable (fun t : ℝ => Real.exp (-t) / t) volume p q := fun hp hpq =>
    ContinuousOn.intervalIntegrable <| by
      rw [Set.uIcc_of_le hpq]
      exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
        fun t ht => (lt_of_lt_of_le hp ht.1).ne'
  have hcontInv : ∀ {p q : ℝ}, 0 < p → p ≤ q →
      IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t) volume p q := fun hp hpq =>
    ContinuousOn.intervalIntegrable <| by
      rw [Set.uIcc_of_le hpq]
      exact continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le hp ht.1).ne'
  rcases le_total 1 c with hc1 | hc1
  · have hle : r ≤ c * r := le_mul_of_one_le_left hr.le hc1
    have hlog : ∫ t in r..(c * r), (1 : ℝ) / t = Real.log c := by
      rw [hintInv hr hle, mul_div_cancel_right₀ c hr.ne']
    constructor
    · have hm := intervalIntegral.integral_mono_on hle
        ((hcontInv hr hle).const_mul (Real.exp (-(c * r)))) (hcontDiv hr hle) fun t ht => by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.2]))
            (lt_of_lt_of_le hr ht.1).le
      rwa [intervalIntegral.integral_const_mul, hlog] at hm
    · have hm := intervalIntegral.integral_mono_on hle
        (hcontDiv hr hle) ((hcontInv hr hle).const_mul (Real.exp (-r))) fun t ht => by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.1]))
            (lt_of_lt_of_le hr ht.1).le
      rwa [intervalIntegral.integral_const_mul, hlog] at hm
  · have hle : c * r ≤ r := mul_le_of_le_one_left hr.le hc1
    have hcr : 0 < c * r := mul_pos hc hr
    have hlog : ∫ t in (c * r)..r, (1 : ℝ) / t = -Real.log c := by
      rw [hintInv hcr hle, div_mul_cancel_right₀ hr.ne', Real.log_inv]
    rw [intervalIntegral.integral_symm (c * r) r]
    have hlo := intervalIntegral.integral_mono_on hle
      ((hcontInv hcr hle).const_mul (Real.exp (-r))) (hcontDiv hcr hle) fun t ht => by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.2]))
          (lt_of_lt_of_le hcr ht.1).le
    have hhi := intervalIntegral.integral_mono_on hle
      (hcontDiv hcr hle) ((hcontInv hcr hle).const_mul (Real.exp (-(c * r)))) fun t ht => by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.1]))
          (lt_of_lt_of_le hcr ht.1).le
    rw [intervalIntegral.integral_const_mul, hlog] at hlo hhi
    exact ⟨by linarith, by linarith⟩

theorem frullaniKern_eq_sub {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    frullaniKern a b u =
      (∫ t in a..(u ^ 2 * a), Real.exp (-t) / t) - (∫ t in b..(u ^ 2 * b), Real.exp (-t) / t) := by
  unfold frullaniKern
  let c : ℝ := u ^ 2
  have hc : 0 < c := sq_pos_of_pos hu
  have hintPos : ∀ {p q : ℝ}, 0 < p → 0 < q →
      IntervalIntegrable (fun t : ℝ => Real.exp (-t) / t) volume p q := fun hp hq =>
    ContinuousOn.intervalIntegrable <|
      (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
        fun t ht => (lt_of_lt_of_le (lt_min hp hq) ht.1).ne'
  have hintC : IntervalIntegrable (fun t : ℝ => Real.exp (-(c * t)) / t) volume a b :=
    ContinuousOn.intervalIntegrable <|
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.div
        continuousOn_id fun t ht => (lt_of_lt_of_le (lt_min ha hb) ht.1).ne'
  have hsub : (fun t : ℝ => (Real.exp (-t) - Real.exp (-u ^ 2 * t)) / t) =
      (fun t : ℝ => Real.exp (-t) / t - Real.exp (-(c * t)) / t) := by
    ext t; simp only [c, sub_div, neg_mul]
  rw [hsub, intervalIntegral.integral_sub (hintPos ha hb) hintC]
  have hchg : ∫ t in a..b, Real.exp (-(c * t)) / t = ∫ s in (c * a)..(c * b), Real.exp (-s) / s := by
    have h := intervalIntegral.integral_comp_mul_left (a := a) (b := b)
      (f := fun s : ℝ => Real.exp (-s) / s) hc.ne'
    have hlhs : ∫ t in a..b, Real.exp (-(c * t)) / (c * t) =
        c⁻¹ * ∫ t in a..b, Real.exp (-(c * t)) / t := by
      simp_rw [show ∀ t : ℝ, Real.exp (-(c * t)) / (c * t) = c⁻¹ * (Real.exp (-(c * t)) / t) by
        intro t; field_simp, intervalIntegral.integral_const_mul]
    rw [smul_eq_mul, hlhs] at h
    exact mul_left_cancel₀ (inv_ne_zero hc.ne') h
  rw [hchg]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hintPos ha (mul_pos hc ha)) (hintPos (mul_pos hc ha) hb)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hintPos (mul_pos hc ha) hb) (hintPos hb (mul_pos hc hb))
  linarith

theorem abs_frullaniKern_le {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) :
    |frullaniKern a b u| ≤ 2 * |Real.log u| := by
  rw [frullaniKern_eq_sub ha hb hu]
  let c : ℝ := u ^ 2
  have hc : 0 < c := sq_pos_of_pos hu
  have hlogc : Real.log c = 2 * Real.log u := by dsimp only [c]; rw [Real.log_pow]; ring
  rcases expDiv_interval_bounds ha hc with ⟨haLo, haHi⟩
  rcases expDiv_interval_bounds hb hc with ⟨hbLo, hbHi⟩
  rcases le_total 1 c with hc1 | hc1
  · have hnn : 0 ≤ Real.log c := Real.log_nonneg hc1
    have ha0 : 0 ≤ ∫ t in a..(c * a), Real.exp (-t) / t := le_trans (mul_nonneg (Real.exp_pos _).le hnn) haLo
    have ha1 : ∫ t in a..(c * a), Real.exp (-t) / t ≤ Real.log c :=
      le_trans haHi (mul_le_of_le_one_left hnn (Real.exp_le_one_iff.mpr (by linarith)))
    have hb0 : 0 ≤ ∫ t in b..(c * b), Real.exp (-t) / t := le_trans (mul_nonneg (Real.exp_pos _).le hnn) hbLo
    have hb1 : ∫ t in b..(c * b), Real.exp (-t) / t ≤ Real.log c :=
      le_trans hbHi (mul_le_of_le_one_left hnn (Real.exp_le_one_iff.mpr (by linarith)))
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.log u), abs_le]; exact ⟨by linarith, by linarith⟩
  · have hnp : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
    have ha0 : Real.log c ≤ ∫ t in a..(c * a), Real.exp (-t) / t :=
      le_trans (by nlinarith [Real.exp_le_one_iff.mpr (show -(c * a) ≤ 0 by nlinarith)]) haLo
    have ha1 : ∫ t in a..(c * a), Real.exp (-t) / t ≤ 0 :=
      le_trans haHi (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnp)
    have hb0 : Real.log c ≤ ∫ t in b..(c * b), Real.exp (-t) / t :=
      le_trans (by nlinarith [Real.exp_le_one_iff.mpr (show -(c * b) ≤ 0 by nlinarith)]) hbLo
    have hb1 : ∫ t in b..(c * b), Real.exp (-t) / t ≤ 0 :=
      le_trans hbHi (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnp)
    rw [abs_of_nonpos (by linarith : Real.log u ≤ 0), abs_le]; exact ⟨by linarith, by linarith⟩

theorem tendsto_frullaniKern {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) u) atTop (𝓝 (2 * Real.log u)) := by
  let c : ℝ := u ^ 2
  have hc : 0 < c := sq_pos_of_pos hu
  have hlogc : Real.log c = 2 * Real.log u := by dsimp only [c]; rw [Real.log_pow]; ring
  simp_rw [show ∀ n : ℕ, frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) u =
    (∫ t in ((n + 1 : ℝ)⁻¹)..(c * (n + 1 : ℝ)⁻¹), Real.exp (-t) / t) -
      (∫ t in (n + 1 : ℝ)..(c * (n + 1 : ℝ)), Real.exp (-t) / t) by
    intro n; exact frullaniKern_eq_sub (by positivity) (by positivity) hu]
  rw [← hlogc, show Real.log c = Real.log c - 0 by ring]
  have htop : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  refine Tendsto.sub ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (Real.continuous_exp.tendsto 0 |>.comp (by simpa using (hinv.const_mul c).neg)).mul_const (Real.log c))
      (by simpa using (Real.continuous_exp.tendsto 0 |>.comp (by simpa using hinv.neg)).mul_const (Real.log c))
      (fun n => (expDiv_interval_bounds (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹) hc).1)
      (fun n => (expDiv_interval_bounds (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹) hc).2)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (htop.const_mul_atTop hc))).mul_const (Real.log c))
      (by simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)).mul_const (Real.log c))
      (fun n => (expDiv_interval_bounds (by positivity : (0 : ℝ) < (n + 1 : ℝ)) hc).1)
      (fun n => (expDiv_interval_bounds (by positivity : (0 : ℝ) < (n + 1 : ℝ)) hc).2)

theorem integrable_abs_log_circle_prod (wc₁ wc₂ : WeightedCircle) :
    Integrable
      (fun p : ℝ × ℝ => |Real.log ‖circleMap wc₁.center wc₁.radius p.1 -
        circleMap wc₂.center wc₂.radius p.2‖|)
      ((volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod
        (volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let R : ℝ := max 1 (‖wc₁.center‖ + wc₁.radius + ‖wc₂.center‖ + wc₂.radius)
  have hlogRnn : 0 ≤ Real.log R := Real.log_nonneg (le_max_left _ _)
  have hcmBound : ∀ (wc : WeightedCircle) (θ : ℝ), ‖circleMap wc.center wc.radius θ‖ ≤ ‖wc.center‖ + wc.radius :=
    fun wc θ => by
      simpa [circleMap, norm_mul, Complex.norm_real, Real.norm_of_nonneg wc.radius_pos.le,
        Complex.norm_exp_ofReal_mul_I] using norm_add_le wc.center ((wc.radius : ℂ) * Complex.exp (θ * Complex.I))
  have habsDom : ∀ θ₁ θ₂ : ℝ,
      |Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖| ≤
        2 * Real.log R - Real.log ‖circleMap wc₁.center wc₁.radius θ₁ -
          circleMap wc₂.center wc₂.radius θ₂‖ := fun θ₁ θ₂ => by
    let u := ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖
    by_cases hu0 : u = 0
    · simp only [u] at hu0; simp only [hu0, Real.log_zero, abs_zero, sub_zero]; linarith
    · have hleR : u ≤ R := le_trans (norm_sub_le _ _) (le_trans (by linarith [hcmBound wc₁ θ₁, hcmBound wc₂ θ₂]) (le_max_right _ _))
      have hlogLe : Real.log u ≤ Real.log R := Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)) hleR
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hcontSub : Continuous (fun p : ℝ × ℝ =>
      circleMap wc₁.center wc₁.radius p.1 - circleMap wc₂.center wc₂.radius p.2) :=
    ((continuous_circleMap wc₁.center wc₁.radius).comp continuous_fst).sub
      ((continuous_circleMap wc₂.center wc₂.radius).comp continuous_snd)
  have haesm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => |Real.log ‖circleMap wc₁.center wc₁.radius p.1 -
        circleMap wc₂.center wc₂.radius p.2‖|) (μ.prod μ) :=
    (continuous_abs.measurable.comp (Real.measurable_log.comp hcontSub.norm.measurable)).aestronglyMeasurable
  rw [MeasureTheory.integrable_prod_iff haesm]
  have hlogInt : ∀ x : ℂ, Integrable (fun θ₂ : ℝ => Real.log ‖circleMap wc₂.center wc₂.radius θ₂ - x‖) μ := fun x =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mp
      (by simpa [CircleIntegrable] using circleIntegrable_log_norm_sub_const (c := wc₂.center) (r := wc₂.radius) (a := x))
  have hdomInt : ∀ x : ℂ, Integrable (fun θ₂ : ℝ => 2 * Real.log R - Real.log ‖circleMap wc₂.center wc₂.radius θ₂ - x‖) μ :=
    fun x => (integrable_const (2 * Real.log R)).sub (hlogInt x)
  have hinner : ∀ θ₁ : ℝ, Integrable (fun θ₂ : ℝ =>
      |Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖|) μ := fun θ₁ => by
    let x := circleMap wc₁.center wc₁.radius θ₁
    refine (hdomInt x).mono'
      (continuous_abs.measurable.comp (Real.measurable_log.comp
        (continuous_const.sub (continuous_circleMap wc₂.center wc₂.radius)).norm.measurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ₂ => by
        rw [Real.norm_eq_abs, abs_abs, norm_sub_rev (circleMap wc₂.center wc₂.radius θ₂) x]
        exact habsDom θ₁ θ₂)
  refine ⟨Eventually.of_forall hinner,
    (integrable_const ((2 * π) * (2 * Real.log R - Real.log wc₂.radius))).mono'
      haesm.norm.integral_prod_right' (Filter.Eventually.of_forall fun θ₁ => ?_)⟩
  let x := circleMap wc₁.center wc₁.radius θ₁
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hle1 := integral_mono (hinner θ₁).norm (hdomInt x) fun θ₂ => by
    rw [Real.norm_eq_abs, abs_abs, norm_sub_rev (circleMap wc₂.center wc₂.radius θ₂) x]; exact habsDom θ₁ θ₂
  have havg : ∫ θ₂ : ℝ, Real.log ‖circleMap wc₂.center wc₂.radius θ₂ - x‖ ∂μ =
      (2 * π) * Real.log (max ‖wc₂.center - x‖ wc₂.radius) := by
    have hca := circleAverage_log_norm_sub_eq wc₂.center x wc₂.radius_pos
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le h2pi.le] at hca
    calc ∫ θ₂ : ℝ, Real.log ‖circleMap wc₂.center wc₂.radius θ₂ - x‖ ∂μ
        = (2 * π) * ((2 * π)⁻¹ * ∫ θ₂ in Set.Ioc 0 (2 * π),
            Real.log ‖circleMap wc₂.center wc₂.radius θ₂ - x‖) := by dsimp only [μ]; field_simp [h2pi.ne']
      _ = (2 * π) * Real.log (max ‖wc₂.center - x‖ wc₂.radius) := by rw [hca]
  have hconst : ∫ _ : ℝ, (2 * Real.log R) ∂μ = (2 * π) * (2 * Real.log R) := by
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h2pi.le]
  rw [integral_sub (integrable_const _) (hlogInt x), hconst, havg] at hle1
  nlinarith [Real.log_le_log wc₂.radius_pos (le_max_right ‖wc₂.center - x‖ wc₂.radius), h2pi]

end ZhangZagierC82a
