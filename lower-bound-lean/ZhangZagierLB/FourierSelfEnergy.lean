module

public import ZhangZagierLB.PoissonCircleIntegral


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory

theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    have hsumInt : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have hEq : (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by ext x; simp
      rw [hEq]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsumInt,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem evalWC_unitCircle_log (a : ℕ → ℝ) (K : ℕ) (z : ℂ) :
    evalWC (unitCircleWC a K) (fun y => Real.log ‖z - y‖) = unitCirclePot a K z := by
  have hlogInt : IntervalIntegrable (fun θ => Real.log ‖z - circleMap 0 1 θ‖) volume 0 (2 * π) := by
    have h1 : IntervalIntegrable (fun θ => Real.log ‖circleMap 0 1 θ - z‖) volume 0 (2 * π) := by
      simpa [CircleIntegrable] using circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (r := 1) (a := z)
    convert h1 using 1; ext θ; rw [norm_sub_rev]
  have htermInt : ∀ k : ℕ, IntervalIntegrable
      (fun θ => (2 * a k * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖) volume 0 (2 * π) :=
    fun k => hlogInt.continuousOn_mul (by fun_prop : Continuous _).continuousOn
  have hrew : ∀ θ : ℝ, cosineDensity a K θ * Real.log ‖z - circleMap 0 1 θ‖ =
      a 0 * Real.log ‖z - circleMap 0 1 θ‖ +
      ∑ k ∈ Finset.Icc 1 K, (2 * a k * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖ := fun θ => by
    simp only [cosineDensity, Finset.mul_sum, Finset.sum_mul, add_mul]
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  have hsumInt : IntervalIntegrable
      (fun θ => ∑ k ∈ Finset.Icc 1 K, (2 * a k * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖)
      volume 0 (2 * π) := by
    have hEq : (fun θ => ∑ k ∈ Finset.Icc 1 K, (2 * a k * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖) =
        ∑ k ∈ Finset.Icc 1 K, fun θ => (2 * a k * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖ := by
      ext θ; simp
    rw [hEq]; exact IntervalIntegrable.sum _ fun k _ => htermInt k
  unfold evalWC; simp only [unitCircleWC]
  simp_rw [hrew]
  rw [intervalIntegral.integral_add (hlogInt.const_mul _) hsumInt,
    intervalIntegral_finset_sum _ _ _ _ fun k _ => htermInt k,
    intervalIntegral.integral_const_mul, mul_add, Finset.mul_sum]
  have hconst : (2 * π)⁻¹ * (a 0 * ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖z - circleMap 0 1 θ‖) =
      a 0 * Real.posLog ‖z‖ := by
    have hca := circleAverage_log_norm_sub_eq (0 : ℂ) z zero_lt_one
    rw [Real.circleAverage_def, smul_eq_mul] at hca
    have hrev : ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖z - circleMap 0 1 θ‖ =
        ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖circleMap 0 1 θ - z‖ :=
      intervalIntegral.integral_congr fun θ _ => by rw [norm_sub_rev]
    rw [hrev, show (2 * π)⁻¹ * (a 0 * ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖circleMap 0 1 θ - z‖) =
        a 0 * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖circleMap 0 1 θ - z‖) by ring, hca]
    congr 1
    simp only [zero_sub, norm_neg]
    change Real.log (max ‖z‖ 1) = max 0 (Real.log ‖z‖)
    by_cases h1 : ‖z‖ ≤ 1
    · rw [max_eq_right h1, Real.log_one, max_eq_left (Real.log_nonpos (norm_nonneg z) h1)]
    · push Not at h1; rw [max_eq_left h1.le, max_eq_right (Real.log_nonneg h1.le)]
  rw [hconst]
  unfold unitCirclePot trigPoly
  rw [Complex.re_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkPos : 0 < k := lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hk).1
  simp_rw [show ∀ θ, (2 * a k * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖ =
      a k * ((2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖) from fun _ => by ring,
    intervalIntegral.integral_const_mul]
  rw [show (2 * π)⁻¹ * (a k * ∫ θ in (0 : ℝ)..(2 * π),
        (2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖) =
      a k * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        (2 * Real.cos ((k : ℝ) * θ)) * Real.log ‖z - circleMap 0 1 θ‖) by ring,
    poisson_cos_log_circle hkPos z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

theorem evalWC_shiftedCircle_eq (a : ℕ → ℝ) (K : ℕ) (f : ℂ → ℝ) :
    evalWC (shiftedCircleWC a K) f = evalWC (unitCircleWC a K) (fun y => f (1 - y)) := by
  unfold evalWC; simp only [shiftedCircleWC, unitCircleWC]; congr 1
  have hcm : ∀ θ : ℝ, circleMap 1 1 θ = 1 - circleMap 0 1 (θ + π) := fun θ => by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    rw [show ((θ + π : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  simp_rw [hcm]
  let g : ℝ → ℝ := fun u => cosineDensity a K u * f (1 - circleMap 0 1 u)
  have hper : Function.Periodic g (2 * π) := fun u => by
    dsimp only [g, cosineDensity]
    have hcos : ∀ k : ℕ, Real.cos ((k : ℝ) * (u + 2 * π)) = Real.cos ((k : ℝ) * u) := fun k => by
      rw [show (k : ℝ) * (u + 2 * π) = (k : ℝ) * u + (k : ℕ) * (2 * π) by ring,
        Real.cos_add_nat_mul_two_pi]
    have hcmPer : circleMap 0 1 (u + 2 * π) = circleMap 0 1 u := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
      rw [show ((u + 2 * π : ℝ) : ℂ) * Complex.I = (u : ℂ) * Complex.I + 2 * π * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp_rw [hcos, hcmPer]
  change ∫ θ in (0 : ℝ)..(2 * π), g (θ + π) = ∫ θ in (0 : ℝ)..(2 * π), g θ
  rw [intervalIntegral.integral_comp_add_right g π, zero_add]
  simpa [add_comm] using hper.intervalIntegral_add_eq π 0

theorem evalWC_shiftedCircle_log (a : ℕ → ℝ) (K : ℕ) (z : ℂ) :
    evalWC (shiftedCircleWC a K) (fun y => Real.log ‖z - y‖) = unitCirclePot a K (1 - z) := by
  rw [evalWC_shiftedCircle_eq]
  have hsub : (fun y : ℂ => Real.log ‖z - (1 - y)‖) = (fun y : ℂ => Real.log ‖(1 - z) - y‖) := by
    ext y; rw [show z - (1 - y) = -((1 - z) - y) by ring, norm_neg]
  rw [hsub]; exact evalWC_unitCircle_log a K (1 - z)

theorem totalMass_unitCircle (a : ℕ → ℝ) (K : ℕ) : evalWC (unitCircleWC a K) (fun _ => 1) = a 0 := by
  unfold evalWC; simp only [unitCircleWC, cosineDensity, mul_one]
  have hi2 : IntervalIntegrable (fun θ => 2 * ∑ k ∈ Finset.Icc 1 K, a k * Real.cos ((k : ℝ) * θ))
      volume 0 (2 * π) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hi2, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum _ _ _ _ fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  have hsum0 : ∑ k ∈ Finset.Icc 1 K, ∫ θ in (0 : ℝ)..(2 * π), a k * Real.cos ((k : ℝ) * θ) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkPos : 0 < k := lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hk).1
    rw [intervalIntegral.integral_const_mul,
      show ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * θ) = 0 by
        simpa using integral_cos_int (k : ℤ) (by omega), mul_zero]
  rw [hsum0, mul_zero, add_zero]
  field_simp [(by positivity : (2 * π : ℝ) ≠ 0)]

theorem totalMass_signedNu {a : ℕ → ℝ} (ha0 : a 0 ≠ 0) (K : ℕ) :
    totalMass (signedNu a K) = 1 := by
  simp only [totalMass, evalSum, signedNu, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, evalWC_scaleCircle, evalWC_shiftedCircle_eq, totalMass_unitCircle]
  field_simp [ha0]; ring

theorem integrable_weighted_log_prod (wc₁ wc₂ : WeightedCircle) :
    Integrable (fun p : ℝ × ℝ =>
      wc₁.density p.1 * wc₂.density p.2 *
        Real.log ‖circleMap wc₁.center wc₁.radius p.1 - circleMap wc₂.center wc₂.radius p.2‖)
      ((volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod
        (volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  rcases isCompact_Icc.exists_bound_of_continuousOn wc₁.cont.continuousOn with ⟨M₁, hM₁⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn wc₂.cont.continuousOn with ⟨M₂, hM₂⟩
  set B₁ := max 0 M₁; set B₂ := max 0 M₂
  refine ((integrable_abs_log_circle_prod wc₁ wc₂).const_mul (B₁ * B₂)).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have hcs : Continuous (fun p : ℝ × ℝ =>
        circleMap wc₁.center wc₁.radius p.1 - circleMap wc₂.center wc₂.radius p.2) :=
      ((continuous_circleMap wc₁.center wc₁.radius).comp continuous_fst).sub
        ((continuous_circleMap wc₂.center wc₂.radius).comp continuous_snd)
    exact (((wc₁.cont.comp continuous_fst).mul (wc₂.cont.comp continuous_snd)).measurable).mul
      (Real.measurable_log.comp hcs.norm.measurable)
  · have h1ae := (MeasureTheory.Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 2 * π)))
    have h2ae := (MeasureTheory.Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 2 * π)))
    filter_upwards [h1ae, h2ae] with ⟨θ₁, θ₂⟩ hθ₁ hθ₂
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_trans (hM₁ θ₁ ⟨hθ₁.1.le, hθ₁.2⟩) (le_max_right _ _))
        (le_trans (hM₂ θ₂ ⟨hθ₂.1.le, hθ₂.2⟩) (le_max_right _ _))
        (abs_nonneg _) (le_max_left _ _)) (abs_nonneg _)

theorem evalWC_log_symm (wc₁ wc₂ : WeightedCircle) :
    evalWC wc₁ (fun x => evalWC wc₂ (fun y => Real.log ‖x - y‖)) =
      evalWC wc₂ (fun x => evalWC wc₁ (fun y => Real.log ‖x - y‖)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  let H : ℝ → ℝ → ℝ := fun θ₁ θ₂ =>
    wc₁.density θ₁ * wc₂.density θ₂ *
      Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖
  have hswap := MeasureTheory.integral_integral_swap (f := H) (integrable_weighted_log_prod wc₁ wc₂)
  have hL : evalWC wc₁ (fun x => evalWC wc₂ (fun y => Real.log ‖x - y‖)) =
      ((2 * π)⁻¹ * (2 * π)⁻¹) * ∫ θ₁ : ℝ, ∫ θ₂ : ℝ, H θ₁ θ₂ ∂μ ∂μ := by
    simp only [evalWC, intervalIntegral.integral_of_le h2pi.le]
    have hp : ∀ θ₁, wc₁.density θ₁ * ((2 * π)⁻¹ * ∫ θ₂ in Set.Ioc 0 (2 * π),
        wc₂.density θ₂ * Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖) =
        (2 * π)⁻¹ * ∫ θ₂ : ℝ, H θ₁ θ₂ ∂μ := fun θ₁ => by
      simp_rw [show ∀ θ₂, H θ₁ θ₂ = wc₁.density θ₁ * (wc₂.density θ₂ *
        Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖) from
        fun _ => by dsimp only [H]; ring, integral_const_mul]; dsimp only [μ]; ring
    simp_rw [hp, integral_const_mul]; dsimp only [μ]; ring
  have hR : evalWC wc₂ (fun x => evalWC wc₁ (fun y => Real.log ‖x - y‖)) =
      ((2 * π)⁻¹ * (2 * π)⁻¹) * ∫ θ₂ : ℝ, ∫ θ₁ : ℝ, H θ₁ θ₂ ∂μ ∂μ := by
    simp only [evalWC, intervalIntegral.integral_of_le h2pi.le]
    have hp : ∀ θ₂, wc₂.density θ₂ * ((2 * π)⁻¹ * ∫ θ₁ in Set.Ioc 0 (2 * π),
        wc₁.density θ₁ * Real.log ‖circleMap wc₂.center wc₂.radius θ₂ - circleMap wc₁.center wc₁.radius θ₁‖) =
        (2 * π)⁻¹ * ∫ θ₁ : ℝ, H θ₁ θ₂ ∂μ := fun θ₂ => by
      simp_rw [show ∀ θ₁, H θ₁ θ₂ = wc₂.density θ₂ * (wc₁.density θ₁ *
        Real.log ‖circleMap wc₂.center wc₂.radius θ₂ - circleMap wc₁.center wc₁.radius θ₁‖) from
        fun θ₁ => by dsimp only [H]; rw [norm_sub_rev]; ring, integral_const_mul]; dsimp only [μ]; ring
    simp_rw [hp, integral_const_mul]; dsimp only [μ]; ring
  rw [hL, hR, hswap]

theorem selfEnergy_signedNu_eq {a : ℕ → ℝ} (ha0 : a 0 ≠ 0) (K : ℕ) :
    a 0 * evalSum (signedNu a K) (fun x => evalSum (signedNu a K) (fun y => Real.log ‖x - y‖)) =
      selfEnergy a K := by
  have hU : ∀ x : ℂ, evalSum (signedNu a K) (fun y => Real.log ‖x - y‖) =
      (2 * a 0)⁻¹ * (unitCirclePot a K x + unitCirclePot a K (1 - x)) := fun x => by
    simp only [evalSum, signedNu, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, evalWC_scaleCircle, evalWC_unitCircle_log, evalWC_shiftedCircle_log]; ring
  simp_rw [hU]
  simp only [evalSum, signedNu, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, evalWC_scaleCircle, evalWC_const_mul, evalWC_shiftedCircle_eq]
  have h1m : (fun y : ℂ => unitCirclePot a K (1 - y) + unitCirclePot a K (1 - (1 - y))) =
      (fun y : ℂ => unitCirclePot a K y + unitCirclePot a K (1 - y)) := by
    ext y; rw [sub_sub_cancel, add_comm]
  have hcont2 : Continuous (fun y : ℂ => unitCirclePot a K (1 - y)) :=
    (continuous_unitCirclePot a K).comp (continuous_const.sub continuous_id)
  rw [h1m, evalWC_add (unitCircleWC a K) (continuous_unitCirclePot a K) hcont2]
  have hdiag : evalWC (unitCircleWC a K) (unitCirclePot a K) =
      -∑ k ∈ Finset.Icc 1 K, a k ^ 2 / (k : ℝ) := by
    have huS1 : ∀ θ : ℝ, unitCirclePot a K (circleMap 0 1 θ) =
        -∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ)) * Real.cos ((k : ℝ) * θ) := fun θ => by
      unfold unitCirclePot trigPoly
      have h1 : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
      rw [h1, Real.posLog_one, mul_zero, zero_sub,
        show circleReflect (circleMap 0 1 θ) = circleMap 0 1 θ by simp [circleReflect, h1],
        Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
      rw [show (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re,
        Complex.sin_ofReal_im, neg_zero, add_zero]
    unfold evalWC; simp only [unitCircleWC]; simp_rw [huS1]
    have hmul : ∀ θ : ℝ, cosineDensity a K θ * (-∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ)) * Real.cos ((k : ℝ) * θ)) =
        -(∑ k ∈ Finset.Icc 1 K, (a 0 * (a k / (k : ℝ))) * Real.cos ((k : ℝ) * θ) +
          ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 K,
            (2 * a m * (a k / (k : ℝ))) * (Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ))) := fun θ => by
      unfold cosineDensity; rw [mul_neg, add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 2
      · exact Finset.sum_congr rfl fun k _ => by ring
      · exact Finset.sum_congr rfl fun k _ => by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hmul, intervalIntegral.integral_neg]
    have hiA : IntervalIntegrable (fun θ => ∑ k ∈ Finset.Icc 1 K,
        (a 0 * (a k / (k : ℝ))) * Real.cos ((k : ℝ) * θ)) volume 0 (2 * π) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hiB : IntervalIntegrable (fun θ => ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 K,
        (2 * a m * (a k / (k : ℝ))) * (Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ))) volume 0 (2 * π) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hiA hiB]
    have hA0 : ∫ θ in (0 : ℝ)..(2 * π), ∑ k ∈ Finset.Icc 1 K,
        (a 0 * (a k / (k : ℝ))) * Real.cos ((k : ℝ) * θ) = 0 := by
      rw [intervalIntegral_finset_sum _ _ _ _ fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkPos : 0 < k := lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hk).1
      rw [intervalIntegral.integral_const_mul,
        show ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * θ) = 0 by
          simpa using integral_cos_int (k : ℤ) (by omega), mul_zero]
    have hB : ∫ θ in (0 : ℝ)..(2 * π), ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 K,
        (2 * a m * (a k / (k : ℝ))) * (Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
        (2 * π) * ∑ k ∈ Finset.Icc 1 K, a k ^ 2 / (k : ℝ) := by
      rw [intervalIntegral_finset_sum _ _ _ _ fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [intervalIntegral_finset_sum _ _ _ _ fun m _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
      have htermM : ∀ m ∈ Finset.Icc 1 K,
          ∫ θ in (0 : ℝ)..(2 * π), (2 * a m * (a k / (k : ℝ))) *
            (Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
          if m = k then (2 * π) * (a k ^ 2 / (k : ℝ)) else 0 := fun m hm => by
        rw [intervalIntegral.integral_const_mul,
          integral_cos_cos m k (lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hm).1)]
        split_ifs with hmk
        · subst hmk; ring
        · ring
      rw [Finset.sum_congr rfl htermM, Finset.sum_ite_eq' (Finset.Icc 1 K) k]
      simp only [hk, ↓reduceIte]
    rw [hA0, zero_add, hB]; field_simp [(by positivity : (2 * π : ℝ) ≠ 0)]
  have hcross : evalWC (unitCircleWC a K) (fun y => unitCirclePot a K (1 - y)) =
      π⁻¹ * ∫ t in (0 : ℝ)..π, cosineDensity a K t * unitCirclePot a K (1 - circleMap 0 1 t) := by
    let g : ℝ → ℝ := fun t => cosineDensity a K t * unitCirclePot a K (1 - circleMap 0 1 t)
    have hgCont : Continuous g :=
      (continuous_cosineDensity a K).mul ((continuous_unitCirclePot a K).comp
        (continuous_const.sub (continuous_circleMap 0 1)))
    have hsymm : ∀ t : ℝ, g (2 * π - t) = g t := fun t => by
      dsimp only [g]
      have hD : cosineDensity a K (2 * π - t) = cosineDensity a K t := by
        unfold cosineDensity; congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show (k : ℝ) * (2 * π - t) = -((k : ℝ) * t) + (k : ℕ) * (2 * π) by ring,
          Real.cos_add_nat_mul_two_pi, Real.cos_neg]
      have hU : unitCirclePot a K (1 - circleMap 0 1 (2 * π - t)) =
          unitCirclePot a K (1 - circleMap 0 1 t) := by
        have hconj : 1 - circleMap 0 1 (2 * π - t) = starRingEnd ℂ (1 - circleMap 0 1 t) := by
          simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, map_sub, map_one,
            ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
          rw [show ((2 * π - t : ℝ) : ℂ) * Complex.I = (2 * π * Complex.I) + (t : ℂ) * (-Complex.I) by
            push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
        rw [hconj, unitCirclePot_conj]
      rw [hD, hU]
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hgCont.intervalIntegrable (μ := volume) 0 π)
      (hgCont.intervalIntegrable (μ := volume) π (2 * π))).symm
    have hsecond : ∫ t in π..(2 * π), g t = ∫ t in (0 : ℝ)..π, g t := by
      have hsub := intervalIntegral.integral_comp_sub_left g (a := (0 : ℝ)) (b := π) (2 * π)
      rw [show 2 * π - π = π by ring, sub_zero] at hsub
      rw [← hsub]; exact intervalIntegral.integral_congr fun t _ => hsymm t
    unfold evalWC; simp only [unitCircleWC]
    change (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), g t = π⁻¹ * ∫ t in (0 : ℝ)..π, g t
    rw [hsplit2, hsecond]; field_simp [Real.pi_ne_zero]; ring
  rw [hdiag, hcross]; unfold selfEnergy; field_simp [ha0]; ring

end ZhangZagierC82a
