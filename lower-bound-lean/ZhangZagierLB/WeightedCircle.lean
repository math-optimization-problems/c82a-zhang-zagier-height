module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import ZhangZagierLB.CirclePotential
import ZhangZagierLB.TrigSound


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory

structure WeightedCircle where
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  density : ℝ → ℝ
  cont : Continuous density

noncomputable def evalWC (wc : WeightedCircle) (f : ℂ → ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), wc.density θ * f (circleMap wc.center wc.radius θ)

noncomputable def evalSum (ms : List WeightedCircle) (f : ℂ → ℝ) : ℝ :=
  (ms.map (fun wc => evalWC wc f)).sum

noncomputable def totalMass (ms : List WeightedCircle) : ℝ :=
  evalSum ms (fun _ => 1)

noncomputable def absMassWC (wc : WeightedCircle) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), |wc.density θ|

noncomputable def absMassSum (ms : List WeightedCircle) : ℝ :=
  (ms.map absMassWC).sum

theorem evalWC_add_of_integrable (wc : WeightedCircle) {f g : ℂ → ℝ}
    (hf : IntervalIntegrable (fun θ => wc.density θ * f (circleMap wc.center wc.radius θ)) volume 0 (2 * π))
    (hg : IntervalIntegrable (fun θ => wc.density θ * g (circleMap wc.center wc.radius θ)) volume 0 (2 * π)) :
    evalWC wc (fun z => f z + g z) = evalWC wc f + evalWC wc g := by
  simp only [evalWC, mul_add]
  rw [intervalIntegral.integral_add hf hg, mul_add]

theorem evalWC_add (wc : WeightedCircle) {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    evalWC wc (fun z => f z + g z) = evalWC wc f + evalWC wc g :=
  evalWC_add_of_integrable wc
    ((wc.cont.mul (hf.comp (continuous_circleMap wc.center wc.radius))).intervalIntegrable _ _)
    ((wc.cont.mul (hg.comp (continuous_circleMap wc.center wc.radius))).intervalIntegrable _ _)

theorem evalWC_sub (wc : WeightedCircle) {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    evalWC wc (fun z => f z - g z) = evalWC wc f - evalWC wc g := by
  have hfi : IntervalIntegrable (fun θ => wc.density θ * f (circleMap wc.center wc.radius θ)) volume 0 (2 * π) :=
    (wc.cont.mul (hf.comp (continuous_circleMap wc.center wc.radius))).intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun θ => wc.density θ * g (circleMap wc.center wc.radius θ)) volume 0 (2 * π) :=
    (wc.cont.mul (hg.comp (continuous_circleMap wc.center wc.radius))).intervalIntegrable _ _
  simp only [evalWC, mul_sub]
  rw [intervalIntegral.integral_sub hfi hgi, mul_sub]

theorem evalWC_const_mul (wc : WeightedCircle) (c : ℝ) (f : ℂ → ℝ) :
    evalWC wc (fun z => c * f z) = c * evalWC wc f := by
  simp only [evalWC]
  simp_rw [show ∀ θ, wc.density θ * (c * f (circleMap wc.center wc.radius θ)) =
    c * (wc.density θ * f (circleMap wc.center wc.radius θ)) by intro _; ring,
    intervalIntegral.integral_const_mul]
  ring

theorem evalSum_add (ms : List WeightedCircle) {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    evalSum ms (fun z => f z + g z) = evalSum ms f + evalSum ms g := by
  induction ms with
  | nil => simp [evalSum]
  | cons wc rest ih =>
    simp only [evalSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalWC_add wc hf hg, ih]; ring

theorem evalSum_sub (ms : List WeightedCircle) {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    evalSum ms (fun z => f z - g z) = evalSum ms f - evalSum ms g := by
  induction ms with
  | nil => simp [evalSum]
  | cons wc rest ih =>
    simp only [evalSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalWC_sub wc hf hg, ih]; ring

theorem evalSum_const_mul (ms : List WeightedCircle) (c : ℝ) (f : ℂ → ℝ) :
    evalSum ms (fun z => c * f z) = c * evalSum ms f := by
  induction ms with
  | nil => simp [evalSum]
  | cons wc rest ih =>
    simp only [evalSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalWC_const_mul, ih]; ring

theorem evalSum_const (ms : List WeightedCircle) (c : ℝ) :
    evalSum ms (fun _ => c) = c * totalMass ms := by
  simpa [totalMass] using evalSum_const_mul ms c (fun _ => 1)

theorem absMassWC_nonneg (wc : WeightedCircle) : 0 ≤ absMassWC wc :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun _ _ => abs_nonneg _)

theorem absMassSum_nonneg (ms : List WeightedCircle) : 0 ≤ absMassSum ms := by
  induction ms with
  | nil => simp [absMassSum]
  | cons wc rest ih =>
    simp only [absMassSum, List.map_cons, List.sum_cons] at ih ⊢
    linarith [absMassWC_nonneg wc]

theorem abs_evalWC_le (wc : WeightedCircle) {f : ℂ → ℝ} (hf : Continuous f) {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ θ, |f (circleMap wc.center wc.radius θ)| ≤ C) :
    |evalWC wc f| ≤ absMassWC wc * C := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  unfold evalWC absMassWC
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)]
  have hmono : ∫ θ in (0 : ℝ)..(2 * π), |wc.density θ * f (circleMap wc.center wc.radius θ)| ≤
      (∫ θ in (0 : ℝ)..(2 * π), |wc.density θ|) * C := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on h2pi
      ((wc.cont.mul (hf.comp (continuous_circleMap wc.center wc.radius))).abs.intervalIntegrable _ _)
      ((wc.cont.abs.mul continuous_const).intervalIntegrable _ _) fun θ _ => ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound θ) (abs_nonneg _)
  calc (2 * π)⁻¹ * |∫ θ in (0 : ℝ)..(2 * π), wc.density θ * f (circleMap wc.center wc.radius θ)|
      ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), |wc.density θ * f (circleMap wc.center wc.radius θ)| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs h2pi) (by positivity)
    _ ≤ (2 * π)⁻¹ * ((∫ θ in (0 : ℝ)..(2 * π), |wc.density θ|) * C) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = _ := by ring

theorem abs_evalSum_le (ms : List WeightedCircle) {f : ℂ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ z, |f z| ≤ C) :
    |evalSum ms f| ≤ absMassSum ms * C := by
  induction ms with
  | nil => simp [evalSum, absMassSum]
  | cons wc rest ih =>
    simp only [evalSum, absMassSum, List.map_cons, List.sum_cons] at ih ⊢
    calc |evalWC wc f + (rest.map fun w => evalWC w f).sum|
        ≤ |evalWC wc f| + |(rest.map fun w => evalWC w f).sum| := abs_add_le _ _
      _ ≤ absMassWC wc * C + (rest.map absMassWC).sum * C :=
          add_le_add (abs_evalWC_le wc hf hC fun _ => hbound _) ih
      _ = _ := by ring

theorem evalWC_continuous (wc : WeightedCircle) {α : Type*} [TopologicalSpace α]
    (g : α → ℂ → ℝ) (hg : Continuous (Function.uncurry g)) :
    Continuous (fun a => evalWC wc (g a)) := by
  refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_const)
  exact (wc.cont.comp continuous_snd).mul
    (hg.comp (continuous_fst.prodMk ((continuous_circleMap wc.center wc.radius).comp continuous_snd)))

theorem evalSum_continuous (ms : List WeightedCircle) {α : Type*} [TopologicalSpace α]
    (g : α → ℂ → ℝ) (hg : Continuous (Function.uncurry g)) :
    Continuous (fun a => evalSum ms (g a)) := by
  induction ms with
  | nil => simpa [evalSum] using continuous_const
  | cons wc rest ih =>
    simp only [evalSum, List.map_cons, List.sum_cons] at ih ⊢
    exact (evalWC_continuous wc g hg).add ih

theorem evalWC_integral_swap (wc : WeightedCircle) (g : ℝ → ℂ → ℝ)
    (hcont : Continuous (Function.uncurry g))
    (hbound : ∃ B : ℝ → ℝ, Integrable B volume ∧ ∀ ξ θ, |g ξ (circleMap wc.center wc.radius θ)| ≤ B ξ) :
    evalWC wc (fun z => ∫ ξ : ℝ, g ξ z) = ∫ ξ : ℝ, evalWC wc (g ξ) := by
  rcases hbound with ⟨B, hBint, hBle⟩
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  simp only [evalWC]; rw [integral_const_mul]; congr 1
  rw [intervalIntegral.integral_of_le h2pi]
  simp_rw [intervalIntegral.integral_of_le h2pi]
  rcases isCompact_Icc.exists_bound_of_continuousOn wc.cont.continuousOn with ⟨M0, hM0⟩
  let M := max 0 M0
  have hMnn : 0 ≤ M := le_max_left _ _
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hintProd : Integrable
      (Function.uncurry fun θ ξ => wc.density θ * g ξ (circleMap wc.center wc.radius θ))
      ((volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod volume) := by
    refine ((integrable_const M).mul_prod hBint).mono'
      ((wc.cont.comp continuous_fst).mul
        (hcont.comp (continuous_snd.prodMk ((continuous_circleMap wc.center wc.radius).comp continuous_fst)))).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with ⟨θ, ξ⟩ hθ
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (le_trans (hM0 θ ⟨hθ.1.le, hθ.2⟩) (le_max_right _ _)) (hBle ξ θ) (abs_nonneg _) hMnn
  simp_rw [show ∀ θ, wc.density θ * ∫ ξ : ℝ, g ξ (circleMap wc.center wc.radius θ) =
    ∫ ξ : ℝ, wc.density θ * g ξ (circleMap wc.center wc.radius θ) by intro _; exact (integral_const_mul _ _).symm]
  exact MeasureTheory.integral_integral_swap hintProd

theorem evalSum_integral_swap (ms : List WeightedCircle) (g : ℝ → ℂ → ℝ)
    (hcont : Continuous (Function.uncurry g))
    (hbound : ∃ B : ℝ → ℝ, Integrable B volume ∧ ∀ ξ z, |g ξ z| ≤ B ξ) :
    evalSum ms (fun z => ∫ ξ : ℝ, g ξ z) = ∫ ξ : ℝ, evalSum ms (g ξ) := by
  rcases hbound with ⟨B, hBint, hBle⟩
  induction ms with
  | nil => simp [evalSum]
  | cons wc rest ih =>
    simp only [evalSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalWC_integral_swap wc g hcont ⟨B, hBint, fun ξ θ => hBle ξ _⟩, ih]
    have h1 : Integrable (fun ξ => evalWC wc (g ξ)) volume :=
      (hBint.const_mul (absMassWC wc)).mono' (evalWC_continuous wc g hcont).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs]
          exact abs_evalWC_le wc (hcont.comp (continuous_const.prodMk continuous_id))
            (le_trans (abs_nonneg _) (hBle ξ 0)) fun θ => hBle ξ _)
    have h2 : Integrable (fun ξ => evalSum rest (g ξ)) volume :=
      (hBint.const_mul (absMassSum rest)).mono' (evalSum_continuous rest g hcont).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs]
          exact abs_evalSum_le rest (hcont.comp (continuous_const.prodMk continuous_id))
            (le_trans (abs_nonneg _) (hBle ξ 0)) fun z => hBle ξ z)
    exact (integral_add h1 h2).symm

theorem evalWC_intervalIntegral_swap (wc : WeightedCircle) {a b : ℝ} (hab : a ≤ b)
    (g : ℝ → ℂ → ℝ) (hcont : Continuous (Function.uncurry g)) :
    evalWC wc (fun z => ∫ t in a..b, g t z) = ∫ t in a..b, evalWC wc (g t) := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  simp only [evalWC]; rw [intervalIntegral.integral_const_mul]; congr 1
  rw [intervalIntegral.integral_of_le h2pi, intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le h2pi, intervalIntegral.integral_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hfCont : Continuous (fun p : ℝ × ℝ => wc.density p.1 * g p.2 (circleMap wc.center wc.radius p.1)) :=
    (wc.cont.comp continuous_fst).mul
      (hcont.comp (continuous_snd.prodMk ((continuous_circleMap wc.center wc.radius).comp continuous_fst)))
  rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hfCont.continuousOn with ⟨M, hM⟩
  have hintProd : Integrable
      (Function.uncurry fun θ t => wc.density θ * g t (circleMap wc.center wc.radius θ))
      ((volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Set.Ioc a b))) := by
    refine (integrable_const M).mono' hfCont.aestronglyMeasurable ?_
    have h1ae := (MeasureTheory.Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))
      (ν := volume.restrict (Set.Ioc a b))).ae (ae_restrict_mem measurableSet_Ioc)
    have h2ae := (MeasureTheory.Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))
      (ν := volume.restrict (Set.Ioc a b))).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1ae, h2ae] with ⟨θ, t⟩ hθ ht
    exact hM (θ, t) ⟨⟨hθ.1.le, hθ.2⟩, ⟨ht.1.le, ht.2⟩⟩
  simp_rw [show ∀ θ, wc.density θ * ∫ t in Set.Ioc a b, g t (circleMap wc.center wc.radius θ) =
    ∫ t in Set.Ioc a b, wc.density θ * g t (circleMap wc.center wc.radius θ) by
      intro _; exact (integral_const_mul _ _).symm]
  exact MeasureTheory.integral_integral_swap hintProd

theorem evalSum_intervalIntegral_swap (ms : List WeightedCircle) {a b : ℝ} (hab : a ≤ b)
    (g : ℝ → ℂ → ℝ) (hcont : Continuous (Function.uncurry g)) :
    evalSum ms (fun z => ∫ t in a..b, g t z) = ∫ t in a..b, evalSum ms (g t) := by
  induction ms with
  | nil => simp [evalSum]
  | cons wc rest ih =>
    simp only [evalSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalWC_intervalIntegral_swap wc hab g hcont, ih]
    exact (intervalIntegral.integral_add
      ((evalWC_continuous wc g hcont).intervalIntegrable a b)
      ((evalSum_continuous rest g hcont).intervalIntegrable a b)).symm

end ZhangZagierC82a
