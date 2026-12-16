module

public import ZhangZagierLB.FrullaniKernel
import ZhangZagierLB.FftLookupSound


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory Filter Topology

private theorem ae_circleMap_ne_prod (wc₁ wc₂ : WeightedCircle) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod
        (volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))),
      circleMap wc₁.center wc₁.radius p.1 ≠ circleMap wc₂.center wc₂.radius p.2 := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hcont : Continuous (fun p : ℝ × ℝ =>
      circleMap wc₁.center wc₁.radius p.1 - circleMap wc₂.center wc₂.radius p.2) :=
    ((continuous_circleMap wc₁.center wc₁.radius).comp continuous_fst).sub
      ((continuous_circleMap wc₂.center wc₂.radius).comp continuous_snd)
  have hmeas : MeasurableSet {p : ℝ × ℝ | circleMap wc₁.center wc₁.radius p.1 ≠
      circleMap wc₂.center wc₂.radius p.2} := by
    have hclosed : IsClosed {p : ℝ × ℝ | circleMap wc₁.center wc₁.radius p.1 =
        circleMap wc₂.center wc₂.radius p.2} := by
      have heq : {p : ℝ × ℝ | circleMap wc₁.center wc₁.radius p.1 =
          circleMap wc₂.center wc₂.radius p.2} = (fun p : ℝ × ℝ =>
          circleMap wc₁.center wc₁.radius p.1 - circleMap wc₂.center wc₂.radius p.2) ⁻¹' {0} := by
        ext p; simp [sub_eq_zero]
      rw [heq]; exact isClosed_singleton.preimage hcont
    exact hclosed.measurableSet.compl
  rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas]
  filter_upwards with θ₁
  let a : ℂ := (circleMap wc₁.center wc₁.radius θ₁ - wc₂.center) / (wc₂.radius : ℂ)
  have hae := ae_circleMap_ne a
  rw [Set.uIoc_of_le h2pi.le] at hae
  filter_upwards [hae] with θ₂ hθ₂ heq
  apply hθ₂
  have hrC : (wc₂.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr wc₂.radius_pos.ne'
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, a] at heq ⊢
  rw [eq_div_iff hrC]; linear_combination -heq

private theorem tendsto_evalWC_frullani (wc₁ wc₂ : WeightedCircle) :
    Tendsto
      (fun n : ℕ => evalWC wc₁ (fun x => evalWC wc₂ (fun y =>
        frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖x - y‖)))
      atTop
      (𝓝 (2 * evalWC wc₁ (fun x => evalWC wc₂ (fun y => Real.log ‖x - y‖)))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rcases isCompact_Icc.exists_bound_of_continuousOn wc₁.cont.continuousOn with ⟨M₁, hM₁⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn wc₂.cont.continuousOn with ⟨M₂, hM₂⟩
  let B₁ := max 0 M₁; let B₂ := max 0 M₂
  let F : ℕ → ℝ × ℝ → ℝ := fun n p =>
    wc₁.density p.1 * wc₂.density p.2 *
      frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)
        ‖circleMap wc₁.center wc₁.radius p.1 - circleMap wc₂.center wc₂.radius p.2‖
  let G : ℝ × ℝ → ℝ := fun p =>
    wc₁.density p.1 * wc₂.density p.2 *
      (2 * Real.log ‖circleMap wc₁.center wc₁.radius p.1 - circleMap wc₂.center wc₂.radius p.2‖)
  let dom : ℝ × ℝ → ℝ := fun p =>
    (B₁ * B₂ * 2) * |Real.log ‖circleMap wc₁.center wc₁.radius p.1 - circleMap wc₂.center wc₂.radius p.2‖|
  have hdomInt : Integrable dom (μ.prod μ) :=
    (integrable_abs_log_circle_prod wc₁ wc₂).const_mul (B₁ * B₂ * 2)
  have hFCont : ∀ n : ℕ, Continuous (F n) := fun n => by
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ((wc₁.cont.comp continuous_fst).mul (wc₂.cont.comp continuous_snd)).mul
      ((frullaniKern_continuous (by positivity) (le_trans (inv_le_one_of_one_le₀ h1) h1)).comp
        (((continuous_circleMap wc₁.center wc₁.radius).comp continuous_fst).sub
          ((continuous_circleMap wc₂.center wc₂.radius).comp continuous_snd)).norm)
  have h1ae := (MeasureTheory.Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 2 * π)))
  have h2ae := (MeasureTheory.Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 2 * π)))
  have hbound : ∀ n : ℕ, ∀ᵐ p ∂(μ.prod μ), ‖F n p‖ ≤ dom p := fun n => by
    filter_upwards [h1ae, h2ae, ae_circleMap_ne_prod wc₁ wc₂] with ⟨θ₁, θ₂⟩ hθ₁ hθ₂ hne
    have hfk := abs_frullaniKern_le (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)
      (by positivity : (0 : ℝ) < (n + 1 : ℝ)) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hd1 : |wc₁.density θ₁| ≤ B₁ := le_trans (hM₁ θ₁ ⟨hθ₁.1.le, hθ₁.2⟩) (le_max_right _ _)
    have hd2 : |wc₂.density θ₂| ≤ B₂ := le_trans (hM₂ θ₂ ⟨hθ₂.1.le, hθ₂.2⟩) (le_max_right _ _)
    simp only [F, dom, Real.norm_eq_abs, abs_mul]
    calc |wc₁.density θ₁| * |wc₂.density θ₂| *
            |frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)
              ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖|
        ≤ (B₁ * B₂) * (2 * |Real.log ‖circleMap wc₁.center wc₁.radius θ₁ -
            circleMap wc₂.center wc₂.radius θ₂‖|) :=
          mul_le_mul (mul_le_mul hd1 hd2 (abs_nonneg _) (le_max_left _ _)) hfk (abs_nonneg _)
            (mul_nonneg (le_max_left _ _) (le_max_left _ _))
      _ = _ := by ring
  have hlim : ∀ᵐ p ∂(μ.prod μ), Tendsto (fun n : ℕ => F n p) atTop (𝓝 (G p)) := by
    filter_upwards [ae_circleMap_ne_prod wc₁ wc₂] with ⟨θ₁, θ₂⟩ hne
    exact (tendsto_frullaniKern (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).const_mul
      (wc₁.density θ₁ * wc₂.density θ₂)
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence dom
    (fun n => (hFCont n).aestronglyMeasurable) hdomInt hbound hlim
  have hFInt : ∀ n, Integrable (F n) (μ.prod μ) := fun n =>
    hdomInt.mono' (hFCont n).aestronglyMeasurable (hbound n)
  have hGInt : Integrable G (μ.prod μ) := by
    refine hdomInt.mono' ?_ ?_
    · have hcs : Continuous (fun p : ℝ × ℝ =>
          circleMap wc₁.center wc₁.radius p.1 - circleMap wc₂.center wc₂.radius p.2) :=
        ((continuous_circleMap wc₁.center wc₁.radius).comp continuous_fst).sub
          ((continuous_circleMap wc₂.center wc₂.radius).comp continuous_snd)
      exact ((((wc₁.cont.comp continuous_fst).mul (wc₂.cont.comp continuous_snd)).measurable).mul
        (measurable_const.mul (Real.measurable_log.comp hcs.norm.measurable))).aestronglyMeasurable
    · filter_upwards [h1ae, h2ae] with ⟨θ₁, θ₂⟩ hθ₁ hθ₂
      have hd1 : |wc₁.density θ₁| ≤ B₁ := le_trans (hM₁ θ₁ ⟨hθ₁.1.le, hθ₁.2⟩) (le_max_right _ _)
      have hd2 : |wc₂.density θ₂| ≤ B₂ := le_trans (hM₂ θ₂ ⟨hθ₂.1.le, hθ₂.2⟩) (le_max_right _ _)
      simp only [G, dom, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by positivity)]
      calc |wc₁.density θ₁| * |wc₂.density θ₂| *
              (2 * |Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖|)
          ≤ (B₁ * B₂) * (2 * |Real.log ‖circleMap wc₁.center wc₁.radius θ₁ -
              circleMap wc₂.center wc₂.radius θ₂‖|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hd1 hd2 (abs_nonneg _) (le_max_left _ _)) (by positivity)
        _ = _ := by ring
  have hLHS : ∀ n : ℕ, evalWC wc₁ (fun x => evalWC wc₂ (fun y =>
      frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖x - y‖)) =
      ((2 * π)⁻¹ * (2 * π)⁻¹) * ∫ p, F n p ∂(μ.prod μ) := fun n => by
    rw [MeasureTheory.integral_prod (F n) (hFInt n)]
    simp only [evalWC, intervalIntegral.integral_of_le h2pi.le]
    have hpull : ∀ θ₁ : ℝ, wc₁.density θ₁ * ((2 * π)⁻¹ *
        ∫ θ₂ in Set.Ioc 0 (2 * π), wc₂.density θ₂ *
          frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)
            ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖) =
        (2 * π)⁻¹ * ∫ θ₂ : ℝ, F n (θ₁, θ₂) ∂μ := fun θ₁ => by
      simp_rw [show ∀ θ₂, F n (θ₁, θ₂) = wc₁.density θ₁ * (wc₂.density θ₂ *
          frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)
            ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖) by
        intro _; simp only [F]; ring, integral_const_mul]
      dsimp only [μ]; ring
    simp_rw [hpull, integral_const_mul]; dsimp only [μ]; ring
  have hRHS : 2 * evalWC wc₁ (fun x => evalWC wc₂ (fun y => Real.log ‖x - y‖)) =
      ((2 * π)⁻¹ * (2 * π)⁻¹) * ∫ p, G p ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod G hGInt]
    simp only [evalWC, intervalIntegral.integral_of_le h2pi.le]
    have hpull : ∀ θ₁ : ℝ, wc₁.density θ₁ * ((2 * π)⁻¹ *
        ∫ θ₂ in Set.Ioc 0 (2 * π), wc₂.density θ₂ *
          Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖) =
        (2 * π)⁻¹ * (2⁻¹ * ∫ θ₂ : ℝ, G (θ₁, θ₂) ∂μ) := fun θ₁ => by
      simp_rw [show ∀ θ₂, G (θ₁, θ₂) = 2 * (wc₁.density θ₁ * (wc₂.density θ₂ *
          Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖)) by
        intro _; simp only [G]; ring, integral_const_mul]
      dsimp only [μ]; ring
    simp_rw [hpull, integral_const_mul]; dsimp only [μ]; ring
  simp_rw [hLHS, hRHS]
  exact htend.const_mul ((2 * π)⁻¹ * (2 * π)⁻¹)

private theorem evalWC_log_intervalIntegrable (wc₁ wc₂ : WeightedCircle) :
    IntervalIntegrable (fun θ₁ => wc₁.density θ₁ *
      evalWC wc₂ (fun y => Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - y‖))
      volume 0 (2 * π) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rcases isCompact_Icc.exists_bound_of_continuousOn wc₁.cont.continuousOn with ⟨M₁, hM₁⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn wc₂.cont.continuousOn with ⟨M₂, hM₂⟩
  let B₁ := max 0 M₁; let B₂ := max 0 M₂
  have hprod : Integrable (fun p : ℝ × ℝ => wc₁.density p.1 * wc₂.density p.2 *
      Real.log ‖circleMap wc₁.center wc₁.radius p.1 - circleMap wc₂.center wc₂.radius p.2‖) (μ.prod μ) := by
    refine ((integrable_abs_log_circle_prod wc₁ wc₂).const_mul (B₁ * B₂)).mono' ?_ ?_
    · have hcs : Continuous (fun p : ℝ × ℝ =>
          circleMap wc₁.center wc₁.radius p.1 - circleMap wc₂.center wc₂.radius p.2) :=
        ((continuous_circleMap wc₁.center wc₁.radius).comp continuous_fst).sub
          ((continuous_circleMap wc₂.center wc₂.radius).comp continuous_snd)
      exact ((((wc₁.cont.comp continuous_fst).mul (wc₂.cont.comp continuous_snd)).measurable).mul
        (Real.measurable_log.comp hcs.norm.measurable)).aestronglyMeasurable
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
  have hrew : (fun θ₁ : ℝ => wc₁.density θ₁ *
      evalWC wc₂ (fun y => Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - y‖)) =
      (fun θ₁ : ℝ => (2 * π)⁻¹ * ∫ θ₂ : ℝ, wc₁.density θ₁ * wc₂.density θ₂ *
        Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖ ∂μ) := by
    ext θ₁; simp only [evalWC, intervalIntegral.integral_of_le h2pi.le]
    simp_rw [show ∀ θ₂, wc₁.density θ₁ * wc₂.density θ₂ *
        Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖ =
        wc₁.density θ₁ * (wc₂.density θ₂ *
          Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖) by
      intro _; ring, integral_const_mul]
    dsimp only [μ]; ring
  rw [hrew, intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le]
  exact hprod.integral_prod_left.const_mul (2 * π)⁻¹

theorem energySum_log_nonpos_of_mass_zero (ms : List WeightedCircle) (h0 : totalMass ms = 0) :
    evalSum ms (fun x => evalSum ms (fun y => Real.log ‖x - y‖)) ≤ 0 := by
  have hfrulLe : ∀ n : ℕ, evalSum ms (fun x => evalSum ms (fun y =>
      frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖x - y‖)) ≤ 0 := fun n => by
    let a : ℝ := (n + 1 : ℝ)⁻¹; let b : ℝ := (n + 1 : ℝ)
    have ha : 0 < a := by positivity
    have h1 : (1 : ℝ) ≤ b := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hab : a ≤ b := le_trans (inv_le_one_of_one_le₀ h1) h1
    let K : ℝ → ℂ → ℂ → ℝ := fun t x y => (Real.exp (-t) - Real.exp (-‖x - y‖ ^ 2 * t)) * (max a t)⁻¹
    have hKeq : ∀ x y : ℂ, frullaniKern a b ‖x - y‖ = ∫ t in a..b, K t x y := fun x y =>
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hab] at ht; simp only [K, max_eq_right ht.1, div_eq_mul_inv]
    have hKContXY : Continuous (Function.uncurry fun (p : ℝ × ℂ) y => K p.1 p.2 y) :=
      Continuous.mul (by fun_prop)
        (Continuous.inv₀ (continuous_const.max (continuous_fst.comp continuous_fst))
          fun p => (lt_of_lt_of_le ha (le_max_left _ _)).ne')
    have hySwap : ∀ x : ℂ, evalSum ms (fun y => frullaniKern a b ‖x - y‖) =
        ∫ t in a..b, evalSum ms (fun y => K t x y) := fun x => by
      simp_rw [hKeq x]
      exact evalSum_intervalIntegral_swap ms hab (fun t y => K t x y)
        (hKContXY.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
    change evalSum ms (fun x => evalSum ms (fun y => frullaniKern a b ‖x - y‖)) ≤ 0
    simp_rw [hySwap]
    have hKContX : Continuous (Function.uncurry fun t x => evalSum ms fun y => K t x y) :=
      evalSum_continuous ms (fun (p : ℝ × ℂ) y => K p.1 p.2 y) hKContXY
    rw [evalSum_intervalIntegral_swap ms hab (fun t x => evalSum ms fun y => K t x y) hKContX]
    have hneg := intervalIntegral.integral_mono_on (g := fun _ => (0 : ℝ)) (μ := volume) hab
      ((evalSum_continuous ms (fun t x => evalSum ms fun y => K t x y) hKContX).intervalIntegrable a b)
      (intervalIntegrable_const (c := (0 : ℝ)) (μ := volume)) fun t ht => by
        have htPos : 0 < t := lt_of_lt_of_le ha ht.1
        have hyLin : ∀ x : ℂ, evalSum ms (fun y => K t x y) =
            (max a t)⁻¹ * (Real.exp (-t) * totalMass ms -
              evalSum ms (fun y => Real.exp (-t * ‖x - y‖ ^ 2))) := fun x => by
          simp_rw [show ∀ y : ℂ, K t x y = (max a t)⁻¹ * (Real.exp (-t) - Real.exp (-t * ‖x - y‖ ^ 2)) by
            intro _; simp only [K]; ring, evalSum_const_mul]
          congr 1
          rw [evalSum_sub ms continuous_const (by fun_prop), evalSum_const]
        simp_rw [hyLin, h0, mul_zero, zero_sub,
          show ∀ x : ℂ, (max a t)⁻¹ * -evalSum ms (fun y => Real.exp (-t * ‖x - y‖ ^ 2)) =
            (-(max a t)⁻¹) * evalSum ms (fun y => Real.exp (-t * ‖x - y‖ ^ 2)) by intro _; ring,
          evalSum_const_mul]
        have hge := gaussEnergy_nonneg ms htPos
        have hinvNn : 0 ≤ (max a t)⁻¹ := inv_nonneg.mpr (le_trans ha.le (le_max_left _ _))
        unfold gaussEnergy at hge; nlinarith
    simpa using hneg
  have htendSum : ∀ (l₁ l₂ : List WeightedCircle),
      Tendsto (fun n : ℕ => evalSum l₁ (fun x => evalSum l₂ (fun y =>
          frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖x - y‖)))
        atTop (𝓝 (2 * evalSum l₁ (fun x => evalSum l₂ (fun y => Real.log ‖x - y‖)))) := fun l₁ l₂ => by
    induction l₁ with
    | nil => simp [evalSum]
    | cons wc₁ rest₁ ih₁ =>
      simp only [evalSum, List.map_cons, List.sum_cons, mul_add] at ih₁ ⊢
      refine Tendsto.add ?_ ih₁
      clear ih₁ rest₁
      induction l₂ with
      | nil => simp [evalWC]
      | cons wc₂ rest₂ ih₂ =>
        simp only [List.map_cons, List.sum_cons] at ih₂ ⊢
        have hsplitN : ∀ n : ℕ,
            evalWC wc₁ (fun x => evalWC wc₂ (fun y => frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖x - y‖) +
              (rest₂.map fun wc => evalWC wc (fun y => frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖x - y‖)).sum) =
            evalWC wc₁ (fun x => evalWC wc₂ (fun y => frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖x - y‖)) +
            evalWC wc₁ (fun x => (rest₂.map fun wc => evalWC wc (fun y => frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖x - y‖)).sum) := fun n => by
          have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hunc : Continuous (Function.uncurry fun x y : ℂ =>
              frullaniKern ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖x - y‖) :=
            (frullaniKern_continuous (by positivity) (le_trans (inv_le_one_of_one_le₀ h1) h1)).comp
              (continuous_fst.sub continuous_snd).norm
          exact evalWC_add wc₁ (evalWC_continuous wc₂ _ hunc) (evalSum_continuous rest₂ _ hunc)
        have hsplitLim :
            evalWC wc₁ (fun x => evalWC wc₂ (fun y => Real.log ‖x - y‖) +
              (rest₂.map fun wc => evalWC wc (fun y => Real.log ‖x - y‖)).sum) =
            evalWC wc₁ (fun x => evalWC wc₂ (fun y => Real.log ‖x - y‖)) +
            evalWC wc₁ (fun x => (rest₂.map fun wc => evalWC wc (fun y => Real.log ‖x - y‖)).sum) := by
          have hintList : ∀ l : List WeightedCircle,
              IntervalIntegrable (fun θ₁ => wc₁.density θ₁ *
                (l.map fun wc => evalWC wc (fun y => Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - y‖)).sum)
                volume 0 (2 * π) := fun l => by
            induction l with
            | nil => simp [intervalIntegrable_const]
            | cons w r ihr =>
              simp only [List.map_cons, List.sum_cons, mul_add]
              exact (evalWC_log_intervalIntegrable wc₁ w).add ihr
          exact evalWC_add_of_integrable wc₁ (evalWC_log_intervalIntegrable wc₁ wc₂) (hintList rest₂)
        simp_rw [hsplitN, hsplitLim, mul_add]
        exact (tendsto_evalWC_frullani wc₁ wc₂).add ih₂
  linarith [le_of_tendsto (htendSum ms ms) (Eventually.of_forall hfrulLe)]

end ZhangZagierC82a
