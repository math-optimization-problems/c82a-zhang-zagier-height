module

public import ZhangZagierLB.PlaneMinPrinciple
import ZhangZagierLB.CertPolys


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory Filter Topology Polynomial

noncomputable def rootCircleWC (α : ℂ) (ε w : ℝ) (hε : 0 < ε) : WeightedCircle where
  center := α
  radius := ε
  radius_pos := hε
  density := fun _ => w
  cont := continuous_const

theorem evalWC_rootCircle (α : ℂ) (ε : ℝ) (hε : 0 < ε) (f : ℂ → ℝ) :
    evalWC (rootCircleWC α ε ε hε) f = ε * Real.circleAverage f α ε := by
  simp only [evalWC, rootCircleWC, Real.circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  ring

theorem evalSum_append (l₁ l₂ : List WeightedCircle) (f : ℂ → ℝ) :
    evalSum (l₁ ++ l₂) f = evalSum l₁ f + evalSum l₂ f := by
  simp [evalSum, List.map_append, List.sum_append]

theorem evalSum_scaleNeg (l : List WeightedCircle) (f : ℂ → ℝ) :
    evalSum (l.map (scaleCircle (-1))) f = -evalSum l f := by
  induction l with
  | nil => simp [evalSum]
  | cons wc rest ih =>
    simp only [evalSum, List.map_cons, List.sum_cons, evalWC_scaleCircle] at ih ⊢
    linarith

theorem evalSum_log_symm (l₁ l₂ : List WeightedCircle) :
    evalSum l₁ (fun x => evalSum l₂ (fun y => Real.log ‖x - y‖)) =
      evalSum l₂ (fun x => evalSum l₁ (fun y => Real.log ‖x - y‖)) := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hintSingle : ∀ (wc₁ wc₂ : WeightedCircle),
      IntervalIntegrable (fun θ₁ => wc₁.density θ₁ *
        evalWC wc₂ (fun y => Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - y‖)) volume 0 (2 * π) := by
    intro wc₁ wc₂
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
    have hrew : (fun θ₁ : ℝ => wc₁.density θ₁ *
        evalWC wc₂ (fun y => Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - y‖)) =
        (fun θ₁ : ℝ => (2 * π)⁻¹ * ∫ θ₂ : ℝ, wc₁.density θ₁ * wc₂.density θ₂ *
          Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖ ∂μ) := by
      ext θ₁; simp only [evalWC, intervalIntegral.integral_of_le h2pi.le]
      simp_rw [show ∀ θ₂, wc₁.density θ₁ * wc₂.density θ₂ *
        Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖ =
        wc₁.density θ₁ * (wc₂.density θ₂ *
          Real.log ‖circleMap wc₁.center wc₁.radius θ₁ - circleMap wc₂.center wc₂.radius θ₂‖) from
        fun _ => by ring, integral_const_mul]; dsimp only [μ]; ring
    rw [hrew, intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le]
    exact (integrable_weighted_log_prod wc₁ wc₂).integral_prod_left.const_mul (2 * π)⁻¹
  have hintList : ∀ (wc : WeightedCircle) (l : List WeightedCircle),
      IntervalIntegrable (fun θ₁ => wc.density θ₁ *
        evalSum l (fun y => Real.log ‖circleMap wc.center wc.radius θ₁ - y‖)) volume 0 (2 * π) := by
    intro wc l
    induction l with
    | nil => simp [evalSum, intervalIntegrable_const]
    | cons w r ih => simp only [evalSum, List.map_cons, List.sum_cons, mul_add] at ih ⊢; exact (hintSingle wc w).add ih
  have hwcSum : ∀ (wc : WeightedCircle) (l : List WeightedCircle),
      evalWC wc (fun x => evalSum l (fun y => Real.log ‖x - y‖)) =
        (l.map (fun wc₂ => evalWC wc (fun x => evalWC wc₂ (fun y => Real.log ‖x - y‖)))).sum := by
    intro wc l
    induction l with
    | nil => simp [evalSum, evalWC]
    | cons wc₂ rest ih =>
      simp only [evalSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [evalWC_add_of_integrable wc (hintSingle wc wc₂) (hintList wc rest), ih]
  induction l₁ with
  | nil =>
    simp only [evalSum, List.map_nil, List.sum_nil]
    have h0 : ∀ l : List WeightedCircle, (l.map (fun wc => evalWC wc (fun _ => (0 : ℝ)))).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ _ => simp [evalWC]
    exact (h0 l₂).symm
  | cons wc₁ rest₁ ih₁ =>
    have hcons : ∀ (w : WeightedCircle) (r : List WeightedCircle) (f : ℂ → ℝ),
        evalSum (w :: r) f = evalWC w f + evalSum r f := fun _ _ _ => rfl
    rw [hcons wc₁ rest₁, hwcSum wc₁ l₂, ih₁]
    simp_rw [hcons wc₁ rest₁]
    clear ih₁
    induction l₂ with
    | nil => simp [evalSum]
    | cons wc₂ r ihr =>
      simp only [List.map_cons, List.sum_cons]
      rw [hcons wc₂ r, hcons wc₂ r]
      rw [evalWC_add_of_integrable wc₂ (hintSingle wc₂ wc₁) (hintList wc₂ rest₁), evalWC_log_symm wc₁ wc₂]
      linarith

theorem rootCircle_log_eval (α : ℂ) {ε : ℝ} (hε : 0 < ε) (x : ℂ) :
    evalWC (rootCircleWC α ε ε hε) (fun y => Real.log ‖x - y‖) = ε * Real.log (max ‖α - x‖ ε) := by
  rw [evalWC_rootCircle]
  rw [Real.circleAverage_congr_sphere (f₂ := fun y => Real.log ‖y - x‖) fun y _ => by rw [norm_sub_rev],
    circleAverage_log_norm_sub_eq α x hε]

theorem continuous_rootCircle_log (α : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun x : ℂ => evalWC (rootCircleWC α ε ε hε) (fun y => Real.log ‖x - y‖)) := by
  simp_rw [rootCircle_log_eval α hε]
  exact continuous_const.mul (Continuous.log ((continuous_const.sub continuous_id).norm.max continuous_const)
    fun x => (lt_of_lt_of_le hε (le_max_right _ _)).ne')

theorem rootCircle_pair_ge (α β : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * (if α = β then Real.log ε else Real.log ‖α - β‖) ≤
      evalWC (rootCircleWC α ε ε hε) (fun x => evalWC (rootCircleWC β ε ε hε) (fun y => Real.log ‖x - y‖)) := by
  simp_rw [rootCircle_log_eval β hε]
  rw [evalWC_rootCircle]
  have hsm : Real.circleAverage (fun x => ε * Real.log (max ‖β - x‖ ε)) α ε =
      ε * Real.circleAverage (fun x => Real.log (max ‖x - β‖ ε)) α ε := by
    change Real.circleAverage (ε • fun x => Real.log (max ‖β - x‖ ε)) α ε = _
    rw [Real.circleAverage_smul, smul_eq_mul]
    congr 1; exact Real.circleAverage_congr_sphere fun x _ => by rw [norm_sub_rev]
  rw [hsm, show ε * (ε * Real.circleAverage (fun x => Real.log (max ‖x - β‖ ε)) α ε) =
      ε ^ 2 * Real.circleAverage (fun x => Real.log (max ‖x - β‖ ε)) α ε by ring]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  split_ifs with heq
  · subst heq
    rw [Real.circleAverage_congr_sphere (f₂ := fun _ => Real.log ε) fun x hx => by
      have hx' : ‖x - α‖ = ε := by simpa [Metric.mem_sphere, Complex.dist_eq, abs_of_pos hε] using hx
      rw [hx', max_self], Real.circleAverage_const]
  · have h2pi : (0 : ℝ) < 2 * π := by positivity
    have hciMax : CircleIntegrable (fun x => Real.log (max ‖x - β‖ ε)) α ε :=
      ((Continuous.log ((continuous_id.sub continuous_const).norm.max continuous_const)
        fun x => (lt_of_lt_of_le hε (le_max_right _ _)).ne').comp
        (continuous_circleMap α ε)).intervalIntegrable _ _
    have hmono : Real.circleAverage (fun x => Real.log ‖x - β‖) α ε ≤
        Real.circleAverage (fun x => Real.log (max ‖x - β‖ ε)) α ε := by
      rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul,
        intervalIntegral.integral_of_le h2pi.le, intervalIntegral.integral_of_le h2pi.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hi1 : Integrable (fun θ => Real.log ‖circleMap α ε θ - β‖) (volume.restrict (Set.Ioc 0 (2 * π))) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mp
          (by simpa [CircleIntegrable] using circleIntegrable_log_norm_sub_const (c := α) (r := ε) (a := β))
      have hi2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mp hciMax
      refine MeasureTheory.integral_mono_ae hi1 hi2 ?_
      have hae := ae_circleMap_ne ((β - α) / (ε : ℂ))
      rw [Set.uIoc_of_le h2pi.le] at hae
      filter_upwards [hae] with θ hθ
      have hneCm : circleMap α ε θ - β ≠ 0 := fun h0 => hθ (by
        have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at h0 ⊢
        rw [eq_div_iff hεC]; linear_combination h0)
      exact Real.log_le_log (norm_pos_iff.mpr hneCm) (le_max_left _ _)
    rw [circleAverage_log_norm_sub_eq α β hε] at hmono
    exact le_trans (Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr heq)) (le_max_left _ _)) hmono

theorem rootCircle_self_energy_ge (rList : List ℂ) (hnd : rList.Nodup) {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * (rList.map (fun α => ((rList.erase α).map (fun β => Real.log ‖α - β‖)).sum + Real.log ε)).sum ≤
      evalSum (rList.map (fun α => rootCircleWC α ε ε hε))
        (fun x => evalSum (rList.map (fun β => rootCircleWC β ε ε hε)) (fun y => Real.log ‖x - y‖)) := by
  have hsumC : ∀ l : List ℂ, Continuous (fun x =>
      evalSum (l.map (fun γ => rootCircleWC γ ε ε hε)) (fun y => Real.log ‖x - y‖)) := by
    intro l; induction l with
    | nil => simpa [evalSum] using continuous_const
    | cons γ rr ih =>
      simp only [evalSum, List.map_cons, List.sum_cons] at ih ⊢
      exact (continuous_rootCircle_log γ hε).add ih
  have hexpInner : ∀ (α : ℂ) (l₂ : List ℂ),
      evalWC (rootCircleWC α ε ε hε)
        (fun x => evalSum (l₂.map (fun β => rootCircleWC β ε ε hε)) (fun y => Real.log ‖x - y‖)) =
      (l₂.map (fun β => evalWC (rootCircleWC α ε ε hε)
        (fun x => evalWC (rootCircleWC β ε ε hε) (fun y => Real.log ‖x - y‖)))).sum := by
    intro α l₂; induction l₂ with
    | nil => simp [evalSum, evalWC]
    | cons β r ihr =>
      change evalWC (rootCircleWC α ε ε hε)
        (fun x => evalWC (rootCircleWC β ε ε hε) (fun y => Real.log ‖x - y‖) +
          evalSum (r.map (fun γ => rootCircleWC γ ε ε hε)) (fun y => Real.log ‖x - y‖)) = _
      rw [evalWC_add _ (continuous_rootCircle_log β hε) (hsumC r), ihr]
      rfl
  have houter : evalSum (rList.map (fun α => rootCircleWC α ε ε hε))
      (fun x => evalSum (rList.map (fun β => rootCircleWC β ε ε hε)) (fun y => Real.log ‖x - y‖)) =
      (rList.map (fun α => (rList.map (fun β => evalWC (rootCircleWC α ε ε hε)
        (fun x => evalWC (rootCircleWC β ε ε hε) (fun y => Real.log ‖x - y‖)))).sum)).sum := by
    simp only [evalSum, List.map_map]; congr 1
    exact List.map_congr_left fun α _ => by simpa [evalSum, List.map_map, Function.comp_def] using hexpInner α rList
  have hlistLe : ∀ (ls : List ℂ) (f g : ℂ → ℝ), (∀ x ∈ ls, f x ≤ g x) → (ls.map f).sum ≤ (ls.map g).sum := by
    intro ls f g hfg; induction ls with
    | nil => simp
    | cons x r ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hfg x (List.mem_cons_self ..)) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
  rw [houter, ← List.sum_map_mul_left]
  refine hlistLe rList _ _ fun α hα => ?_
  have hiteSum : ∀ (l₂ : List ℂ), l₂.Nodup → α ∈ l₂ →
      ((l₂.erase α).map (fun β => Real.log ‖α - β‖)).sum + Real.log ε =
        (l₂.map (fun β => if α = β then Real.log ε else Real.log ‖α - β‖)).sum := by
    intro l₂ hl₂ hαM; induction l₂ with
    | nil => cases hαM
    | cons b rest ih =>
      rcases List.nodup_cons.mp hl₂ with ⟨hbNot, hrestNd⟩
      by_cases hab : α = b
      · subst hab; simp only [List.erase_cons_head, List.map_cons, List.sum_cons, ↓reduceIte]
        have hrEq : rest.map (fun β => if α = β then Real.log ε else Real.log ‖α - β‖) =
            rest.map (fun β => Real.log ‖α - β‖) :=
          List.map_congr_left fun β hβ => by simp only [show α ≠ β from fun h => hbNot (h ▸ hβ), ↓reduceIte]
        rw [hrEq]; ring
      · have hba : (b == α) = false := beq_false_of_ne (Ne.symm hab)
        simp only [List.erase_cons, hba, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hab]
        linarith [ih hrestNd ((List.mem_cons.mp hαM).resolve_left hab)]
  rw [hiteSum rList hnd hα, ← List.sum_map_mul_left]
  exact hlistLe rList _ _ fun β _ => rootCircle_pair_ge α β hε

end ZhangZagierC82a
