module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import ZhangZagierLB.AuxPolyPotential


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory Filter Topology Polynomial

private noncomputable def auxPotBase (a : ℕ → ℝ) (K : ℕ) (z : ℂ) : ℝ :=
  (1 - a 0) * (Real.posLog ‖z‖ + Real.posLog ‖1 - z‖) +
  (trigPoly a K (circleReflect z)).re + (trigPoly a K (circleReflect (1 - z))).re +
  selfEnergy a K

private theorem continuous_auxPotBase (a : ℕ → ℝ) (K : ℕ) : Continuous (auxPotBase a K) := by
  have hrew : auxPotBase a K = fun z =>
      (Real.posLog ‖z‖ + Real.posLog ‖1 - z‖) - unitCirclePot a K z -
      unitCirclePot a K (1 - z) + selfEnergy a K := by
    ext z; dsimp only [auxPotBase, unitCirclePot]; ring
  rw [hrew]
  have hpl : Continuous (fun z : ℂ => Real.posLog ‖z‖) :=
    continuous_iff_continuousAt.mpr fun z => Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨ε, hε, fun w hw => by
        rw [Real.dist_eq]; rw [Complex.dist_eq] at hw
        exact lt_of_le_of_lt (abs_posLog_norm_sub_le w z) hw⟩
  exact (((hpl.add (hpl.comp (continuous_const.sub continuous_id))).sub (continuous_unitCirclePot a K)).sub
    ((continuous_unitCirclePot a K).comp (continuous_const.sub continuous_id))).add continuous_const

open Classical in
private theorem auxPot_lsc (a : ℕ → ℝ) (K : ℕ) (polys : List (ℝ × Polynomial ℤ)) (m : ℝ)
    (hpolys : ∀ p ∈ polys, 0 < p.1 ∧ 0 < p.2.leadingCoeff ∧ 0 < p.2.natDegree) :
    LowerSemicontinuous (fun z => if z ∈ symZeroSet polys then m else auxPotential a K polys z) := by
  have hZClosed : IsClosed (symZeroSet polys) := (finite_symZeroSet polys hpolys).isClosed
  intro z
  by_cases hzZ : z ∈ symZeroSet polys
  · intro y hy
    simp only [hzZ, ↓reduceIte] at hy
    rcases hzZ with ⟨p₀, hp₀Mem, hp₀Zero⟩
    have hp₀W : 0 < p₀.1 := (hpolys p₀ hp₀Mem).1
    have hbaseNear : ∀ᶠ w in 𝓝 z, auxPotBase a K z - 1 ≤ auxPotBase a K w := by
      filter_upwards [(continuous_auxPotBase a K).continuousAt.eventually
        (Ioi_mem_nhds (by linarith : auxPotBase a K z - 1 < auxPotBase a K z))] with w hw using hw.le
    have hlistUb : ∀ (l : List (ℝ × Polynomial ℤ)), (∀ p ∈ l, 0 < p.1) →
        ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ (_ : w ∉ symZeroSet polys),
          (l.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval w‖)).sum ≤ C := by
      intro l hl
      induction l with
      | nil => exact ⟨0, Eventually.of_forall fun _ _ => by simp⟩
      | cons q rest ih =>
        have hq := hl q (List.mem_cons_self ..)
        rcases ih fun r hr => hl r (List.mem_cons_of_mem _ hr) with ⟨Cr, hCr⟩
        have hc : Continuous (fun w : ℂ => ‖((symPoly q.2).map (Int.castRingHom ℂ)).eval w‖) :=
          ((symPoly q.2).map (Int.castRingHom ℂ)).continuous.norm
        set M := max 1 (‖((symPoly q.2).map (Int.castRingHom ℂ)).eval z‖ + 1)
        have hqEv : ∀ᶠ w in 𝓝 z, ‖((symPoly q.2).map (Int.castRingHom ℂ)).eval w‖ ≤ M := by
          filter_upwards [hc.continuousAt.eventually
            (Iio_mem_nhds (lt_of_lt_of_le (lt_add_one _) (le_max_right 1 _)))] with w hw using hw.le
        refine ⟨q.1 * Real.log M + Cr, ?_⟩
        filter_upwards [hqEv, hCr] with w hwM hwr hwZ
        simp only [List.map_cons, List.sum_cons]
        have hlogQ : Real.log ‖((symPoly q.2).map (Int.castRingHom ℂ)).eval w‖ ≤ Real.log M := by
          by_cases h0 : ‖((symPoly q.2).map (Int.castRingHom ℂ)).eval w‖ = 0
          · rw [h0, Real.log_zero]; exact Real.log_nonneg (le_max_left _ _)
          · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hwM
        linarith [mul_le_mul_of_nonneg_left hlogQ hq.le, hwr hwZ]
    rcases List.append_of_mem hp₀Mem with ⟨l₁, l₂, hpolysEq⟩
    rcases hlistUb l₁ (fun q hq => (hpolys q (hpolysEq ▸ List.mem_append_left _ hq)).1) with ⟨C₁, hC₁⟩
    rcases hlistUb l₂ (fun q hq => (hpolys q (hpolysEq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))).1)
      with ⟨C₂, hC₂⟩
    set thresh : ℝ := Real.exp (-((y - (auxPotBase a K z - 1) + C₁ + C₂ + 1) / p₀.1))
    have hp0Ev : ∀ᶠ w in 𝓝 z, ‖((symPoly p₀.2).map (Int.castRingHom ℂ)).eval w‖ < thresh := by
      have hc : Continuous (fun w : ℂ => ‖((symPoly p₀.2).map (Int.castRingHom ℂ)).eval w‖) :=
        ((symPoly p₀.2).map (Int.castRingHom ℂ)).continuous.norm
      exact hc.continuousAt.eventually (Iio_mem_nhds (by
        change ‖((symPoly p₀.2).map (Int.castRingHom ℂ)).eval z‖ < thresh
        simp [hp₀Zero, thresh, Real.exp_pos]))
    filter_upwards [hbaseNear, hC₁, hC₂, hp0Ev] with w hbw h1w h2w h0w
    split_ifs with hwZ
    · exact hy
    · have hne0 : 0 < ‖((symPoly p₀.2).map (Int.castRingHom ℂ)).eval w‖ :=
        norm_pos_iff.mpr fun h0 => hwZ ⟨p₀, hp₀Mem, h0⟩
      have hlog0 : Real.log ‖((symPoly p₀.2).map (Int.castRingHom ℂ)).eval w‖ <
          -((y - (auxPotBase a K z - 1) + C₁ + C₂ + 1) / p₀.1) := by
        simpa [thresh] using Real.log_lt_log hne0 h0w
      have hmul0 : p₀.1 * Real.log ‖((symPoly p₀.2).map (Int.castRingHom ℂ)).eval w‖ <
          -(y - (auxPotBase a K z - 1) + C₁ + C₂ + 1) := by
        have hm := mul_lt_mul_of_pos_left hlog0 hp₀W
        rwa [mul_neg, mul_div_cancel₀ _ hp₀W.ne'] at hm
      have hsumEq : (polys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval w‖)).sum =
          (l₁.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval w‖)).sum +
          p₀.1 * Real.log ‖((symPoly p₀.2).map (Int.castRingHom ℂ)).eval w‖ +
          (l₂.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval w‖)).sum := by
        rw [hpolysEq, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; ring
      change y < auxPotBase a K w -
        (polys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval w‖)).sum
      rw [hsumEq]; linarith [h1w hwZ, h2w hwZ]
  · have heqEv : (fun w => if w ∈ symZeroSet polys then m else auxPotential a K polys w) =ᶠ[𝓝 z]
        auxPotential a K polys := by
      filter_upwards [hZClosed.isOpen_compl.mem_nhds hzZ] with w hw
      have hw' : w ∉ symZeroSet polys := hw
      simp only [hw', ↓reduceIte]
    have hcontSum : ∀ l : List (ℝ × Polynomial ℤ), z ∉ symZeroSet l →
        ContinuousAt (fun w : ℂ =>
          (l.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval w‖)).sum) z := by
      intro l hzL
      induction l with
      | nil => simpa using continuousAt_const
      | cons q rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hqNe : ‖((symPoly q.2).map (Int.castRingHom ℂ)).eval z‖ ≠ 0 :=
          norm_ne_zero_iff.mpr fun h0 => hzL ⟨q, List.mem_cons_self .., h0⟩
        have hqCont : ContinuousAt (fun w : ℂ =>
            q.1 * Real.log ‖((symPoly q.2).map (Int.castRingHom ℂ)).eval w‖) z :=
          continuousAt_const.mul (ContinuousAt.comp (g := Real.log)
            (f := fun w : ℂ => ‖((symPoly q.2).map (Int.castRingHom ℂ)).eval w‖)
            (Real.continuousAt_log hqNe)
            ((symPoly q.2).map (Int.castRingHom ℂ)).continuous.norm.continuousAt)
        exact hqCont.add (ih fun ⟨r, hr, hev⟩ => hzL ⟨r, List.mem_cons_of_mem _ hr, hev⟩)
    exact (((continuous_auxPotBase a K).continuousAt.sub (hcontSum polys hzZ)).congr
      heqEv.symm).lowerSemicontinuousAt

private theorem auxPotential_circleAverage_eq {a : ℕ → ℝ} {K : ℕ} {polys : List (ℝ × Polynomial ℤ)}
    (hpolys : ∀ p ∈ polys, 0 < p.1 ∧ 0 < p.2.leadingCoeff ∧ 0 < p.2.natDegree)
    {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hNoS0 : ∀ z ∈ Metric.closedBall w r, ‖z‖ ≠ 1)
    (hNoS1 : ∀ z ∈ Metric.closedBall w r, ‖1 - z‖ ≠ 1)
    (hNoZ : ∀ z ∈ Metric.closedBall w r, z ∉ symZeroSet polys) :
    CircleIntegrable (auxPotential a K polys) w r ∧
    Real.circleAverage (auxPotential a K polys) w r = auxPotential a K polys w := by
  have hsignConst : ∀ (c : ℂ), (∀ z ∈ Metric.closedBall w r, ‖z - c‖ ≠ 1) →
      (∀ z ∈ Metric.closedBall w r, ‖z - c‖ < 1) ∨ (∀ z ∈ Metric.closedBall w r, 1 < ‖z - c‖) := by
    intro c hne
    have hconn := ((convex_closedBall w r).isConnected ⟨w, Metric.mem_closedBall_self hr.le⟩).image
      (fun z : ℂ => ‖z - c‖) (continuous_id.sub continuous_const).norm.continuousOn
    have h1Not : (1 : ℝ) ∉ (fun z : ℂ => ‖z - c‖) '' Metric.closedBall w r :=
      fun ⟨z, hz, heq⟩ => hne z hz heq
    rcases lt_or_gt_of_ne (hne w (Metric.mem_closedBall_self hr.le)) with hwLt | hwGt
    · left; intro z hz; by_contra hge; push Not at hge
      exact h1Not (hconn.isPreconnected.Icc_subset ⟨w, Metric.mem_closedBall_self hr.le, rfl⟩
        ⟨z, hz, rfl⟩ ⟨hwLt.le, hge⟩)
    · right; intro z hz; by_contra hle; push Not at hle
      exact h1Not (hconn.isPreconnected.Icc_subset ⟨z, hz, rfl⟩
        ⟨w, Metric.mem_closedBall_self hr.le, rfl⟩ ⟨hle, hwGt.le⟩)
  have hciCongr : ∀ {f g : ℂ → ℝ}, CircleIntegrable f w r →
      (∀ z ∈ Metric.closedBall w r, f z = g z) → CircleIntegrable g w r := fun hf heq =>
    hf.congr fun θ _ => heq (circleMap w r θ) (by
      rw [Metric.mem_closedBall, Complex.dist_eq, circleMap, add_sub_cancel_left,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hcaPosLog : ∀ (c : ℂ), (∀ z ∈ Metric.closedBall w r, ‖z - c‖ ≠ 1) →
      CircleIntegrable (fun z => Real.posLog ‖z - c‖) w r ∧
      Real.circleAverage (fun z => Real.posLog ‖z - c‖) w r = Real.posLog ‖w - c‖ := by
    intro c hne
    rcases hsignConst c hne with hlt | hgt
    · have h0 : ∀ z ∈ Metric.closedBall w r, Real.posLog ‖z - c‖ = 0 := fun z hz =>
        max_eq_left (Real.log_nonpos (norm_nonneg _) (hlt z hz).le)
      refine ⟨hciCongr (circleIntegrable_const (0 : ℝ) w r) (fun z hz => (h0 z hz).symm), ?_⟩
      rw [Real.circleAverage_congr_sphere (f₂ := fun _ => (0 : ℝ)) fun z hz => by
        rw [Metric.mem_sphere, abs_of_pos hr] at hz; exact h0 z (by rw [Metric.mem_closedBall]; exact hz.le),
        Real.circleAverage_const, h0 w (Metric.mem_closedBall_self hr.le)]
    · have hlog : ∀ z ∈ Metric.closedBall w r, Real.posLog ‖z - c‖ = Real.log ‖z - c‖ := fun z hz =>
        max_eq_right (Real.log_nonneg (hgt z hz).le)
      have hfar : r < ‖w - c‖ := by
        by_contra hle; push Not at hle
        have := hgt c (by rw [Metric.mem_closedBall, Complex.dist_eq, norm_sub_rev]; exact hle)
        rw [sub_self, norm_zero] at this; linarith
      refine ⟨hciCongr (circleIntegrable_log_norm_sub_const (c := w) (r := r) (a := c))
        (fun z hz => (hlog z hz).symm), ?_⟩
      rw [Real.circleAverage_congr_sphere (f₂ := fun z => Real.log ‖z - c‖) fun z hz => by
        rw [Metric.mem_sphere, abs_of_pos hr] at hz; exact hlog z (by rw [Metric.mem_closedBall]; exact hz.le),
        circleAverage_log_norm_sub_eq w c hr, max_eq_left hfar.le, hlog w (Metric.mem_closedBall_self hr.le)]
  have hcaTrig : ∀ (g : ℂ → ℂ), (∀ z, DifferentiableAt ℂ g z) →
      ((∀ z ∈ Metric.closedBall w r, ‖g z‖ < 1) ∨ (∀ z ∈ Metric.closedBall w r, 1 < ‖g z‖)) →
      CircleIntegrable (fun z => (trigPoly a K (circleReflect (g z))).re) w r ∧
      Real.circleAverage (fun z => (trigPoly a K (circleReflect (g z))).re) w r =
        (trigPoly a K (circleReflect (g w))).re := by
    intro g hgDiff hside
    have hgCont : Continuous g := continuous_iff_continuousAt.mpr fun z => (hgDiff z).continuousAt
    have hci : CircleIntegrable (fun z => (trigPoly a K (circleReflect (g z))).re) w r := by
      have hreflCont : Continuous circleReflect := Metric.continuous_iff.mpr fun x ε hε =>
        ⟨ε, hε, fun y hy => by
          simpa [Complex.dist_eq] using
            lt_of_le_of_lt (norm_circleReflect_sub_le y x) (by simpa [Complex.dist_eq] using hy)⟩
      exact (Complex.continuous_re.comp ((by unfold trigPoly; fun_prop : Continuous (trigPoly a K)).comp
        (hreflCont.comp hgCont)) |>.comp (continuous_circleMap w r)).intervalIntegrable _ _
    refine ⟨hci, ?_⟩
    rcases hside with hlt | hgt
    · have heq : ∀ z ∈ Metric.closedBall w r,
          (trigPoly a K (circleReflect (g z))).re = (trigPoly a K (g z)).re := fun z hz => by
        simp [circleReflect, (hlt z hz).le]
      rw [Real.circleAverage_congr_sphere (f₂ := fun z => (trigPoly a K (g z)).re) fun z hz => by
        rw [Metric.mem_sphere, abs_of_pos hr] at hz; exact heq z (by rw [Metric.mem_closedBall]; exact hz.le),
        heq w (Metric.mem_closedBall_self hr.le)]
      refine circleAverage_re_of_holomorphic (f := fun z => trigPoly a K (g z)) hr
        ((by unfold trigPoly; fun_prop : Continuous (trigPoly a K)).comp hgCont).continuousOn fun z _ => ?_
      have hdiffT : Differentiable ℂ (trigPoly a K) := by unfold trigPoly; fun_prop
      exact (hdiffT (g z)).comp z (hgDiff z)
    · have heq : ∀ z ∈ Metric.closedBall w r,
          (trigPoly a K (circleReflect (g z))).re = (trigPoly a K (g z)⁻¹).re := fun z hz => by
        unfold trigPoly; rw [Complex.re_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            re_pow_circleReflect_eq_inv (hgt z hz)]
      rw [Real.circleAverage_congr_sphere (f₂ := fun z => (trigPoly a K (g z)⁻¹).re) fun z hz => by
        rw [Metric.mem_sphere, abs_of_pos hr] at hz; exact heq z (by rw [Metric.mem_closedBall]; exact hz.le),
        heq w (Metric.mem_closedBall_self hr.le)]
      refine circleAverage_re_of_holomorphic (f := fun z => trigPoly a K (g z)⁻¹) hr ?_ ?_
      · exact (by unfold trigPoly; fun_prop : Continuous (trigPoly a K)).continuousOn.comp
          (hgCont.continuousOn.inv₀ fun z hz => norm_pos_iff.mp (lt_trans zero_lt_one (hgt z hz)))
          fun _ _ => Set.mem_univ _
      · intro z hz
        have hneZ : g z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (hgt z (Metric.ball_subset_closedBall hz)))
        have hdiffT : Differentiable ℂ (trigPoly a K) := by unfold trigPoly; fun_prop
        exact DifferentiableAt.comp (f := fun x => (g x)⁻¹) (g := trigPoly a K) z
          (hdiffT (g z)⁻¹) ((hgDiff z).inv hneZ)
  have h1' : CircleIntegrable (fun z => Real.posLog ‖z‖) w r ∧
      Real.circleAverage (fun z => Real.posLog ‖z‖) w r = Real.posLog ‖w‖ := by
    simpa using hcaPosLog 0 fun z hz => by simpa using hNoS0 z hz
  have h2' : CircleIntegrable (fun z => Real.posLog ‖1 - z‖) w r ∧
      Real.circleAverage (fun z => Real.posLog ‖1 - z‖) w r = Real.posLog ‖1 - w‖ := by
    simpa [norm_sub_rev] using hcaPosLog 1 fun z hz => by rw [norm_sub_rev]; exact hNoS1 z hz
  have h3 := hcaTrig (fun z => z) (fun _ => differentiableAt_id)
    (by simpa using hsignConst 0 fun z hz => by simpa using hNoS0 z hz)
  have h4 := hcaTrig (fun z => 1 - z) (fun _ => (differentiableAt_const 1).sub differentiableAt_id)
    (by simpa [norm_sub_rev] using hsignConst 1 fun z hz => by rw [norm_sub_rev]; exact hNoS1 z hz)
  have hpolysCa : ∀ l : List (ℝ × Polynomial ℤ),
      (∀ p ∈ l, 0 < p.1 ∧ 0 < p.2.leadingCoeff ∧ 0 < p.2.natDegree) →
      (∀ z ∈ Metric.closedBall w r, z ∉ symZeroSet l) →
      CircleIntegrable (fun z => (l.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval z‖)).sum) w r ∧
      Real.circleAverage (fun z => (l.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval z‖)).sum) w r =
      (l.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval w‖)).sum := by
    intro l hl hcbL
    induction l with
    | nil => exact ⟨circleIntegrable_const (0 : ℝ) w r, by simp [Real.circleAverage_const]⟩
    | cons p rest ih =>
      have hp := hl p (List.mem_cons_self ..)
      have hPne : (symPoly p.2).map (Int.castRingHom ℂ) ≠ 0 := fun h0 =>
        symPoly_ne_zero hp.2.1 hp.2.2
          (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h0))
      have hnzP : ∀ z ∈ Metric.closedBall w r, ((symPoly p.2).map (Int.castRingHom ℂ)).eval z ≠ 0 :=
        fun z hz h0 => hcbL z hz ⟨p, List.mem_cons_self .., h0⟩
      have hciP : CircleIntegrable (fun z => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval z‖) w r :=
        ((continuousOn_const.mul (ContinuousOn.log ((symPoly p.2).map (Int.castRingHom ℂ)).continuous.norm.continuousOn
          fun z hz => norm_ne_zero_iff.mpr (hnzP z hz))).comp (continuous_circleMap w r).continuousOn fun θ _ => by
            rw [Metric.mem_closedBall, Complex.dist_eq, circleMap, add_sub_cancel_left,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]).intervalIntegrable
      have hcaP : Real.circleAverage (fun z => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval z‖) w r =
          p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval w‖ := by
        change Real.circleAverage (p.1 • fun z => Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval z‖) w r = _
        rw [Real.circleAverage_smul, smul_eq_mul, circleAverage_log_norm_poly hr hPne hnzP]
      rcases ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        (fun z hz ⟨q, hq, hev⟩ => hcbL z hz ⟨q, List.mem_cons_of_mem _ hq, hev⟩) with ⟨hciR, hcaR⟩
      have hfn : (fun z => ((p :: rest).map (fun q => q.1 * Real.log ‖((symPoly q.2).map (Int.castRingHom ℂ)).eval z‖)).sum) =
          (fun z => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval z‖) +
          (fun z => (rest.map (fun q => q.1 * Real.log ‖((symPoly q.2).map (Int.castRingHom ℂ)).eval z‖)).sum) := by
        ext z; simp
      rw [hfn]
      exact ⟨hciP.add hciR, by rw [Real.circleAverage_add hciP hciR, hcaP, hcaR]; simp⟩
  have hpCa := hpolysCa polys hpolys hNoZ
  have hci12 := CircleIntegrable.add h1'.1 h2'.1
  have hciS12 : CircleIntegrable ((1 - a 0) • ((fun z => Real.posLog ‖z‖) + (fun z => Real.posLog ‖1 - z‖))) w r :=
    IntervalIntegrable.smul hci12 (1 - a 0)
  have hci123 := CircleIntegrable.add hciS12 h3.1
  have hci1234 := CircleIntegrable.add hci123 h4.1
  have hfn : auxPotBase a K = (((1 - a 0) • ((fun z => Real.posLog ‖z‖) + (fun z => Real.posLog ‖1 - z‖)) +
      (fun z => (trigPoly a K (circleReflect z)).re)) +
      (fun z => (trigPoly a K (circleReflect (1 - z))).re)) + (fun _ => selfEnergy a K) := by
    ext z; simp only [auxPotBase, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hciBase : CircleIntegrable (auxPotBase a K) w r := by
    rw [hfn]; exact CircleIntegrable.add hci1234 (circleIntegrable_const (selfEnergy a K) w r)
  have hcaBase : Real.circleAverage (auxPotBase a K) w r = auxPotBase a K w := by
    rw [hfn, Real.circleAverage_add hci1234 (circleIntegrable_const (selfEnergy a K) w r),
      Real.circleAverage_add hci123 h4.1, Real.circleAverage_add hciS12 h3.1,
      Real.circleAverage_smul, Real.circleAverage_add h1'.1 h2'.1,
      Real.circleAverage_const, h1'.2, h2'.2, h3.2, h4.2]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨hciBase.sub hpCa.1, ?_⟩
  change Real.circleAverage (auxPotBase a K - fun z =>
    (polys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval z‖)).sum) w r = _
  rw [Real.circleAverage_sub hciBase hpCa.1, hcaBase, hpCa.2]; rfl

theorem auxPotential_ge_on_plane {a : ℕ → ℝ} {K : ℕ} {polys : List (ℝ × Polynomial ℤ)} {m : ℝ}
    (_ha0 : 0 < a 0)
    (hpolys : ∀ p ∈ polys, 0 < p.1 ∧ 0 < p.2.leadingCoeff ∧ 0 < p.2.natDegree)
    (hB : a 0 + (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum < 1)
    (hcircle : ∀ t ∈ Set.Icc (0 : ℝ) π, circleMap 0 1 t ∉ symZeroSet polys →
      m ≤ auxPotential a K polys (circleMap 0 1 t)) :
    ∀ z : ℂ, z ∉ symZeroSet polys → m ≤ auxPotential a K polys z := by
  have hS1 : ∀ z : ℂ, ‖z‖ = 1 → z ∉ symZeroSet polys → m ≤ auxPotential a K polys z := by
    intro z hz1 hzZ
    set θ : ℝ := Complex.arg z
    have hzEq : circleMap 0 1 θ = z := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
      have harg := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz1, Complex.ofReal_one, one_mul] at harg
    by_cases hθ0 : 0 ≤ θ
    · rw [← hzEq] at hzZ ⊢; exact hcircle θ ⟨hθ0, Complex.arg_le_pi z⟩ hzZ
    · push Not at hθ0
      have hconjEq : circleMap 0 1 (-θ) = starRingEnd ℂ z := by
        rw [← hzEq]
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      have hconjZ : starRingEnd ℂ z ∉ symZeroSet polys := fun ⟨p, hp, hev⟩ =>
        hzZ ⟨p, hp, (map_eq_zero (starRingEnd ℂ)).mp (by rwa [symPoly_eval_conj] at hev)⟩
      rw [← auxPotential_conj a K polys z, ← hconjEq]
      exact hcircle (-θ) ⟨by linarith, by linarith [Complex.neg_pi_lt_arg z]⟩ (hconjEq ▸ hconjZ)
  intro z₀ hz₀Z
  classical
  rcases auxPotential_asymptotic_ge (a := a) (K := K) (m := m) hpolys hB with ⟨R₀, hR₀Ge2, hR₀Bound⟩
  set R : ℝ := max R₀ (‖z₀‖ + 1)
  have hRPos : 0 < R := lt_of_lt_of_le (by positivity) (le_trans hR₀Ge2 (le_max_left _ _))
  have hz₀Mem : z₀ ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_trans (by linarith) (le_max_right _ _)
  let F_ext : ℂ → ℝ := fun z => if z ∈ symZeroSet polys then m else auxPotential a K polys z
  let S : Set ℂ := Metric.sphere (0 : ℂ) 1 ∪ Metric.sphere (1 : ℂ) 1 ∪ symZeroSet polys
  have hSClosed : IsClosed S :=
    (Metric.isClosed_sphere.union Metric.isClosed_sphere).union (finite_symZeroSet polys hpolys).isClosed
  have hlsc : LowerSemicontinuousOn F_ext (Metric.closedBall 0 R) :=
    (auxPot_lsc a K polys m hpolys).lowerSemicontinuousOn _
  have hbdry : ∀ z ∈ Metric.closedBall (0 : ℂ) R, z ∈ S ∨ ‖z‖ = R → m ≤ F_ext z := by
    intro z _ hzs
    dsimp only [F_ext]; split_ifs with hzZ
    · exact le_rfl
    · rcases hzs with (⟨h1 | h2⟩ | h3) | hReq
      · exact hS1 z (by rwa [Metric.mem_sphere, dist_zero_right] at h1) hzZ
      · rw [Metric.mem_sphere, Complex.dist_eq, norm_sub_rev] at h2
        rw [← auxPotential_symm]
        exact hS1 (1 - z) h2 fun ⟨p, hp, hev⟩ => hzZ ⟨p, hp, by rwa [symPoly_eval_symm] at hev⟩
      · exact absurd h3 hzZ
      · exact hR₀Bound z (hReq.symm ▸ le_max_left _ _) hzZ
  have hsuper : ∀ w ∈ Metric.ball (0 : ℂ) R, w ∉ S →
      ∃ r > 0, Metric.sphere w r ⊆ Metric.closedBall (0 : ℂ) R ∧
        CircleIntegrable F_ext w r ∧ Real.circleAverage F_ext w r ≤ F_ext w := by
    intro w hwBall hwNotS
    have hopen : IsOpen (Metric.ball (0 : ℂ) R ∩ Sᶜ) := Metric.isOpen_ball.inter hSClosed.isOpen_compl
    rcases Metric.isOpen_iff.mp hopen w ⟨hwBall, hwNotS⟩ with ⟨ρ, hρPos, hballSub⟩
    set r : ℝ := ρ / 2
    have hrPos : 0 < r := half_pos hρPos
    have hcbSub : Metric.closedBall w r ⊆ Metric.ball (0 : ℂ) R ∩ Sᶜ := fun z hz =>
      hballSub (lt_of_le_of_lt hz (half_lt_self hρPos))
    have hNoZ : ∀ z ∈ Metric.closedBall w r, z ∉ symZeroSet polys := fun z hz hZ =>
      (hcbSub hz).2 (Or.inr hZ)
    have hNoS0 : ∀ z ∈ Metric.closedBall w r, ‖z‖ ≠ 1 := fun z hz h1 =>
      (hcbSub hz).2 (Or.inl (Or.inl (by rwa [Metric.mem_sphere, dist_zero_right])))
    have hNoS1 : ∀ z ∈ Metric.closedBall w r, ‖1 - z‖ ≠ 1 := fun z hz h1 =>
      (hcbSub hz).2 (Or.inl (Or.inr (by rw [Metric.mem_sphere, Complex.dist_eq, norm_sub_rev]; exact h1)))
    rcases auxPotential_circleAverage_eq hpolys hrPos hNoS0 hNoS1 hNoZ with ⟨hciPot, hcaPot⟩
    have heqCb : ∀ z ∈ Metric.closedBall w r, F_ext z = auxPotential a K polys z := fun z hz => by
      simp [F_ext, hNoZ z hz]
    refine ⟨r, hrPos, fun z hz => Metric.ball_subset_closedBall (hcbSub (Metric.sphere_subset_closedBall hz)).1,
      hciPot.congr fun θ _ => (heqCb (circleMap w r θ) (by
        rw [Metric.mem_closedBall, Complex.dist_eq, circleMap, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hrPos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one])).symm, ?_⟩
    rw [Real.circleAverage_congr_sphere (f₂ := auxPotential a K polys) fun z hz => by
      rw [Metric.mem_sphere, abs_of_pos hrPos] at hz; exact heqCb z (by rw [Metric.mem_closedBall]; exact hz.le),
      hcaPot, heqCb w (Metric.mem_closedBall_self hrPos.le)]
  have hmain := minimum_principle_superharmonic_disk hRPos hlsc hbdry hsuper z₀ hz₀Mem
  simpa [F_ext, hz₀Z] using hmain

end ZhangZagierC82a
