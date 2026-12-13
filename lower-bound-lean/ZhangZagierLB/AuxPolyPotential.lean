module

public import Mathlib.Analysis.Complex.MeanValue
public import ZhangZagierLB.FourierSelfEnergy


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory Polynomial

noncomputable def symPoly (Q : Polynomial ℤ) : Polynomial ℤ :=
  Q.comp (Polynomial.X - Polynomial.X ^ 2)

noncomputable def auxPotential (a : ℕ → ℝ) (K : ℕ) (polys : List (ℝ × Polynomial ℤ)) (z : ℂ) : ℝ :=
  (1 - a 0) * (Real.posLog ‖z‖ + Real.posLog ‖1 - z‖) +
  (trigPoly a K (circleReflect z)).re + (trigPoly a K (circleReflect (1 - z))).re +
  selfEnergy a K -
  (polys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval z‖)).sum

def symZeroSet (polys : List (ℝ × Polynomial ℤ)) : Set ℂ :=
  { z : ℂ | ∃ p ∈ polys, ((symPoly p.2).map (Int.castRingHom ℂ)).eval z = 0 }


theorem natDegree_X_sub_X_sq : ((Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ)).natDegree = 2 := by
  have hle : (Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (by simp [Polynomial.natDegree_X])
  have hge : 2 ≤ (Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by simp [Polynomial.coeff_X, Polynomial.coeff_X_pow])
  omega

theorem symPoly_natDegree (Q : Polynomial ℤ) : (symPoly Q).natDegree = 2 * Q.natDegree := by
  unfold symPoly; rw [Polynomial.natDegree_comp, natDegree_X_sub_X_sq]; ring

theorem symPoly_ne_zero {Q : Polynomial ℤ} (_hlead : 0 < Q.leadingCoeff) (hdeg : 0 < Q.natDegree) :
    symPoly Q ≠ 0 := fun h0 => by
  have hd := symPoly_natDegree Q
  rw [h0, Polynomial.natDegree_zero] at hd; omega

theorem symPoly_eval_eq (Q : Polynomial ℤ) (z : ℂ) :
    ((symPoly Q).map (Int.castRingHom ℂ)).eval z = (Q.map (Int.castRingHom ℂ)).eval (z - z ^ 2) := by
  unfold symPoly; rw [Polynomial.map_comp, Polynomial.eval_comp]
  simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]

theorem symPoly_eval_symm (Q : Polynomial ℤ) (z : ℂ) :
    ((symPoly Q).map (Int.castRingHom ℂ)).eval (1 - z) =
      ((symPoly Q).map (Int.castRingHom ℂ)).eval z := by
  rw [symPoly_eval_eq, symPoly_eval_eq]; congr 1; ring

theorem symPoly_eval_conj (Q : Polynomial ℤ) (z : ℂ) :
    ((symPoly Q).map (Int.castRingHom ℂ)).eval (starRingEnd ℂ z) =
      starRingEnd ℂ (((symPoly Q).map (Int.castRingHom ℂ)).eval z) := by
  set Rc := (symPoly Q).map (Int.castRingHom ℂ)
  have hmap : Rc.map (starRingEnd ℂ) = Rc := by
    dsimp only [Rc]; rw [Polynomial.map_map]; congr 1; ext n; simp
  have h := Polynomial.eval_map_apply (starRingEnd ℂ) (p := Rc) z
  rwa [hmap] at h

theorem auxPotential_symm (a : ℕ → ℝ) (K : ℕ) (polys : List (ℝ × Polynomial ℤ)) (z : ℂ) :
    auxPotential a K polys (1 - z) = auxPotential a K polys z := by
  unfold auxPotential; rw [sub_sub_cancel]
  have hsum : (polys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval (1 - z)‖)).sum =
      (polys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval z‖)).sum := by
    congr 1; exact List.map_congr_left fun p _ => by rw [symPoly_eval_symm]
  rw [hsum]; ring

theorem auxPotential_conj (a : ℕ → ℝ) (K : ℕ) (polys : List (ℝ × Polynomial ℤ)) (z : ℂ) :
    auxPotential a K polys (starRingEnd ℂ z) = auxPotential a K polys z := by
  unfold auxPotential
  have h1m : 1 - starRingEnd ℂ z = starRingEnd ℂ (1 - z) := by simp
  rw [h1m, Complex.norm_conj, Complex.norm_conj, circleReflect_conj, circleReflect_conj,
    trigPoly_conj, trigPoly_conj, Complex.conj_re, Complex.conj_re]
  congr 1; congr 1
  exact List.map_congr_left fun p _ => by rw [symPoly_eval_conj, Complex.norm_conj]

theorem finite_symZeroSet (polys : List (ℝ × Polynomial ℤ))
    (hpolys : ∀ p ∈ polys, 0 < p.1 ∧ 0 < p.2.leadingCoeff ∧ 0 < p.2.natDegree) :
    (symZeroSet polys).Finite := by
  have hsub : symZeroSet polys ⊆ ⋃ p ∈ polys, { z : ℂ | ((symPoly p.2).map (Int.castRingHom ℂ)).eval z = 0 } := by
    intro z ⟨p, hp, hev⟩; exact Set.mem_iUnion₂.mpr ⟨p, hp, hev⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.biUnion (List.finite_toSet polys) fun p hp => ?_
  have hne : (symPoly p.2).map (Int.castRingHom ℂ) ≠ 0 := fun h0 =>
    symPoly_ne_zero (hpolys p hp).2.1 (hpolys p hp).2.2
      (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h0))
  have hset : { z : ℂ | ((symPoly p.2).map (Int.castRingHom ℂ)).eval z = 0 } =
      (((symPoly p.2).map (Int.castRingHom ℂ)).roots.toFinset : Set ℂ) := by
    ext z; simp [Polynomial.mem_roots hne]
  rw [hset]; exact Finset.finite_toSet _


theorem circleAverage_re_of_holomorphic {f : ℂ → ℂ} {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (Metric.closedBall w r))
    (hdiff : ∀ z ∈ Metric.ball w r, DifferentiableAt ℂ f z) :
    Real.circleAverage (fun z => (f z).re) w r = (f w).re := by
  have hca := circleAverage_of_differentiable_on_off_countable (s := (∅ : Set ℂ))
    Set.countable_empty (by rwa [abs_of_pos hr]) (fun z hz => hdiff z (by simpa [abs_of_pos hr] using hz.1))
  have hre := congrArg Complex.re hca
  rw [Real.circleAverage_def, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [Real.circleAverage_def, smul_eq_mul, ← hre]; congr 1
  have hint : IntervalIntegrable (fun θ => f (circleMap w r θ)) volume 0 (2 * π) :=
    (hcont.comp (continuous_circleMap w r).continuousOn fun θ _ => by
      rw [Metric.mem_closedBall, Complex.dist_eq, circleMap, add_sub_cancel_left,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]).intervalIntegrable
  simpa [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hint

theorem circleAverage_log_norm_poly {P : Polynomial ℂ} {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hP : P ≠ 0) (hnz : ∀ z ∈ Metric.closedBall w r, P.eval z ≠ 0) :
    Real.circleAverage (fun z => Real.log ‖P.eval z‖) w r = Real.log ‖P.eval w‖ := by
  have hsplit := (IsAlgClosed.splits P).eq_prod_roots
  have hleadNe : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hrootsFar : ∀ β ∈ P.roots, r < ‖w - β‖ := fun β hβ => by
    by_contra hle; push Not at hle
    exact hnz β (by rw [Metric.mem_closedBall, Complex.dist_eq, norm_sub_rev]; exact hle)
      ((Polynomial.mem_roots hP).mp hβ)
  have hevalLog : ∀ z ∈ Metric.closedBall w r,
      Real.log ‖P.eval z‖ = Real.log ‖P.leadingCoeff‖ + (P.roots.map (fun β => Real.log ‖z - β‖)).sum := by
    intro z hz
    have hev : P.eval z = P.leadingCoeff * (P.roots.map (fun β => z - β)).prod := by
      conv_lhs => rw [hsplit]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 2; exact Multiset.map_congr rfl fun β _ => by simp
    have hprodNe : (P.roots.map (fun β => ‖z - β‖)).prod ≠ 0 := fun h0 => by
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨β, hβ, hnb⟩
      exact hnz z hz (sub_eq_zero.mp (norm_eq_zero.mp hnb) ▸ (Polynomial.mem_roots hP).mp hβ)
    have hnorm : ‖P.eval z‖ = ‖P.leadingCoeff‖ * (P.roots.map (fun β => ‖z - β‖)).prod := by
      rw [hev, norm_mul]; congr 1
      change normHom (P.roots.map (fun β => z - β)).prod = _
      rw [map_multiset_prod, Multiset.map_map]; rfl
    have heachNe : ∀ x ∈ P.roots.map (fun β => ‖z - β‖), x ≠ 0 := fun x hx h0 =>
      hprodNe (Multiset.prod_eq_zero (h0 ▸ hx))
    rw [hnorm, Real.log_mul (norm_ne_zero_iff.mpr hleadNe) hprodNe,
      Real.log_multiset_prod heachNe, Multiset.map_map]; rfl
  have hcongr : Real.circleAverage (fun z => Real.log ‖P.eval z‖) w r =
      Real.circleAverage (fun z => Real.log ‖P.leadingCoeff‖ +
        (P.roots.map (fun β => Real.log ‖z - β‖)).sum) w r :=
    Real.circleAverage_congr_sphere fun z hz => by
      rw [Metric.mem_sphere, abs_of_pos hr] at hz
      exact hevalLog z (by rw [Metric.mem_closedBall]; exact hz.le)
  rw [hcongr, hevalLog w (Metric.mem_closedBall_self hr.le)]
  have hintSum : ∀ s : Multiset ℂ, (∀ β ∈ s, r < ‖w - β‖) →
      CircleIntegrable (fun z => (s.map (fun β => Real.log ‖z - β‖)).sum) w r ∧
      Real.circleAverage (fun z => (s.map (fun β => Real.log ‖z - β‖)).sum) w r =
        (s.map (fun β => Real.log ‖w - β‖)).sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => exact ⟨circleIntegrable_const _ _ _, by simp [Real.circleAverage_const]⟩
    | cons β rest ih =>
      have hβ := hs β (Multiset.mem_cons_self β rest)
      rcases ih fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ) with ⟨hiRest, haRest⟩
      have hiβ := circleIntegrable_log_norm_sub_const (c := w) (r := r) (a := β)
      have hfun : (fun z => ((β ::ₘ rest).map (fun γ => Real.log ‖z - γ‖)).sum) =
          (fun z => Real.log ‖z - β‖) + (fun z => (rest.map (fun γ => Real.log ‖z - γ‖)).sum) := by
        ext z; simp
      rw [hfun]
      refine ⟨hiβ.add hiRest, ?_⟩
      rw [Real.circleAverage_add hiβ hiRest, haRest, circleAverage_log_norm_sub_eq w β hr,
        max_eq_left hβ.le]; simp
  rcases hintSum P.roots hrootsFar with ⟨hiS, haS⟩
  change Real.circleAverage ((fun _ => Real.log ‖P.leadingCoeff‖) +
    (fun z => (P.roots.map (fun β => Real.log ‖z - β‖)).sum)) w r = _
  rw [Real.circleAverage_add (circleIntegrable_const _ _ _) hiS, Real.circleAverage_const, haS]

theorem auxPotential_asymptotic_ge {a : ℕ → ℝ} {K : ℕ} {polys : List (ℝ × Polynomial ℤ)} {m : ℝ}
    (hpolys : ∀ p ∈ polys, 0 < p.1 ∧ 0 < p.2.leadingCoeff ∧ 0 < p.2.natDegree)
    (hB : a 0 + (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum < 1) :
    ∃ R₀ : ℝ, 2 ≤ R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ symZeroSet polys → m ≤ auxPotential a K polys z := by
  set C_p : ℝ := ∑ k ∈ Finset.Icc 1 K, |a k| / (k : ℝ)
  have hpBound : ∀ u : ℂ, ‖u‖ ≤ 1 → |(trigPoly a K u).re| ≤ C_p := fun u hu => by
    refine le_trans (Complex.abs_re_le_norm _) ?_
    unfold trigPoly
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, norm_pow,
      abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) by positivity)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg u) hu)
  have hpolyGrowth : ∀ Q : Polynomial ℤ, ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖((symPoly Q).map (Int.castRingHom ℂ)).eval z‖ ≤ C * ‖z‖ ^ (2 * Q.natDegree) := fun Q => by
    set Rc := (symPoly Q).map (Int.castRingHom ℂ)
    set C : ℝ := max 1 (∑ i ∈ Finset.range (Rc.natDegree + 1), ‖Rc.coeff i‖)
    refine ⟨C, le_max_left _ _, fun z hz1 => ?_⟩
    have hdegEq : Rc.natDegree = 2 * Q.natDegree := by
      dsimp only [Rc]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, symPoly_natDegree]
    rw [Polynomial.eval_eq_sum_range, ← hdegEq]
    calc ‖∑ i ∈ Finset.range (Rc.natDegree + 1), Rc.coeff i * z ^ i‖
        ≤ ∑ i ∈ Finset.range (Rc.natDegree + 1), ‖Rc.coeff i‖ * ‖z‖ ^ Rc.natDegree :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i hi => by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hz1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _))
      _ = (∑ i ∈ Finset.range (Rc.natDegree + 1), ‖Rc.coeff i‖) * ‖z‖ ^ Rc.natDegree :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C * ‖z‖ ^ Rc.natDegree := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hsumBound : ∀ l : List (ℝ × Polynomial ℤ),
      (∀ p ∈ l, 0 < p.1 ∧ 0 < p.2.leadingCoeff ∧ 0 < p.2.natDegree) →
      ∃ C_log : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → z ∉ symZeroSet l →
        (l.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval z‖)).sum ≤
          C_log + 2 * (l.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum * Real.log ‖z‖ := by
    intro l hl
    induction l with
    | nil => exact ⟨0, fun _ _ _ => by simp⟩
    | cons p rest ih =>
      have hp := hl p (List.mem_cons_self ..)
      rcases ih fun q hq => hl q (List.mem_cons_of_mem _ hq) with ⟨Crest, hCrest⟩
      rcases hpolyGrowth p.2 with ⟨Cp, hCp1, hCp⟩
      refine ⟨p.1 * Real.log Cp + Crest, fun z hz1 hzZ => ?_⟩
      have hneP : ((symPoly p.2).map (Int.castRingHom ℂ)).eval z ≠ 0 :=
        fun h0 => hzZ ⟨p, List.mem_cons_self .., h0⟩
      have hlogP : Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval z‖ ≤
          Real.log Cp + 2 * (p.2.natDegree : ℝ) * Real.log ‖z‖ := by
        have hle := Real.log_le_log (norm_pos_iff.mpr hneP) (hCp z hz1)
        rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hCp1).ne'
          (pow_pos (lt_of_lt_of_le zero_lt_one hz1) _).ne', Real.log_pow] at hle
        push_cast at hle; linarith
      simp only [List.map_cons, List.sum_cons]
      have hzRest : z ∉ symZeroSet rest := fun ⟨q, hq, hev⟩ => hzZ ⟨q, List.mem_cons_of_mem _ hq, hev⟩
      linarith [mul_le_mul_of_nonneg_left hlogP hp.1.le, hCrest z hz1 hzRest]
  rcases hsumBound polys hpolys with ⟨C_log, hClog⟩
  set δ : ℝ := 1 - (a 0 + (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum)
  have hδ : 0 < δ := sub_pos.mpr hB
  set K_const : ℝ := (1 - a 0) * Real.log 2 + 2 * C_p - selfEnergy a K + C_log + m
  set R₀ : ℝ := max 2 (Real.exp (max 0 (K_const / (2 * δ))))
  refine ⟨R₀, le_max_left _ _, fun z hzR hzZ => ?_⟩
  have hz2 : 2 ≤ ‖z‖ := le_trans (le_max_left _ _) hzR
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have h1mGe : ‖z‖ / 2 ≤ ‖1 - z‖ := by
    have htri := norm_sub_norm_le z 1; rw [norm_one, norm_sub_rev] at htri; linarith
  have hpl1 : Real.posLog ‖z‖ = Real.log ‖z‖ := max_eq_right (Real.log_nonneg hz1)
  have hpl2 : Real.log ‖z‖ - Real.log 2 ≤ Real.posLog ‖1 - z‖ := by
    change Real.log ‖z‖ - Real.log 2 ≤ max 0 (Real.log ‖1 - z‖)
    rw [max_eq_right (Real.log_nonneg (by linarith : (1 : ℝ) ≤ ‖1 - z‖))]
    have hl := Real.log_le_log (by positivity : 0 < ‖z‖ / 2) h1mGe
    rwa [Real.log_div (by linarith : ‖z‖ ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at hl
  have h1ma0 : 0 ≤ 1 - a 0 := by
    have hnn : 0 ≤ (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact mul_nonneg (hpolys p hp).1.le (Nat.cast_nonneg _)
    linarith
  have h2δlog : K_const ≤ 2 * δ * Real.log ‖z‖ := by
    have hleExp : Real.exp (max 0 (K_const / (2 * δ))) ≤ ‖z‖ := le_trans (le_max_right _ _) hzR
    have hl := Real.log_le_log (Real.exp_pos _) hleExp; rw [Real.log_exp] at hl
    have hm := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hl) (show 0 ≤ 2 * δ by linarith)
    rwa [mul_div_cancel₀ _ (by positivity : 2 * δ ≠ 0)] at hm
  have hp1 := (abs_le.mp (hpBound _ (norm_circleReflect_le_one z))).1
  have hp2 := (abs_le.mp (hpBound _ (norm_circleReflect_le_one (1 - z)))).1
  have hplSum := hClog z hz1 hzZ
  unfold auxPotential
  have h1 := mul_le_mul_of_nonneg_left hpl2 h1ma0
  dsimp only [δ, K_const] at h2δlog
  rw [hpl1]; nlinarith

end ZhangZagierC82a
