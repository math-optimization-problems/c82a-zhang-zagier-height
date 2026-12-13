module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import ZhangZagierLB.RootCircleEnergy


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory Filter Topology Polynomial

theorem circle_floor_implies_essential_minimum
    {a : ℕ → ℝ} {K : ℕ} {polys : List (ℝ × Polynomial ℤ)} {m : ℝ}
    (ha0 : 0 < a 0)
    (hpolys : ∀ p ∈ polys, 0 < p.1 ∧ 0 < p.2.leadingCoeff ∧ 0 < p.2.natDegree)
    (hB : a 0 + (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum < 1)
    (hcircle : ∀ t ∈ Set.Icc (0 : ℝ) π, circleMap 0 1 t ∉ symZeroSet polys →
      m ≤ auxPotential a K polys (circleMap 0 1 t)) :
    ∀ H : ℝ, H < m →
      Set.Finite { P : Polynomial ℤ |
        P.IsPrimitive ∧ Irreducible P ∧ 0 < P.leadingCoeff ∧ 0 < P.natDegree ∧
        zhangZagierHeight P ≤ H } := by
  have hplane := auxPotential_ge_on_plane ha0 hpolys hB hcircle
  intro H hH
  set M_u : ℝ := |a 0| + ∑ k ∈ Finset.Icc 1 K, |a k|
  set C_Lip : ℝ := 2 * M_u
  have htendErr : Tendsto (fun d : ℕ => (C_Lip + a 0 * Real.log (d : ℝ)) / (d : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => C_Lip / (d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlogDiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun d : ℕ => a 0 * (Real.log (d : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
      simpa using (hlogDiv.comp tendsto_natCast_atTop_atTop).const_mul (a 0)
    rw [show (fun d : ℕ => (C_Lip + a 0 * Real.log (d : ℝ)) / (d : ℝ)) =
        (fun d : ℕ => C_Lip / (d : ℝ) + a 0 * (Real.log (d : ℝ) / (d : ℝ))) from by ext d; ring]
    simpa using h1.add h2
  rcases Metric.tendsto_atTop.mp htendErr (m - H) (sub_pos.mpr hH) with ⟨D_asymp, hD_asymp⟩
  set D_poly : ℕ := (polys.map (fun p => (symPoly p.2).natDegree)).foldr max 0
  set D₀ : ℕ := max (max D_asymp D_poly) 1
  have hdegLe : ∀ P : Polynomial ℤ, P.IsPrimitive → Irreducible P → 0 < P.leadingCoeff →
      0 < P.natDegree → zhangZagierHeight P ≤ H → P.natDegree ≤ D₀ := by
    intro P hprim hirr hlead hdeg hzh
    by_contra hgtD0; push Not at hgtD0
    set d : ℕ := P.natDegree
    have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdeg
    have hεPos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr hdPos
    have hPne : P ≠ 0 := hirr.ne_zero
    have hNotDvd : ∀ p ∈ polys, ¬ P ∣ symPoly p.2 := fun p hp hdvd => by
      have hle := Polynomial.natDegree_le_of_dvd hdvd (symPoly_ne_zero (hpolys p hp).2.1 (hpolys p hp).2.2)
      have hmax : ∀ (l : List (ℝ × Polynomial ℤ)), p ∈ l →
          (symPoly p.2).natDegree ≤ (l.map (fun q => (symPoly q.2).natDegree)).foldr max 0 := by
        intro l hl; induction l with
        | nil => cases hl
        | cons q r ih =>
          simp only [List.map_cons, List.foldr_cons]
          rcases List.mem_cons.mp hl with rfl | hm
          · exact le_max_left _ _
          · exact le_trans (ih hm) (le_max_right _ _)
      have : d ≤ D_poly := le_trans hle (hmax polys hp)
      have : D_poly ≤ D₀ := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    have hRootsNotZ : ∀ α ∈ complexRoots P, α ∉ symZeroSet polys := fun α hα ⟨p, hp, hev⟩ => by
      have hresNe := resultant_ne_zero_of_not_dvd P (symPoly p.2) hprim hirr (hNotDvd p hp)
      have hprod := resultant_complex_eq_prod P (symPoly p.2) hPne
      rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨α, hα, hev⟩), mul_zero] at hprod
      exact hresNe (Int.cast_eq_zero.mp hprod)
    set rList : List ℂ := (complexRoots P).toList
    have hrCoe : (rList : Multiset ℂ) = complexRoots P := Multiset.coe_toList _
    have hrLen : rList.length = d := by
      simpa [card_complexRoots P] using congrArg Multiset.card hrCoe
    have hrNd : rList.Nodup := by
      have hsepC : (P.map (Int.castRingHom ℂ)).Separable := by
        have hcomp : P.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ) := by
          rw [Polynomial.map_map]; exact congrArg (fun φ => P.map φ) (RingHom.ext fun _ => by simp)
        rw [hcomp]; exact (map_rat_irreducible P hprim hirr).separable.map
      have hnd : (complexRoots P).Nodup := Polynomial.nodup_roots hsepC
      rwa [← hrCoe, Multiset.coe_nodup] at hnd
    let σ : List WeightedCircle := rList.map (fun α => rootCircleWC α (d : ℝ)⁻¹ (d : ℝ)⁻¹ hεPos)
    let negNu : List WeightedCircle := (signedNu a K).map (scaleCircle (-1))
    let δ : List WeightedCircle := σ ++ negNu
    have hmassσ : totalMass σ = 1 := by
      have h1 : ∀ l : List ℂ, totalMass (l.map (fun α => rootCircleWC α (d : ℝ)⁻¹ (d : ℝ)⁻¹ hεPos)) =
          (l.length : ℝ) * (d : ℝ)⁻¹ := by
        intro l; induction l with
        | nil => simp [totalMass, evalSum]
        | cons α r ih =>
          simp only [totalMass, evalSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
          rw [evalWC_rootCircle, Real.circleAverage_const, ih]; ring
      rw [h1 rList, hrLen, mul_inv_cancel₀ hdPos.ne']
    have hmassδ : totalMass δ = 0 := by
      change evalSum (σ ++ negNu) (fun _ => 1) = 0
      rw [evalSum_append, evalSum_scaleNeg]
      change totalMass σ + -totalMass (signedNu a K) = 0
      rw [hmassσ, totalMass_signedNu ha0.ne' K]; ring
    have hEnonpos := energySum_log_nonpos_of_mass_zero δ hmassδ
    have hUeq : ∀ x : ℂ, 2 * a 0 * evalSum (signedNu a K) (fun y => Real.log ‖x - y‖) =
        unitCirclePot a K x + unitCirclePot a K (1 - x) := fun x => by
      simp only [evalSum, signedNu, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, evalWC_scaleCircle, evalWC_unitCircle_log, evalWC_shiftedCircle_log]
      field_simp [ha0.ne']
    have hUcont : Continuous (fun x => evalSum (signedNu a K) (fun y => Real.log ‖x - y‖)) := by
      have hrew : (fun x => evalSum (signedNu a K) (fun y => Real.log ‖x - y‖)) =
          (fun x => (2 * a 0)⁻¹ * (unitCirclePot a K x + unitCirclePot a K (1 - x))) := by
        ext x; rw [← hUeq x]; field_simp [ha0.ne']
      rw [hrew]
      exact continuous_const.mul ((continuous_unitCirclePot a K).add
        ((continuous_unitCirclePot a K).comp (continuous_const.sub continuous_id)))
    have hσCont : Continuous (fun x => evalSum σ (fun y => Real.log ‖x - y‖)) := by
      have hc : ∀ l : List ℂ, Continuous (fun x =>
          evalSum (l.map (fun α => rootCircleWC α (d : ℝ)⁻¹ (d : ℝ)⁻¹ hεPos)) (fun y => Real.log ‖x - y‖)) := by
        intro l; induction l with
        | nil => simpa [evalSum] using continuous_const
        | cons α r ih =>
          simp only [evalSum, List.map_cons, List.sum_cons] at ih ⊢
          exact (continuous_rootCircle_log α hεPos).add ih
      exact hc rList
    have hEexpand :
        evalSum σ (fun x => evalSum σ (fun y => Real.log ‖x - y‖)) -
        2 * evalSum σ (fun x => evalSum (signedNu a K) (fun y => Real.log ‖x - y‖)) +
        evalSum (signedNu a K) (fun x => evalSum (signedNu a K) (fun y => Real.log ‖x - y‖)) ≤ 0 := by
      simp_rw [show ∀ x, evalSum δ (fun y => Real.log ‖x - y‖) =
        evalSum σ (fun y => Real.log ‖x - y‖) - evalSum (signedNu a K) (fun y => Real.log ‖x - y‖) from
        fun x => by rw [evalSum_append, evalSum_scaleNeg, sub_eq_add_neg]] at hEnonpos
      rw [evalSum_append, evalSum_scaleNeg, evalSum_sub σ hσCont hUcont,
        evalSum_sub (signedNu a K) hσCont hUcont, evalSum_log_symm (signedNu a K) σ] at hEnonpos
      linarith
    have hIσGe :
        ((d : ℝ)⁻¹) ^ 2 * ((complexRoots P).map (fun α =>
          (((complexRoots P).erase α).map (fun β => Real.log ‖α - β‖)).sum)).sum +
        (d : ℝ)⁻¹ * Real.log (d : ℝ)⁻¹ ≤
        evalSum σ (fun x => evalSum σ (fun y => Real.log ‖x - y‖)) := by
      have hstep := rootCircle_self_energy_ge rList hrNd hεPos
      have hadd : ∀ (f : ℂ → ℝ) (l : List ℂ), (l.map (fun α => f α + Real.log (d : ℝ)⁻¹)).sum =
          (l.map f).sum + (l.length : ℝ) * Real.log (d : ℝ)⁻¹ := by
        intro f l; induction l with
        | nil => simp
        | cons x r ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [ih]; ring
      have hmsEq : (rList.map (fun α => ((rList.erase α).map (fun β => Real.log ‖α - β‖)).sum + Real.log (d : ℝ)⁻¹)).sum =
          ((complexRoots P).map (fun α => (((complexRoots P).erase α).map (fun β => Real.log ‖α - β‖)).sum)).sum +
          (d : ℝ) * Real.log (d : ℝ)⁻¹ := by
        rw [hadd _ rList, hrLen]; congr 1
        rw [← hrCoe]; simp only [← Multiset.coe_erase, ← Multiset.sum_coe, ← Multiset.map_coe]
      rw [hmsEq] at hstep
      have hsimp : ((d : ℝ)⁻¹) ^ 2 *
          (((complexRoots P).map (fun α => (((complexRoots P).erase α).map (fun β => Real.log ‖α - β‖)).sum)).sum +
            (d : ℝ) * Real.log (d : ℝ)⁻¹) =
          ((d : ℝ)⁻¹) ^ 2 * ((complexRoots P).map (fun α =>
            (((complexRoots P).erase α).map (fun β => Real.log ‖α - β‖)).sum)).sum +
          (d : ℝ)⁻¹ * Real.log (d : ℝ)⁻¹ := by field_simp [hdPos.ne']
      linarith
    have hcrossUb :
        2 * a 0 * evalSum σ (fun x => evalSum (signedNu a K) (fun y => Real.log ‖x - y‖)) ≤
        (d : ℝ)⁻¹ * ((complexRoots P).map (fun α => unitCirclePot a K α + unitCirclePot a K (1 - α))).sum +
          C_Lip * (d : ℝ)⁻¹ := by
      rw [← evalSum_const_mul]; simp_rw [hUeq]
      have hsingle : ∀ α : ℂ,
          evalWC (rootCircleWC α (d : ℝ)⁻¹ (d : ℝ)⁻¹ hεPos) (fun x => unitCirclePot a K x + unitCirclePot a K (1 - x)) ≤
            (d : ℝ)⁻¹ * (unitCirclePot a K α + unitCirclePot a K (1 - α) + C_Lip * (d : ℝ)⁻¹) := fun α => by
        rw [evalWC_rootCircle]; refine mul_le_mul_of_nonneg_left ?_ hεPos.le
        have hci : CircleIntegrable (fun x => unitCirclePot a K x + unitCirclePot a K (1 - x)) α (d : ℝ)⁻¹ :=
          (((continuous_unitCirclePot a K).add ((continuous_unitCirclePot a K).comp
            (continuous_const.sub continuous_id))).comp (continuous_circleMap α (d : ℝ)⁻¹)).intervalIntegrable _ _
        have hmono := Real.circleAverage_mono hci
          (circleIntegrable_const (unitCirclePot a K α + unitCirclePot a K (1 - α) + C_Lip * (d : ℝ)⁻¹) α (d : ℝ)⁻¹)
          fun x hx => by
            rw [Metric.mem_sphere, Complex.dist_eq, abs_of_pos hεPos] at hx
            have h1 := (abs_le.mp (unitCirclePot_lipschitz a K x α)).2
            have h2 := (abs_le.mp (unitCirclePot_lipschitz a K (1 - x) (1 - α))).2
            rw [show (1 - x) - (1 - α) = -(x - α) by ring, norm_neg, hx] at h2
            rw [hx] at h1; dsimp only [C_Lip, M_u] at *; linarith
        rwa [Real.circleAverage_const] at hmono
      have hlist : ∀ l : List ℂ,
          evalSum (l.map (fun α => rootCircleWC α (d : ℝ)⁻¹ (d : ℝ)⁻¹ hεPos))
            (fun x => unitCirclePot a K x + unitCirclePot a K (1 - x)) ≤
          (d : ℝ)⁻¹ * (l.map (fun α => unitCirclePot a K α + unitCirclePot a K (1 - α))).sum +
            (l.length : ℝ) * (d : ℝ)⁻¹ * (C_Lip * (d : ℝ)⁻¹) := by
        intro l; induction l with
        | nil => simp [evalSum]
        | cons α r ih =>
          simp only [evalSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
          linarith [hsingle α]
      have hfin := hlist rList
      rw [hrLen, mul_inv_cancel₀ hdPos.ne', one_mul] at hfin
      rwa [show (rList.map (fun α => unitCirclePot a K α + unitCirclePot a K (1 - α))).sum =
        ((complexRoots P).map (fun α => unitCirclePot a K α + unitCirclePot a K (1 - α))).sum from by
        rw [← hrCoe, ← Multiset.sum_coe, ← Multiset.map_coe]] at hfin
    have hdisc := discriminant_log_diff_ge P hprim hirr hlead hdeg
    have hresAll : ∀ l : List (ℝ × Polynomial ℤ),
        (∀ p ∈ l, 0 < p.1 ∧ 0 < p.2.leadingCoeff ∧ 0 < p.2.natDegree) →
        (∀ p ∈ l, ¬ P ∣ symPoly p.2) →
        -((l.map (fun p => p.1 * (2 * (p.2.natDegree : ℝ)))).sum * Real.log (P.leadingCoeff : ℝ)) ≤
        ((complexRoots P).map (fun α =>
          (l.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval α‖)).sum)).sum := by
      intro l hl hnd; induction l with
      | nil => simp
      | cons p rest ih =>
        have hp := hl p (List.mem_cons_self ..)
        have hresP := resultant_log_sum_ge P (symPoly p.2) hPne hlead
          (resultant_ne_zero_of_not_dvd P (symPoly p.2) hprim hirr (hnd p (List.mem_cons_self ..)))
        rw [symPoly_natDegree p.2, Nat.cast_mul, Nat.cast_ofNat] at hresP
        have hrest := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (fun q hq => hnd q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, List.sum_cons, Multiset.sum_map_add]
        rw [show ((complexRoots P).map (fun α => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval α‖)).sum =
          p.1 * ((complexRoots P).map (fun α => Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval α‖)).sum from
          Multiset.sum_map_mul_left]
        linarith [mul_le_mul_of_nonneg_left hresP hp.1.le]
    have hFavg : (d : ℝ) * m ≤ ((complexRoots P).map (fun α => auxPotential a K polys α)).sum := by
      have hmsLe : ∀ (s : Multiset ℂ) (f g : ℂ → ℝ), (∀ α ∈ s, f α ≤ g α) → (s.map f).sum ≤ (s.map g).sum := by
        intro s f g hfg; induction s using Multiset.induction_on with
        | empty => simp
        | cons x r ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          exact add_le_add (hfg x (Multiset.mem_cons_self ..)) (ih fun y hy => hfg y (Multiset.mem_cons_of_mem hy))
      simpa [Multiset.map_const', card_complexRoots P, nsmul_eq_mul, d] using
        hmsLe (complexRoots P) (fun _ => m) (auxPotential a K polys) fun α hα => hplane α (hRootsNotZ α hα)
    have hFexpand : ((complexRoots P).map (fun α => auxPotential a K polys α)).sum =
        ((complexRoots P).map (fun α => Real.posLog ‖α‖ + Real.posLog ‖1 - α‖)).sum -
        ((complexRoots P).map (fun α => unitCirclePot a K α + unitCirclePot a K (1 - α))).sum +
        (d : ℝ) * selfEnergy a K -
        ((complexRoots P).map (fun α =>
          (polys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval α‖)).sum)).sum := by
      simp_rw [show ∀ α, auxPotential a K polys α =
        (Real.posLog ‖α‖ + Real.posLog ‖1 - α‖) - (unitCirclePot a K α + unitCirclePot a K (1 - α)) +
        selfEnergy a K - (polys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval α‖)).sum from
        fun α => by unfold auxPotential unitCirclePot; ring, sub_eq_add_neg, Multiset.sum_map_add, Multiset.sum_map_neg]
      simp [Multiset.map_const', card_complexRoots P, nsmul_eq_mul, d]
    have hEa0 : a 0 * evalSum σ (fun x => evalSum σ (fun y => Real.log ‖x - y‖)) -
        2 * a 0 * evalSum σ (fun x => evalSum (signedNu a K) (fun y => Real.log ‖x - y‖)) +
        selfEnergy a K ≤ 0 := by
      have hm := mul_nonpos_of_nonneg_of_nonpos ha0.le hEexpand
      rw [← selfEnergy_signedNu_eq ha0.ne' K]; linarith
    have hlogLeadNn : 0 ≤ Real.log (P.leadingCoeff : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show (1 : ℤ) ≤ P.leadingCoeff by omega))
    have hdiscDiv : -(2 * a 0 * Real.log (P.leadingCoeff : ℝ) / (d : ℝ)) ≤
        a 0 * ((d : ℝ)⁻¹) ^ 2 * ((complexRoots P).map (fun α =>
          (((complexRoots P).erase α).map (fun β => Real.log ‖α - β‖)).sum)).sum := by
      have hd1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      have h1 : -(2 * (d : ℝ) * Real.log (P.leadingCoeff : ℝ)) ≤
          ((complexRoots P).map (fun α => (((complexRoots P).erase α).map (fun β => Real.log ‖α - β‖)).sum)).sum := by
        nlinarith
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a 0 * ((d : ℝ)⁻¹) ^ 2)
      have hsimp : a 0 * ((d : ℝ)⁻¹) ^ 2 * -(2 * (d : ℝ) * Real.log (P.leadingCoeff : ℝ)) =
          -(2 * a 0 * Real.log (P.leadingCoeff : ℝ) / (d : ℝ)) := by field_simp [hdPos.ne']
      linarith
    have hresDiv : -(2 * (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum *
        Real.log (P.leadingCoeff : ℝ) / (d : ℝ)) ≤
        (d : ℝ)⁻¹ * ((complexRoots P).map (fun α =>
          (polys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval α‖)).sum)).sum := by
      have h2s : ∀ l : List (ℝ × Polynomial ℤ),
          (l.map (fun p => p.1 * (2 * (p.2.natDegree : ℝ)))).sum = 2 * (l.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum := by
        intro l; induction l with | nil => simp | cons _ _ ih => simp [List.map_cons, List.sum_cons, ih]; ring
      have hr := hresAll polys hpolys hNotDvd; rw [h2s polys] at hr
      have hm := mul_le_mul_of_nonneg_left hr hεPos.le
      have hsimp : (d : ℝ)⁻¹ * -(2 * (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum * Real.log (P.leadingCoeff : ℝ)) =
          -(2 * (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum * Real.log (P.leadingCoeff : ℝ) / (d : ℝ)) := by
        field_simp [hdPos.ne']
      linarith
    have hbudgetSlack : 0 ≤ 2 * (1 - (a 0 + (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum)) *
        Real.log (P.leadingCoeff : ℝ) / (d : ℝ) := by
      have : 0 ≤ 1 - (a 0 + (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum) := by linarith
      positivity
    have hFavgDiv : m ≤ (d : ℝ)⁻¹ * ((complexRoots P).map (fun α => auxPotential a K polys α)).sum := by
      have hm := mul_le_mul_of_nonneg_left hFavg hεPos.le
      rwa [← mul_assoc, inv_mul_cancel₀ hdPos.ne', one_mul] at hm
    rw [hFexpand] at hFavgDiv
    have hzhEq : zhangZagierHeight P =
        2 * Real.log (P.leadingCoeff : ℝ) / (d : ℝ) +
        (d : ℝ)⁻¹ * ((complexRoots P).map (fun α => Real.posLog ‖α‖ + Real.posLog ‖1 - α‖)).sum := by
      unfold zhangZagierHeight
      change (2 * Real.log (P.leadingCoeff : ℝ) +
        ((complexRoots P).map (fun α => Real.posLog ‖α‖ + Real.posLog ‖1 - α‖)).sum) / (d : ℝ) = _
      field_simp [hdPos.ne']
    have hIa0 := mul_le_mul_of_nonneg_left hIσGe ha0.le
    rw [Real.log_inv (d : ℝ)] at hIa0
    have hzhGe : m - (C_Lip + a 0 * Real.log (d : ℝ)) / (d : ℝ) ≤ zhangZagierHeight P := by
      rw [hzhEq, show (C_Lip + a 0 * Real.log (d : ℝ)) / (d : ℝ) =
        C_Lip * (d : ℝ)⁻¹ + a 0 * ((d : ℝ)⁻¹ * Real.log (d : ℝ)) by field_simp [hdPos.ne']]
      have hexpDiv :
          (d : ℝ)⁻¹ * (((complexRoots P).map (fun α => Real.posLog ‖α‖ + Real.posLog ‖1 - α‖)).sum -
            ((complexRoots P).map (fun α => unitCirclePot a K α + unitCirclePot a K (1 - α))).sum +
            (d : ℝ) * selfEnergy a K -
            ((complexRoots P).map (fun α =>
              (polys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval α‖)).sum)).sum) =
          (d : ℝ)⁻¹ * ((complexRoots P).map (fun α => Real.posLog ‖α‖ + Real.posLog ‖1 - α‖)).sum -
          (d : ℝ)⁻¹ * ((complexRoots P).map (fun α => unitCirclePot a K α + unitCirclePot a K (1 - α))).sum +
          selfEnergy a K -
          (d : ℝ)⁻¹ * ((complexRoots P).map (fun α =>
            (polys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval α‖)).sum)).sum := by
        field_simp [hdPos.ne']
      rw [hexpDiv] at hFavgDiv
      have hbudgetEq :
          2 * (1 - (a 0 + (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum)) *
            Real.log (P.leadingCoeff : ℝ) / (d : ℝ) =
          2 * Real.log (P.leadingCoeff : ℝ) / (d : ℝ) -
          2 * a 0 * Real.log (P.leadingCoeff : ℝ) / (d : ℝ) -
          2 * (polys.map (fun p => p.1 * (p.2.natDegree : ℝ))).sum * Real.log (P.leadingCoeff : ℝ) / (d : ℝ) := by ring
      linarith [hEa0, hIa0, hcrossUb, hdiscDiv, hresDiv, hbudgetSlack, hbudgetEq, hFavgDiv]
    have hdGeAsymp : D_asymp ≤ d := by
      have : D_asymp ≤ D₀ := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    have herrLt : (C_Lip + a 0 * Real.log (d : ℝ)) / (d : ℝ) < m - H := by
      have h := hD_asymp d hdGeAsymp; rw [Real.dist_eq, sub_zero] at h
      exact lt_of_le_of_lt (le_abs_self _) h
    linarith
  have hsub : { P : Polynomial ℤ |
      P.IsPrimitive ∧ Irreducible P ∧ 0 < P.leadingCoeff ∧ 0 < P.natDegree ∧ zhangZagierHeight P ≤ H } ⊆
      ⋃ d ∈ Finset.Icc 1 D₀, { P : Polynomial ℤ | 0 < P.leadingCoeff ∧ P.natDegree = d ∧ zhangZagierHeight P ≤ H } := by
    intro P ⟨hprim, hirr, hlead, hdeg, hzh⟩
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hdeg, hdegLe P hprim hirr hlead hdeg hzh⟩) ⟨hlead, rfl, hzh⟩
  exact Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun d hd =>
    bounded_degree_height_finite d (Finset.mem_Icc.mp hd).1 H) hsub

end ZhangZagierC82a
