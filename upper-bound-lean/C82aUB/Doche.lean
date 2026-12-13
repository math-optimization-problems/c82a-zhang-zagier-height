module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import C82aUB.Potential


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex MeasureTheory Filter Topology Polynomial

noncomputable def Tpoly : Polynomial ℤ := Polynomial.X - Polynomial.X ^ 2

noncomputable def logMahler (f : Polynomial ℤ) : ℝ :=
  Real.log |(f.leadingCoeff : ℝ)| + ((complexRoots f).map (fun z : ℂ => Real.posLog ‖z‖)).sum

def totalDenDeg (dens : List (ℕ × Polynomial ℤ)) : ℕ :=
  (dens.map (fun p => p.1 * p.2.natDegree)).sum

def totalNumDeg (nums : List (ℕ × Polynomial ℤ)) : ℕ :=
  (nums.map (fun p => p.1 * p.2.natDegree)).sum

noncomputable def polyB (Q : ℕ) (dens : List (ℕ × Polynomial ℤ)) : Polynomial ℤ :=
  (dens.map (fun p => p.2 ^ (Q * p.1))).prod

noncomputable def polyA (nums : List (ℕ × Polynomial ℤ)) : Polynomial ℤ :=
  (nums.map (fun p => p.2 ^ p.1)).prod

noncomputable def docheG (Q : ℕ) (dens nums : List (ℕ × Polynomial ℤ)) (t : ℝ) : ℝ :=
  let w : ℂ := circleMap 0 1 t - (circleMap 0 1 t) ^ 2
  ((nums.map (fun p => (p.1 : ℝ) * Real.log ‖(p.2.map (Int.castRingHom ℂ)).eval w‖)).sum -
    (Q : ℝ) * (dens.map (fun p => (p.1 : ℝ) * Real.log ‖(p.2.map (Int.castRingHom ℂ)).eval w‖)).sum) /
    ((Q : ℝ) * (totalDenDeg dens : ℝ))

noncomputable def docheMahler (dens : List (ℕ × Polynomial ℤ)) : ℝ :=
  (dens.map (fun p => (p.1 : ℝ) * logMahler (p.2.comp Tpoly))).sum / (totalDenDeg dens : ℝ)

noncomputable def docheBound (Q : ℕ) (dens nums : List (ℕ × Polynomial ℤ)) : ℝ :=
  docheMahler dens + π⁻¹ * ∫ t in (0 : ℝ)..π, max 0 (docheG Q dens nums t)


theorem card_complexRoots_ub (P : Polynomial ℤ) : (complexRoots P).card = P.natDegree := by
  have hsplit : (P.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
  have hcard := Polynomial.Splits.natDegree_eq_card_roots hsplit
  have hdeg : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  rw [complexRoots, ← hcard, hdeg]

theorem map_complex_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) :
    P.map (Int.castRingHom ℂ) ≠ 0 := by
  intro h0
  exact hP (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa using h0))

theorem natDegree_Tpoly : Tpoly.natDegree = 2 := by
  unfold Tpoly
  have hle : (Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (by simp [Polynomial.natDegree_X])
  have hc2 : (Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).coeff 2 ≠ 0 := by
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hge : 2 ≤ (Polynomial.X - Polynomial.X ^ 2 : Polynomial ℤ).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hc2
  omega

theorem leadingCoeff_Tpoly : Tpoly.leadingCoeff = -1 := by
  rw [Polynomial.leadingCoeff, natDegree_Tpoly]
  simp [Tpoly, Polynomial.coeff_X, Polynomial.coeff_X_pow]

theorem Tpoly_comp_one_sub : Tpoly.comp (1 - Polynomial.X) = Tpoly := by
  unfold Tpoly
  simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp]
  ring

theorem logMahler_mul {f g : Polynomial ℤ} (hf : f ≠ 0) (hg : g ≠ 0) :
    logMahler (f * g) = logMahler f + logMahler g := by
  unfold logMahler complexRoots
  have hfc : f.map (Int.castRingHom ℂ) ≠ 0 := map_complex_ne_zero hf
  have hgc : g.map (Int.castRingHom ℂ) ≠ 0 := map_complex_ne_zero hg
  have hmul : (f * g).map (Int.castRingHom ℂ) ≠ 0 := by
    rw [Polynomial.map_mul]; exact mul_ne_zero hfc hgc
  rw [Polynomial.leadingCoeff_mul, Int.cast_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)))
      (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg))),
    Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hfc hgc),
    Multiset.map_add, Multiset.sum_add]
  ring

theorem logMahler_pow {f : Polynomial ℤ} (hf : f ≠ 0) (n : ℕ) :
    logMahler (f ^ n) = (n : ℝ) * logMahler f := by
  induction n with
  | zero =>
    simp [logMahler, complexRoots]
  | succ k ih =>
    rw [pow_succ, logMahler_mul (pow_ne_zero k hf) hf, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem logMahler_list_prod (l : List (Polynomial ℤ)) (hl : ∀ f ∈ l, f ≠ 0) :
    logMahler l.prod = (l.map logMahler).sum := by
  induction l with
  | nil =>
    simp [logMahler, complexRoots]
  | cons f rest ih =>
    have hf : f ≠ 0 := hl f (List.mem_cons_self ..)
    have hrest : ∀ g ∈ rest, g ≠ 0 := fun g hg => hl g (List.mem_cons_of_mem _ hg)
    have hprod_ne : rest.prod ≠ 0 := List.prod_ne_zero (fun h0 => hrest 0 h0 rfl)
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    rw [logMahler_mul hf hprod_ne, ih hrest]

theorem logMahler_eq_circleAverage {f : Polynomial ℤ} (hf : f ≠ 0) :
    logMahler f = Real.circleAverage (fun z : ℂ => Real.log ‖(f.map (Int.castRingHom ℂ)).eval z‖) 0 1 := by
  set fc := f.map (Int.castRingHom ℂ)
  have hfc : fc ≠ 0 := map_complex_ne_zero hf
  have hlead_eq : fc.leadingCoeff = (f.leadingCoeff : ℂ) := by
    dsimp only [fc]
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    rfl
  have hlead_ne : fc.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfc
  have hsplit : fc = Polynomial.C fc.leadingCoeff * (fc.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.splits fc).natDegree_eq_card_roots.symm).symm
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hae_miss : ∀ s : Multiset ℂ,
      ∀ᵐ θ ∂(volume.restrict (Set.uIoc 0 (2 * π))), ∀ a ∈ s, circleMap 0 1 θ ≠ a := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact Eventually.of_forall (fun _ _ h => (Multiset.notMem_zero _ h).elim)
    | cons a r ih =>
      filter_upwards [ae_circleMap_ne a, ih] with θ ha hr b hb
      rcases Multiset.mem_cons.mp hb with rfl | hbr
      · exact ha
      · exact hr b hbr
  have hae_eq : ∀ᵐ θ ∂(volume.restrict (Set.uIoc 0 (2 * π))),
      Real.log ‖fc.eval (circleMap 0 1 θ)‖ =
        Real.log |(f.leadingCoeff : ℝ)| + (fc.roots.map (fun a => Real.log ‖circleMap 0 1 θ - a‖)).sum := by
    filter_upwards [hae_miss fc.roots] with θ hmiss
    set z := circleMap 0 1 θ
    have hev : fc.eval z = fc.leadingCoeff * (fc.roots.map (fun a => z - a)).prod := by
      conv_lhs => rw [hsplit]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1; congr 1
      refine Multiset.map_congr rfl (fun a _ => by simp)
    have hprod_ne : (fc.roots.map (fun a => ‖z - a‖)).prod ≠ 0 := by
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      rcases Multiset.mem_map.mp h0 with ⟨a, ha, hna⟩
      exact hmiss a ha (sub_eq_zero.mp (norm_eq_zero.mp hna))
    have hnorm : ‖fc.eval z‖ = ‖fc.leadingCoeff‖ * (fc.roots.map (fun a => ‖z - a‖)).prod := by
      rw [hev, norm_mul]
      congr 1
      have hmp : ∀ s : Multiset ℂ, ‖(s.map (fun a => z - a)).prod‖ = (s.map (fun a => ‖z - a‖)).prod := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp
        | cons a r ih => simp [ih]
      exact hmp fc.roots
    have heach_ne : ∀ x ∈ fc.roots.map (fun a => ‖z - a‖), x ≠ 0 := by
      intro x hx h0; exact hprod_ne (Multiset.prod_eq_zero (h0 ▸ hx))
    rw [hnorm, Real.log_mul (norm_ne_zero_iff.mpr hlead_ne) hprod_ne,
      Real.log_multiset_prod heach_ne, Multiset.map_map, hlead_eq, Complex.norm_intCast]
    rfl
  have hsum_ca : ∀ s : Multiset ℂ,
      CircleIntegrable (fun z => (s.map (fun a => Real.log ‖z - a‖)).sum) 0 1 ∧
      Real.circleAverage (fun z => (s.map (fun a => Real.log ‖z - a‖)).sum) 0 1 =
        (s.map (fun a => Real.posLog ‖a‖)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact ⟨circleIntegrable_const 0 0 1, by simp [Real.circleAverage_const]⟩
    | cons a r ih =>
      have hfn : (fun z : ℂ => ((a ::ₘ r).map (fun b => Real.log ‖z - b‖)).sum) =
          (fun z => Real.log ‖z - a‖) + (fun z => (r.map (fun b => Real.log ‖z - b‖)).sum) := by
        ext z; simp
      rw [hfn]
      have hia : CircleIntegrable (fun z => Real.log ‖z - a‖) 0 1 :=
        circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (r := 1) (a := a)
      refine ⟨hia.add ih.1, ?_⟩
      rw [Real.circleAverage_add hia ih.1, ih.2, circleAverage_log_norm_sub_unit a]
      simp
  rcases hsum_ca fc.roots with ⟨hi_s, ha_s⟩
  have hca_eq : Real.circleAverage (fun z => Real.log ‖fc.eval z‖) 0 1 =
      Real.circleAverage (fun z => Real.log |(f.leadingCoeff : ℝ)| +
        (fc.roots.map (fun a => Real.log ‖z - a‖)).sum) 0 1 := by
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
    congr 1
    exact intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_eq)
  rw [hca_eq]
  have hfn2 : (fun z => Real.log |(f.leadingCoeff : ℝ)| + (fc.roots.map (fun a => Real.log ‖z - a‖)).sum) =
      (fun _ => Real.log |(f.leadingCoeff : ℝ)|) + (fun z => (fc.roots.map (fun a => Real.log ‖z - a‖)).sum) := rfl
  rw [hfn2, Real.circleAverage_add (circleIntegrable_const _ _ _) hi_s,
    Real.circleAverage_const, ha_s]
  rfl

theorem natDegree_mul_zhangZagierHeight_eq {q : Polynomial ℤ} (hmon : q.Monic) :
    (q.natDegree : ℝ) * zhangZagierHeight q = logMahler q + logMahler (q.comp (1 - Polynomial.X)) := by
  have hq_ne : q ≠ 0 := hmon.ne_zero
  have hdeg1m : (1 - Polynomial.X : Polynomial ℤ).natDegree = 1 := by
    have hle : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
    have hc1 : (1 - Polynomial.X : Polynomial ℤ).coeff 1 ≠ 0 := by simp [Polynomial.coeff_X, Polynomial.coeff_one]
    have hge : 1 ≤ (1 - Polynomial.X : Polynomial ℤ).natDegree := Polynomial.le_natDegree_of_ne_zero hc1
    omega
  have hlead1m : (1 - Polynomial.X : Polynomial ℤ).leadingCoeff = -1 := by
    rw [Polynomial.leadingCoeff, hdeg1m]; simp [Polynomial.coeff_X, Polynomial.coeff_one]
  have hcomp_deg : (q.comp (1 - Polynomial.X)).natDegree = q.natDegree := by
    rw [Polynomial.natDegree_comp, hdeg1m, mul_one]
  have hcomp_lead : |(q.comp (1 - Polynomial.X)).leadingCoeff| = 1 := by
    rw [Polynomial.leadingCoeff_comp (by rw [hdeg1m]; exact one_ne_zero),
      hmon.leadingCoeff, one_mul, hlead1m, abs_pow, abs_neg, abs_one, one_pow]
  have hroots_1m : complexRoots (q.comp (1 - Polynomial.X)) = (complexRoots q).map (fun z => 1 - z) := by
    set qc := q.map (Int.castRingHom ℂ)
    set q1m := (q.comp (1 - Polynomial.X)).map (Int.castRingHom ℂ)
    have hq1m_eq : q1m = qc.comp (1 - Polynomial.X) := by
      dsimp only [q1m, qc]
      rw [Polynomial.map_comp]
      simp [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
    have hqc_ne : qc ≠ 0 := map_complex_ne_zero hq_ne
    have hq1m_ne : q1m ≠ 0 := by
      refine map_complex_ne_zero (fun h0 => ?_)
      have hlc := congrArg Polynomial.leadingCoeff h0
      rw [Polynomial.leadingCoeff_zero] at hlc
      rw [hlc, abs_zero] at hcomp_lead
      norm_num at hcomp_lead
    have hsplit : qc = (qc.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
      have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.splits qc).natDegree_eq_card_roots.symm
      have hlc : qc.leadingCoeff = 1 := by
        dsimp only [qc]; rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, hmon.leadingCoeff]; simp
      rw [hlc, map_one, one_mul] at h
      exact h.symm
    have hsplit1m : q1m = Polynomial.C ((-1 : ℂ) ^ qc.roots.card) *
        ((qc.roots.map (fun a => 1 - a)).map (fun b => Polynomial.X - Polynomial.C b)).prod := by
      rw [hq1m_eq]
      conv_lhs => rw [hsplit]
      rw [Polynomial.multiset_prod_comp, Multiset.map_map]
      have hfac : ∀ s : Multiset ℂ,
          (s.map (fun a => (Polynomial.X - Polynomial.C a).comp (1 - Polynomial.X))).prod =
          Polynomial.C ((-1 : ℂ) ^ s.card) *
            ((s.map (fun a => 1 - a)).map (fun b => Polynomial.X - Polynomial.C b)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a r ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', map_mul]
          rw [ih]
          have hlin : (Polynomial.X - Polynomial.C a).comp (1 - Polynomial.X) =
              Polynomial.C (-1 : ℂ) * (Polynomial.X - Polynomial.C (1 - a)) := by
            simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg, map_one, map_sub]
            ring
          rw [hlin]; ring
      exact hfac qc.roots
    change q1m.roots = qc.roots.map (fun z => 1 - z)
    rw [hsplit1m, Polynomial.roots_C_mul _ (pow_ne_zero _ (by norm_num))]
    have hroots_prod : ∀ s : Multiset ℂ, (s.map (fun b => Polynomial.X - Polynomial.C b)).prod.roots = s := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons b r ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul]
        · rw [Polynomial.roots_X_sub_C, ih]; rfl
        · refine mul_ne_zero (Polynomial.X_sub_C_ne_zero b) ?_
          intro h0
          rw [Multiset.prod_eq_zero_iff] at h0
          rcases Multiset.mem_map.mp h0 with ⟨c, _, hc⟩
          exact Polynomial.X_sub_C_ne_zero c hc
    exact hroots_prod _
  by_cases hd0 : q.natDegree = 0
  · have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd0
    subst hq1
    simp [zhangZagierHeight, logMahler, complexRoots]
  · have hd_pos : (0 : ℝ) < (q.natDegree : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
    unfold zhangZagierHeight logMahler
    rw [mul_div_cancel₀ _ hd_pos.ne', hmon.leadingCoeff, Int.cast_one, abs_one, Real.log_one,
      mul_zero, zero_add, zero_add]
    have habs1m : |((q.comp (1 - Polynomial.X)).leadingCoeff : ℝ)| = 1 := by
      exact_mod_cast hcomp_lead
    rw [habs1m, Real.log_one, zero_add, hroots_1m, Multiset.map_map, Multiset.sum_map_add]
    rfl

theorem exists_monic_irreducible_factors :
    ∀ d : ℕ, ∀ f : Polynomial ℤ, f.Monic → f.natDegree = d → 0 < d →
      ∃ fs : List (Polynomial ℤ),
        (∀ q ∈ fs, q.Monic ∧ Irreducible q ∧ 0 < q.natDegree) ∧ fs.prod = f := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hmon hdeg hd
    by_cases hirr : Irreducible f
    · exact ⟨[f], fun q hq => by
        rcases List.mem_singleton.mp hq with rfl
        exact ⟨hmon, hirr, hdeg ▸ hd⟩, by simp⟩
    · have hnotu : ¬ IsUnit f := by
        intro hu
        have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      have hred : ∃ a b : Polynomial ℤ, f = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        by_contra hall
        push Not at hall
        exact hirr ⟨hnotu, fun a b hab => by
          by_cases ha : IsUnit a
          · exact Or.inl ha
          · exact Or.inr (hall a b hab ha)⟩
      rcases hred with ⟨a, b, hab, ha_nu, hb_nu⟩
      have ha_ne : a ≠ 0 := fun h0 => hmon.ne_zero (by rw [hab, h0, zero_mul])
      have hb_ne : b ≠ 0 := fun h0 => hmon.ne_zero (by rw [hab, h0, mul_zero])
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
      have ha_lc : a.leadingCoeff = 1 ∨ a.leadingCoeff = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hlc
      set a' : Polynomial ℤ := if a.leadingCoeff = 1 then a else -a
      set b' : Polynomial ℤ := if a.leadingCoeff = 1 then b else -b
      have ha'_mon : a'.Monic := by
        dsimp only [a']
        rcases ha_lc with h1 | hm1
        · simp only [h1, ↓reduceIte]; exact h1
        · simp [hm1, Polynomial.Monic]
      have hb'_mon : b'.Monic := by
        dsimp only [b']
        rcases ha_lc with h1 | hm1
        · simp only [h1, ↓reduceIte]; rw [h1, one_mul] at hlc; exact hlc
        · have hb1 : b.leadingCoeff = -1 := by rw [hm1] at hlc; linarith
          simp [hm1, Polynomial.Monic, hb1]
      have hab' : f = a' * b' := by
        dsimp only [a', b']; split_ifs <;> simp [hab]
      have hdeg_add : a'.natDegree + b'.natDegree = d := by
        rw [← hdeg, hab', Polynomial.natDegree_mul ha'_mon.ne_zero hb'_mon.ne_zero]
      have ha'_pos : 0 < a'.natDegree := by
        by_contra h0
        have ha1 : a' = 1 := Polynomial.eq_one_of_monic_natDegree_zero ha'_mon (by omega)
        apply ha_nu
        dsimp only [a'] at ha1
        split_ifs at ha1
        · rw [ha1]; exact isUnit_one
        · have : a = -1 := by linear_combination -ha1
          rw [this]; exact isUnit_one.neg
      have hb'_pos : 0 < b'.natDegree := by
        by_contra h0
        have hb1 : b' = 1 := Polynomial.eq_one_of_monic_natDegree_zero hb'_mon (by omega)
        apply hb_nu
        dsimp only [b'] at hb1
        split_ifs at hb1
        · rw [hb1]; exact isUnit_one
        · have : b = -1 := by linear_combination -hb1
          rw [this]; exact isUnit_one.neg
      rcases ih a'.natDegree (by omega) a' ha'_mon rfl ha'_pos with ⟨fs1, hfs1, hprod1⟩
      rcases ih b'.natDegree (by omega) b' hb'_mon rfl hb'_pos with ⟨fs2, hfs2, hprod2⟩
      refine ⟨fs1 ++ fs2, fun q hq => ?_, by rw [List.prod_append, hprod1, hprod2, ← hab']⟩
      rcases List.mem_append.mp hq with h1 | h2
      · exact hfs1 q h1
      · exact hfs2 q h2

private theorem exists_le_weighted_avg {α : Type*} (l : List α) (w v : α → ℝ) (B : ℝ)
    (hne : l ≠ []) (hw : ∀ x ∈ l, 0 < w x)
    (havg : (l.map (fun x => w x * v x)).sum ≤ (l.map w).sum * B) :
    ∃ x ∈ l, v x ≤ B := by
  by_contra hnot
  push Not at hnot
  have hstrict : (l.map w).sum * B < (l.map (fun x => w x * v x)).sum := by
    clear havg
    induction l with
    | nil => exact absurd rfl hne
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      have hwa : 0 < w a := hw a (List.mem_cons_self ..)
      have hva : B < v a := hnot a (List.mem_cons_self ..)
      have ha_lt : w a * B < w a * v a := mul_lt_mul_of_pos_left hva hwa
      by_cases hrest : rest = []
      · subst hrest; simp; exact ha_lt
      · have hr_lt := ih hrest (fun x hx => hw x (List.mem_cons_of_mem _ hx))
          (fun x hx => hnot x (List.mem_cons_of_mem _ hx))
        linarith
  linarith

theorem doche_upper_bound_infinite
    {Q : ℕ} {dens nums : List (ℕ × Polynomial ℤ)}
    (hQ : 0 < Q)
    (hdens : ∀ p ∈ dens, 0 < p.1 ∧ p.2.Monic ∧ 0 < p.2.natDegree)
    (hD : 0 < totalDenDeg dens)
    (hnums : ∀ p ∈ nums, 0 < p.1 ∧ p.2 ≠ 0 ∧ 0 < p.2.natDegree)
    (hdeg : totalNumDeg nums < Q * totalDenDeg dens)
    (hcop : ∀ s ∈ nums, ∀ r ∈ dens,
      ∃ (u v : Polynomial ℤ) (c : ℤ), c ≠ 0 ∧ u * s.2 + v * r.2 = Polynomial.C c)
    {B_target : ℝ} (hB_ge : docheBound Q dens nums ≤ B_target) :
    ∀ ε : ℝ, 0 < ε →
      Set.Infinite { P : Polynomial ℤ |
        P.IsPrimitive ∧ Irreducible P ∧ 0 < P.leadingCoeff ∧ 0 < P.natDegree ∧
        zhangZagierHeight P ≤ B_target + ε } := by
  set D : ℕ := totalDenDeg dens
  set Bw : Polynomial ℤ := polyB Q dens
  set Aw : Polynomial ℤ := polyA nums
  set BT : Polynomial ℤ := Bw.comp Tpoly
  set AT : Polynomial ℤ := Aw.comp Tpoly
  have hBw_mon : Bw.Monic := by
    unfold Bw polyB
    have haux : ∀ l : List (ℕ × Polynomial ℤ), (∀ p ∈ l, p.2.Monic) →
        (l.map (fun (p : ℕ × Polynomial ℤ) => p.2 ^ (Q * p.1))).prod.Monic := by
      intro l hl; induction l with
      | nil => simp [Polynomial.monic_one]
      | cons p r ih =>
        simp only [List.map_cons, List.prod_cons]
        exact ((hl p (List.mem_cons_self ..)).pow _).mul (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))
    exact haux dens (fun p hp => (hdens p hp).2.1)
  have hBw_deg : Bw.natDegree = Q * D := by
    unfold Bw polyB D totalDenDeg
    have haux : ∀ l : List (ℕ × Polynomial ℤ), (∀ p ∈ l, p.2.Monic) →
        (l.map (fun (p : ℕ × Polynomial ℤ) => p.2 ^ (Q * p.1))).prod.natDegree =
          Q * (l.map (fun (p : ℕ × Polynomial ℤ) => p.1 * p.2.natDegree)).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons p r ih =>
        have hpm := hl p (List.mem_cons_self ..)
        have hrm : (r.map (fun (q : ℕ × Polynomial ℤ) => q.2 ^ (Q * q.1))).prod.Monic := by
          clear ih; induction r with
          | nil => simp [Polynomial.monic_one]
          | cons q rr ihr =>
            simp only [List.map_cons, List.prod_cons]
            exact ((hl q (List.mem_cons_of_mem _ (List.mem_cons_self ..))).pow _).mul
              (ihr (fun x hx => hl x (by
                rcases List.mem_cons.mp hx with rfl | hxx
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxx))))
        simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_add]
        rw [Polynomial.natDegree_mul (hpm.pow _).ne_zero hrm.ne_zero,
          hpm.natDegree_pow, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
        ring
    exact haux dens (fun p hp => (hdens p hp).2.1)
  have hAw_ne : Aw ≠ 0 := by
    unfold Aw polyA
    refine List.prod_ne_zero (fun h0 => ?_)
    rcases List.mem_map.mp h0 with ⟨p, hp, hp0⟩
    exact pow_ne_zero p.1 (hnums p hp).2.1 hp0
  have hAw_deg : Aw.natDegree = totalNumDeg nums := by
    unfold Aw polyA totalNumDeg
    have haux : ∀ l : List (ℕ × Polynomial ℤ), (∀ p ∈ l, p.2 ≠ 0) →
        (l.map (fun (p : ℕ × Polynomial ℤ) => p.2 ^ p.1)).prod.natDegree =
          (l.map (fun (p : ℕ × Polynomial ℤ) => p.1 * p.2.natDegree)).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons p r ih =>
        have hpne := hl p (List.mem_cons_self ..)
        have hrne : (r.map (fun (q : ℕ × Polynomial ℤ) => q.2 ^ q.1)).prod ≠ 0 := List.prod_ne_zero (fun h0 => by
          rcases List.mem_map.mp h0 with ⟨q, hq, hq0⟩
          exact pow_ne_zero q.1 (hl q (List.mem_cons_of_mem _ hq)) hq0)
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        rw [Polynomial.natDegree_mul (pow_ne_zero p.1 hpne) hrne, Polynomial.natDegree_pow,
          ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    exact haux nums (fun p hp => (hnums p hp).2.1)
  have hBT_deg : BT.natDegree = 2 * Q * D := by
    dsimp only [BT]; rw [Polynomial.natDegree_comp, hBw_deg, natDegree_Tpoly]; ring
  have hBT_lead : BT.leadingCoeff = (-1 : ℤ) ^ (Q * D) := by
    dsimp only [BT]
    rw [Polynomial.leadingCoeff_comp (by rw [natDegree_Tpoly]; norm_num),
      hBw_mon.leadingCoeff, one_mul, leadingCoeff_Tpoly, hBw_deg]
  have hAT_deg : AT.natDegree = 2 * totalNumDeg nums := by
    dsimp only [AT]; rw [Polynomial.natDegree_comp, hAw_deg, natDegree_Tpoly]; ring
  have hBT_symm : BT.comp (1 - Polynomial.X) = BT := by
    dsimp only [BT]; rw [Polynomial.comp_assoc, Tpoly_comp_one_sub]
  have hAT_symm : AT.comp (1 - Polynomial.X) = AT := by
    dsimp only [AT]; rw [Polynomial.comp_assoc, Tpoly_comp_one_sub]
  have hBT_ne : BT ≠ 0 := by
    intro h0; have := congrArg Polynomial.leadingCoeff h0
    rw [Polynomial.leadingCoeff_zero, hBT_lead] at this
    exact pow_ne_zero _ (by norm_num) this
  have hAT_ne : AT ≠ 0 := by
    intro h0
    have hlc := Polynomial.leadingCoeff_comp (p := Aw) (q := Tpoly) (by rw [natDegree_Tpoly]; norm_num)
    change AT.leadingCoeff = Aw.leadingCoeff * Tpoly.leadingCoeff ^ Aw.natDegree at hlc
    rw [h0, Polynomial.leadingCoeff_zero, leadingCoeff_Tpoly] at hlc
    have h1 : Aw.leadingCoeff = 0 := by
      rcases mul_eq_zero.mp hlc.symm with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ (by norm_num))
    exact Polynomial.leadingCoeff_ne_zero.mpr hAw_ne h1
  have hno_common_root : ∀ α : ℂ,
      (AT.map (Int.castRingHom ℂ)).eval α = 0 → (BT.map (Int.castRingHom ℂ)).eval α = 0 → False := by
    intro α hA0 hB0
    set w : ℂ := α - α ^ 2
    have hAw0 : (Aw.map (Int.castRingHom ℂ)).eval w = 0 := by
      simpa [AT, Tpoly, Polynomial.map_comp, Polynomial.eval_comp, w] using hA0
    have hBw0 : (BT.map (Int.castRingHom ℂ)).eval α = 0 → (Bw.map (Int.castRingHom ℂ)).eval w = 0 := fun h => by
      simpa [BT, Tpoly, Polynomial.map_comp, Polynomial.eval_comp, w] using h
    have hBw0' := hBw0 hB0
    have hex_s : ∃ s ∈ nums, (s.2.map (Int.castRingHom ℂ)).eval w = 0 := by
      unfold Aw polyA at hAw0
      rw [Polynomial.map_list_prod, Polynomial.eval_list_prod, List.map_map, List.map_map,
        List.prod_eq_zero_iff] at hAw0
      rcases List.mem_map.mp hAw0 with ⟨s, hs, hse⟩
      simp only [Function.comp_def, Polynomial.map_pow, Polynomial.eval_pow] at hse
      exact ⟨s, hs, eq_zero_of_pow_eq_zero hse⟩
    have hex_r : ∃ r ∈ dens, (r.2.map (Int.castRingHom ℂ)).eval w = 0 := by
      unfold Bw polyB at hBw0'
      rw [Polynomial.map_list_prod, Polynomial.eval_list_prod, List.map_map, List.map_map,
        List.prod_eq_zero_iff] at hBw0'
      rcases List.mem_map.mp hBw0' with ⟨r, hr, hre⟩
      simp only [Function.comp_def, Polynomial.map_pow, Polynomial.eval_pow] at hre
      exact ⟨r, hr, eq_zero_of_pow_eq_zero hre⟩
    rcases hex_s with ⟨s, hs, hsw⟩
    rcases hex_r with ⟨r, hr, hrw⟩
    rcases hcop s hs r hr with ⟨u, v, c, hc_ne, hbez⟩
    have hev := congrArg (fun f : Polynomial ℤ => (f.map (Int.castRingHom ℂ)).eval w) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hsw, hrw, mul_zero, add_zero] at hev
    exact hc_ne (Int.cast_eq_zero.mp hev.symm)
  let P : ℕ → Polynomial ℤ := fun k => BT ^ (2 ^ k) + AT ^ (2 ^ k)
  have hP_deg : ∀ k : ℕ, (P k).natDegree = 2 ^ k * (2 * Q * D) := by
    intro k
    have hlt : (AT ^ (2 ^ k)).natDegree < (BT ^ (2 ^ k)).natDegree := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hAT_deg, hBT_deg]
      have h2k : 0 < 2 ^ k := by positivity
      have h2qd : 2 * totalNumDeg nums < 2 * Q * D := by
        rw [show 2 * Q * D = 2 * (Q * D) by ring]
        exact Nat.mul_lt_mul_of_pos_left hdeg two_pos
      exact Nat.mul_lt_mul_of_pos_left h2qd h2k
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_pow, hBT_deg]
  have hP_mon : ∀ k : ℕ, 1 ≤ k → (P k).Monic := by
    intro k hk
    have hlt : (AT ^ (2 ^ k)).natDegree < (BT ^ (2 ^ k)).natDegree := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hAT_deg, hBT_deg]
      have h2k : 0 < 2 ^ k := by positivity
      have h2qd : 2 * totalNumDeg nums < 2 * Q * D := by
        rw [show 2 * Q * D = 2 * (Q * D) by ring]
        exact Nat.mul_lt_mul_of_pos_left hdeg two_pos
      exact Nat.mul_lt_mul_of_pos_left h2qd h2k
    dsimp only [P]
    rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt
      (Polynomial.degree_lt_degree hlt), Polynomial.leadingCoeff_pow, hBT_lead]
    rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
    have hsq : ∀ x : ℕ, ((-1 : ℤ) ^ x) ^ 2 = 1 := fun x => by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hpow : ((-1 : ℤ) ^ (Q * D)) ^ (2 ^ (m + 1)) = ((-1 : ℤ) ^ (Q * D * 2 ^ m)) ^ 2 := by
      rw [← pow_mul, pow_succ, ← mul_assoc, pow_mul]
    rw [hpow, hsq]
  have hP_symm : ∀ k : ℕ, (P k).comp (1 - Polynomial.X) = P k := by
    intro k
    simp only [P, Polynomial.add_comp, Polynomial.pow_comp, hBT_symm, hAT_symm]
  have hBT_mahler : logMahler BT / ((Q : ℝ) * (D : ℝ)) = docheMahler dens := by
    have hBT_prod : BT = (dens.map (fun p => (p.2.comp Tpoly) ^ (Q * p.1))).prod := by
      dsimp only [BT, Bw, polyB]
      rw [Polynomial.list_prod_comp, List.map_map]
      congr 1; refine List.map_congr_left (fun p _ => by simp [Polynomial.pow_comp])
    rw [hBT_prod, logMahler_list_prod]
    · have hmap_aux : ∀ l : List (ℕ × Polynomial ℤ),
          (∀ p ∈ l, 0 < p.1 ∧ p.2.Monic ∧ 0 < p.2.natDegree) →
          ((l.map (fun (p : ℕ × Polynomial ℤ) => (p.2.comp Tpoly) ^ (Q * p.1))).map logMahler).sum =
          (Q : ℝ) * (l.map (fun (p : ℕ × Polynomial ℤ) => (p.1 : ℝ) * logMahler (p.2.comp Tpoly))).sum := by
        intro l hl
        rw [List.map_map]
        induction l with
        | nil => simp
        | cons p r ih =>
          have hp := hl p (List.mem_cons_self ..)
          have hRT_ne : p.2.comp Tpoly ≠ 0 := by
            intro h0
            have hlc := Polynomial.leadingCoeff_comp (p := p.2) (q := Tpoly) (by rw [natDegree_Tpoly]; norm_num)
            rw [h0, Polynomial.leadingCoeff_zero, hp.2.1.leadingCoeff, one_mul, leadingCoeff_Tpoly] at hlc
            exact pow_ne_zero _ (by norm_num) hlc.symm
          simp only [List.map_cons, List.sum_cons, Function.comp_def] at ih ⊢
          rw [logMahler_pow hRT_ne, Nat.cast_mul, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
          ring
      rw [hmap_aux dens hdens]
      unfold docheMahler D
      have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
      field_simp [hQr]
    · intro f hf
      rcases List.mem_map.mp hf with ⟨p, hp, rfl⟩
      refine pow_ne_zero _ (fun h0 => ?_)
      have hlc := Polynomial.leadingCoeff_comp (p := p.2) (q := Tpoly) (by rw [natDegree_Tpoly]; norm_num)
      rw [h0, Polynomial.leadingCoeff_zero, (hdens p hp).2.1.leadingCoeff, one_mul, leadingCoeff_Tpoly] at hlc
      exact pow_ne_zero _ (by norm_num) hlc.symm
  have hPk_mahler_ub : ∀ k : ℕ, 1 ≤ k →
      logMahler (P k) ≤ Real.log 2 + ((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)) * docheBound Q dens nums := by
    intro k hk
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    have hQD_pos : (0 : ℝ) < (Q : ℝ) * (D : ℝ) := by positivity
    rw [logMahler_eq_circleAverage (hP_mon k hk).ne_zero]
    set Pkc := (P k).map (Int.castRingHom ℂ)
    set BTc := BT.map (Int.castRingHom ℂ)
    set ATc := AT.map (Int.castRingHom ℂ)
    have hae_miss_all : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * π))),
        Pkc.eval (circleMap 0 1 θ) ≠ 0 ∧ BTc.eval (circleMap 0 1 θ) ≠ 0 ∧ ATc.eval (circleMap 0 1 θ) ≠ 0 := by
      have hae_poly : ∀ f : Polynomial ℤ, f ≠ 0 →
          ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * π))), (f.map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ) ≠ 0 := by
        intro f hf
        have hfc := map_complex_ne_zero hf
        have hmiss : ∀ s : Multiset ℂ, ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * π))),
            ∀ a ∈ s, circleMap 0 1 θ ≠ a := by
          intro s; induction s using Multiset.induction_on with
          | empty => exact Eventually.of_forall (fun _ _ h => (Multiset.notMem_zero _ h).elim)
          | cons a r ih =>
            have ha := ae_circleMap_ne a; rw [Set.uIoc_of_le h2pi.le] at ha
            filter_upwards [ha, ih] with θ ha' hr b hb
            rcases Multiset.mem_cons.mp hb with rfl | hbr
            · exact ha'
            · exact hr b hbr
        filter_upwards [hmiss (f.map (Int.castRingHom ℂ)).roots] with θ hθ h0
        exact hθ _ ((Polynomial.mem_roots hfc).mpr h0) rfl
      filter_upwards [hae_poly (P k) (hP_mon k hk).ne_zero, hae_poly BT hBT_ne, hae_poly AT hAT_ne]
        with θ h1 h2 h3 using ⟨h1, h2, h3⟩
    have hlog_prod_aux : ∀ (w : ℂ) (c : ℕ) (l : List (ℕ × Polynomial ℤ)),
        (∀ p ∈ l, (p.2.map (Int.castRingHom ℂ)).eval w ≠ 0) →
        Real.log ‖(l.map (fun p => ((p.2.map (Int.castRingHom ℂ)).eval w) ^ (c * p.1))).prod‖ =
          (c : ℝ) * (l.map (fun p => (p.1 : ℝ) * Real.log ‖(p.2.map (Int.castRingHom ℂ)).eval w‖)).sum := by
      intro w c l hne_all
      induction l with
      | nil => simp
      | cons p r ih =>
        have hp0 := hne_all p (List.mem_cons_self ..)
        have hr0 : (r.map (fun q => (q.2.map (Int.castRingHom ℂ)).eval w ^ (c * q.1))).prod ≠ 0 :=
          List.prod_ne_zero (fun h0 => by
            rcases List.mem_map.mp h0 with ⟨q, hq, hq0⟩
            exact pow_ne_zero (c * q.1) (hne_all q (List.mem_cons_of_mem _ hq)) hq0)
        simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul, norm_pow]
        rw [Real.log_mul (pow_pos (norm_pos_iff.mpr hp0) _).ne' (norm_pos_iff.mpr hr0).ne',
          Real.log_pow, Nat.cast_mul, ih (fun q hq => hne_all q (List.mem_cons_of_mem _ hq))]
        ring
    have hae_le : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * π))),
        Real.log ‖Pkc.eval (circleMap 0 1 θ)‖ ≤
          Real.log 2 + ((2 ^ k : ℕ) : ℝ) * Real.log ‖BTc.eval (circleMap 0 1 θ)‖ +
          ((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)) * max 0 (docheG Q dens nums θ) := by
      filter_upwards [hae_miss_all] with θ ⟨hPne, hBne, hAne⟩
      set z := circleMap 0 1 θ
      set m : ℕ := 2 ^ k
      have htri : ‖Pkc.eval z‖ ≤ 2 * max (‖BTc.eval z‖ ^ m) (‖ATc.eval z‖ ^ m) := by
        have hev : Pkc.eval z = (BTc.eval z) ^ m + (ATc.eval z) ^ m := by
          simp [Pkc, BTc, ATc, P, m]
        rw [hev]
        calc
          ‖(BTc.eval z) ^ m + (ATc.eval z) ^ m‖
            ≤ ‖(BTc.eval z) ^ m‖ + ‖(ATc.eval z) ^ m‖ := norm_add_le _ _
          _ = ‖BTc.eval z‖ ^ m + ‖ATc.eval z‖ ^ m := by rw [norm_pow, norm_pow]
          _ ≤ max (‖BTc.eval z‖ ^ m) (‖ATc.eval z‖ ^ m) + max (‖BTc.eval z‖ ^ m) (‖ATc.eval z‖ ^ m) :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max (‖BTc.eval z‖ ^ m) (‖ATc.eval z‖ ^ m) := by ring
      have hBpos : 0 < ‖BTc.eval z‖ := norm_pos_iff.mpr hBne
      have hApos : 0 < ‖ATc.eval z‖ := norm_pos_iff.mpr hAne
      have hmax_pos : 0 < max (‖BTc.eval z‖ ^ m) (‖ATc.eval z‖ ^ m) :=
        lt_of_lt_of_le (pow_pos hBpos m) (le_max_left _ _)
      have hlog_tri := Real.log_le_log (norm_pos_iff.mpr hPne) htri
      rw [Real.log_mul (by norm_num) hmax_pos.ne'] at hlog_tri
      have hlog_max : Real.log (max (‖BTc.eval z‖ ^ m) (‖ATc.eval z‖ ^ m)) =
          (m : ℝ) * Real.log ‖BTc.eval z‖ +
          (m : ℝ) * max 0 (Real.log ‖ATc.eval z‖ - Real.log ‖BTc.eval z‖) := by
        rcases le_total (‖BTc.eval z‖ ^ m) (‖ATc.eval z‖ ^ m) with hle | hge
        · have hba : ‖BTc.eval z‖ ≤ ‖ATc.eval z‖ := by
            by_contra hlt; push Not at hlt
            have hmpos : 0 < m := by positivity
            exact not_lt.mpr hle (pow_lt_pow_left₀ hlt hApos.le hmpos.ne')
          have hlba : Real.log ‖BTc.eval z‖ ≤ Real.log ‖ATc.eval z‖ := Real.log_le_log hBpos hba
          rw [max_eq_right hle, Real.log_pow, max_eq_right (sub_nonneg.mpr hlba)]; ring
        · have hab : ‖ATc.eval z‖ ≤ ‖BTc.eval z‖ := by
            by_contra hlt; push Not at hlt
            have hmpos : 0 < m := by positivity
            exact not_lt.mpr hge (pow_lt_pow_left₀ hlt hBpos.le hmpos.ne')
          have hlab : Real.log ‖ATc.eval z‖ ≤ Real.log ‖BTc.eval z‖ := Real.log_le_log hApos hab
          rw [max_eq_left hge, Real.log_pow, max_eq_left (sub_nonpos.mpr hlab)]; ring
      have hlog_diff : Real.log ‖ATc.eval z‖ - Real.log ‖BTc.eval z‖ =
          ((Q : ℝ) * (D : ℝ)) * docheG Q dens nums θ := by
        set w : ℂ := z - z ^ 2
        have hAT_log : Real.log ‖ATc.eval z‖ =
            (nums.map (fun p => (p.1 : ℝ) * Real.log ‖(p.2.map (Int.castRingHom ℂ)).eval w‖)).sum := by
          have hev : ATc.eval z = (nums.map (fun p => ((p.2.map (Int.castRingHom ℂ)).eval w) ^ (1 * p.1))).prod := by
            simp only [ATc, AT, Aw, polyA, Tpoly, Polynomial.map_comp, Polynomial.eval_comp,
              Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.map_list_prod,
              Polynomial.eval_list_prod, List.map_map, one_mul]
            congr 1; refine List.map_congr_left (fun p _ => by simp [w])
          have hne_all : ∀ p ∈ nums, (p.2.map (Int.castRingHom ℂ)).eval w ≠ 0 := by
            intro p hp h0; apply hAne; rw [hev]
            exact List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, by rw [h0, one_mul, zero_pow (hnums p hp).1.ne']⟩)
          rw [hev, hlog_prod_aux w 1 nums hne_all]; simp
        have hBT_log : Real.log ‖BTc.eval z‖ =
            (Q : ℝ) * (dens.map (fun p => (p.1 : ℝ) * Real.log ‖(p.2.map (Int.castRingHom ℂ)).eval w‖)).sum := by
          have hev : BTc.eval z = (dens.map (fun p => ((p.2.map (Int.castRingHom ℂ)).eval w) ^ (Q * p.1))).prod := by
            simp only [BTc, BT, Bw, polyB, Tpoly, Polynomial.map_comp, Polynomial.eval_comp,
              Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.map_list_prod,
              Polynomial.eval_list_prod, List.map_map]
            congr 1; refine List.map_congr_left (fun p _ => by simp [w])
          have hne_all : ∀ p ∈ dens, (p.2.map (Int.castRingHom ℂ)).eval w ≠ 0 := by
            intro p hp h0; apply hBne; rw [hev]
            exact List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, by rw [h0, zero_pow (mul_pos hQ (hdens p hp).1).ne']⟩)
          rw [hev, hlog_prod_aux w Q dens hne_all]
        rw [hAT_log, hBT_log]
        unfold docheG D
        change _ = (Q : ℝ) * (totalDenDeg dens : ℝ) * (_ / ((Q : ℝ) * (totalDenDeg dens : ℝ)))
        rw [mul_div_cancel₀ _ hQD_pos.ne']
      have hmax_pull : max 0 (((Q : ℝ) * (D : ℝ)) * docheG Q dens nums θ) =
          ((Q : ℝ) * (D : ℝ)) * max 0 (docheG Q dens nums θ) := by
        rw [mul_max_of_nonneg _ _ hQD_pos.le, mul_zero]
      rw [hlog_max, hlog_diff, hmax_pull] at hlog_tri
      linarith
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
    have : IsFiniteMeasure μ :=
      isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    have hint_poly_log : ∀ f : Polynomial ℤ, f ≠ 0 →
        Integrable (fun θ : ℝ => Real.log ‖(f.map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ)‖) μ := by
      intro f hf
      set fc := f.map (Int.castRingHom ℂ)
      have hfc := map_complex_ne_zero hf
      have hsplit : fc = Polynomial.C fc.leadingCoeff * (fc.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
        (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.splits fc).natDegree_eq_card_roots.symm).symm
      have hint_sum : ∀ s : Multiset ℂ, Integrable (fun θ => (s.map (fun a => Real.log ‖circleMap 0 1 θ - a‖)).sum) μ := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp
        | cons a r ih =>
          have hia : Integrable (fun θ => Real.log ‖circleMap 0 1 θ - a‖) μ :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mp
              (by simpa [CircleIntegrable] using circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (r := 1) (a := a))
          have hadd : Integrable (fun θ => Real.log ‖circleMap 0 1 θ - a‖ +
              (r.map (fun b => Real.log ‖circleMap 0 1 θ - b‖)).sum) μ := hia.add ih
          simpa only [Multiset.map_cons, Multiset.sum_cons] using hadd
      have hae_f : (fun θ => Real.log ‖fc.eval (circleMap 0 1 θ)‖) =ᵐ[μ]
          (fun θ => Real.log ‖fc.leadingCoeff‖ + (fc.roots.map (fun a => Real.log ‖circleMap 0 1 θ - a‖)).sum) := by
        have hmiss : ∀ s : Multiset ℂ, ∀ᵐ θ ∂μ, ∀ a ∈ s, circleMap 0 1 θ ≠ a := by
          intro s; induction s using Multiset.induction_on with
          | empty => exact Eventually.of_forall (fun _ _ h => (Multiset.notMem_zero _ h).elim)
          | cons a r ih =>
            have ha := ae_circleMap_ne a; rw [Set.uIoc_of_le h2pi.le] at ha
            filter_upwards [ha, ih] with θ ha' hr b hb
            rcases Multiset.mem_cons.mp hb with rfl | hbr
            · exact ha'
            · exact hr b hbr
        filter_upwards [hmiss fc.roots] with θ hθ
        set z := circleMap 0 1 θ
        have hev : fc.eval z = fc.leadingCoeff * (fc.roots.map (fun a => z - a)).prod := by
          conv_lhs => rw [hsplit]
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
          congr 1; congr 1; refine Multiset.map_congr rfl (fun a _ => by simp)
        have hprod_ne : (fc.roots.map (fun a => ‖z - a‖)).prod ≠ 0 := by
          intro h0; rw [Multiset.prod_eq_zero_iff] at h0
          rcases Multiset.mem_map.mp h0 with ⟨a, ha, hna⟩
          exact hθ a ha (sub_eq_zero.mp (norm_eq_zero.mp hna))
        have hnorm : ‖fc.eval z‖ = ‖fc.leadingCoeff‖ * (fc.roots.map (fun a => ‖z - a‖)).prod := by
          rw [hev, norm_mul]; congr 1
          have hmp : ∀ s : Multiset ℂ, ‖(s.map (fun a => z - a)).prod‖ = (s.map (fun a => ‖z - a‖)).prod := by
            intro s; induction s using Multiset.induction_on with
            | empty => simp
            | cons a r ih => simp [ih]
          exact hmp fc.roots
        have heach_ne : ∀ x ∈ fc.roots.map (fun a => ‖z - a‖), x ≠ 0 :=
          fun x hx h0 => hprod_ne (Multiset.prod_eq_zero (h0 ▸ hx))
        rw [hnorm, Real.log_mul (norm_ne_zero_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hfc)) hprod_ne,
          Real.log_multiset_prod heach_ne, Multiset.map_map]; rfl
      exact ((integrable_const _).add (hint_sum fc.roots)).congr hae_f.symm
    have hint_g : Integrable (fun θ => max 0 (docheG Q dens nums θ)) μ := by
      have hdiff_int : Integrable (fun θ => (Real.log ‖ATc.eval (circleMap 0 1 θ)‖ -
          Real.log ‖BTc.eval (circleMap 0 1 θ)‖) / ((Q : ℝ) * (D : ℝ))) μ :=
        ((hint_poly_log AT hAT_ne).sub (hint_poly_log BT hBT_ne)).div_const _
      have hae_g : (fun θ => max 0 ((Real.log ‖ATc.eval (circleMap 0 1 θ)‖ -
          Real.log ‖BTc.eval (circleMap 0 1 θ)‖) / ((Q : ℝ) * (D : ℝ)))) =ᵐ[μ]
          (fun θ => max 0 (docheG Q dens nums θ)) := by
        filter_upwards [hae_miss_all] with θ ⟨_, hBne, hAne⟩
        congr 1
        set z := circleMap 0 1 θ
        set w := z - z ^ 2
        have hAT_log : Real.log ‖ATc.eval z‖ =
            (nums.map (fun p => (p.1 : ℝ) * Real.log ‖(p.2.map (Int.castRingHom ℂ)).eval w‖)).sum := by
          have hev : ATc.eval z = (nums.map (fun p => ((p.2.map (Int.castRingHom ℂ)).eval w) ^ (1 * p.1))).prod := by
            simp only [ATc, AT, Aw, polyA, Tpoly, Polynomial.map_comp, Polynomial.eval_comp,
              Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.map_list_prod,
              Polynomial.eval_list_prod, List.map_map, one_mul]
            congr 1; refine List.map_congr_left (fun p _ => by simp [w])
          have hne_all : ∀ p ∈ nums, (p.2.map (Int.castRingHom ℂ)).eval w ≠ 0 := by
            intro p hp h0; apply hAne; rw [hev]
            exact List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, by rw [h0, one_mul, zero_pow (hnums p hp).1.ne']⟩)
          rw [hev, hlog_prod_aux w 1 nums hne_all]; simp
        have hBT_log : Real.log ‖BTc.eval z‖ =
            (Q : ℝ) * (dens.map (fun p => (p.1 : ℝ) * Real.log ‖(p.2.map (Int.castRingHom ℂ)).eval w‖)).sum := by
          have hev : BTc.eval z = (dens.map (fun p => ((p.2.map (Int.castRingHom ℂ)).eval w) ^ (Q * p.1))).prod := by
            simp only [BTc, BT, Bw, polyB, Tpoly, Polynomial.map_comp, Polynomial.eval_comp,
              Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.map_list_prod,
              Polynomial.eval_list_prod, List.map_map]
            congr 1; refine List.map_congr_left (fun p _ => by simp [w])
          have hne_all : ∀ p ∈ dens, (p.2.map (Int.castRingHom ℂ)).eval w ≠ 0 := by
            intro p hp h0; apply hBne; rw [hev]
            exact List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, by rw [h0, zero_pow (mul_pos hQ (hdens p hp).1).ne']⟩)
          rw [hev, hlog_prod_aux w Q dens hne_all]
        rw [hAT_log, hBT_log]; rfl
      exact (Integrable.sup (integrable_const 0) hdiff_int).congr hae_g
    have hi_c : Integrable (fun _ : ℝ => Real.log 2) μ := integrable_const (Real.log 2)
    have hi_BT : Integrable (fun θ : ℝ => ((2 ^ k : ℕ) : ℝ) * Real.log ‖BTc.eval (circleMap 0 1 θ)‖) μ :=
      (hint_poly_log BT hBT_ne).const_mul ((2 ^ k : ℕ) : ℝ)
    have hi_g : Integrable (fun θ : ℝ => ((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)) * max 0 (docheG Q dens nums θ)) μ :=
      hint_g.const_mul (((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)))
    have hi_12 : Integrable (fun θ : ℝ => Real.log 2 + ((2 ^ k : ℕ) : ℝ) * Real.log ‖BTc.eval (circleMap 0 1 θ)‖) μ :=
      hi_c.add hi_BT
    have hi_123 : Integrable (fun θ : ℝ => Real.log 2 + ((2 ^ k : ℕ) : ℝ) * Real.log ‖BTc.eval (circleMap 0 1 θ)‖ +
        ((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)) * max 0 (docheG Q dens nums θ)) μ :=
      hi_12.add hi_g
    have hint_mono := MeasureTheory.integral_mono_ae (hint_poly_log (P k) (hP_mon k hk).ne_zero) hi_123 hae_le
    rw [integral_add hi_12 hi_g, integral_add hi_c hi_BT,
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
      Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal h2pi.le] at hint_mono
    have hg_symm : ∀ θ : ℝ, docheG Q dens nums (2 * π - θ) = docheG Q dens nums θ := by
      intro θ
      unfold docheG
      have hconj : circleMap 0 1 (2 * π - θ) = starRingEnd ℂ (circleMap 0 1 θ) := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [show ((2 * π - θ : ℝ) : ℂ) * Complex.I = (2 * π * Complex.I) + (θ : ℂ) * (-Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
      have hw_conj : circleMap 0 1 (2 * π - θ) - circleMap 0 1 (2 * π - θ) ^ 2 =
          starRingEnd ℂ (circleMap 0 1 θ - circleMap 0 1 θ ^ 2) := by
        rw [hconj, map_sub, map_pow]
      have hev_conj : ∀ (p : Polynomial ℤ) (w : ℂ),
          ‖(p.map (Int.castRingHom ℂ)).eval (starRingEnd ℂ w)‖ = ‖(p.map (Int.castRingHom ℂ)).eval w‖ := by
        intro p w
        have hmap : (p.map (Int.castRingHom ℂ)).map (starRingEnd ℂ) = p.map (Int.castRingHom ℂ) := by
          rw [Polynomial.map_map]; congr 1; ext; simp
        have h := Polynomial.eval_map_apply (starRingEnd ℂ) (p := p.map (Int.castRingHom ℂ)) w
        rw [hmap] at h
        rw [h, Complex.norm_conj]
      simp only [hw_conj]
      congr 1; congr 1
      · congr 1; refine List.map_congr_left (fun p _ => by rw [hev_conj])
      · congr 1; congr 1; refine List.map_congr_left (fun p _ => by rw [hev_conj])
    have hint_g_int : IntervalIntegrable (fun θ => max 0 (docheG Q dens nums θ)) volume 0 (2 * π) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr hint_g
    have hint_g_half : ∫ θ : ℝ, max 0 (docheG Q dens nums θ) ∂μ =
        2 * ∫ θ in (0 : ℝ)..π, max 0 (docheG Q dens nums θ) := by
      rw [show ∫ θ : ℝ, max 0 (docheG Q dens nums θ) ∂μ =
          ∫ θ in (0 : ℝ)..(2 * π), max 0 (docheG Q dens nums θ) from
        (intervalIntegral.integral_of_le h2pi.le).symm]
      have h0pi : (0 : ℝ) ≤ π := Real.pi_pos.le
      have hpi2pi : π ≤ 2 * π := by linarith [Real.pi_pos]
      have hi1 : IntervalIntegrable (fun θ => max 0 (docheG Q dens nums θ)) volume 0 π :=
        hint_g_int.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
          (by rw [Set.uIcc_of_le h2pi.le]; exact ⟨h0pi, hpi2pi⟩))
      have hi2 : IntervalIntegrable (fun θ => max 0 (docheG Q dens nums θ)) volume π (2 * π) :=
        hint_g_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le h2pi.le]; exact ⟨h0pi, hpi2pi⟩) Set.right_mem_uIcc)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have h2nd : ∫ θ in π..(2 * π), max 0 (docheG Q dens nums θ) =
          ∫ θ in (0 : ℝ)..π, max 0 (docheG Q dens nums θ) := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun θ => max 0 (docheG Q dens nums θ)) (a := (0 : ℝ)) (b := π) (2 * π)
        rw [show 2 * π - π = π by ring, sub_zero] at hsub
        rw [← hsub]
        exact intervalIntegral.integral_congr (fun θ _ => by rw [hg_symm])
      rw [h2nd]; ring
    have hBT_int : (2 * π)⁻¹ * ∫ θ : ℝ, Real.log ‖BTc.eval (circleMap 0 1 θ)‖ ∂μ =
        ((Q : ℝ) * (D : ℝ)) * docheMahler dens := by
      have hca := logMahler_eq_circleAverage hBT_ne
      rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le h2pi.le] at hca
      have h1 : logMahler BT = ((Q : ℝ) * (D : ℝ)) * docheMahler dens := by
        rw [← hBT_mahler, mul_div_cancel₀ _ hQD_pos.ne']
      rw [← h1]; exact hca.symm
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le h2pi.le]
    have hm := mul_le_mul_of_nonneg_left hint_mono (show (0 : ℝ) ≤ (2 * π)⁻¹ by positivity)
    rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ h2pi.ne', one_mul,
      show (2 * π)⁻¹ * (((2 ^ k : ℕ) : ℝ) * ∫ θ, Real.log ‖BTc.eval (circleMap 0 1 θ)‖ ∂μ) =
        ((2 ^ k : ℕ) : ℝ) * ((2 * π)⁻¹ * ∫ θ, Real.log ‖BTc.eval (circleMap 0 1 θ)‖ ∂μ) by ring,
      hBT_int, hint_g_half] at hm
    unfold docheBound
    have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hrhs : (2 * π)⁻¹ * (((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)) *
        (2 * ∫ θ in (0 : ℝ)..π, max 0 (docheG Q dens nums θ))) =
        ((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)) * (π⁻¹ * ∫ θ in (0 : ℝ)..π, max 0 (docheG Q dens nums θ)) := by
      field_simp [hpi_ne]
    rw [hrhs] at hm
    linarith
  have hex_factor : ∀ k : ℕ, 1 ≤ k →
      ∃ q : Polynomial ℤ, q.Monic ∧ Irreducible q ∧ 0 < q.natDegree ∧ q ∣ P k ∧
        zhangZagierHeight q ≤ docheBound Q dens nums + Real.log 2 / (((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ))) := by
    intro k hk
    have hdeg_pos : 0 < (P k).natDegree := by rw [hP_deg k]; positivity
    rcases exists_monic_irreducible_factors (P k).natDegree (P k) (hP_mon k hk) rfl hdeg_pos with ⟨fs, hfs, hprod⟩
    have hfs_ne : fs ≠ [] := by
      intro hnil; subst hnil; simp at hprod
      have := congrArg Polynomial.natDegree hprod
      simp at this; omega
    have hdeg_sum : (fs.map (fun q => (q.natDegree : ℝ))).sum = ((P k).natDegree : ℝ) := by
      have hnat : ∀ l : List (Polynomial ℤ), (∀ q ∈ l, q.Monic) →
          (l.map Polynomial.natDegree).sum = l.prod.natDegree := by
        intro l hl; induction l with
        | nil => simp
        | cons q r ih =>
          have hqm := hl q (List.mem_cons_self ..)
          have hrm : r.prod.Monic := by
            clear ih; induction r with
            | nil => simp [Polynomial.monic_one]
            | cons a rr ihr =>
              rw [List.prod_cons]
              exact (hl a (List.mem_cons_of_mem _ (List.mem_cons_self ..))).mul
                (ihr (fun x hx => hl x (by
                  rcases List.mem_cons.mp hx with rfl | hxx
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxx))))
          simp only [List.map_cons, List.sum_cons, List.prod_cons]
          rw [Polynomial.natDegree_mul hqm.ne_zero hrm.ne_zero, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      have hn := hnat fs (fun q hq => (hfs q hq).1)
      rw [hprod] at hn
      rw [← hn]
      have hcast : ∀ l : List (Polynomial ℤ),
          (l.map (fun q => (q.natDegree : ℝ))).sum = ((l.map Polynomial.natDegree).sum : ℝ) := by
        intro l; induction l with
        | nil => simp
        | cons q r ih => simp [List.map_cons, List.sum_cons, ih]
      exact hcast fs
    have hzh_sum : (fs.map (fun q => (q.natDegree : ℝ) * zhangZagierHeight q)).sum = 2 * logMahler (P k) := by
      have h1 : (fs.map (fun q => (q.natDegree : ℝ) * zhangZagierHeight q)).sum =
          (fs.map logMahler).sum + (fs.map (fun q => logMahler (q.comp (1 - Polynomial.X)))).sum := by
        have hpt : ∀ l : List (Polynomial ℤ), (∀ q ∈ l, q.Monic) →
            (l.map (fun q => (q.natDegree : ℝ) * zhangZagierHeight q)).sum =
            (l.map logMahler).sum + (l.map (fun q => logMahler (q.comp (1 - Polynomial.X)))).sum := by
          intro l hl; induction l with
          | nil => simp
          | cons q r ih =>
            simp only [List.map_cons, List.sum_cons]
            rw [natDegree_mul_zhangZagierHeight_eq (hl q (List.mem_cons_self ..)),
              ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
            ring
        exact hpt fs (fun q hq => (hfs q hq).1)
      rw [h1, ← logMahler_list_prod fs (fun q hq => (hfs q hq).1.ne_zero), hprod]
      have h2 : (fs.map (fun q => logMahler (q.comp (1 - Polynomial.X)))).sum =
          logMahler ((P k).comp (1 - Polynomial.X)) := by
        rw [← hprod, Polynomial.list_prod_comp, logMahler_list_prod]
        · rw [List.map_map]; rfl
        · intro g hg
          rcases List.mem_map.mp hg with ⟨q, hq, rfl⟩
          intro h0
          have hlc := Polynomial.leadingCoeff_comp (p := q) (q := 1 - Polynomial.X) (by
            have hle : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
              le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
            have hc1 : (1 - Polynomial.X : Polynomial ℤ).coeff 1 ≠ 0 := by
              simp [Polynomial.coeff_X, Polynomial.coeff_one]
            have hge := Polynomial.le_natDegree_of_ne_zero hc1
            omega)
          have h1m_lc : (1 - Polynomial.X : Polynomial ℤ).leadingCoeff = -1 := by
            have hle : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
              le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
            have hc1 : (1 - Polynomial.X : Polynomial ℤ).coeff 1 ≠ 0 := by
              simp [Polynomial.coeff_X, Polynomial.coeff_one]
            have hge := Polynomial.le_natDegree_of_ne_zero hc1
            have hdeg1 : (1 - Polynomial.X : Polynomial ℤ).natDegree = 1 := by omega
            rw [Polynomial.leadingCoeff, hdeg1]; simp [Polynomial.coeff_X, Polynomial.coeff_one]
          rw [h0, Polynomial.leadingCoeff_zero, (hfs q hq).1.leadingCoeff, one_mul, h1m_lc] at hlc
          exact pow_ne_zero _ (by norm_num) hlc.symm
      rw [h2, hP_symm k]; ring
    have havg : (fs.map (fun q => (q.natDegree : ℝ) * zhangZagierHeight q)).sum ≤
        (fs.map (fun q => (q.natDegree : ℝ))).sum *
          (docheBound Q dens nums + Real.log 2 / (((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)))) := by
      rw [hzh_sum, hdeg_sum, hP_deg k]
      have hub := hPk_mahler_ub k hk
      have hden_ne : ((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)) ≠ 0 := by positivity
      have hcast : ((2 ^ k * (2 * Q * D) : ℕ) : ℝ) = 2 * (((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ))) := by
        push_cast; ring
      rw [hcast]
      have hm : 2 * (((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ))) *
          (docheBound Q dens nums + Real.log 2 / (((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)))) =
          2 * (Real.log 2 + ((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)) * docheBound Q dens nums) := by
        field_simp [hden_ne]; ring
      linarith
    rcases exists_le_weighted_avg fs (fun q => (q.natDegree : ℝ)) zhangZagierHeight _ hfs_ne
      (fun q hq => by exact_mod_cast (hfs q hq).2.2) havg with ⟨q, hq_mem, hq_zh⟩
    have hq_dvd : q ∣ P k := hprod ▸ List.dvd_prod hq_mem
    exact ⟨q, (hfs q hq_mem).1, (hfs q hq_mem).2.1, (hfs q hq_mem).2.2, hq_dvd, hq_zh⟩
  have hfermat_disjoint : ∀ {j k : ℕ} {q : Polynomial ℤ},
      j < k → 0 < q.natDegree → q ∣ P j → q ∣ P k → False := by
    intro j k q hjk hq_deg hqj hqk
    have hcard : 0 < (complexRoots q).card := by rw [card_complexRoots_ub]; exact hq_deg
    rcases Multiset.card_pos_iff_exists_mem.mp hcard with ⟨α, hα⟩
    have hq0 : (q.map (Int.castRingHom ℂ)).eval α = 0 :=
      (Polynomial.mem_roots (map_complex_ne_zero (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hq_deg; omega))).mp hα
    have hPj0 : ((P j).map (Int.castRingHom ℂ)).eval α = 0 := by
      rcases hqj with ⟨r, hr⟩
      rw [hr, Polynomial.map_mul, Polynomial.eval_mul, hq0, zero_mul]
    have hPk0 : ((P k).map (Int.castRingHom ℂ)).eval α = 0 := by
      rcases hqk with ⟨r, hr⟩
      rw [hr, Polynomial.map_mul, Polynomial.eval_mul, hq0, zero_mul]
    set b : ℂ := (BT.map (Int.castRingHom ℂ)).eval α
    set a : ℂ := (AT.map (Int.castRingHom ℂ)).eval α
    have hbaj : b ^ (2 ^ j) + a ^ (2 ^ j) = 0 := by
      simpa [P, b, a] using hPj0
    have hbak : b ^ (2 ^ k) + a ^ (2 ^ k) = 0 := by
      simpa [P, b, a] using hPk0
    have hneg : b ^ (2 ^ j) = -(a ^ (2 ^ j)) := eq_neg_of_add_eq_zero_left hbaj
    rcases Nat.exists_eq_add_of_lt hjk with ⟨m, rfl⟩
    have hpow_eq : b ^ (2 ^ (j + m + 1)) = a ^ (2 ^ (j + m + 1)) := by
      have hexp : 2 ^ (j + m + 1) = 2 ^ j * (2 * 2 ^ m) := by
        rw [show j + m + 1 = j + (m + 1) by omega, pow_add, pow_succ']
      rw [hexp, pow_mul, pow_mul, hneg, pow_mul, neg_sq, ← pow_mul]
    have h2a0 : (2 : ℂ) * a ^ (2 ^ (j + m + 1)) = 0 := by
      rw [hpow_eq] at hbak
      linear_combination hbak
    have ha0 : a = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2a0).resolve_left (by norm_num))
    have hb0 : b = 0 := by
      rw [ha0, zero_pow (by positivity)] at hpow_eq
      exact eq_zero_of_pow_eq_zero hpow_eq
    exact hno_common_root α ha0 hb0
  intro ε hε
  have htend0 : Tendsto (fun k : ℕ => Real.log 2 / (((2 ^ k : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ)))) atTop (𝓝 0) := by
    have h2top : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
      have : (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) = (fun k : ℕ => (2 : ℝ) ^ k) := by ext k; push_cast; rfl
      rw [this]
      exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact tendsto_const_nhds.div_atTop (h2top.atTop_mul_const (by positivity : (0 : ℝ) < (Q : ℝ) * (D : ℝ)))
  rcases (Metric.tendsto_atTop.mp htend0 ε hε) with ⟨K₁, hK₁⟩
  set K₀ : ℕ := max K₁ 1
  choose q_seq hq_mon hq_irr hq_deg hq_dvd hq_zh using (fun n : ℕ =>
    hex_factor (n + K₀) (by omega))
  refine Set.infinite_of_injective_forall_mem (f := q_seq) ?_ ?_
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hfermat_disjoint (by omega : i + K₀ < j + K₀) (hq_deg i) (hq_dvd i) (hij ▸ hq_dvd j)
    · exact hfermat_disjoint (by omega : j + K₀ < i + K₀) (hq_deg j) (hq_dvd j) (hij.symm ▸ hq_dvd i)
  · intro n
    have hprim : (q_seq n).IsPrimitive := (hq_mon n).isPrimitive
    have hlead : 0 < (q_seq n).leadingCoeff := by rw [(hq_mon n).leadingCoeff]; exact zero_lt_one
    have herr_lt : Real.log 2 / (((2 ^ (n + K₀) : ℕ) : ℝ) * ((Q : ℝ) * (D : ℝ))) < ε := by
      have hk1 : K₁ ≤ n + K₀ := by omega
      have hdist := hK₁ (n + K₀) hk1
      rw [Real.dist_eq, sub_zero] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    exact ⟨hprim, hq_irr n, hlead, hq_deg n, by linarith [hq_zh n]⟩

end ZhangZagierC82aUB
