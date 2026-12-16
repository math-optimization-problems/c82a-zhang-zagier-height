module

public import ZhangZagierLB.ResultantBounds
import ZhangZagierLB.DyadicFFTSound


@[expose] public section

namespace ZhangZagierC82a

open Polynomial

theorem natDegree_derivative_int (P : Polynomial ℤ) (hdeg : 0 < P.natDegree) :
    P.derivative.natDegree = P.natDegree - 1 := by
  have hP : P ≠ 0 := by rintro rfl; simp at hdeg
  refine le_antisymm (Polynomial.natDegree_derivative_le P) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg]
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (by omega)

theorem discr_ne_zero_of_irreducible (P : Polynomial ℤ) (hprim : P.IsPrimitive)
    (hirr : Irreducible P) (hdeg : 0 < P.natDegree) : P.discr ≠ 0 := by
  have hP : P ≠ 0 := hirr.ne_zero
  let Pq := P.map (Int.castRingHom ℚ)
  have hresQ : Pq.resultant Pq.derivative ≠ 0 :=
    Polynomial.resultant_ne_zero _ _ (map_rat_irreducible P hprim hirr).separable
  have hdegPos : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP]; exact_mod_cast hdeg
  have hderivQ : Pq.derivative.natDegree = P.natDegree - 1 := by
    rw [Polynomial.derivative_map, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    exact natDegree_derivative_int P hdeg
  intro hdiscr0
  have hresZ : P.resultant P.derivative P.natDegree (P.natDegree - 1) = 0 := by
    simpa [hdiscr0] using Polynomial.resultant_deriv (f := P) hdegPos
  apply hresQ
  rw [Polynomial.resultant, Polynomial.natDegree_map_eq_of_injective Int.cast_injective P,
    hderivQ, Polynomial.derivative_map]
  have hm := Polynomial.resultant_map_map (f := P) (g := P.derivative)
    (m := P.natDegree) (n := P.natDegree - 1) (Int.castRingHom ℚ)
  rw [hresZ, map_zero] at hm
  exact hm

theorem eval_derivative_at_root (P : Polynomial ℤ) (a : ℂ) (ha : a ∈ complexRoots P) :
    (P.map (Int.castRingHom ℂ)).derivative.eval a =
      (P.leadingCoeff : ℂ) * (((complexRoots P).erase a).map (fun b => a - b)).prod := by
  let Pc := P.map (Int.castRingHom ℂ)
  have hsplit : Pc = C Pc.leadingCoeff * (Pc.roots.map (fun b => X - C b)).prod :=
    (IsAlgClosed.splits Pc).eq_prod_roots
  have hderiv : Pc.derivative =
      C Pc.leadingCoeff * (Pc.roots.map (fun b => ((Pc.roots.erase b).map (fun c => X - C c)).prod)).sum := by
    conv_lhs => rw [hsplit]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_prod]
    congr 1; apply congrArg Multiset.sum
    exact Multiset.map_congr rfl fun b _ => by simp
  rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, leadingCoeff_map_complex]
  congr 1
  change (Polynomial.evalRingHom a) _ = _
  rw [map_multiset_sum, Multiset.map_map]
  have hcons : Pc.roots = a ::ₘ Pc.roots.erase a := (Multiset.cons_erase ha).symm
  conv_lhs => arg 1; arg 2; rw [hcons]
  rw [Multiset.map_cons, Multiset.sum_cons]
  have htailZero : (Multiset.map (Function.comp (Polynomial.evalRingHom a) fun b =>
      ((Pc.roots.erase b).map (fun c => X - C c)).prod) (Pc.roots.erase a)).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx => ?_
    rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
    simp only [Function.comp_def, Polynomial.coe_evalRingHom,
      Polynomial.eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, ?_, by simp⟩)
    by_cases hba : b = a
    · exact hba ▸ hb
    · exact (Multiset.mem_erase_of_ne (Ne.symm hba)).mpr ha
  rw [htailZero, add_zero]
  simp only [Function.comp_def, Polynomial.coe_evalRingHom,
    Polynomial.eval_multiset_prod, Multiset.map_map, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  rfl

theorem discriminant_log_diff_ge (P : Polynomial ℤ) (hprim : P.IsPrimitive)
    (hirr : Irreducible P) (hlead : 0 < P.leadingCoeff) (hdeg : 0 < P.natDegree) :
    -(2 * ((P.natDegree - 1 : ℕ) : ℝ) * Real.log (P.leadingCoeff : ℝ)) ≤
      ((complexRoots P).map (fun a =>
        (((complexRoots P).erase a).map (fun b => Real.log ‖a - b‖)).sum)).sum := by
  have hP : P ≠ 0 := hirr.ne_zero
  have hlcPos : (0 : ℝ) < (P.leadingCoeff : ℝ) := Int.cast_pos.mpr hlead
  have hdiscrNe : P.discr ≠ 0 := discr_ne_zero_of_irreducible P hprim hirr hdeg
  have hdegPos : 0 < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP]; exact_mod_cast hdeg
  have hprodDeriv := resultant_complex_eq_prod P P.derivative hP
  rw [natDegree_derivative_int P hdeg, Polynomial.resultant_deriv (f := P) hdegPos] at hprodDeriv
  let pairProds : Multiset ℝ :=
    (complexRoots P).map (fun z => (((complexRoots P).erase z).map (fun b => ‖z - b‖)).prod)
  have hnormEval :
      ‖((complexRoots P).map (fun z => (P.derivative.map (Int.castRingHom ℂ)).eval z)).prod‖ =
      (P.leadingCoeff : ℝ) ^ P.natDegree * pairProds.prod := by
    rw [norm_multiset_prod_map, ← card_complexRoots P]
    have hcongr :
        (complexRoots P).map (fun z => ‖(P.derivative.map (Int.castRingHom ℂ)).eval z‖) =
        (complexRoots P).map (fun z =>
          (P.leadingCoeff : ℝ) * (((complexRoots P).erase z).map (fun b => ‖z - b‖)).prod) := by
      refine Multiset.map_congr rfl fun a ha => ?_
      rw [← Polynomial.derivative_map, eval_derivative_at_root P a ha, norm_mul,
        Complex.norm_intCast, abs_of_pos hlcPos, norm_multiset_prod_map]
    rw [hcongr, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  have hpowEq : (P.leadingCoeff : ℝ) ^ (P.natDegree - 1) * (P.leadingCoeff : ℝ) ^ P.natDegree =
      (P.leadingCoeff : ℝ) * (P.leadingCoeff : ℝ) ^ (2 * (P.natDegree - 1)) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  have hgeLc : (P.leadingCoeff : ℝ) ≤
      (P.leadingCoeff : ℝ) * ((P.leadingCoeff : ℝ) ^ (2 * (P.natDegree - 1)) * pairProds.prod) := by
    calc (P.leadingCoeff : ℝ)
        = (P.leadingCoeff : ℝ) * 1 := (mul_one _).symm
      _ ≤ (P.leadingCoeff : ℝ) * ‖(P.discr : ℂ)‖ := by
          gcongr; rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hdiscrNe
      _ = ‖(((-1) ^ (P.natDegree * (P.natDegree - 1) / 2) * P.leadingCoeff * P.discr : ℤ) : ℂ)‖ := by
          push_cast
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Complex.norm_intCast P.leadingCoeff, abs_of_pos hlcPos]
      _ = (P.leadingCoeff : ℝ) ^ (P.natDegree - 1) *
            ((P.leadingCoeff : ℝ) ^ P.natDegree * pairProds.prod) := by
          rw [hprodDeriv, norm_mul, norm_pow, Complex.norm_intCast, abs_of_pos hlcPos, hnormEval]
      _ = _ := by rw [← mul_assoc, hpowEq, mul_assoc]
  have honeLe : (1 : ℝ) ≤ (P.leadingCoeff : ℝ) ^ (2 * (P.natDegree - 1)) * pairProds.prod :=
    le_of_mul_le_mul_left (by simpa using hgeLc) hlcPos
  have houterNe : pairProds.prod ≠ 0 := fun h0 => by rw [h0, mul_zero] at honeLe; linarith
  have houterEach : ∀ x ∈ pairProds, x ≠ 0 := fun x hx h0 =>
    houterNe (Multiset.prod_eq_zero (h0 ▸ hx))
  have hlog := Real.log_nonneg honeLe
  rw [Real.log_mul (pow_pos hlcPos _).ne' houterNe, Real.log_pow,
    Real.log_multiset_prod houterEach, Multiset.map_map] at hlog
  have hrewrite :
      (complexRoots P).map (Real.log ∘ fun z : ℂ =>
        (((complexRoots P).erase z).map (fun b => ‖z - b‖)).prod) =
      (complexRoots P).map (fun a =>
        (((complexRoots P).erase a).map (fun b => Real.log ‖a - b‖)).sum) := by
    refine Multiset.map_congr rfl fun a ha => ?_
    have haNe : (((complexRoots P).erase a).map (fun b => ‖a - b‖)).prod ≠ 0 :=
      houterEach _ (Multiset.mem_map.mpr ⟨a, ha, rfl⟩)
    have hsubNe : ∀ y ∈ ((complexRoots P).erase a).map (fun b => ‖a - b‖), y ≠ 0 :=
      fun y hy h0 => haNe (Multiset.prod_eq_zero (h0 ▸ hy))
    simp only [Function.comp_def, Real.log_multiset_prod hsubNe, Multiset.map_map]
  rw [hrewrite] at hlog
  push_cast at hlog
  linarith

theorem norm_coeff_le_mahler_prod (s : Multiset ℂ) (k : ℕ) :
    ‖((s.map (fun a => X - C a)).prod).coeff k‖ ≤
      (2 : ℝ) ^ s.card * (s.map (fun a => max (1 : ℝ) ‖a‖)).prod := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, one_mul,
      Polynomial.coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    let Q := (s.map (fun b => X - C b)).prod
    let M := (2 : ℝ) ^ s.card * (s.map (fun b => max (1 : ℝ) ‖b‖)).prod
    have hMnn : 0 ≤ M := by
      refine mul_nonneg (by positivity) (Multiset.prod_nonneg fun x hx => ?_)
      rcases Multiset.mem_map.mp hx with ⟨b, _, rfl⟩
      exact le_trans zero_le_one (le_max_left _ _)
    have hmax1 : (1 : ℝ) ≤ max (1 : ℝ) ‖a‖ := le_max_left _ _
    have hmaxA : ‖a‖ ≤ max (1 : ℝ) ‖a‖ := le_max_right _ _
    have hrhs : (2 : ℝ) ^ (a ::ₘ s).card * ((a ::ₘ s).map (fun b => max (1 : ℝ) ‖b‖)).prod =
        (2 * max (1 : ℝ) ‖a‖) * M := by
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ', M]; ring
    rw [Multiset.map_cons, Multiset.prod_cons, hrhs, show (X - C a) * Q = X * Q - C a * Q by ring,
      Polynomial.coeff_sub]
    cases k with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, zero_sub, norm_neg, Polynomial.coeff_C_mul, norm_mul]
      calc ‖a‖ * ‖Q.coeff 0‖
          ≤ (2 * max 1 ‖a‖) * M := mul_le_mul (by linarith) (ih 0) (norm_nonneg _) (by positivity)
    | succ k' =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      calc ‖Q.coeff k' - a * Q.coeff (k' + 1)‖
          ≤ ‖Q.coeff k'‖ + ‖a‖ * ‖Q.coeff (k' + 1)‖ := by
            simpa [norm_mul] using norm_sub_le (Q.coeff k') (a * Q.coeff (k' + 1))
        _ ≤ 1 * M + ‖a‖ * M := by
            have h1 := ih k'; have h2 := ih (k' + 1)
            nlinarith [norm_nonneg a]
        _ ≤ max 1 ‖a‖ * M + max 1 ‖a‖ * M := by nlinarith
        _ = (2 * max 1 ‖a‖) * M := by ring

private theorem exp_posLog_eq_max_one (r : ℝ) (hr : 0 ≤ r) :
    Real.exp (Real.posLog r) = max 1 r := by
  change Real.exp (max 0 (Real.log r)) = max 1 r
  by_cases h1 : r ≤ 1
  · rw [max_eq_left (Real.log_nonpos hr h1), Real.exp_zero, max_eq_left h1]
  · push Not at h1
    rw [max_eq_right (Real.log_nonneg h1.le), Real.exp_log (lt_trans zero_lt_one h1),
      max_eq_right h1.le]

theorem coeff_abs_le_exp_height (P : Polynomial ℤ) (hlead : 0 < P.leadingCoeff)
    (hdeg : 0 < P.natDegree) (k : ℕ) :
    |(P.coeff k : ℝ)| ≤ (2 : ℝ) ^ P.natDegree * Real.exp ((P.natDegree : ℝ) * zhangZagierHeight P) := by
  let Pc := P.map (Int.castRingHom ℂ)
  have hlcPos : (0 : ℝ) < (P.leadingCoeff : ℝ) := Int.cast_pos.mpr hlead
  have hlcGe1 : (1 : ℝ) ≤ (P.leadingCoeff : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ P.leadingCoeff by omega)
  have hdPos : (0 : ℝ) < (P.natDegree : ℝ) := Nat.cast_pos.mpr hdeg
  have hsplit := (IsAlgClosed.splits Pc).eq_prod_roots
  have hcoeffEq : |(P.coeff k : ℝ)| = (P.leadingCoeff : ℝ) * ‖((Pc.roots.map (fun a => X - C a)).prod).coeff k‖ := by
    have hc : Pc.coeff k = Pc.leadingCoeff * ((Pc.roots.map (fun a => X - C a)).prod).coeff k := by
      conv_lhs => rw [hsplit]
      rw [Polynomial.coeff_C_mul]
    have hnormEq : ‖Pc.coeff k‖ = (P.leadingCoeff : ℝ) * ‖((Pc.roots.map (fun a => X - C a)).prod).coeff k‖ := by
      rw [hc, norm_mul, leadingCoeff_map_complex, Complex.norm_intCast, abs_of_pos hlcPos]
    simpa [Pc] using hnormEq
  have hmahlerExp :
      (P.leadingCoeff : ℝ) * ((complexRoots P).map (fun a => max (1 : ℝ) ‖a‖)).prod =
      Real.exp (Real.log (P.leadingCoeff : ℝ) + ((complexRoots P).map (fun a => Real.posLog ‖a‖)).sum) := by
    rw [Real.exp_add, Real.exp_log hlcPos, Real.exp_multiset_sum, Multiset.map_map]
    congr 1; apply congrArg Multiset.prod
    exact Multiset.map_congr rfl fun a _ => (exp_posLog_eq_max_one ‖a‖ (norm_nonneg a)).symm
  have hexpArg : Real.log (P.leadingCoeff : ℝ) + ((complexRoots P).map (fun a => Real.posLog ‖a‖)).sum ≤
      (P.natDegree : ℝ) * zhangZagierHeight P := by
    rw [zhangZagierHeight, mul_div_cancel₀ _ hdPos.ne', Multiset.sum_map_add]
    have h1mNn : 0 ≤ ((complexRoots P).map (fun a => Real.posLog ‖1 - a‖)).sum :=
      Multiset.sum_nonneg fun x hx => by rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact Real.posLog_nonneg
    linarith [Real.log_nonneg hlcGe1]
  calc |(P.coeff k : ℝ)|
      = (P.leadingCoeff : ℝ) * ‖((Pc.roots.map (fun a => X - C a)).prod).coeff k‖ := hcoeffEq
    _ ≤ (P.leadingCoeff : ℝ) * ((2 : ℝ) ^ P.natDegree * ((complexRoots P).map (fun a => max 1 ‖a‖)).prod) := by
        have hnb := norm_coeff_le_mahler_prod Pc.roots k
        have hcard : Pc.roots.card = P.natDegree := card_complexRoots P
        rw [hcard] at hnb
        exact mul_le_mul_of_nonneg_left hnb hlcPos.le
    _ = (2 : ℝ) ^ P.natDegree * Real.exp (Real.log (P.leadingCoeff : ℝ) + ((complexRoots P).map (fun a => Real.posLog ‖a‖)).sum) := by
        rw [← hmahlerExp]; ring
    _ ≤ (2 : ℝ) ^ P.natDegree * Real.exp ((P.natDegree : ℝ) * zhangZagierHeight P) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexpArg) (by positivity)

theorem bounded_degree_height_finite (d : ℕ) (hd : 0 < d) (H : ℝ) :
    Set.Finite { P : Polynomial ℤ |
      0 < P.leadingCoeff ∧ P.natDegree = d ∧ zhangZagierHeight P ≤ H } := by
  let B : ℤ := ⌈(2 : ℝ) ^ d * Real.exp ((d : ℝ) * H)⌉
  let box : Set (Fin (d + 1) → ℤ) := Set.pi Set.univ fun _ => Set.Icc (-B) B
  refine Set.Finite.of_finite_image (f := fun P : Polynomial ℤ => fun i : Fin (d + 1) => P.coeff i.val) ?_ ?_
  · refine (Set.Finite.pi fun _ => Set.finite_Icc (-B) B).subset ?_
    rintro _ ⟨P, ⟨hlead, hdeg, hh⟩, rfl⟩ i _
    have hcb := coeff_abs_le_exp_height P hlead (hdeg ▸ hd) i.val
    rw [hdeg] at hcb
    have hleB : |(P.coeff i.val : ℝ)| ≤ (B : ℝ) :=
      le_trans hcb (le_trans (by gcongr) (Int.le_ceil _))
    exact abs_le.mp (by exact_mod_cast hleB)
  · intro P hP Q hQ hEq
    ext k
    by_cases hk : k ≤ d
    · exact congrFun hEq ⟨k, Nat.lt_succ_of_le hk⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.2.1 ▸ Nat.lt_of_not_ge hk),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.2.1 ▸ Nat.lt_of_not_ge hk)]

end ZhangZagierC82a
