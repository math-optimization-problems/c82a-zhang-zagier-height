module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Content
import ZhangZagierLB.PanelCore
import ZhangZagierLB.FixedPointSound


@[expose] public section

namespace ZhangZagierC82a

open Polynomial

noncomputable def complexRoots (P : Polynomial ℤ) : Multiset ℂ :=
  (P.map (Int.castRingHom ℂ)).roots

noncomputable def zhangZagierHeight (P : Polynomial ℤ) : ℝ :=
  (2 * Real.log (P.leadingCoeff : ℝ) +
    ((complexRoots P).map (fun z : ℂ => Real.posLog ‖z‖ + Real.posLog ‖1 - z‖)).sum) /
    (P.natDegree : ℝ)

noncomputable def c82aTarget : ℝ := (124916313 : ℝ) / (500000000 : ℝ)

theorem card_complexRoots (P : Polynomial ℤ) : (complexRoots P).card = P.natDegree := by
  calc (complexRoots P).card
      = (P.map (Int.castRingHom ℂ)).natDegree :=
        (IsAlgClosed.splits (P.map (Int.castRingHom ℂ))).natDegree_eq_card_roots.symm
    _ = P.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective P

theorem leadingCoeff_map_complex (P : Polynomial ℤ) :
    (P.map (Int.castRingHom ℂ)).leadingCoeff = (P.leadingCoeff : ℂ) :=
  Polynomial.leadingCoeff_map_of_injective Int.cast_injective P

theorem norm_multiset_prod_map {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ‖(s.map f).prod‖ = (s.map (fun x => ‖f x‖)).prod := by
  change normHom (s.map f).prod = _
  rw [map_multiset_prod, Multiset.map_map]
  rfl

theorem resultant_multiset_prod_X_sub_C (s : Multiset ℂ) (Rc : Polynomial ℂ) :
    (s.map (fun b => X - C b)).prod.resultant Rc s.card Rc.natDegree =
      (s.map (fun b => Rc.eval b)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hdegLin : (X - C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
    have hdegProd : (s.map (fun b => X - C b)).prod.natDegree = s.card := by
      simp [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
    calc ((a ::ₘ s).map (fun b => X - C b)).prod.resultant Rc (a ::ₘ s).card Rc.natDegree
        = ((X - C a) * (s.map (fun b => X - C b)).prod).resultant Rc
            ((X - C a).natDegree + (s.map (fun b => X - C b)).prod.natDegree) Rc.natDegree := by
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, hdegLin, hdegProd, add_comm]
      _ = (X - C a).resultant Rc 1 Rc.natDegree *
            (s.map (fun b => X - C b)).prod.resultant Rc s.card Rc.natDegree := by
          rw [Polynomial.resultant_mul_left _ _ _ _ le_rfl, hdegLin, hdegProd]
      _ = Rc.eval a * (s.map (fun b => Rc.eval b)).prod := by
          rw [Polynomial.resultant_X_sub_C_left a (g := Rc) (n := Rc.natDegree) le_rfl, ih]
      _ = ((a ::ₘ s).map (fun b => Rc.eval b)).prod := by
          rw [Multiset.map_cons, Multiset.prod_cons]

theorem resultant_complex_eq_prod (P R : Polynomial ℤ) (_hP : P ≠ 0) :
    ((P.resultant R P.natDegree R.natDegree : ℤ) : ℂ) =
      (P.leadingCoeff : ℂ) ^ R.natDegree *
        ((complexRoots P).map (fun z : ℂ => (R.map (Int.castRingHom ℂ)).eval z)).prod := by
  let Pc : Polynomial ℂ := P.map (Int.castRingHom ℂ)
  let Rc : Polynomial ℂ := R.map (Int.castRingHom ℂ)
  have hdegP : Pc.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hdegR : Rc.natDegree = R.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective R
  have hsplit : Pc = C Pc.leadingCoeff * (Pc.roots.map (fun a => X - C a)).prod :=
    (IsAlgClosed.splits Pc).eq_prod_roots
  have hcard : Pc.roots.card = Pc.natDegree :=
    (IsAlgClosed.splits Pc).natDegree_eq_card_roots.symm
  have hdegC : (C Pc.leadingCoeff).natDegree = 0 := Polynomial.natDegree_C _
  have hdegM : (Pc.roots.map (fun a => X - C a)).prod.natDegree = Pc.natDegree := by
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  calc ((P.resultant R P.natDegree R.natDegree : ℤ) : ℂ)
      = Pc.resultant Rc P.natDegree R.natDegree :=
        (Polynomial.resultant_map_map (f := P) (g := R) (m := P.natDegree) (n := R.natDegree)
          (Int.castRingHom ℂ)).symm
    _ = (C Pc.leadingCoeff * (Pc.roots.map (fun a => X - C a)).prod).resultant Rc
          ((C Pc.leadingCoeff).natDegree + (Pc.roots.map (fun a => X - C a)).prod.natDegree)
          Rc.natDegree := by
        rw [← hsplit, hdegC, hdegM, zero_add, hdegP, hdegR]
    _ = (C Pc.leadingCoeff).resultant Rc 0 Rc.natDegree *
          (Pc.roots.map (fun a => X - C a)).prod.resultant Rc Pc.roots.card Rc.natDegree := by
        rw [Polynomial.resultant_mul_left _ _ _ _ le_rfl, hdegC, hdegM, hcard]
    _ = Pc.leadingCoeff ^ Rc.natDegree * (Pc.roots.map (fun b => Rc.eval b)).prod := by
        rw [Polynomial.resultant_C_left, resultant_multiset_prod_X_sub_C]; simp
    _ = (P.leadingCoeff : ℂ) ^ R.natDegree *
          ((complexRoots P).map (fun z : ℂ => Rc.eval z)).prod := by
        rw [leadingCoeff_map_complex, hdegR]; rfl

theorem resultant_log_sum_ge (P R : Polynomial ℤ) (hP : P ≠ 0)
    (hlead : 0 < P.leadingCoeff)
    (hres : P.resultant R P.natDegree R.natDegree ≠ 0) :
    -((R.natDegree : ℝ) * Real.log (P.leadingCoeff : ℝ)) ≤
      ((complexRoots P).map (fun z : ℂ => Real.log ‖(R.map (Int.castRingHom ℂ)).eval z‖)).sum := by
  have hlcPos : (0 : ℝ) < (P.leadingCoeff : ℝ) := Int.cast_pos.mpr hlead
  let evalNorms : Multiset ℝ :=
    (complexRoots P).map (fun z : ℂ => ‖(R.map (Int.castRingHom ℂ)).eval z‖)
  have hresGe1 : (1 : ℝ) ≤ (P.leadingCoeff : ℝ) ^ R.natDegree * evalNorms.prod := by
    calc (1 : ℝ)
        ≤ |(P.resultant R P.natDegree R.natDegree : ℝ)| := by
          exact_mod_cast Int.one_le_abs hres
      _ = ‖((P.resultant R P.natDegree R.natDegree : ℤ) : ℂ)‖ := (Complex.norm_intCast _).symm
      _ = ‖(P.leadingCoeff : ℂ) ^ R.natDegree‖ *
            ‖((complexRoots P).map (fun z => (R.map (Int.castRingHom ℂ)).eval z)).prod‖ := by
          rw [resultant_complex_eq_prod P R hP, norm_mul]
      _ = (P.leadingCoeff : ℝ) ^ R.natDegree * evalNorms.prod := by
          rw [norm_pow, Complex.norm_intCast, abs_of_pos hlcPos, norm_multiset_prod_map]
  have hprodNe : evalNorms.prod ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hresGe1; linarith
  have hmemNe : ∀ x ∈ evalNorms, x ≠ 0 := fun x hx h0 =>
    hprodNe (Multiset.prod_eq_zero (h0 ▸ hx))
  have hlogNn : (0 : ℝ) ≤ Real.log ((P.leadingCoeff : ℝ) ^ R.natDegree * evalNorms.prod) :=
    Real.log_nonneg hresGe1
  rw [Real.log_mul (pow_pos hlcPos _).ne' hprodNe, Real.log_pow,
    Real.log_multiset_prod hmemNe, Multiset.map_map] at hlogNn
  exact neg_le_iff_add_nonneg'.mpr (by simpa [Function.comp_def] using hlogNn)

theorem map_rat_irreducible (P : Polynomial ℤ) (hprim : P.IsPrimitive) (hirr : Irreducible P) :
    Irreducible (P.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hirr

theorem resultant_ne_zero_of_not_dvd (P R : Polynomial ℤ) (hprim : P.IsPrimitive)
    (hirr : Irreducible P) (hdvd : ¬ P ∣ R) :
    P.resultant R P.natDegree R.natDegree ≠ 0 := by
  let Pq := P.map (Int.castRingHom ℚ)
  let Rq := R.map (Int.castRingHom ℚ)
  have hcop : IsCoprime Pq Rq :=
    (map_rat_irreducible P hprim hirr).coprime_iff_not_dvd.mpr fun h =>
      hdvd ((Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hprim).mpr h)
  have hresQ : Pq.resultant Rq ≠ 0 := Polynomial.resultant_ne_zero _ _ hcop
  intro hzero
  apply hresQ
  rw [Polynomial.resultant,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P,
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective R]
  have hm := Polynomial.resultant_map_map (f := P) (g := R) (m := P.natDegree) (n := R.natDegree)
    (Int.castRingHom ℚ)
  rw [hzero, map_zero] at hm
  exact hm

end ZhangZagierC82a
