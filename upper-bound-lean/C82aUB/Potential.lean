module

public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Content
import C82aUB.Shard14
import C82aUB.Shard15


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex MeasureTheory

noncomputable def complexRoots (P : Polynomial ℤ) : Multiset ℂ :=
  (P.map (Int.castRingHom ℂ)).roots

noncomputable def zhangZagierHeight (P : Polynomial ℤ) : ℝ :=
  (2 * Real.log (P.leadingCoeff : ℝ) +
    ((complexRoots P).map (fun z : ℂ => Real.posLog ‖z‖ + Real.posLog ‖1 - z‖)).sum) /
    (P.natDegree : ℝ)

noncomputable def c82aUbTarget : ℝ := (5037103 : ℝ) / (20000000 : ℝ)

theorem ae_circleMap_ne (a : ℂ) :
    ∀ᵐ θ ∂(volume.restrict (Set.uIoc 0 (2 * π))), circleMap 0 1 θ ≠ a := by
  have hsub : ({θ ∈ Set.uIoc 0 (2 * π) | circleMap 0 1 θ = a}).Subsingleton := by
    intro θ₁ h₁ θ₂ h₂
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    rw [Set.uIoc_of_le h2pi.le] at h₁ h₂
    have heq : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := by
      simpa [circleMap] using h₁.2.trans h₂.2.symm
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨k, hk⟩
    have hre : θ₁ = θ₂ + (k : ℝ) * (2 * π) := by
      have := congrArg Complex.im hk
      simp at this
      linarith
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [h₁.1.1, h₁.1.2, h₂.1.1, h₂.1.2]
    subst hk0
    simpa using hre
  have hmeas : volume ({θ ∈ Set.uIoc 0 (2 * π) | circleMap 0 1 θ = a}) = 0 :=
    hsub.countable.measure_zero volume
  rw [ae_restrict_iff' measurableSet_uIoc, MeasureTheory.ae_iff]
  refine measure_mono_null (fun θ hθ => ?_) hmeas
  simp only [Set.mem_ofPred_eq, not_imp, not_not] at hθ
  exact hθ

theorem circleAverage_log_norm_sub_unit (a : ℂ) :
    Real.circleAverage (fun z : ℂ => Real.log ‖z - a‖) 0 1 = Real.posLog ‖a‖ :=
  circleAverage_log_norm_sub_const_eq_posLog

end ZhangZagierC82aUB
