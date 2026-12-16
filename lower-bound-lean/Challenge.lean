module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Zhang-Zagier Height Essential Minimum Lower Bound (`C_{82a}`) — Specification

Defines the Zhang-Zagier height `h_Z(P) = h(α) + h(1 - α)` for a primitive irreducible
integer polynomial `P ∈ ℤ[X]` with positive leading coefficient and positive degree, and
states the finiteness theorem implying `C_{82a} ≥ 124916313 / 500000000 = 0.2498326260`.
-/

@[expose] public section

namespace ZhangZagierC82a

/-- Complex roots multiset of an integer polynomial `P ∈ ℤ[X]`. -/
noncomputable def complexRoots (P : Polynomial ℤ) : Multiset ℂ :=
  (P.map (Int.castRingHom ℂ)).roots

/-- Zhang-Zagier logarithmic height `h(α) + h(1 - α)` expressed directly in terms of the
primitive irreducible minimal polynomial `P ∈ ℤ[X]` with positive leading coefficient:
`h_Z(P) = (2 log(lead P) + ∑_{α ∈ roots(P)} (log⁺ ‖α‖ + log⁺ ‖1 - α‖)) / deg(P)`. -/
noncomputable def zhangZagierHeight (P : Polynomial ℤ) : ℝ :=
  (2 * Real.log (P.leadingCoeff : ℝ) +
    ((complexRoots P).map (fun z : ℂ => Real.posLog ‖z‖ + Real.posLog ‖1 - z‖)).sum) /
    (P.natDegree : ℝ)

/-- Target rational lower bound `124916313 / 500000000 = 0.2498326260`. -/
noncomputable def c82aTarget : ℝ := (124916313 : ℝ) / (500000000 : ℝ)

/-- Finiteness statement implying `C_{82a} ≥ 124916313 / 500000000`:
for every `H < 124916313 / 500000000`, only finitely many primitive irreducible polynomials
`P ∈ ℤ[X]` with `P.leadingCoeff > 0` and `P.natDegree > 0` satisfy `zhangZagierHeight P ≤ H`. -/
theorem zhang_zagier_essential_minimum_lower_bound (H : ℝ) (hH : H < c82aTarget) :
    Set.Finite { P : Polynomial ℤ |
      P.IsPrimitive ∧ Irreducible P ∧ 0 < P.leadingCoeff ∧ 0 < P.natDegree ∧
      zhangZagierHeight P ≤ H } := by
  sorry

end ZhangZagierC82a
