module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Zhang–Zagier Height Essential Minimum Upper Bound (`C_{82a}`) — Challenge Specification

Defines the Zhang–Zagier height `h_Z(P) = h(α) + h(1 - α)` for a primitive irreducible
integer polynomial `P ∈ ℤ[X]` with positive leading coefficient and positive degree, and
states the infinitude theorem certifying `C_{82a} ≤ c82aUbTarget`.
-/

@[expose] public section

namespace ZhangZagierC82aUB

/-- Complex roots multiset of an integer polynomial `P ∈ ℤ[X]`. -/
noncomputable def complexRoots (P : Polynomial ℤ) : Multiset ℂ :=
  (P.map (Int.castRingHom ℂ)).roots

/-- Zhang–Zagier logarithmic height `h(α) + h(1 - α)` of a primitive irreducible `P ∈ ℤ[X]`
with positive leading coefficient and positive degree. -/
noncomputable def zhangZagierHeight (P : Polynomial ℤ) : ℝ :=
  (2 * Real.log (P.leadingCoeff : ℝ) +
    ((complexRoots P).map (fun z : ℂ => Real.posLog ‖z‖ + Real.posLog ‖1 - z‖)).sum) /
    (P.natDegree : ℝ)

/-- Target rational upper bound `157420511 / 625000000 = 0.2518728176`. -/
noncomputable def c82aUbTarget : ℝ := (157420511 : ℝ) / (625000000 : ℝ)

/-- Certified upper bound for the essential minimum of the Zhang–Zagier height (`C_{82a}`):
for every `ε > 0`, infinitely many distinct primitive irreducible polynomials `P ∈ ℤ[X]`
with `P.leadingCoeff > 0` and `P.natDegree > 0` satisfy `zhangZagierHeight P ≤ c82aUbTarget + ε`. -/
theorem zhang_zagier_essential_minimum_upper_bound (ε : ℝ) (hε : 0 < ε) :
    Set.Infinite { P : Polynomial ℤ |
      P.IsPrimitive ∧ Irreducible P ∧ 0 < P.leadingCoeff ∧ 0 < P.natDegree ∧
      zhangZagierHeight P ≤ c82aUbTarget + ε } := by
  sorry

end ZhangZagierC82aUB
