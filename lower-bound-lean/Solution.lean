module

public import ZhangZagierLB.CertAssemblyB


@[expose] public section

namespace ZhangZagierC82a

open Real Complex Polynomial

theorem zhang_zagier_essential_minimum_lower_bound (H : ℝ) (hH : H < c82aTarget) :
    Set.Finite { P : Polynomial ℤ |
      P.IsPrimitive ∧ Irreducible P ∧ 0 < P.leadingCoeff ∧ 0 < P.natDegree ∧
      zhangZagierHeight P ≤ H } := by
  have ha0 : 0 < certA 0 := by
    unfold certA certANum certA0Num certDenom
    norm_num
  exact circle_floor_implies_essential_minimum ha0 certPolys_valid certPolys_budget
    circle_auxPotential_ge_target H hH

end ZhangZagierC82a
