module

public import ZhangZagierLB.CombineAll

@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory


theorem evalNode_in_0_ud_ok : decide ((evalNode false 0).ud == 0) = true := by decide +kernel
theorem evalNode_out_24576_ud_ok : decide ((evalNode true 24576).ud == 0) = true := by decide +kernel
theorem evalNode_8192_uv_diff_ok :
    decide (((evalNode false 8192).uv - (evalNode true 8192).uv).natAbs ≤ 1000) = true := by decide +kernel
theorem evalNode_8192_ud_diff_ok :
    decide ((evalNode false 8192).ud - (evalNode true 8192).ud == -26738929992) = true := by decide +kernel

private theorem ceilDivNat_mul_ge' (a : Nat) {b : Nat} (hb : 0 < b) :
    a ≤ ceilDivNat a b * b := by
  unfold ceilDivNat
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hcomm : (a + b - 1) / b * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
  omega

theorem sumA2OverK_bound :
    ∑ k ∈ Finset.Icc 1 4095, certA k ^ 2 / (k : ℝ) ≤ (6135456327651 : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have hchk := of_decide_eq_true sumA2OverK_ok
  rw [DyadicVec.sumIdxNat_eq _ 12 0 aShiftVec] at hchk
  simp only [zero_add] at hchk
  have hchkR : (∑ m ∈ Finset.range (2 ^ 12),
      ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * (DyadicVec.get 12 aShiftVec m).natAbs * SCALE_NAT)
        (certDenom * certDenom * (m + 1)) : Nat) : ℝ)) ≤ 6135456327651 := by
    have h := Nat.cast_le (α := ℝ).mpr hchk
    unfold sumA2OverKHi52 at h
    simpa only [Nat.cast_sum, Nat.cast_ofNat] using h
  have hsub : (∑ k ∈ Finset.Icc 1 4095, certA k ^ 2 / (k : ℝ)) * S_REAL ≤
      ∑ m ∈ Finset.range (2 ^ 12),
        ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * (DyadicVec.get 12 aShiftVec m).natAbs * SCALE_NAT)
          (certDenom * certDenom * (m + 1)) : Nat) : ℝ) := by
    rw [Finset.sum_mul]
    have hbij : ∑ k ∈ Finset.Icc 1 4095, certA k ^ 2 / (k : ℝ) * S_REAL =
        ∑ m ∈ Finset.range 4095, certA (m + 1) ^ 2 / ((m + 1 : Nat) : ℝ) * S_REAL := by
      refine Finset.sum_bij (fun k _ => k - 1)
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k1 hk1 k2 hk2 h => by have := Finset.mem_Icc.mp hk1; have := Finset.mem_Icc.mp hk2; omega)
        (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
        (fun k hk => by have := Finset.mem_Icc.mp hk; rw [show k - 1 + 1 = k by omega])
    rw [hbij]
    refine le_trans (Finset.sum_le_sum fun m hm => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun _ _ _ => Nat.cast_nonneg _))
    have hm' := Finset.mem_range.mp hm
    rw [certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega]
    have hden_pos : 0 < certDenom * certDenom * (m + 1) := by unfold certDenom; positivity
    have hdenR : (0 : ℝ) < (certDenom : ℝ) * (certDenom : ℝ) * ((m + 1 : Nat) : ℝ) := by unfold certDenom; positivity
    have hceil := ceilDivNat_mul_ge' ((DyadicVec.get 12 aShiftVec m).natAbs * (DyadicVec.get 12 aShiftVec m).natAbs * SCALE_NAT) hden_pos
    have hceilR : (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * S_REAL) ≤
        ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * (DyadicVec.get 12 aShiftVec m).natAbs * SCALE_NAT)
          (certDenom * certDenom * (m + 1)) : Nat) : ℝ) *
        ((certDenom : ℝ) * (certDenom : ℝ) * ((m + 1 : Nat) : ℝ)) := by
      have h := Nat.cast_le (α := ℝ).mpr hceil
      have hSN : (SCALE_NAT : ℝ) = S_REAL := rfl
      simpa only [Nat.cast_mul, hSN] using h
    have hsq : ((DyadicVec.get 12 aShiftVec m : Int) : ℝ) ^ 2 =
        ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) := by
      rw [← sq_abs, ← Int.cast_abs, ← Nat.cast_natAbs, sq]
    have heq : (((DyadicVec.get 12 aShiftVec m : Int) : ℝ) / (certDenom : ℝ)) ^ 2 / ((m + 1 : Nat) : ℝ) * S_REAL =
        (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * S_REAL) /
          ((certDenom : ℝ) * (certDenom : ℝ) * ((m + 1 : Nat) : ℝ)) := by
      rw [div_pow, hsq]; ring
    rw [heq, div_le_iff₀ hdenR]; exact hceilR
  rw [le_div_iff₀ hS]; exact le_trans hsub hchkR

theorem normDSq_sqrt_bound :
    Real.sqrt (certA 0 ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 4095, certA k ^ 2) ≤ 16027 / 100000 := by
  have hchk := of_decide_eq_true normDSq_ok
  rw [DyadicVec.sumIdxNat_eq _ 12 0 aShiftVec] at hchk
  have hchkR : (certA0Num.natAbs : ℝ) ^ 2 +
      2 * ∑ m ∈ Finset.range (2 ^ 12), ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) ^ 2 = (normDSqInt : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hchk
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
    simpa only [sq] using h
  have htail : ∑ m ∈ Finset.range (2 ^ 12), ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) ^ 2 =
      ∑ m ∈ Finset.range 4095, ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) ^ 2 := by
    symm
    refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
      fun m hm hnot => ?_
    have hlt4096 : m < 4096 := by have := Finset.mem_range.mp hm; norm_num at this; exact this
    have hm1 : 4095 ≤ m := by by_contra h; exact hnot (Finset.mem_range.mpr (by omega))
    rw [aShiftVec_tail_zero m hm1 hlt4096]; simp
  have hbij : ∑ k ∈ Finset.Icc 1 4095, certA k ^ 2 =
      (∑ m ∈ Finset.range 4095, ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) ^ 2) / (certDenom : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun k _ => k - 1)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k1 hk1 k2 hk2 h => by have := Finset.mem_Icc.mp hk1; have := Finset.mem_Icc.mp hk2; omega)
      (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
      fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [certA_eq_shift hk'.1 hk'.2, div_pow, ← sq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
  have ha0 : certA 0 ^ 2 = (certA0Num.natAbs : ℝ) ^ 2 / (certDenom : ℝ) ^ 2 := by
    unfold certA certANum; simp only [beq_self_eq_true, ↓reduceIte]
    rw [div_pow, ← sq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
  have hsum_eq : certA 0 ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 4095, certA k ^ 2 =
      (normDSqInt : ℝ) / (certDenom : ℝ) ^ 2 := by
    rw [ha0, hbij, ← htail, ← hchkR]; ring
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  rw [hsum_eq]; unfold normDSqInt certDenom; norm_num

end ZhangZagierC82a
