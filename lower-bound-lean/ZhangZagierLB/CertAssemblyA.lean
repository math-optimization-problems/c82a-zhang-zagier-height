module

public import ZhangZagierLB.Combine0A
public import ZhangZagierLB.Combine0B
public import ZhangZagierLB.Combine1A
public import ZhangZagierLB.Combine1B
public import ZhangZagierLB.Combine2A
public import ZhangZagierLB.Combine2B
public import ZhangZagierLB.Combine3A
public import ZhangZagierLB.Combine3B

@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory


private theorem in_0_808 : RangeOk false 0 808 626456281631 :=
  RangeOk.trans shard0_ok shard1_ok rfl

private theorem in_808_1616 : RangeOk false 808 1616 (-2064130397432) :=
  RangeOk.trans shard2_ok shard3_ok rfl

private theorem in_1616_2048 : RangeOk false 1616 2048 (-1189974868932) :=
  RangeOk.trans shard4_ok shard5_in_ok rfl

private theorem in_0_1616 : RangeOk false 0 1616 (-1437674115801) :=
  RangeOk.trans in_0_808 in_808_1616 rfl

theorem allIn_ok : RangeOk false 0 2048 (-2627648984733) :=
  RangeOk.trans in_0_1616 in_1616_2048 rfl

private theorem out_2048_2552 : RangeOk true 2048 2552 (-617799463084) :=
  RangeOk.trans shard5_out_ok shard6_ok rfl

private theorem out_2552_3360 : RangeOk true 2552 3360 2422840993493 :=
  RangeOk.trans shard7_ok shard8_ok rfl

private theorem out_3360_4168 : RangeOk true 3360 4168 4599671823651 :=
  RangeOk.trans shard9_ok shard10_ok rfl

private theorem out_4168_4976 : RangeOk true 4168 4976 5877582033385 :=
  RangeOk.trans shard11_ok shard12_ok rfl

private theorem out_4976_5784 : RangeOk true 4976 5784 6629021262128 :=
  RangeOk.trans shard13_ok shard14_ok rfl

private theorem out_2048_3360 : RangeOk true 2048 3360 1805041530409 :=
  RangeOk.trans out_2048_2552 out_2552_3360 rfl

private theorem out_3360_4976 : RangeOk true 3360 4976 10477253857036 :=
  RangeOk.trans out_3360_4168 out_4168_4976 rfl

private theorem out_4976_6144 : RangeOk true 4976 6144 9685885599598 :=
  RangeOk.trans out_4976_5784 shard15_ok rfl

private theorem out_2048_4976 : RangeOk true 2048 4976 12282295387445 :=
  RangeOk.trans out_2048_3360 out_3360_4976 rfl

theorem allOut_ok : RangeOk true 2048 6144 21968180987043 :=
  RangeOk.trans out_2048_4976 out_4976_6144 rfl


theorem evalNode_in_0_ud_ok : decide ((evalNode false 0).ud == 0) = true := by decide +kernel
theorem evalNode_out_6144_ud_ok : decide ((evalNode true 6144).ud == 0) = true := by decide +kernel
theorem evalNode_2048_uv_diff_ok :
    decide (((evalNode false 2048).uv - (evalNode true 2048).uv).natAbs ≤ 1000) = true := by decide +kernel
theorem evalNode_2048_ud_diff_ok :
    decide ((evalNode false 2048).ud - (evalNode true 2048).ud == (-1482851827385)) = true := by decide +kernel

private theorem ceilDivNat_mul_ge' (a : Nat) {b : Nat} (hb : 0 < b) :
    a ≤ ceilDivNat a b * b := by
  unfold ceilDivNat
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hcomm : (a + b - 1) / b * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
  omega

theorem sumA2OverK_bound :
    ∑ k ∈ Finset.Icc 1 2000, certA k ^ 2 / (k : ℝ) ≤ (6146187424543 : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have hchk := of_decide_eq_true sumA2OverK_ok
  rw [DyadicVec.sumIdxNat_eq _ 11 0 aShiftVec] at hchk
  simp only [zero_add] at hchk
  have hchkR : (∑ m ∈ Finset.range (2 ^ 11),
      ((ceilDivNat ((DyadicVec.get 11 aShiftVec m).natAbs * (DyadicVec.get 11 aShiftVec m).natAbs * SCALE_NAT)
        (certDenom * certDenom * (m + 1)) : Nat) : ℝ)) ≤ 6146187424543 := by
    have h := Nat.cast_le (α := ℝ).mpr hchk
    unfold sumA2OverKHi52 at h
    simpa only [Nat.cast_sum, Nat.cast_ofNat] using h
  have hsub : (∑ k ∈ Finset.Icc 1 2000, certA k ^ 2 / (k : ℝ)) * S_REAL ≤
      ∑ m ∈ Finset.range (2 ^ 11),
        ((ceilDivNat ((DyadicVec.get 11 aShiftVec m).natAbs * (DyadicVec.get 11 aShiftVec m).natAbs * SCALE_NAT)
          (certDenom * certDenom * (m + 1)) : Nat) : ℝ) := by
    rw [Finset.sum_mul]
    have hbij : ∑ k ∈ Finset.Icc 1 2000, certA k ^ 2 / (k : ℝ) * S_REAL =
        ∑ m ∈ Finset.range 2000, certA (m + 1) ^ 2 / ((m + 1 : Nat) : ℝ) * S_REAL := by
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
    have hceil := ceilDivNat_mul_ge' ((DyadicVec.get 11 aShiftVec m).natAbs * (DyadicVec.get 11 aShiftVec m).natAbs * SCALE_NAT) hden_pos
    have hceilR : (((DyadicVec.get 11 aShiftVec m).natAbs : ℝ) * ((DyadicVec.get 11 aShiftVec m).natAbs : ℝ) * S_REAL) ≤
        ((ceilDivNat ((DyadicVec.get 11 aShiftVec m).natAbs * (DyadicVec.get 11 aShiftVec m).natAbs * SCALE_NAT)
          (certDenom * certDenom * (m + 1)) : Nat) : ℝ) *
        ((certDenom : ℝ) * (certDenom : ℝ) * ((m + 1 : Nat) : ℝ)) := by
      have h := Nat.cast_le (α := ℝ).mpr hceil
      have hSN : (SCALE_NAT : ℝ) = S_REAL := rfl
      simpa only [Nat.cast_mul, hSN] using h
    have hsq : ((DyadicVec.get 11 aShiftVec m : Int) : ℝ) ^ 2 =
        ((DyadicVec.get 11 aShiftVec m).natAbs : ℝ) * ((DyadicVec.get 11 aShiftVec m).natAbs : ℝ) := by
      rw [← sq_abs, ← Int.cast_abs, ← Nat.cast_natAbs, sq]
    have heq : (((DyadicVec.get 11 aShiftVec m : Int) : ℝ) / (certDenom : ℝ)) ^ 2 / ((m + 1 : Nat) : ℝ) * S_REAL =
        (((DyadicVec.get 11 aShiftVec m).natAbs : ℝ) * ((DyadicVec.get 11 aShiftVec m).natAbs : ℝ) * S_REAL) /
          ((certDenom : ℝ) * (certDenom : ℝ) * ((m + 1 : Nat) : ℝ)) := by
      rw [div_pow, hsq]; ring
    rw [heq, div_le_iff₀ hdenR]; exact hceilR
  rw [le_div_iff₀ hS]; exact le_trans hsub hchkR

theorem normDSq_sqrt_bound :
    Real.sqrt (certA 0 ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 2000, certA k ^ 2) ≤ 16036 / 100000 := by
  have hchk := of_decide_eq_true normDSq_ok
  rw [DyadicVec.sumIdxNat_eq _ 11 0 aShiftVec] at hchk
  have hchkR : (certA0Num.natAbs : ℝ) ^ 2 +
      2 * ∑ m ∈ Finset.range (2 ^ 11), ((DyadicVec.get 11 aShiftVec m).natAbs : ℝ) ^ 2 = (normDSqInt : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hchk
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
    simpa only [sq] using h
  have htail : ∑ m ∈ Finset.range (2 ^ 11), ((DyadicVec.get 11 aShiftVec m).natAbs : ℝ) ^ 2 =
      ∑ m ∈ Finset.range 2000, ((DyadicVec.get 11 aShiftVec m).natAbs : ℝ) ^ 2 := by
    symm
    refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
      fun m hm hnot => ?_
    have hlt2048 : m < 2048 := by have := Finset.mem_range.mp hm; norm_num at this; exact this
    have hm1 : 2000 ≤ m := by by_contra h; exact hnot (Finset.mem_range.mpr (by omega))
    rw [aShiftVec_tail_zero m hm1 hlt2048]; simp
  have hbij : ∑ k ∈ Finset.Icc 1 2000, certA k ^ 2 =
      (∑ m ∈ Finset.range 2000, ((DyadicVec.get 11 aShiftVec m).natAbs : ℝ) ^ 2) / (certDenom : ℝ) ^ 2 := by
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
  have hsum_eq : certA 0 ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 2000, certA k ^ 2 =
      (normDSqInt : ℝ) / (certDenom : ℝ) ^ 2 := by
    rw [ha0, hbij, ← htail, ← hchkR]; ring
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
  rw [hsum_eq]; unfold normDSqInt certDenom; norm_num

end ZhangZagierC82a
