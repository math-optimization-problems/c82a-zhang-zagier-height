module

public import ZhangZagierLB.FftNodeSound2A

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


private theorem cos_nat_mul_pi_div_three (k : Nat) :
    2 * Real.cos ((k : ℝ) * (π / 3)) = (cos6Coeff k : ℝ) := by
  have hmod : ∃ q r, k = 6 * q + r ∧ r < 6 := ⟨k / 6, k % 6, (Nat.div_add_mod k 6).symm, Nat.mod_lt k (by omega)⟩
  rcases hmod with ⟨q, r, rfl, hr⟩
  have hper : ((6 * q + r : Nat) : ℝ) * (π / 3) = (r : ℝ) * (π / 3) + (q : ℤ) * (2 * π) := by
    push_cast; ring
  rw [hper, Real.cos_add_int_mul_two_pi]
  have hrmod : (6 * q + r) % 6 = r := by omega
  unfold cos6Coeff; rw [hrmod]
  interval_cases r
  · simp
  · simp [Real.cos_pi_div_three]
  · have : ((2 : Nat) : ℝ) * (π / 3) = π - π / 3 := by push_cast; ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · have : ((3 : Nat) : ℝ) * (π / 3) = π := by push_cast; ring
    rw [this, Real.cos_pi]; norm_num
  · have : ((4 : Nat) : ℝ) * (π / 3) = π / 3 + π := by push_cast; ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  · have : ((5 : Nat) : ℝ) * (π / 3) = 2 * π - π / 3 := by push_cast; ring
    rw [this, Real.cos_two_pi_sub, Real.cos_pi_div_three]; norm_num

private theorem sin_nat_mul_pi_div_three (k : Nat) :
    2 * Real.sin ((k : ℝ) * (π / 3)) = (sin6Coeff k : ℝ) * Real.sqrt 3 := by
  have hmod : ∃ q r, k = 6 * q + r ∧ r < 6 := ⟨k / 6, k % 6, (Nat.div_add_mod k 6).symm, Nat.mod_lt k (by omega)⟩
  rcases hmod with ⟨q, r, rfl, hr⟩
  have hper : ((6 * q + r : Nat) : ℝ) * (π / 3) = (r : ℝ) * (π / 3) + (q : ℤ) * (2 * π) := by
    push_cast; ring
  rw [hper, Real.sin_add_int_mul_two_pi]
  have hrmod : (6 * q + r) % 6 = r := by omega
  unfold sin6Coeff; rw [hrmod]
  interval_cases r
  · simp
  · simp [Real.sin_pi_div_three]; ring
  · have : ((2 : Nat) : ℝ) * (π / 3) = π - π / 3 := by push_cast; ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]; push_cast; ring
  · have : ((3 : Nat) : ℝ) * (π / 3) = π := by push_cast; ring
    rw [this, Real.sin_pi]; norm_num
  · have : ((4 : Nat) : ℝ) * (π / 3) = π / 3 + π := by push_cast; ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_three]; push_cast; ring
  · have : ((5 : Nat) : ℝ) * (π / 3) = 2 * π - π / 3 := by push_cast; ring
    rw [this, Real.sin_two_pi_sub, Real.sin_pi_div_three]; push_cast; ring

private theorem shiftVec_sum_approx (g : Nat → Int) (denFn : Nat → Nat) (target : Nat → ℝ)
    (hden : ∀ k, 1 ≤ k → k ≤ 4095 → 0 < denFn k)
    (hmatch : ∀ k, 1 ≤ k → k ≤ 4095 →
      ((g k * DyadicVec.get 12 aShiftVec (k - 1) * SCALE_INT : Int) : ℝ) / ((denFn k : ℝ) * S_REAL) = target k) :
    |((DyadicVec.sumIdxInt (fun m v => intDivFloor (g (m + 1) * v * SCALE_INT) (denFn (m + 1))) 12 0 aShiftVec : Int) : ℝ) / S_REAL -
      ∑ k ∈ Finset.Icc 1 4095, target k| ≤ 4095 / S_REAL := by
  rw [DyadicVec.sumIdxInt_eq _ 12 0 aShiftVec, Int.cast_sum, Finset.sum_div]
  simp only [zero_add]
  have hcut : ∑ m ∈ Finset.range (2 ^ 12),
      ((intDivFloor (g (m + 1) * DyadicVec.get 12 aShiftVec m * SCALE_INT) (denFn (m + 1)) : Int) : ℝ) / S_REAL =
      ∑ m ∈ Finset.range 4095,
      ((intDivFloor (g (m + 1) * DyadicVec.get 12 aShiftVec m * SCALE_INT) (denFn (m + 1)) : Int) : ℝ) / S_REAL := by
    symm
    refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
      (fun m hm hnot => ?_)
    have hlt4096 : m < 4096 := by have := Finset.mem_range.mp hm; norm_num at this; exact this
    have hm1 : 4095 ≤ m := by by_contra h; exact hnot (Finset.mem_range.mpr (by omega))
    rw [aShiftVec_tail_zero m hm1 hlt4096]
    simp [intDivFloor]
  rw [hcut]
  have hbij : ∑ m ∈ Finset.range 4095,
      ((intDivFloor (g (m + 1) * DyadicVec.get 12 aShiftVec m * SCALE_INT) (denFn (m + 1)) : Int) : ℝ) / S_REAL =
      ∑ k ∈ Finset.Icc 1 4095,
      ((intDivFloor (g k * DyadicVec.get 12 aShiftVec (k - 1) * SCALE_INT) (denFn k) : Int) : ℝ) / S_REAL := by
    refine Finset.sum_bij (fun m _ => m + 1) (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega))
      (fun _ _ _ _ h => by omega)
      (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun m _ => by simp only [Nat.add_sub_cancel])
  rw [hbij, ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.Icc 1 4095, (((intDivFloor (g k * DyadicVec.get 12 aShiftVec (k - 1) * SCALE_INT) (denFn k) : Int) : ℝ) / S_REAL - target k)|
      ≤ ∑ k ∈ Finset.Icc 1 4095, |((intDivFloor (g k * DyadicVec.get 12 aShiftVec (k - 1) * SCALE_INT) (denFn k) : Int) : ℝ) / S_REAL - target k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 4095, (1 / S_REAL) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkm := Finset.mem_Icc.mp hk
          rw [← hmatch k hkm.1 hkm.2]
          exact intDivFloor_approx_real _ (hden k hkm.1 hkm.2)
    _ = 4095 / S_REAL := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num; ring

theorem f2At0Sum_sound : |(f2At0Sum : ℝ) / S_REAL - f2Osc certA 4095 0| ≤ 4095 / S_REAL := by
  have hS := S_REAL_pos
  rw [f2At0Sum_eq]
  have hf2 : f2Osc certA 4095 0 = ∑ k ∈ Finset.Icc 1 4095, (-2 * certA k / (k : ℝ) ^ 2) := by
    unfold f2Osc; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by simp; ring
  rw [hf2]
  exact shiftVec_sum_approx (fun _ => -2) (fun k => certDenom * k * k) (fun k => -2 * certA k / (k : ℝ) ^ 2)
    (fun k hk1 _ => by unfold certDenom; positivity)
    (fun k hk1 hk2 => by
      rw [certA_eq_shift hk1 hk2]; push_cast; rw [SCALE_INT_cast]
      field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num, show (k : ℝ) ≠ 0 by positivity])

theorem f2AtPiSum_sound : |(f2AtPiSum : ℝ) / S_REAL - f2Osc certA 4095 π| ≤ 4095 / S_REAL := by
  have hS := S_REAL_pos
  rw [f2AtPiSum_eq]
  have hf2 : f2Osc certA 4095 π = ∑ k ∈ Finset.Icc 1 4095, ((if k % 2 == 1 then (2 : ℝ) else -2) * certA k / (k : ℝ) ^ 2) := by
    unfold f2Osc; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.cos_nat_mul_pi]
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm
    · have hbf : (k % 2 == 1) = false := by rw [hm]; rfl
      obtain ⟨q, hq⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hpow : (-1 : ℝ) ^ k = 1 := by rw [hq, pow_mul]; norm_num
      rw [hpow]; ring
    · have hbt : (k % 2 == 1) = true := by rw [hm]; rfl
      obtain ⟨q, hq⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
      rw [hbt]; simp only [↓reduceIte]
      have hpow : (-1 : ℝ) ^ k = -1 := by rw [hq, pow_succ, pow_mul]; norm_num
      rw [hpow]; ring
  rw [hf2]
  exact shiftVec_sum_approx (fun k => if k % 2 == 1 then 2 else -2) (fun k => certDenom * k * k)
    (fun k => (if k % 2 == 1 then (2 : ℝ) else -2) * certA k / (k : ℝ) ^ 2)
    (fun k hk1 _ => by unfold certDenom; positivity)
    (fun k hk1 hk2 => by
      rw [certA_eq_shift hk1 hk2]
      by_cases hodd : (k % 2 == 1) = true
      · simp only [hodd, ↓reduceIte]; push_cast; rw [SCALE_INT_cast]
        field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num, show (k : ℝ) ≠ 0 by positivity]
      · simp only [hodd, Bool.false_eq_true, ↓reduceIte]; push_cast; rw [SCALE_INT_cast]
        field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num, show (k : ℝ) ≠ 0 by positivity])

theorem f2AtP3Sum_sound : |(f2AtP3Sum : ℝ) / S_REAL - f2Osc certA 4095 (π / 3)| ≤ 4095 / S_REAL := by
  have hS := S_REAL_pos
  rw [f2AtP3Sum_eq]
  have hf2 : f2Osc certA 4095 (π / 3) = ∑ k ∈ Finset.Icc 1 4095, ((-(cos6Coeff k : ℝ)) * certA k / (k : ℝ) ^ 2) := by
    unfold f2Osc; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcos := cos_nat_mul_pi_div_three k
    calc -2 * (certA k / (k : ℝ) ^ 2 * Real.cos ((k : ℝ) * (π / 3)))
        = -(2 * Real.cos ((k : ℝ) * (π / 3))) * certA k / (k : ℝ) ^ 2 := by ring
      _ = -(cos6Coeff k : ℝ) * certA k / (k : ℝ) ^ 2 := by rw [hcos]
  rw [hf2]
  exact shiftVec_sum_approx (fun k => -cos6Coeff k) (fun k => certDenom * k * k)
    (fun k => (-(cos6Coeff k : ℝ)) * certA k / (k : ℝ) ^ 2)
    (fun k hk1 _ => by unfold certDenom; positivity)
    (fun k hk1 hk2 => by
      rw [certA_eq_shift hk1 hk2]; push_cast; rw [SCALE_INT_cast]
      field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num, show (k : ℝ) ≠ 0 by positivity])

theorem f1AtP3Raw_sound :
    |(f1AtP3Raw : ℝ) / S_REAL * Real.sqrt 3 - f1Osc certA 4095 (π / 3)| ≤ 4095 * Real.sqrt 3 / S_REAL := by
  have hS := S_REAL_pos
  have hraw : |(f1AtP3Raw : ℝ) / S_REAL - ∑ k ∈ Finset.Icc 1 4095, ((sin6Coeff k : ℝ) * certA k / (k : ℝ))| ≤ 4095 / S_REAL := by
    rw [f1AtP3Raw_eq]
    exact shiftVec_sum_approx sin6Coeff (fun k => certDenom * k) (fun k => (sin6Coeff k : ℝ) * certA k / (k : ℝ))
      (fun k hk1 _ => by unfold certDenom; positivity)
      (fun k hk1 hk2 => by
        rw [certA_eq_shift hk1 hk2]; push_cast; rw [SCALE_INT_cast]
        field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num, show (k : ℝ) ≠ 0 by positivity])
  have hf1 : f1Osc certA 4095 (π / 3) =
      (∑ k ∈ Finset.Icc 1 4095, ((sin6Coeff k : ℝ) * certA k / (k : ℝ))) * Real.sqrt 3 := by
    unfold f1Osc; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsin := sin_nat_mul_pi_div_three k
    calc 2 * (certA k / (k : ℝ) * Real.sin ((k : ℝ) * (π / 3)))
        = (2 * Real.sin ((k : ℝ) * (π / 3))) * certA k / (k : ℝ) := by ring
      _ = (sin6Coeff k : ℝ) * certA k / (k : ℝ) * Real.sqrt 3 := by rw [hsin]; ring
  rw [hf1, ← sub_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
  have hmul := mul_le_mul_of_nonneg_right hraw (Real.sqrt_nonneg 3)
  linarith [show 4095 / S_REAL * Real.sqrt 3 = 4095 * Real.sqrt 3 / S_REAL by ring]

end ZhangZagierC82a
