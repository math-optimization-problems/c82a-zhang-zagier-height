module

public import Mathlib.Algebra.BigOperators.Field
public import ZhangZagierLB.FftLookupSound
public import ZhangZagierLB.CircleFourthDerivA
import ZhangZagierLB.EstrinCoreSoundA

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


theorem DyadicVec.sumIdxNat_eq {α : Type} (f : Nat → α → Nat) :
    ∀ (d base : Nat) (v : DyadicVec α d),
      DyadicVec.sumIdxNat f d base v = ∑ m ∈ Finset.range (2 ^ d), f (base + m) (DyadicVec.get d v m) := by
  intro d
  induction d with
  | zero =>
    intro base v
    simp [DyadicVec.sumIdxNat, DyadicVec.get]
  | succ d ih =>
    intro base v
    rcases v with ⟨l, r⟩
    simp only [DyadicVec.sumIdxNat]
    rw [ih base l, ih (base + (1 <<< d)) r]
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [DyadicVec.get_pair_left d l r (Finset.mem_range.mp hm)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      rw [hsh, add_comm (2 ^ d) m, DyadicVec.get_pair_right d l r (Finset.mem_range.mp hm)]
      congr 1; omega

theorem DyadicVec.sumIdxInt_eq {α : Type} (f : Nat → α → Int) :
    ∀ (d base : Nat) (v : DyadicVec α d),
      DyadicVec.sumIdxInt f d base v = ∑ m ∈ Finset.range (2 ^ d), f (base + m) (DyadicVec.get d v m) := by
  intro d
  induction d with
  | zero =>
    intro base v
    simp [DyadicVec.sumIdxInt, DyadicVec.get]
  | succ d ih =>
    intro base v
    rcases v with ⟨l, r⟩
    simp only [DyadicVec.sumIdxInt, evalStrictInt_eq]
    rw [ih base l, ih (base + (1 <<< d)) r]
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [DyadicVec.get_pair_left d l r (Finset.mem_range.mp hm)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      rw [hsh, add_comm (2 ^ d) m, DyadicVec.get_pair_right d l r (Finset.mem_range.mp hm)]
      congr 1; omega

theorem DyadicVec.mapIdx_get {α β : Type} (f : Nat → α → β) :
    ∀ (d base : Nat) (v : DyadicVec α d) (m : Nat), m < 2 ^ d →
      DyadicVec.get d (DyadicVec.mapIdx f d base v) m = f (base + m) (DyadicVec.get d v m) := by
  intro d
  induction d with
  | zero =>
    intro base v m hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; simp [DyadicVec.mapIdx, DyadicVec.get]
  | succ d ih =>
    intro base v m hm
    rcases v with ⟨l, r⟩
    simp only [DyadicVec.mapIdx]
    by_cases hm1 : m < 2 ^ d
    · rw [DyadicVec.get_pair_left d _ _ hm1, DyadicVec.get_pair_left d _ _ hm1]
      exact ih base l m hm1
    · have hm2 : m - 2 ^ d < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      have hmeq : m = (m - 2 ^ d) + 2 ^ d := by omega
      conv_lhs => rw [hmeq]
      conv_rhs => rw [hmeq]
      rw [DyadicVec.get_pair_right d _ _ hm2, DyadicVec.get_pair_right d _ _ hm2]
      have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      rw [ih (base + (1 <<< d)) r (m - 2 ^ d) hm2, hsh]
      congr 1; omega

theorem aShiftVec_tail_zero_check :
    decide (DyadicVec.sumIdxNat (fun m v => if m ≥ 4095 then v.natAbs else 0) 12 0 aShiftVec = 0) = true := by
  decide +kernel

theorem aShiftVec_tail_zero (m : Nat) (hm1 : 4095 ≤ m) (hm2 : m < 4096) :
    DyadicVec.get 12 aShiftVec m = 0 := by
  have hsum := of_decide_eq_true aShiftVec_tail_zero_check
  rw [DyadicVec.sumIdxNat_eq _ 12 0 aShiftVec] at hsum
  have hmem : m ∈ Finset.range (2 ^ 12) := Finset.mem_range.mpr (by omega)
  have h0 := Finset.sum_eq_zero_iff.mp hsum m hmem
  simp only [zero_add, hm1, ↓reduceIte] at h0
  exact Int.natAbs_eq_zero.mp h0

private theorem ceilDivNat_mul_ge (a : Nat) {b : Nat} (hb : 0 < b) :
    a ≤ ceilDivNat a b * b := by
  unfold ceilDivNat
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hcomm : (a + b - 1) / b * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
  omega

theorem l1_p1_ok :
    decide (DyadicVec.sumIdxNat (fun m v => ceilDivNat (v.natAbs * 1000000) (certDenom * (m + 1))) 12 0 aShiftVec ≤ 70000) = true := by
  decide +kernel

theorem l1_d1_ok :
    decide (100 * DyadicVec.sumIdxNat (fun _ v => v.natAbs) 12 0 aShiftVec ≤ 105 * certDenom) = true := by
  decide +kernel

theorem l1_f3_ok :
    decide (DyadicVec.sumIdxNat (fun m v => let k := m + 1; ceilDivNat (v.natAbs * F34_SCALE * 100) (certDenom * k * k * k)) 12 0 aShiftVec ≤ 2000000) = true := by
  decide +kernel

theorem l1_f4_ok :
    decide (DyadicVec.sumIdxNat (fun m v => let k := m + 1; ceilDivNat (v.natAbs * F34_SCALE * 100) (certDenom * k * k * k * k)) 12 0 aShiftVec ≤ 1900000) = true := by
  decide +kernel

theorem intDivFloor_approx_real (a : Int) {b : Nat} (hb : 0 < b) :
    |(intDivFloor a b : ℝ) / S_REAL - (a : ℝ) / ((b : ℝ) * S_REAL)| ≤ 1 / S_REAL := by
  have hS := S_REAL_pos
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsp := intDivFloor_bounds a hb
  have h1 : (intDivFloor a b : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hsp.1
  have h2 : (a : ℝ) < ((intDivFloor a b : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hsp.2
  have hlo : (a : ℝ) / (b : ℝ) - 1 < (intDivFloor a b : ℝ) := by
    have := (div_lt_iff₀ hbR).mpr h2; linarith
  have hhi : (intDivFloor a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := (le_div_iff₀ hbR).mpr h1
  have hrew : (a : ℝ) / ((b : ℝ) * S_REAL) = ((a : ℝ) / (b : ℝ)) / S_REAL := by field_simp [hbR.ne', hS.ne']
  rw [hrew, abs_le]
  constructor
  · have h := (div_lt_div_iff_of_pos_right hS).mpr hlo
    rw [sub_div] at h; linarith
  · have h := (div_le_div_iff_of_pos_right hS).mpr hhi
    linarith [show 0 < 1 / S_REAL by positivity]

theorem certA_eq_shift {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 4095) :
    certA k = ((DyadicVec.get 12 aShiftVec (k - 1) : Int) : ℝ) / (certDenom : ℝ) := by
  unfold certA certANum certK
  have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
  simp [hk0, hk2]

theorem l1_p1_bound : ∑ k ∈ Finset.Icc 1 4095, |certA k / (k : ℝ)| ≤ 7 / 100 := by
  have hchk := of_decide_eq_true l1_p1_ok
  rw [DyadicVec.sumIdxNat_eq _ 12 0 aShiftVec] at hchk
  simp only [zero_add] at hchk
  have hchkR : (∑ m ∈ Finset.range (2 ^ 12), ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * 1000000) (certDenom * (m + 1)) : Nat) : ℝ)) ≤ 70000 := by
    have h := Nat.cast_le (α := ℝ).mpr hchk
    simpa only [Nat.cast_sum, Nat.cast_ofNat] using h
  have hsub : ∑ k ∈ Finset.Icc 1 4095, |certA k / (k : ℝ)| * 1000000 ≤
      ∑ m ∈ Finset.range (2 ^ 12), ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * 1000000) (certDenom * (m + 1)) : Nat) : ℝ) := by
    have hbij : ∑ k ∈ Finset.Icc 1 4095, |certA k / (k : ℝ)| * 1000000 =
        ∑ m ∈ Finset.range 4095, |certA (m + 1) / ((m + 1 : Nat) : ℝ)| * 1000000 := by
      refine Finset.sum_bij (fun k _ => k - 1) (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k1 hk1 k2 hk2 h => by have := Finset.mem_Icc.mp hk1; have := Finset.mem_Icc.mp hk2; omega)
        (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
        (fun k hk => by have := Finset.mem_Icc.mp hk; rw [show k - 1 + 1 = k by omega])
    rw [hbij]
    refine le_trans (Finset.sum_le_sum fun m hm => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun _ _ _ => Nat.cast_nonneg _))
    have hm' := Finset.mem_range.mp hm
    rw [certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega]
    have hden_pos : 0 < certDenom * (m + 1) := by unfold certDenom; positivity
    have hdenR : (0 : ℝ) < (certDenom : ℝ) * ((m + 1 : Nat) : ℝ) := by unfold certDenom; positivity
    have hceil := ceilDivNat_mul_ge ((DyadicVec.get 12 aShiftVec m).natAbs * 1000000) hden_pos
    have hceilR : (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * 1000000) ≤
        ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * 1000000) (certDenom * (m + 1)) : Nat) : ℝ) *
        ((certDenom : ℝ) * ((m + 1 : Nat) : ℝ)) := by
      have h := Nat.cast_le (α := ℝ).mpr hceil
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
    have habs : |((DyadicVec.get 12 aShiftVec m : Int) : ℝ) / (certDenom : ℝ) / ((m + 1 : Nat) : ℝ)| * 1000000 =
        (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * 1000000) / ((certDenom : ℝ) * ((m + 1 : Nat) : ℝ)) := by
      rw [abs_div, abs_div, abs_of_pos (show (0 : ℝ) < certDenom by unfold certDenom; norm_num),
          abs_of_pos (show (0 : ℝ) < ((m + 1 : Nat) : ℝ) by positivity), Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [habs, div_le_iff₀ hdenR]
    exact hceilR
  rw [← Finset.sum_mul] at hsub
  have htot := le_trans hsub hchkR
  linarith

theorem l1_d1_bound : ∑ k ∈ Finset.Icc 1 4095, |certA k| ≤ 105 / 100 := by
  have hchk := of_decide_eq_true l1_d1_ok
  rw [DyadicVec.sumIdxNat_eq _ 12 0 aShiftVec] at hchk
  have hchkR : 100 * (∑ m ∈ Finset.range (2 ^ 12), ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ)) ≤ 105 * (certDenom : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hchk
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using h
  have hden_pos : (0 : ℝ) < (certDenom : ℝ) := by unfold certDenom; norm_num
  have hbij : ∑ k ∈ Finset.Icc 1 4095, |certA k| =
      (∑ m ∈ Finset.range 4095, ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ)) / (certDenom : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun k _ => k - 1) (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k1 hk1 k2 hk2 h => by have := Finset.mem_Icc.mp hk1; have := Finset.mem_Icc.mp hk2; omega)
      (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
      (fun k hk => by
        have hkm := Finset.mem_Icc.mp hk
        rw [certA_eq_shift hkm.1 hkm.2, abs_div, abs_of_pos hden_pos, Nat.cast_natAbs, Int.cast_abs])
  rw [hbij, div_le_iff₀ hden_pos]
  have hsub : ∑ m ∈ Finset.range 4095, ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) ≤
      ∑ m ∈ Finset.range (2 ^ 12), ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
      (fun _ _ _ => Nat.cast_nonneg _)
  linarith

theorem l1_f3_bound :
    ∑ k ∈ Finset.Icc 1 4095, |certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 3| ≤ 20000 := by
  have hchk := of_decide_eq_true l1_f3_ok
  rw [DyadicVec.sumIdxNat_eq _ 12 0 aShiftVec] at hchk
  simp only [zero_add] at hchk
  have hchkR : (∑ m ∈ Finset.range (2 ^ 12),
      ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * F34_SCALE * 100) (certDenom * (m + 1) * (m + 1) * (m + 1)) : Nat) : ℝ)) ≤ 2000000 := by
    have h := Nat.cast_le (α := ℝ).mpr hchk
    simpa only [Nat.cast_sum, Nat.cast_ofNat] using h
  have hsub : ∑ k ∈ Finset.Icc 1 4095, |certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 3| * 100 ≤
      ∑ m ∈ Finset.range (2 ^ 12),
        ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * F34_SCALE * 100) (certDenom * (m + 1) * (m + 1) * (m + 1)) : Nat) : ℝ) := by
    have hbij : ∑ k ∈ Finset.Icc 1 4095, |certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 3| * 100 =
        ∑ m ∈ Finset.range 4095, |certA (m + 1) * (F34_SCALE : ℝ) / ((m + 1 : Nat) : ℝ) ^ 3| * 100 := by
      refine Finset.sum_bij (fun k _ => k - 1) (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k1 hk1 k2 hk2 h => by have := Finset.mem_Icc.mp hk1; have := Finset.mem_Icc.mp hk2; omega)
        (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
        (fun k hk => by have := Finset.mem_Icc.mp hk; rw [show k - 1 + 1 = k by omega])
    rw [hbij]
    refine le_trans (Finset.sum_le_sum fun m hm => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun _ _ _ => Nat.cast_nonneg _))
    have hm' := Finset.mem_range.mp hm
    rw [certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega]
    have hden_pos : 0 < certDenom * (m + 1) * (m + 1) * (m + 1) := by unfold certDenom; positivity
    have hdenR : (0 : ℝ) < (certDenom : ℝ) * ((m + 1 : Nat) : ℝ) ^ 3 := by unfold certDenom; positivity
    have hceil := ceilDivNat_mul_ge ((DyadicVec.get 12 aShiftVec m).natAbs * F34_SCALE * 100) hden_pos
    have hceilR : (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * (F34_SCALE : ℝ) * 100) ≤
        ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * F34_SCALE * 100) (certDenom * (m + 1) * (m + 1) * (m + 1)) : Nat) : ℝ) *
        ((certDenom : ℝ) * ((m + 1 : Nat) : ℝ) ^ 3) := by
      have h := Nat.cast_le (α := ℝ).mpr hceil
      have hcast : ((certDenom * (m + 1) * (m + 1) * (m + 1) : Nat) : ℝ) = (certDenom : ℝ) * ((m + 1 : Nat) : ℝ) ^ 3 := by
        push_cast; ring
      simpa only [Nat.cast_mul, Nat.cast_ofNat, hcast] using h
    have habs : |((DyadicVec.get 12 aShiftVec m : Int) : ℝ) / (certDenom : ℝ) * (F34_SCALE : ℝ) / ((m + 1 : Nat) : ℝ) ^ 3| * 100 =
        (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * (F34_SCALE : ℝ) * 100) / ((certDenom : ℝ) * ((m + 1 : Nat) : ℝ) ^ 3) := by
      rw [abs_div, abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < certDenom by unfold certDenom; norm_num),
          abs_of_pos (show (0 : ℝ) < (F34_SCALE : ℝ) by unfold F34_SCALE; norm_num),
          abs_of_pos (show (0 : ℝ) < ((m + 1 : Nat) : ℝ) ^ 3 by positivity), Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [habs, div_le_iff₀ hdenR]; exact hceilR
  rw [← Finset.sum_mul] at hsub
  have htot := le_trans hsub hchkR
  linarith

theorem l1_f4_bound :
    ∑ k ∈ Finset.Icc 1 4095, |certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4| ≤ 19000 := by
  have hchk := of_decide_eq_true l1_f4_ok
  rw [DyadicVec.sumIdxNat_eq _ 12 0 aShiftVec] at hchk
  simp only [zero_add] at hchk
  have hchkR : (∑ m ∈ Finset.range (2 ^ 12),
      ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * F34_SCALE * 100) (certDenom * (m + 1) * (m + 1) * (m + 1) * (m + 1)) : Nat) : ℝ)) ≤ 1900000 := by
    have h := Nat.cast_le (α := ℝ).mpr hchk
    simpa only [Nat.cast_sum, Nat.cast_ofNat] using h
  have hsub : ∑ k ∈ Finset.Icc 1 4095, |certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4| * 100 ≤
      ∑ m ∈ Finset.range (2 ^ 12),
        ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * F34_SCALE * 100) (certDenom * (m + 1) * (m + 1) * (m + 1) * (m + 1)) : Nat) : ℝ) := by
    have hbij : ∑ k ∈ Finset.Icc 1 4095, |certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4| * 100 =
        ∑ m ∈ Finset.range 4095, |certA (m + 1) * (F34_SCALE : ℝ) / ((m + 1 : Nat) : ℝ) ^ 4| * 100 := by
      refine Finset.sum_bij (fun k _ => k - 1) (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k1 hk1 k2 hk2 h => by have := Finset.mem_Icc.mp hk1; have := Finset.mem_Icc.mp hk2; omega)
        (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
        (fun k hk => by have := Finset.mem_Icc.mp hk; rw [show k - 1 + 1 = k by omega])
    rw [hbij]
    refine le_trans (Finset.sum_le_sum fun m hm => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun _ _ _ => Nat.cast_nonneg _))
    have hm' := Finset.mem_range.mp hm
    rw [certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega]
    have hden_pos : 0 < certDenom * (m + 1) * (m + 1) * (m + 1) * (m + 1) := by unfold certDenom; positivity
    have hdenR : (0 : ℝ) < (certDenom : ℝ) * ((m + 1 : Nat) : ℝ) ^ 4 := by unfold certDenom; positivity
    have hceil := ceilDivNat_mul_ge ((DyadicVec.get 12 aShiftVec m).natAbs * F34_SCALE * 100) hden_pos
    have hceilR : (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * (F34_SCALE : ℝ) * 100) ≤
        ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * F34_SCALE * 100) (certDenom * (m + 1) * (m + 1) * (m + 1) * (m + 1)) : Nat) : ℝ) *
        ((certDenom : ℝ) * ((m + 1 : Nat) : ℝ) ^ 4) := by
      have h := Nat.cast_le (α := ℝ).mpr hceil
      have hcast : ((certDenom * (m + 1) * (m + 1) * (m + 1) * (m + 1) : Nat) : ℝ) = (certDenom : ℝ) * ((m + 1 : Nat) : ℝ) ^ 4 := by
        push_cast; ring
      simpa only [Nat.cast_mul, Nat.cast_ofNat, hcast] using h
    have habs : |((DyadicVec.get 12 aShiftVec m : Int) : ℝ) / (certDenom : ℝ) * (F34_SCALE : ℝ) / ((m + 1 : Nat) : ℝ) ^ 4| * 100 =
        (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * (F34_SCALE : ℝ) * 100) / ((certDenom : ℝ) * ((m + 1 : Nat) : ℝ) ^ 4) := by
      rw [abs_div, abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < certDenom by unfold certDenom; norm_num),
          abs_of_pos (show (0 : ℝ) < (F34_SCALE : ℝ) by unfold F34_SCALE; norm_num),
          abs_of_pos (show (0 : ℝ) < ((m + 1 : Nat) : ℝ) ^ 4 by positivity), Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [habs, div_le_iff₀ hdenR]; exact hceilR
  rw [← Finset.sum_mul] at hsub
  have htot := le_trans hsub hchkR
  linarith

theorem p1Node_sound (j : Nat) (hj : j ≤ 24576) :
    |(p1Node j : ℝ) / S_REAL - p1Cos certA 4095 ((j : ℝ) * π / 24576)| ≤ 260000 / S_REAL := by
  have hS := S_REAL_pos
  have hc_approx : ∀ k, 1 ≤ k → k ≤ 4095 →
      |((DyadicVec.get 12 aVal52Vec (k - 1) : Int) : ℝ) / S_REAL - certA k / (k : ℝ)| ≤ 1 / S_REAL := by
    intro k hk1 hk2
    unfold aVal52Vec
    rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec (k - 1) (by omega), zero_add,
        show k - 1 + 1 = k by omega, certA_eq_shift hk1 hk2]
    have h := intDivFloor_approx_real (DyadicVec.get 12 aShiftVec (k - 1) * SCALE_INT) (b := certDenom * k) (by unfold certDenom; positivity)
    have hrew : ((DyadicVec.get 12 aShiftVec (k - 1) * SCALE_INT : Int) : ℝ) / (((certDenom * k : Nat) : ℝ) * S_REAL) =
        ((DyadicVec.get 12 aShiftVec (k - 1) : Int) : ℝ) / (certDenom : ℝ) / (k : ℝ) := by
      push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num,
        show (k : ℝ) ≠ 0 by positivity]
    rwa [hrew] at h
  have hc_zero : ∀ k, 4096 ≤ k → k ≤ 4096 → DyadicVec.get 12 aVal52Vec (k - 1) = 0 := by
    intro k hk1 hk2
    unfold aVal52Vec
    rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec (k - 1) (by omega), zero_add,
        aShiftVec_tail_zero (k - 1) (by omega) (by omega)]
    simp [intDivFloor]
  by_cases hj24576 : j = 24576
  · subst hj24576
    have hb : ((24576 : Nat) == N_PANELS) = true := rfl
    simp only [p1Node, hb, ↓reduceIte, p1AtPi52_eq]
    rw [DyadicVec.sumIdxInt_eq _ 12 0 aVal52Vec]
    simp only [zero_add]
    have hpi : ((24576 : Nat) : ℝ) * π / 24576 = π := by push_cast; ring
    rw [hpi]
    unfold p1Cos
    have hsum_eq : (((∑ m ∈ Finset.range (2 ^ 12), (if (m + 1) % 2 == 1 then -DyadicVec.get 12 aVal52Vec m else DyadicVec.get 12 aVal52Vec m) : Int) : ℝ) / S_REAL) =
        ∑ k ∈ Finset.Icc 1 4095, (-1 : ℝ) ^ k * (((DyadicVec.get 12 aVal52Vec (k - 1) : Int) : ℝ) / S_REAL) := by
      rw [Int.cast_sum, Finset.sum_div]
      have hcut : ∑ m ∈ Finset.range (2 ^ 12), ((if (m + 1) % 2 == 1 then -DyadicVec.get 12 aVal52Vec m else DyadicVec.get 12 aVal52Vec m : Int) : ℝ) / S_REAL =
          ∑ m ∈ Finset.range 4095, ((if (m + 1) % 2 == 1 then -DyadicVec.get 12 aVal52Vec m else DyadicVec.get 12 aVal52Vec m : Int) : ℝ) / S_REAL := by
        symm
        refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
          (fun m hm hnot => ?_)
        have hlt4096 : m < 4096 := by have := Finset.mem_range.mp hm; norm_num at this; exact this
        have hm1 : 4096 ≤ m + 1 := by by_contra h; exact hnot (Finset.mem_range.mpr (by omega))
        have hz := hc_zero (m + 1) hm1 (by omega)
        simp only [Nat.add_sub_cancel] at hz; rw [hz]; simp
      rw [hcut]
      refine Finset.sum_bij (fun m _ => m + 1) (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun m _ => ?_)
      simp only [Nat.add_sub_cancel]
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with hmod | hmod
      · have hbf : ((m + 1) % 2 == 1) = false := by rw [hmod]; rfl
        have hpow : (-1 : ℝ) ^ (m + 1) = 1 := by
          obtain ⟨q, hq⟩ : ∃ q, m + 1 = 2 * q := ⟨(m + 1) / 2, by omega⟩
          rw [hq, pow_mul]; norm_num
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hpow, one_mul]
      · have hbt : ((m + 1) % 2 == 1) = true := by rw [hmod]; rfl
        have hpow : (-1 : ℝ) ^ (m + 1) = -1 := by
          obtain ⟨q, hq⟩ : ∃ q, m + 1 = 2 * q + 1 := ⟨(m + 1) / 2, by omega⟩
          rw [hq, pow_succ, pow_mul]; norm_num
        simp only [hbt, ↓reduceIte, Int.cast_neg, neg_div, hpow, neg_one_mul]
    rw [hsum_eq, ← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.Icc 1 4095, ((-1 : ℝ) ^ k * (((DyadicVec.get 12 aVal52Vec (k - 1) : Int) : ℝ) / S_REAL) -
          certA k / (k : ℝ) * Real.cos ((k : ℝ) * π))|
        ≤ ∑ k ∈ Finset.Icc 1 4095, |(-1 : ℝ) ^ k * (((DyadicVec.get 12 aVal52Vec (k - 1) : Int) : ℝ) / S_REAL) -
            certA k / (k : ℝ) * Real.cos ((k : ℝ) * π)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 4095, (1 / S_REAL) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkm := Finset.mem_Icc.mp hk
          rw [Real.cos_nat_mul_pi, mul_comm (certA k / (k : ℝ)), ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hc_approx k hkm.1 hkm.2
      _ ≤ 260000 / S_REAL := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; rw [S_REAL_eq]; norm_num
  · have hb : (j == N_PANELS) = false := beq_false_of_ne hj24576
    simp only [p1Node, hb, Bool.false_eq_true, ↓reduceIte]
    set q := j / 6; set r := j % 6
    have hq : q < 4096 := by omega
    have hr : r < 6 := Nat.mod_lt j (by omega)
    have hjeq : 6 * q + r = j := Nat.div_add_mod j 6
    have hlookup : fftP1Lookup j = (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aVal52Vec)) q).1 := by
      unfold fftP1Lookup
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hr_cases with hr0 | hr1 | hr2 | hr3 | hr4 | hr5
      · rw [show j % 6 = 0 from hr0]; exact quarter_match_re 0 aVal52Vec _ _ _ _ fftP1_r0_q0_ok fftP1_r0_q1_ok fftP1_r0_q2_ok fftP1_r0_q3_ok q hq |> fun h => by rwa [hr0]
      · rw [show j % 6 = 1 from hr1]; exact quarter_match_re 1 aVal52Vec _ _ _ _ fftP1_r1_q0_ok fftP1_r1_q1_ok fftP1_r1_q2_ok fftP1_r1_q3_ok q hq |> fun h => by rwa [hr1]
      · rw [show j % 6 = 2 from hr2]; exact quarter_match_re 2 aVal52Vec _ _ _ _ fftP1_r2_q0_ok fftP1_r2_q1_ok fftP1_r2_q2_ok fftP1_r2_q3_ok q hq |> fun h => by rwa [hr2]
      · rw [show j % 6 = 3 from hr3]; exact quarter_match_re 3 aVal52Vec _ _ _ _ fftP1_r3_q0_ok fftP1_r3_q1_ok fftP1_r3_q2_ok fftP1_r3_q3_ok q hq |> fun h => by rwa [hr3]
      · rw [show j % 6 = 4 from hr4]; exact quarter_match_re 4 aVal52Vec _ _ _ _ fftP1_r4_q0_ok fftP1_r4_q1_ok fftP1_r4_q2_ok fftP1_r4_q3_ok q hq |> fun h => by rwa [hr4]
      · rw [show j % 6 = 5 from hr5]; exact quarter_match_re 5 aVal52Vec _ _ _ _ fftP1_r5_q0_ok fftP1_r5_q1_ok fftP1_r5_q2_ok fftP1_r5_q3_ok q hq |> fun h => by rwa [hr5]
    rw [hlookup]
    have hgen := generic_coset_fft_sound aVal52Vec (fun k => certA k / (k : ℝ)) (7 / 100) l1_p1_bound hc_approx (fun k hk1 hk2 => hc_zero k hk1 (by omega)) r hr q hq
    dsimp only at hgen
    rw [hjeq] at hgen
    have hre_eq : (toC (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aVal52Vec)) q) -
        ∑ k ∈ Finset.Icc 1 4095, ((certA k / (k : ℝ) : ℝ) : ℂ) * Complex.exp (((k : ℝ) * ((j : ℝ) * π / 24576) : ℝ) * Complex.I)).re =
        ((DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aVal52Vec)) q).1 : ℝ) / S_REAL -
        p1Cos certA 4095 ((j : ℝ) * π / 24576) := by
      rw [Complex.sub_re, toC_re, Complex.re_sum]
      congr 1; unfold p1Cos
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero]
    have hnum : (1 + 109 / S_REAL) ^ 13 * 13 * (8192 * (2 / S_REAL) + (109 / S_REAL) * (7 / 100 * (1 + 109 / S_REAL) + 4095 * (4 / S_REAL))) +
        7 / 100 * (109 / S_REAL) + 4095 * (4 / S_REAL) ≤ 260000 / S_REAL := by
      rw [S_REAL_eq]; norm_num
    rw [← hre_eq]
    exact le_trans (Complex.abs_re_le_norm _) (le_trans hgen hnum)

end ZhangZagierC82a
