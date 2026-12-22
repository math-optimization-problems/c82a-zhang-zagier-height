module

public import ZhangZagierLB.FftNodeSound
public import ZhangZagierLB.IbpSound

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


theorem d1Node_sound (j : Nat) (hj : j ≤ 24576) :
    |(d1Node j : ℝ) / S_REAL - (-∑ k ∈ Finset.Icc 1 4095, certA k * Real.sin ((k : ℝ) * ((j : ℝ) * π / 24576)))| ≤
      280000 / S_REAL := by
  have hS := S_REAL_pos
  have hc_approx : ∀ k, 1 ≤ k → k ≤ 4095 →
      |((DyadicVec.get 12 aDer52Vec (k - 1) : Int) : ℝ) / S_REAL - certA k| ≤ 1 / S_REAL := by
    intro k hk1 hk2
    unfold aDer52Vec
    rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec (k - 1) (by omega), certA_eq_shift hk1 hk2]
    have h := intDivFloor_approx_real (DyadicVec.get 12 aShiftVec (k - 1) * SCALE_INT) (b := certDenom) (by unfold certDenom; positivity)
    have hrew : ((DyadicVec.get 12 aShiftVec (k - 1) * SCALE_INT : Int) : ℝ) / (((certDenom : Nat) : ℝ) * S_REAL) =
        ((DyadicVec.get 12 aShiftVec (k - 1) : Int) : ℝ) / (certDenom : ℝ) := by
      push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num]
    rwa [hrew] at h
  have hc_zero : ∀ k, 4096 ≤ k → k < 4096 → DyadicVec.get 12 aDer52Vec (k - 1) = 0 := by
    intro k hk1 hk2
    unfold aDer52Vec
    rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec (k - 1) (by omega),
        aShiftVec_tail_zero (k - 1) (by omega) (by omega)]
    simp [intDivFloor]
  by_cases hj24576 : j = 24576
  · subst hj24576
    have hb : ((24576 : Nat) == N_PANELS) = true := rfl
    simp only [d1Node, hb, ↓reduceIte, Int.cast_zero, zero_div, zero_sub, abs_neg]
    have hpi : ((24576 : Nat) : ℝ) * π / 24576 = π := by push_cast; ring
    have hsum0 : ∑ k ∈ Finset.Icc 1 4095, certA k * Real.sin ((k : ℝ) * (((24576 : Nat) : ℝ) * π / 24576)) = 0 := by
      rw [hpi]; exact Finset.sum_eq_zero fun k _ => by rw [Real.sin_nat_mul_pi, mul_zero]
    rw [hsum0, abs_zero]; positivity
  · have hb : (j == N_PANELS) = false := beq_false_of_ne hj24576
    simp only [d1Node, hb, Bool.false_eq_true, ↓reduceIte]
    set q := j / 6; set r := j % 6
    have hq : q < 4096 := by omega
    have hr : r < 6 := Nat.mod_lt j (by omega)
    have hjeq : 6 * q + r = j := Nat.div_add_mod j 6
    have hlookup : fftD1Lookup j = (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aDer52Vec)) q).2 := by
      unfold fftD1Lookup
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hr_cases with hr0 | hr1 | hr2 | hr3 | hr4 | hr5
      · rw [show j % 6 = 0 from hr0]; exact quarter_match_im 0 aDer52Vec _ _ _ _ fftD1_r0_q0_ok fftD1_r0_q1_ok fftD1_r0_q2_ok fftD1_r0_q3_ok q hq |> fun h => by rwa [hr0]
      · rw [show j % 6 = 1 from hr1]; exact quarter_match_im 1 aDer52Vec _ _ _ _ fftD1_r1_q0_ok fftD1_r1_q1_ok fftD1_r1_q2_ok fftD1_r1_q3_ok q hq |> fun h => by rwa [hr1]
      · rw [show j % 6 = 2 from hr2]; exact quarter_match_im 2 aDer52Vec _ _ _ _ fftD1_r2_q0_ok fftD1_r2_q1_ok fftD1_r2_q2_ok fftD1_r2_q3_ok q hq |> fun h => by rwa [hr2]
      · rw [show j % 6 = 3 from hr3]; exact quarter_match_im 3 aDer52Vec _ _ _ _ fftD1_r3_q0_ok fftD1_r3_q1_ok fftD1_r3_q2_ok fftD1_r3_q3_ok q hq |> fun h => by rwa [hr3]
      · rw [show j % 6 = 4 from hr4]; exact quarter_match_im 4 aDer52Vec _ _ _ _ fftD1_r4_q0_ok fftD1_r4_q1_ok fftD1_r4_q2_ok fftD1_r4_q3_ok q hq |> fun h => by rwa [hr4]
      · rw [show j % 6 = 5 from hr5]; exact quarter_match_im 5 aDer52Vec _ _ _ _ fftD1_r5_q0_ok fftD1_r5_q1_ok fftD1_r5_q2_ok fftD1_r5_q3_ok q hq |> fun h => by rwa [hr5]
    rw [Int.cast_neg, neg_div, hlookup]
    have hgen := generic_coset_fft_sound aDer52Vec certA (105 / 100) l1_d1_bound hc_approx hc_zero r hr q hq
    dsimp only at hgen
    rw [hjeq] at hgen
    have him_eq : (toC (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aDer52Vec)) q) -
        ∑ k ∈ Finset.Icc 1 4095, (certA k : ℂ) * Complex.exp (((k : ℝ) * ((j : ℝ) * π / 24576) : ℝ) * Complex.I)).im =
        ((DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aDer52Vec)) q).2 : ℝ) / S_REAL -
        ∑ k ∈ Finset.Icc 1 4095, certA k * Real.sin ((k : ℝ) * ((j : ℝ) * π / 24576)) := by
      rw [Complex.sub_im, toC_im, Complex.im_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.exp_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.cos_ofReal_im, zero_add, Complex.mul_I_im, Complex.sin_ofReal_re]
    have hneg_eq : -(((DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aDer52Vec)) q).2 : ℝ) / S_REAL) -
        (-∑ k ∈ Finset.Icc 1 4095, certA k * Real.sin ((k : ℝ) * ((j : ℝ) * π / 24576))) =
        -(((DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aDer52Vec)) q).2 : ℝ) / S_REAL -
          ∑ k ∈ Finset.Icc 1 4095, certA k * Real.sin ((k : ℝ) * ((j : ℝ) * π / 24576))) := by ring
    have hnum : (1 + 109 / S_REAL) ^ 13 * 13 * (8192 * (2 / S_REAL) + (109 / S_REAL) * ((105 / 100) * (1 + 109 / S_REAL) + 4095 * (4 / S_REAL))) +
        (105 / 100) * (109 / S_REAL) + 4095 * (4 / S_REAL) ≤ 280000 / S_REAL := by
      rw [S_REAL_eq]; norm_num
    rw [hneg_eq, abs_neg, ← him_eq]
    exact le_trans (Complex.abs_im_le_norm _) (le_trans hgen hnum)

theorem f3Node_sound (j : Nat) (hj : j ≤ 24576) :
    |(f3Node j : ℝ) / S_REAL - (F34_SCALE : ℝ) * f3Osc certA 4095 ((j : ℝ) * π / 24576)| ≤
      (F3_ERR_SC : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have hc_approx : ∀ k, 1 ≤ k → k ≤ 4095 →
      |((DyadicVec.get 12 aF3ScaledVec (k - 1) : Int) : ℝ) / S_REAL - certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 3| ≤ 1 / S_REAL := by
    intro k hk1 hk2
    unfold aF3ScaledVec
    rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec (k - 1) (by omega), zero_add,
        show k - 1 + 1 = k by omega, certA_eq_shift hk1 hk2]
    have h := intDivFloor_approx_real (DyadicVec.get 12 aShiftVec (k - 1) * (Int.ofNat F34_SCALE) * SCALE_INT)
      (b := certDenom * k * k * k) (by unfold certDenom; positivity)
    have hrew : ((DyadicVec.get 12 aShiftVec (k - 1) * (Int.ofNat F34_SCALE) * SCALE_INT : Int) : ℝ) /
        (((certDenom * k * k * k : Nat) : ℝ) * S_REAL) =
        ((DyadicVec.get 12 aShiftVec (k - 1) : Int) : ℝ) / (certDenom : ℝ) * (F34_SCALE : ℝ) / (k : ℝ) ^ 3 := by
      simp only [Int.ofNat_eq_natCast]; push_cast; rw [SCALE_INT_cast]
      field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num,
        show (k : ℝ) ≠ 0 by positivity]
    rwa [hrew] at h
  have hc_zero : ∀ k, 4096 ≤ k → k < 4096 → DyadicVec.get 12 aF3ScaledVec (k - 1) = 0 := by
    intro k hk1 hk2
    unfold aF3ScaledVec
    rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec (k - 1) (by omega), zero_add,
        aShiftVec_tail_zero (k - 1) (by omega) (by omega)]
    simp [intDivFloor]
  by_cases hj24576 : j = 24576
  · subst hj24576
    have hb : ((24576 : Nat) == N_PANELS) = true := rfl
    simp only [f3Node, hb, ↓reduceIte, Int.cast_zero, zero_div, zero_sub, abs_neg]
    have hpi : ((24576 : Nat) : ℝ) * π / 24576 = π := by push_cast; ring
    have hsum0 : f3Osc certA 4095 (((24576 : Nat) : ℝ) * π / 24576) = 0 := by
      unfold f3Osc; rw [hpi]
      rw [Finset.sum_eq_zero fun k _ => by rw [Real.sin_nat_mul_pi, mul_zero], mul_zero]
    rw [hsum0, mul_zero, abs_zero]
    unfold F3_ERR_SC; positivity
  · have hb : (j == N_PANELS) = false := beq_false_of_ne hj24576
    simp only [f3Node, hb, Bool.false_eq_true, ↓reduceIte]
    set q := j / 6; set r := j % 6
    have hq : q < 4096 := by omega
    have hr : r < 6 := Nat.mod_lt j (by omega)
    have hjeq : 6 * q + r = j := Nat.div_add_mod j 6
    have hlookup : fftF3Lookup j = (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aF3ScaledVec)) q).2 := by
      unfold fftF3Lookup
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hr_cases with hr0 | hr1 | hr2 | hr3 | hr4 | hr5
      · rw [show j % 6 = 0 from hr0]; exact quarter_match_im 0 aF3ScaledVec _ _ _ _ fftF3_r0_q0_ok fftF3_r0_q1_ok fftF3_r0_q2_ok fftF3_r0_q3_ok q hq |> fun h => by rwa [hr0]
      · rw [show j % 6 = 1 from hr1]; exact quarter_match_im 1 aF3ScaledVec _ _ _ _ fftF3_r1_q0_ok fftF3_r1_q1_ok fftF3_r1_q2_ok fftF3_r1_q3_ok q hq |> fun h => by rwa [hr1]
      · rw [show j % 6 = 2 from hr2]; exact quarter_match_im 2 aF3ScaledVec _ _ _ _ fftF3_r2_q0_ok fftF3_r2_q1_ok fftF3_r2_q2_ok fftF3_r2_q3_ok q hq |> fun h => by rwa [hr2]
      · rw [show j % 6 = 3 from hr3]; exact quarter_match_im 3 aF3ScaledVec _ _ _ _ fftF3_r3_q0_ok fftF3_r3_q1_ok fftF3_r3_q2_ok fftF3_r3_q3_ok q hq |> fun h => by rwa [hr3]
      · rw [show j % 6 = 4 from hr4]; exact quarter_match_im 4 aF3ScaledVec _ _ _ _ fftF3_r4_q0_ok fftF3_r4_q1_ok fftF3_r4_q2_ok fftF3_r4_q3_ok q hq |> fun h => by rwa [hr4]
      · rw [show j % 6 = 5 from hr5]; exact quarter_match_im 5 aF3ScaledVec _ _ _ _ fftF3_r5_q0_ok fftF3_r5_q1_ok fftF3_r5_q2_ok fftF3_r5_q3_ok q hq |> fun h => by rwa [hr5]
    rw [hlookup]
    have hgen := generic_coset_fft_sound aF3ScaledVec (fun k => certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 3) 20000
      l1_f3_bound hc_approx hc_zero r hr q hq
    dsimp only at hgen
    rw [hjeq] at hgen
    have him_eq : (toC (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aF3ScaledVec)) q) -
        ∑ k ∈ Finset.Icc 1 4095, ((certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 3 : ℝ) : ℂ) *
          Complex.exp (((k : ℝ) * ((j : ℝ) * π / 24576) : ℝ) * Complex.I)).im =
        ((DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aF3ScaledVec)) q).2 : ℝ) / S_REAL -
        ∑ k ∈ Finset.Icc 1 4095, (certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 3) * Real.sin ((k : ℝ) * ((j : ℝ) * π / 24576)) := by
      rw [Complex.sub_im, toC_im, Complex.im_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.exp_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.cos_ofReal_im, zero_add, Complex.mul_I_im, Complex.sin_ofReal_re]
    have hf3_eq : (F34_SCALE : ℝ) * f3Osc certA 4095 ((j : ℝ) * π / 24576) =
        (-2 : ℝ) * ∑ k ∈ Finset.Icc 1 4095, (certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 3) * Real.sin ((k : ℝ) * ((j : ℝ) * π / 24576)) := by
      unfold f3Osc
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    have hdiff_eq : (((-2 : Int) * (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aF3ScaledVec)) q).2 : Int) : ℝ) / S_REAL -
        (F34_SCALE : ℝ) * f3Osc certA 4095 ((j : ℝ) * π / 24576) =
        (-2 : ℝ) * (((DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aF3ScaledVec)) q).2 : ℝ) / S_REAL -
          ∑ k ∈ Finset.Icc 1 4095, (certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 3) * Real.sin ((k : ℝ) * ((j : ℝ) * π / 24576))) := by
      rw [hf3_eq]; push_cast; ring
    have hnum : 2 * ((1 + 109 / S_REAL) ^ 13 * 13 * (8192 * (2 / S_REAL) + (109 / S_REAL) * (20000 * (1 + 109 / S_REAL) + 4095 * (4 / S_REAL))) +
        20000 * (109 / S_REAL) + 4095 * (4 / S_REAL)) ≤ (F3_ERR_SC : ℝ) / S_REAL := by
      rw [S_REAL_eq]; unfold F3_ERR_SC; norm_num
    rw [hdiff_eq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, ← him_eq]
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans (Complex.abs_im_le_norm _) hgen) (by norm_num)) hnum

theorem f4Node_sound (j : Nat) (hj : j ≤ 24576) :
    |(f4Node j : ℝ) / S_REAL - (F34_SCALE : ℝ) * f4Osc certA 4095 ((j : ℝ) * π / 24576)| ≤
      (F4_ERR_SC : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have hc_approx : ∀ k, 1 ≤ k → k ≤ 4095 →
      |((DyadicVec.get 12 aF4ScaledVec (k - 1) : Int) : ℝ) / S_REAL - certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4| ≤ 1 / S_REAL := by
    intro k hk1 hk2
    unfold aF4ScaledVec
    rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec (k - 1) (by omega), zero_add,
        show k - 1 + 1 = k by omega, certA_eq_shift hk1 hk2]
    have h := intDivFloor_approx_real (DyadicVec.get 12 aShiftVec (k - 1) * (Int.ofNat F34_SCALE) * SCALE_INT)
      (b := certDenom * k * k * k * k) (by unfold certDenom; positivity)
    have hrew : ((DyadicVec.get 12 aShiftVec (k - 1) * (Int.ofNat F34_SCALE) * SCALE_INT : Int) : ℝ) /
        (((certDenom * k * k * k * k : Nat) : ℝ) * S_REAL) =
        ((DyadicVec.get 12 aShiftVec (k - 1) : Int) : ℝ) / (certDenom : ℝ) * (F34_SCALE : ℝ) / (k : ℝ) ^ 4 := by
      simp only [Int.ofNat_eq_natCast]; push_cast; rw [SCALE_INT_cast]
      field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num,
        show (k : ℝ) ≠ 0 by positivity]
    rwa [hrew] at h
  have hc_zero : ∀ k, 4096 ≤ k → k ≤ 4096 → DyadicVec.get 12 aF4ScaledVec (k - 1) = 0 := by
    intro k hk1 hk2
    unfold aF4ScaledVec
    rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec (k - 1) (by omega), zero_add,
        aShiftVec_tail_zero (k - 1) (by omega) (by omega)]
    simp [intDivFloor]
  by_cases hj24576 : j = 24576
  · subst hj24576
    have hb : ((24576 : Nat) == N_PANELS) = true := rfl
    simp only [f4Node, hb, ↓reduceIte, f4AtPiScaled_eq]
    rw [DyadicVec.sumIdxInt_eq _ 12 0 aF4ScaledVec]
    simp only [zero_add]
    have hpi : ((24576 : Nat) : ℝ) * π / 24576 = π := by push_cast; ring
    rw [hpi]
    have hsum_eq : (((2 * ∑ m ∈ Finset.range (2 ^ 12), (if (m + 1) % 2 == 1 then -DyadicVec.get 12 aF4ScaledVec m else DyadicVec.get 12 aF4ScaledVec m) : Int) : ℝ) / S_REAL) =
        2 * ∑ k ∈ Finset.Icc 1 4095, (-1 : ℝ) ^ k * (((DyadicVec.get 12 aF4ScaledVec (k - 1) : Int) : ℝ) / S_REAL) := by
      rw [Int.cast_mul, Int.cast_ofNat, mul_div_assoc, Int.cast_sum, Finset.sum_div]
      refine congrArg ((2 : ℝ) * ·) ?_
      have hcut : ∑ m ∈ Finset.range (2 ^ 12), ((if (m + 1) % 2 == 1 then -DyadicVec.get 12 aF4ScaledVec m else DyadicVec.get 12 aF4ScaledVec m : Int) : ℝ) / S_REAL =
          ∑ m ∈ Finset.range 4095, ((if (m + 1) % 2 == 1 then -DyadicVec.get 12 aF4ScaledVec m else DyadicVec.get 12 aF4ScaledVec m : Int) : ℝ) / S_REAL := by
        symm
        refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
          (fun m hm hnot => ?_)
        have hlt4096 : m < 4096 := by have := Finset.mem_range.mp hm; norm_num at this; exact this
        have hm1 : 4096 ≤ m + 1 := by by_contra h; exact hnot (Finset.mem_range.mpr (by omega))
        have hz := hc_zero (m + 1) hm1 (by omega)
        simp only [Nat.add_sub_cancel] at hz
        rw [hz]; simp only [neg_zero, ite_self, Int.cast_zero, zero_div]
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
    have hf4_eq : (F34_SCALE : ℝ) * f4Osc certA 4095 π =
        2 * ∑ k ∈ Finset.Icc 1 4095, (-1 : ℝ) ^ k * (certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4) := by
      unfold f4Osc; rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Real.cos_nat_mul_pi]; ring
    rw [hsum_eq, hf4_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_sub_distrib]
    calc
      2 * |∑ k ∈ Finset.Icc 1 4095, ((-1 : ℝ) ^ k * (((DyadicVec.get 12 aF4ScaledVec (k - 1) : Int) : ℝ) / S_REAL) -
          (-1 : ℝ) ^ k * (certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4))|
        ≤ 2 * ∑ k ∈ Finset.Icc 1 4095, |(-1 : ℝ) ^ k * (((DyadicVec.get 12 aF4ScaledVec (k - 1) : Int) : ℝ) / S_REAL) -
            (-1 : ℝ) ^ k * (certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ∑ _k ∈ Finset.Icc 1 4095, (1 / S_REAL) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by norm_num)
            have hkm := Finset.mem_Icc.mp hk
            rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hc_approx k hkm.1 hkm.2
      _ ≤ (F4_ERR_SC : ℝ) / S_REAL := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, S_REAL_eq]; unfold F4_ERR_SC; norm_num
  · have hb : (j == N_PANELS) = false := beq_false_of_ne hj24576
    simp only [f4Node, hb, Bool.false_eq_true, ↓reduceIte]
    set q := j / 6; set r := j % 6
    have hq : q < 4096 := by omega
    have hr : r < 6 := Nat.mod_lt j (by omega)
    have hjeq : 6 * q + r = j := Nat.div_add_mod j 6
    have hlookup : fftF4Lookup j = (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aF4ScaledVec)) q).1 := by
      unfold fftF4Lookup
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hr_cases with hr0 | hr1 | hr2 | hr3 | hr4 | hr5
      · rw [show j % 6 = 0 from hr0]; exact quarter_match_re 0 aF4ScaledVec _ _ _ _ fftF4_r0_q0_ok fftF4_r0_q1_ok fftF4_r0_q2_ok fftF4_r0_q3_ok q hq |> fun h => by rwa [hr0]
      · rw [show j % 6 = 1 from hr1]; exact quarter_match_re 1 aF4ScaledVec _ _ _ _ fftF4_r1_q0_ok fftF4_r1_q1_ok fftF4_r1_q2_ok fftF4_r1_q3_ok q hq |> fun h => by rwa [hr1]
      · rw [show j % 6 = 2 from hr2]; exact quarter_match_re 2 aF4ScaledVec _ _ _ _ fftF4_r2_q0_ok fftF4_r2_q1_ok fftF4_r2_q2_ok fftF4_r2_q3_ok q hq |> fun h => by rwa [hr2]
      · rw [show j % 6 = 3 from hr3]; exact quarter_match_re 3 aF4ScaledVec _ _ _ _ fftF4_r3_q0_ok fftF4_r3_q1_ok fftF4_r3_q2_ok fftF4_r3_q3_ok q hq |> fun h => by rwa [hr3]
      · rw [show j % 6 = 4 from hr4]; exact quarter_match_re 4 aF4ScaledVec _ _ _ _ fftF4_r4_q0_ok fftF4_r4_q1_ok fftF4_r4_q2_ok fftF4_r4_q3_ok q hq |> fun h => by rwa [hr4]
      · rw [show j % 6 = 5 from hr5]; exact quarter_match_re 5 aF4ScaledVec _ _ _ _ fftF4_r5_q0_ok fftF4_r5_q1_ok fftF4_r5_q2_ok fftF4_r5_q3_ok q hq |> fun h => by rwa [hr5]
    rw [hlookup]
    have hgen := generic_coset_fft_sound aF4ScaledVec (fun k => certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4) 19000
      l1_f4_bound hc_approx (fun k hk1 hk2 => hc_zero k hk1 (by omega)) r hr q hq
    dsimp only at hgen
    rw [hjeq] at hgen
    have hre_eq : (toC (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aF4ScaledVec)) q) -
        ∑ k ∈ Finset.Icc 1 4095, ((certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4 : ℝ) : ℂ) *
          Complex.exp (((k : ℝ) * ((j : ℝ) * π / 24576) : ℝ) * Complex.I)).re =
        ((DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aF4ScaledVec)) q).1 : ℝ) / S_REAL -
        ∑ k ∈ Finset.Icc 1 4095, (certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4) * Real.cos ((k : ℝ) * ((j : ℝ) * π / 24576)) := by
      rw [Complex.sub_re, toC_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero]
    have hf4_eq : (F34_SCALE : ℝ) * f4Osc certA 4095 ((j : ℝ) * π / 24576) =
        2 * ∑ k ∈ Finset.Icc 1 4095, (certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4) * Real.cos ((k : ℝ) * ((j : ℝ) * π / 24576)) := by
      unfold f4Osc; rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    have hdiff_eq : (((2 : Int) * (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aF4ScaledVec)) q).1 : Int) : ℝ) / S_REAL -
        (F34_SCALE : ℝ) * f4Osc certA 4095 ((j : ℝ) * π / 24576) =
        2 * (((DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r aF4ScaledVec)) q).1 : ℝ) / S_REAL -
          ∑ k ∈ Finset.Icc 1 4095, (certA k * (F34_SCALE : ℝ) / (k : ℝ) ^ 4) * Real.cos ((k : ℝ) * ((j : ℝ) * π / 24576))) := by
      rw [hf4_eq]; push_cast; ring
    have hnum : 2 * ((1 + 109 / S_REAL) ^ 13 * 13 * (8192 * (2 / S_REAL) + (109 / S_REAL) * (19000 * (1 + 109 / S_REAL) + 4095 * (4 / S_REAL))) +
        19000 * (109 / S_REAL) + 4095 * (4 / S_REAL)) ≤ (F4_ERR_SC : ℝ) / S_REAL := by
      rw [S_REAL_eq]; unfold F4_ERR_SC; norm_num
    rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← hre_eq]
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans (Complex.abs_re_le_norm _) hgen) (by norm_num)) hnum

end ZhangZagierC82a
