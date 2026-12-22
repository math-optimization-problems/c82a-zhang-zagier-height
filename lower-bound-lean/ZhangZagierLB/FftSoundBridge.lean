module

public import Mathlib.Tactic.IntervalCases
public import ZhangZagierLB.FftSound
import ZhangZagierLB.GaussianEnergy

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


private theorem pi_le_32 : π ≤ 16 / 5 := by
  have h := pi_mem_52.2; unfold piHi52 at h; rw [S_REAL_eq] at h; linarith

private theorem getElem_eq_of_list_eq {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) {j : Nat}
    (hj₁ : j < l₁.length) (hj₂ : j < l₂.length) : l₁[j]'hj₁ = l₂[j]'hj₂ := by
  subst h; rfl

private theorem scMid_bound {num den : Nat} (hden : 0 < den)
    (hfrac : (num : ℝ) / (den : ℝ) ≤ 1 / 2)
    (hw : scWidthOk num den = true) :
    ‖toC (scMidPiFrac num den) - Complex.exp ((((num : ℝ) / (den : ℝ) * π : ℝ) : ℂ) * Complex.I)‖ ≤
      7 / S_REAL := by
  refine scMidPiFrac_sound hden ?_ hw
  have hpi := pi_le_32
  have hnn : 0 ≤ (num : ℝ) / (den : ℝ) := by positivity
  nlinarith [Real.pi_pos]

private theorem pow11_err_le :
    (0 : ℝ) * (1 + 7 / S_REAL) ^ 12 +
    (12 : ℝ) * (7 / S_REAL + 2 / S_REAL) * (1 + 7 / S_REAL) ^ 12 ≤ 109 / S_REAL := by
  rw [S_REAL_eq]; norm_num

private theorem toC_one : toC (SCALE_INT, 0) = 1 := by
  apply Complex.ext
  · simp [toC, SCALE_INT_cast, div_self S_REAL_pos.ne']
  · simp [toC]

private theorem toC_I : toC (0, SCALE_INT) = Complex.I := by
  apply Complex.ext
  · simp [toC]
  · simp [toC, SCALE_INT_cast, div_self S_REAL_pos.ne']

private theorem exp_nat_mul_I (c : ℝ) (n : Nat) :
    Complex.exp ((c : ℂ) * Complex.I) ^ n = Complex.exp ((((n : ℝ) * c : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem sectorP6_sound :
    ‖toC sectorP6 - Complex.exp (((π / 6 : ℝ) : ℂ) * Complex.I)‖ ≤ 7 / S_REAL := by
  rw [sectorP6_eq]
  simpa [one_div, inv_mul_eq_div] using scMid_bound (num := 1) (den := 6) (by omega) (by norm_num) (by rfl)

theorem sectorP3_sound :
    ‖toC sectorP3 - Complex.exp (((π / 3 : ℝ) : ℂ) * Complex.I)‖ ≤ 7 / S_REAL := by
  rw [sectorP3_eq]
  simpa [one_div, inv_mul_eq_div] using scMid_bound (num := 1) (den := 3) (by omega) (by norm_num) (by rfl)

theorem subRot_sound (d : Nat) (hd : d < 3) :
    ‖toC (subRot d) - Complex.exp (((π / (98304 * (2 ^ d : Nat) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
      7 / S_REAL := by
  interval_cases d
  · simp only [subRot, subRot0_eq, pow_zero]
    simpa [one_div, inv_mul_eq_div] using scMid_bound (num := 1) (den := 98304) (by omega) (by norm_num) (by rfl)
  · simp only [subRot, subRot1_eq, pow_one]
    rw [show (98304 * ((2 : Nat) : ℝ) : ℝ) = 196608 by norm_num]
    simpa [one_div, inv_mul_eq_div] using scMid_bound (num := 1) (den := 196608) (by omega) (by norm_num) (by rfl)
  · simp only [subRot, subRot2_eq]
    rw [show (98304 * ((2 ^ 2 : Nat) : ℝ) : ℝ) = 393216 by norm_num]
    simpa [one_div, inv_mul_eq_div] using scMid_bound (num := 1) (den := 393216) (by omega) (by norm_num) (by rfl)

theorem sectorRot_sound (q : Nat) (hq : q < 6) :
    ‖toC (sectorRot q) - Complex.exp ((((q : ℝ) * π / 6 : ℝ) : ℂ) * Complex.I)‖ ≤ 7 / S_REAL := by
  have hS := S_REAL_pos
  interval_cases q
  · simp [sectorRot, toC_one]; positivity
  · simpa [sectorRot] using sectorP6_sound
  · have h2 : (((2 : Nat) : ℝ) * π / 6 : ℝ) = π / 3 := by push_cast; ring
    rw [h2]; simpa [sectorRot] using sectorP3_sound
  · have h3 : Complex.exp ((((3 : Nat) : ℝ) * π / 6 : ℝ) * Complex.I) = Complex.I := by
      have : (((3 : Nat) : ℝ) * π / 6 : ℝ) = π / 2 := by push_cast; ring
      rw [this, Complex.exp_mul_I]; simp
    rw [h3]; simp [sectorRot, toC_I]; positivity
  · have h4 : toC (sectorRot 4) - Complex.exp ((((4 : Nat) : ℝ) * π / 6 : ℝ) * Complex.I) =
        -starRingEnd ℂ (toC sectorP3 - Complex.exp (((π / 3 : ℝ) : ℂ) * Complex.I)) := by
      apply Complex.ext
      · simp only [sectorRot, Complex.sub_re, Complex.neg_re, Complex.conj_re, toC_re,
          Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re,
          Complex.sin_ofReal_im, neg_zero, add_zero, Int.cast_neg, neg_div]
        have hcos : Real.cos (((4 : Nat) : ℝ) * π / 6) = -Real.cos (π / 3) := by
          rw [show ((4 : Nat) : ℝ) * π / 6 = π - π / 3 by push_cast; ring, Real.cos_pi_sub]
        rw [hcos]; ring
      · simp only [sectorRot, Complex.sub_im, Complex.neg_im, Complex.conj_im, toC_im,
          Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im,
          Complex.sin_ofReal_re, zero_add]
        have hsin : Real.sin (((4 : Nat) : ℝ) * π / 6) = Real.sin (π / 3) := by
          rw [show ((4 : Nat) : ℝ) * π / 6 = π - π / 3 by push_cast; ring, Real.sin_pi_sub]
        rw [hsin]; ring
    rw [h4, norm_neg, Complex.norm_conj]; exact sectorP3_sound
  · have h5 : toC (sectorRot 5) - Complex.exp ((((5 : Nat) : ℝ) * π / 6 : ℝ) * Complex.I) =
        -starRingEnd ℂ (toC sectorP6 - Complex.exp (((π / 6 : ℝ) : ℂ) * Complex.I)) := by
      apply Complex.ext
      · simp only [sectorRot, Complex.sub_re, Complex.neg_re, Complex.conj_re, toC_re,
          Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re,
          Complex.sin_ofReal_im, neg_zero, add_zero, Int.cast_neg, neg_div]
        have hcos : Real.cos (((5 : Nat) : ℝ) * π / 6) = -Real.cos (π / 6) := by
          rw [show ((5 : Nat) : ℝ) * π / 6 = π - π / 6 by push_cast; ring, Real.cos_pi_sub]
        rw [hcos]; ring
      · simp only [sectorRot, Complex.sub_im, Complex.neg_im, Complex.conj_im, toC_im,
          Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im,
          Complex.sin_ofReal_re, zero_add]
        have hsin : Real.sin (((5 : Nat) : ℝ) * π / 6) = Real.sin (π / 6) := by
          rw [show ((5 : Nat) : ℝ) * π / 6 = π - π / 6 by push_cast; ring, Real.sin_pi_sub]
        rw [hsin]; ring
    rw [h5, norm_neg, Complex.norm_conj]; exact sectorP6_sound

theorem halfStepSq13_elem_sound (j : Nat) (hj : j < halfStepSq13.length) :
    ‖toC (halfStepSq13[j]'hj) - Complex.exp (((π / 49152 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (12 - j))‖ ≤
      7 / S_REAL := by
  have hlen : halfStepSq13.length = 13 := rfl
  have hj13 : j < 13 := hlen ▸ hj
  have hre : ∀ (n : Nat),
      Complex.exp (((π / 49152 : ℝ) : ℂ) * Complex.I) ^ n =
      Complex.exp ((((n : ℝ) / 49152 * π : ℝ) : ℂ) * Complex.I) := fun n => by
    rw [exp_nat_mul_I]; congr 1; push_cast; ring
  rw [getElem_eq_of_list_eq halfStepSq13_eq hj (by simp; omega)]
  interval_cases j <;>
    (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hre];
     exact scMid_bound (by omega) (by norm_num) (by rfl))

private theorem pow13_err_le :
    (13 : ℝ) * (7 / S_REAL + 2 / S_REAL) * (1 + 7 / S_REAL) ^ 13 ≤ 118 / S_REAL := by
  rw [S_REAL_eq]; norm_num

theorem halfStepVec_sound :
    ∀ r < 8192,
      ‖toC (DyadicVec.get 13 halfStepVec r) - Complex.exp ((((r : ℝ) * π / 49152 : ℝ) : ℂ) * Complex.I)‖ ≤
        118 / S_REAL := by
  have hS := S_REAL_pos
  have h := powVecFromSquares_sound 13 halfStepSq13
    (Complex.exp (((π / 49152 : ℝ) : ℂ) * Complex.I)) 1 SCALE_INT 0 0 (7 / S_REAL)
    rfl le_rfl (by positivity) (Complex.norm_exp_ofReal_mul_I _) norm_one
    (by rw [toC_one, sub_self, norm_zero]) (fun j hj => halfStepSq13_elem_sound j hj)
  intro r hr
  have h2 := h r hr
  have hexp : (1 : ℂ) * Complex.exp (((π / 49152 : ℝ) : ℂ) * Complex.I) ^ r =
      Complex.exp ((((r : ℝ) * π / 49152 : ℝ) : ℂ) * Complex.I) := by
    rw [one_mul, exp_nat_mul_I]; congr 1; push_cast; ring
  rw [hexp] at h2
  exact le_trans h2 (by linarith [pow13_err_le])

theorem expHalfStep_sound (m : Nat) (hm : m ≤ 49152) :
    ‖toC (expHalfStep m) - Complex.exp ((((m : ℝ) * π / 49152 : ℝ) : ℂ) * Complex.I)‖ ≤
      1572 / S_REAL := by
  have hS := S_REAL_pos
  unfold expHalfStep
  by_cases hm49 : m = 49152
  · subst hm49
    have h12 : ((49152 : Nat) == 49152) = true := rfl
    simp only [h12, ↓reduceIte]
    have hneg : toC (-SCALE_INT, 0) = (-1 : ℂ) := by
      unfold toC; rw [show ((-SCALE_INT : Int) : ℝ) / S_REAL = -1 by
        rw [Int.cast_neg]; change -S_REAL / S_REAL = -1; field_simp [hS.ne']]; simp
    have hexp : Complex.exp ((((49152 : Nat) : ℝ) * π / 49152 : ℝ) * Complex.I) = -1 := by
      have : (((49152 : Nat) : ℝ) * π / 49152 : ℝ) = π := by push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    rw [hneg, hexp, sub_self, norm_zero]; positivity
  · have hne : (m == 49152) = false := beq_false_of_ne hm49
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    set q := m / 8192
    set r := m % 8192
    have hq6 : q < 6 := by omega
    have hr8192 : r < 8192 := Nat.mod_lt m (by omega)
    have hmr : m = q * 8192 + r := by omega
    have hhr := halfStepVec_sound r hr8192
    by_cases hq0 : q = 0
    · simp only [hq0, beq_self_eq_true, ↓reduceIte]
      have hmr' : m = r := by omega
      rw [hmr']; exact le_trans hhr (div_le_div_of_nonneg_right (by norm_num) hS.le)
    · have hqf : (q == 0) = false := beq_false_of_ne hq0
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      have hw := sectorRot_sound q hq6
      set wT : ℂ := Complex.exp ((((q : ℝ) * π / 6 : ℝ) : ℂ) * Complex.I)
      set hT : ℂ := Complex.exp ((((r : ℝ) * π / 49152 : ℝ) : ℂ) * Complex.I)
      have hprod : wT * hT = Complex.exp ((((m : ℝ) * π / 49152 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [wT, hT]; rw [← Complex.exp_add]; congr 1
        have hcast : (m : ℂ) = (q : ℂ) * 8192 + (r : ℂ) := by exact_mod_cast hmr
        push_cast; rw [hcast]; ring
      set W := toC (sectorRot q); set H := toC (DyadicVec.get 13 halfStepVec r)
      have h1 := norm_toC_fpComplexMul_sub (sectorRot q).1 (sectorRot q).2
        (DyadicVec.get 13 halfStepVec r).1 (DyadicVec.get 13 halfStepVec r).2
      have hW_bd : ‖W‖ ≤ 1 + 7 / S_REAL := by
        have := norm_sub_norm_le W wT; rw [Complex.norm_exp_ofReal_mul_I] at this; linarith
      have hhT_norm : ‖hT‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have htri : toC (fpComplexMul (sectorRot q).1 (sectorRot q).2
          (DyadicVec.get 13 halfStepVec r).1 (DyadicVec.get 13 halfStepVec r).2) - wT * hT =
          (toC (fpComplexMul (sectorRot q).1 (sectorRot q).2
            (DyadicVec.get 13 halfStepVec r).1 (DyadicVec.get 13 halfStepVec r).2) - W * H) +
          W * (H - hT) + (W - wT) * hT := by ring
      have h2 : ‖W * (H - hT)‖ ≤ (1 + 7 / S_REAL) * (118 / S_REAL) := by
        rw [norm_mul]; exact mul_le_mul hW_bd hhr (norm_nonneg _) (by positivity)
      have h3 : ‖(W - wT) * hT‖ ≤ 7 / S_REAL := by
        rw [norm_mul, hhT_norm, mul_one]; exact hw
      have hsum : 2 / S_REAL + (1 + 7 / S_REAL) * (118 / S_REAL) + 7 / S_REAL ≤ 1572 / S_REAL := by
        rw [S_REAL_eq]; norm_num
      rw [← hprod, htri]
      have ha := norm_add_le
        ((toC (fpComplexMul (sectorRot q).1 (sectorRot q).2
            (DyadicVec.get 13 halfStepVec r).1 (DyadicVec.get 13 halfStepVec r).2) - W * H) +
          W * (H - hT))
        ((W - wT) * hT)
      have hb := norm_add_le
        (toC (fpComplexMul (sectorRot q).1 (sectorRot q).2
            (DyadicVec.get 13 halfStepVec r).1 (DyadicVec.get 13 halfStepVec r).2) - W * H)
        (W * (H - hT))
      linarith

theorem zetaSq12_elem_sound (j : Nat) (hj : j < zetaSq12.length) :
    ‖toC (zetaSq12[j]'hj) - Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (11 - j))‖ ≤
      7 / S_REAL := by
  have hS := S_REAL_pos
  have hlen : zetaSq12.length = 12 := rfl
  have hj12 : j < 12 := hlen ▸ hj
  have hre : ∀ (n : Nat),
      Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I) ^ n =
      Complex.exp ((((n : ℝ) / 4096 * π : ℝ) : ℂ) * Complex.I) := fun n => by
    rw [exp_nat_mul_I]; congr 1; push_cast; ring
  rw [getElem_eq_of_list_eq zetaSq12_eq hj (by simp; omega)]
  interval_cases j
  · simp only [List.getElem_cons_zero]
    rw [hre, toC_I]
    have hpi2 : (((2 ^ 11 : Nat) : ℝ) / 4096 * π : ℝ) = π / 2 := by push_cast; norm_num; ring
    rw [hpi2, Complex.exp_mul_I]
    simp; positivity
  all_goals
    (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hre];
     exact scMid_bound (by omega) (by norm_num) (by rfl))

private theorem zeta_stage_sound (m : Nat) (hm : m ≤ 12) :
    ∀ k < 2 ^ m,
      ‖toC (DyadicVec.get m (powVecFromSquares m (zetaSq12.take m) SCALE_INT 0) k) -
        (Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (12 - m))) ^ k‖ ≤ 109 / S_REAL := by
  have hS := S_REAL_pos
  have hlen : (zetaSq12.take m).length = m := by
    rw [List.length_take]; simp [zetaSq12]; omega
  set ζm : ℂ := Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (12 - m))
  have hζm_norm : ‖ζm‖ = 1 := by rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hsq : ∀ (j : Nat) (hj : j < (zetaSq12.take m).length),
      ‖toC ((zetaSq12.take m)[j]'hj) - ζm ^ (2 ^ ((zetaSq12.take m).length - 1 - j))‖ ≤ 7 / S_REAL := by
    intro j hj
    have hj12 : j < zetaSq12.length := by simp [zetaSq12] at hj ⊢; omega
    rw [List.getElem_take]
    have hpow : ζm ^ (2 ^ ((zetaSq12.take m).length - 1 - j)) =
        Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (11 - j)) := by
      dsimp only [ζm]; rw [← pow_mul, ← pow_add]
      congr 2; rw [hlen]; omega
    rw [hpow]
    exact zetaSq12_elem_sound j hj12
  have h := powVecFromSquares_sound m (zetaSq12.take m) ζm 1 SCALE_INT 0 0 (7 / S_REAL)
    hlen le_rfl (by positivity) hζm_norm norm_one
    (by rw [toC_one, sub_self, norm_zero]) hsq
  intro k hk
  have hk' := h k hk
  rw [one_mul] at hk'
  have hm24 : (m : ℝ) ≤ 12 := by exact_mod_cast hm
  have hpow12 : (1 + 7 / S_REAL) ^ m ≤ (1 + 7 / S_REAL) ^ 12 :=
    pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 7 / S_REAL by positivity]) hm
  have hbd : (0 : ℝ) * (1 + 7 / S_REAL) ^ m + (m : ℝ) * (7 / S_REAL + 2 / S_REAL) * (1 + 7 / S_REAL) ^ m ≤
      109 / S_REAL := by
    have h1 : (m : ℝ) * (7 / S_REAL + 2 / S_REAL) * (1 + 7 / S_REAL) ^ m ≤
        12 * (7 / S_REAL + 2 / S_REAL) * (1 + 7 / S_REAL) ^ 12 := by
      have ha : (m : ℝ) * (7 / S_REAL + 2 / S_REAL) ≤ 12 * (7 / S_REAL + 2 / S_REAL) :=
        mul_le_mul_of_nonneg_right hm24 (by positivity)
      exact mul_le_mul ha hpow12 (by positivity) (by positivity)
    linarith [pow11_err_le]
  exact le_trans hk' hbd

theorem fftTws13_sound :
    TwiddleTowerApprox 13 (Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I)) fftTws13 (109 / S_REAL) := by
  have hS := S_REAL_pos
  have hstep : ∀ (m : Nat) (hm : m ≤ 12) (ζ : ℂ),
      ζ = Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (12 - m)) →
      ∀ k < 2 ^ m,
        ‖toC (DyadicVec.get m (powVecFromSquares m (zetaSq12.take m) SCALE_INT 0) k) - ζ ^ k‖ ≤ 109 / S_REAL := by
    intro m hm ζ hζ k hk; rw [hζ]; exact zeta_stage_sound m hm k hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact hstep 12 (by omega) _ (by simp)
  · exact hstep 11 (by omega) _ (by ring)
  · exact hstep 10 (by omega) _ (by ring)
  · exact hstep 9 (by omega) _ (by ring)
  · exact hstep 8 (by omega) _ (by ring)
  · exact hstep 7 (by omega) _ (by ring)
  · exact hstep 6 (by omega) _ (by ring)
  · exact hstep 5 (by omega) _ (by ring)
  · exact hstep 4 (by omega) _ (by ring)
  · exact hstep 3 (by omega) _ (by ring)
  · exact hstep 2 (by omega) _ (by ring)
  · exact hstep 1 (by omega) _ (by ring)
  · intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp [DyadicVec.get, toC_one]; positivity

private theorem cosetSq_sound_of_list (r : Nat) (hr : 1 ≤ r) (hr5 : r ≤ 5) (sq : List (Int × Int))
    (hlen : sq.length = 12)
    (helem : ∀ (j : Nat) (hj : j < sq.length),
      sq[j]'hj = scMidPiFrac (r * 2 ^ (11 - j)) 24576) :
    ∀ k < 4096,
      ‖toC (DyadicVec.get 12 (powVecFromSquares 12 sq SCALE_INT 0) k) -
        Complex.exp ((((2 * r * k : Nat) : ℝ) * π / 49152 : ℝ) * Complex.I)‖ ≤
        109 / S_REAL := by
  have hS := S_REAL_pos
  have h := powVecFromSquares_sound 12 sq
    (Complex.exp ((((r : ℝ) * π / 24576 : ℝ) : ℂ) * Complex.I)) 1 SCALE_INT 0 0 (7 / S_REAL)
    hlen le_rfl (by positivity) (Complex.norm_exp_ofReal_mul_I _) norm_one
    (by rw [toC_one, sub_self, norm_zero]) (fun j hj => by
      rw [helem j hj, hlen, exp_nat_mul_I]
      have hθ : ((r * 2 ^ (11 - j) : Nat) : ℝ) / (24576 : ℝ) * π ≤ 8 / 5 := by
        have hpow : 2 ^ (11 - j) ≤ 2048 := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 11 - j ≤ 11 by omega)
          norm_num at this; exact this
        have hnumR : ((r * 2 ^ (11 - j) : Nat) : ℝ) ≤ 5 * 2048 := by exact_mod_cast (Nat.mul_le_mul hr5 hpow)
        have hpi : π < 3.15 := Real.pi_lt_d2
        nlinarith
      have hrew : ((((2 ^ (12 - 1 - j) : Nat) : ℝ) * ((r : ℝ) * π / 24576) : ℝ) : ℂ) =
          ((((r * 2 ^ (11 - j) : Nat) : ℝ) / (24576 : ℝ) * π : ℝ) : ℂ) := by
        congr 1; push_cast; ring
      rw [hrew]
      refine scMidPiFrac_sound (by omega) hθ ?_
      have hj12 : j < 12 := hlen ▸ hj
      interval_cases r <;> interval_cases j <;> rfl)
  intro k hk
  have h2 := h k hk
  have hexp : (1 : ℂ) * Complex.exp ((((r : ℝ) * π / 24576 : ℝ) : ℂ) * Complex.I) ^ k =
      Complex.exp ((((2 * r * k : Nat) : ℝ) * π / 49152 : ℝ) * Complex.I) := by
    rw [one_mul, exp_nat_mul_I]; congr 1; push_cast; ring
  rw [hexp] at h2
  exact le_trans h2 pow11_err_le

theorem cosetModVec_sound (r : Nat) (hr : 1 ≤ r ∧ r < 6) :
    ∀ k < 4096,
      ‖toC (DyadicVec.get 12 (cosetModVec r) k) -
        Complex.exp ((((2 * r * k : Nat) : ℝ) * π / 49152 : ℝ) * Complex.I)‖ ≤
        109 / S_REAL := by
  rcases hr with ⟨hr1, hr5⟩
  interval_cases r
  · exact cosetSq_sound_of_list 1 (by omega) (by omega) cosetSq1 rfl
      (fun j hj => by have hj12 : j < 12 := hj; interval_cases j <;> rfl)
  · exact cosetSq_sound_of_list 2 (by omega) (by omega) cosetSq2 rfl
      (fun j hj => by have hj12 : j < 12 := hj; interval_cases j <;> rfl)
  · exact cosetSq_sound_of_list 3 (by omega) (by omega) cosetSq3 rfl
      (fun j hj => by have hj12 : j < 12 := hj; interval_cases j <;> rfl)
  · exact cosetSq_sound_of_list 4 (by omega) (by omega) cosetSq4 rfl
      (fun j hj => by have hj12 : j < 12 := hj; interval_cases j <;> rfl)
  · exact cosetSq_sound_of_list 5 (by omega) (by omega) cosetSq5 rfl
      (fun j hj => by have hj12 : j < 12 := hj; interval_cases j <;> rfl)

end ZhangZagierC82a
