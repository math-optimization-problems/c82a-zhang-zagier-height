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
      92 / S_REAL := by
  refine scMidPiFrac_sound hden ?_ hw
  have hpi := pi_le_32
  have hnn : 0 ≤ (num : ℝ) / (den : ℝ) := by positivity
  nlinarith [Real.pi_pos]

private theorem pow11_err_le :
    (0 : ℝ) * (1 + 92 / S_REAL) ^ 12 +
    (12 : ℝ) * (92 / S_REAL + 2 / S_REAL) * (1 + 92 / S_REAL) ^ 12 ≤ 1441 / S_REAL := by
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
    ‖toC sectorP6 - Complex.exp (((π / 6 : ℝ) : ℂ) * Complex.I)‖ ≤ 92 / S_REAL := by
  rw [sectorP6_eq]
  simpa [one_div, inv_mul_eq_div] using scMid_bound (num := 1) (den := 6) (by omega) (by norm_num) (by rfl)

theorem sectorP3_sound :
    ‖toC sectorP3 - Complex.exp (((π / 3 : ℝ) : ℂ) * Complex.I)‖ ≤ 92 / S_REAL := by
  rw [sectorP3_eq]
  simpa [one_div, inv_mul_eq_div] using scMid_bound (num := 1) (den := 3) (by omega) (by norm_num) (by rfl)

theorem subRot_sound (d : Nat) (hd : d < 3) :
    ‖toC (subRot d) - Complex.exp (((π / (49152 * (2 ^ d : Nat) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
      92 / S_REAL := by
  interval_cases d
  · simp only [subRot, subRot0_eq, pow_zero]
    simpa [one_div, inv_mul_eq_div] using scMid_bound (num := 1) (den := 49152) (by omega) (by norm_num) (by rfl)
  · simp only [subRot, subRot1_eq, pow_one]
    rw [show (49152 * ((2 : Nat) : ℝ) : ℝ) = 98304 by norm_num]
    simpa [one_div, inv_mul_eq_div] using scMid_bound (num := 1) (den := 98304) (by omega) (by norm_num) (by rfl)
  · simp only [subRot, subRot2_eq]
    rw [show (49152 * ((2 ^ 2 : Nat) : ℝ) : ℝ) = 196608 by norm_num]
    simpa [one_div, inv_mul_eq_div] using scMid_bound (num := 1) (den := 196608) (by omega) (by norm_num) (by rfl)

theorem sectorRot_sound (q : Nat) (hq : q < 6) :
    ‖toC (sectorRot q) - Complex.exp ((((q : ℝ) * π / 6 : ℝ) : ℂ) * Complex.I)‖ ≤ 92 / S_REAL := by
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

theorem halfStepSq12_elem_sound (j : Nat) (hj : j < halfStepSq12.length) :
    ‖toC (halfStepSq12[j]'hj) - Complex.exp (((π / 24576 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (11 - j))‖ ≤
      92 / S_REAL := by
  have hlen : halfStepSq12.length = 12 := rfl
  have hj12 : j < 12 := hlen ▸ hj
  have hre : ∀ (n : Nat),
      Complex.exp (((π / 24576 : ℝ) : ℂ) * Complex.I) ^ n =
      Complex.exp ((((n : ℝ) / 24576 * π : ℝ) : ℂ) * Complex.I) := fun n => by
    rw [exp_nat_mul_I]; congr 1; push_cast; ring
  rw [getElem_eq_of_list_eq halfStepSq12_eq hj (by simp; omega)]
  interval_cases j <;>
    (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hre];
     exact scMid_bound (by omega) (by norm_num) (by rfl))

theorem halfStepVec_sound :
    ∀ r < 4096,
      ‖toC (DyadicVec.get 12 halfStepVec r) - Complex.exp ((((r : ℝ) * π / 24576 : ℝ) : ℂ) * Complex.I)‖ ≤
        1441 / S_REAL := by
  have hS := S_REAL_pos
  have h := powVecFromSquares_sound 12 halfStepSq12
    (Complex.exp (((π / 24576 : ℝ) : ℂ) * Complex.I)) 1 SCALE_INT 0 0 (92 / S_REAL)
    rfl le_rfl (by positivity) (Complex.norm_exp_ofReal_mul_I _) norm_one
    (by rw [toC_one, sub_self, norm_zero]) (fun j hj => halfStepSq12_elem_sound j hj)
  intro r hr
  have h2 := h r hr
  have hexp : (1 : ℂ) * Complex.exp (((π / 24576 : ℝ) : ℂ) * Complex.I) ^ r =
      Complex.exp ((((r : ℝ) * π / 24576 : ℝ) : ℂ) * Complex.I) := by
    rw [one_mul, exp_nat_mul_I]; congr 1; push_cast; ring
  rw [hexp] at h2
  exact le_trans h2 pow11_err_le

theorem expHalfStep_sound (m : Nat) (hm : m ≤ 24576) :
    ‖toC (expHalfStep m) - Complex.exp ((((m : ℝ) * π / 24576 : ℝ) : ℂ) * Complex.I)‖ ≤
      1572 / S_REAL := by
  have hS := S_REAL_pos
  unfold expHalfStep
  by_cases hm24 : m = 24576
  · subst hm24
    have h12 : ((24576 : Nat) == 24576) = true := rfl
    rw [h12]; simp only [↓reduceIte]
    have hto : toC (-SCALE_INT, 0) = -1 := by
      apply Complex.ext
      · simp [toC, Int.cast_neg, SCALE_INT_cast, neg_div, div_self hS.ne']
      · simp [toC]
    have hexp : Complex.exp ((((24576 : Nat) : ℝ) * π / 24576 : ℝ) * Complex.I) = -1 := by
      have : (((24576 : Nat) : ℝ) * π / 24576 : ℝ) = π := by push_cast; ring
      rw [this, Complex.exp_mul_I]; simp
    rw [hto, hexp, sub_self, norm_zero]; positivity
  · have hne : (m == 24576) = false := beq_false_of_ne hm24
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    set q := m / 4096
    set r := m % 4096
    have hq6 : q < 6 := by omega
    have hr4096 : r < 4096 := Nat.mod_lt m (by omega)
    have hmr : m = q * 4096 + r := by omega
    have hhr := halfStepVec_sound r hr4096
    by_cases hq0 : q = 0
    · have hqb : (q == 0) = true := by simp [hq0]
      rw [hqb]; simp only [↓reduceIte]
      have hmeq : m = r := by omega
      rw [hmeq]
      exact le_trans hhr (by rw [S_REAL_eq]; norm_num)
    · have hqb : (q == 0) = false := beq_false_of_ne hq0
      rw [hqb]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hw := sectorRot_sound q hq6
      set wT : ℂ := Complex.exp ((((q : ℝ) * π / 6 : ℝ) : ℂ) * Complex.I)
      set hT : ℂ := Complex.exp ((((r : ℝ) * π / 24576 : ℝ) : ℂ) * Complex.I)
      have hprod : wT * hT = Complex.exp ((((m : ℝ) * π / 24576 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [wT, hT]; rw [← Complex.exp_add]; congr 1
        have hcast : (m : ℝ) = (q : ℝ) * 4096 + (r : ℝ) := by exact_mod_cast hmr
        rw [hcast]; push_cast; ring
      rw [← hprod]
      set W := toC (sectorRot q); set H := toC (DyadicVec.get 12 halfStepVec r)
      have h1 := norm_toC_fpComplexMul_sub (sectorRot q).1 (sectorRot q).2
        (DyadicVec.get 12 halfStepVec r).1 (DyadicVec.get 12 halfStepVec r).2
      have hW_norm : ‖W‖ ≤ 1 + 92 / S_REAL := by
        have := norm_add_le (W - wT) wT
        rw [sub_add_cancel, Complex.norm_exp_ofReal_mul_I] at this; linarith
      have htri : toC (fpComplexMul (sectorRot q).1 (sectorRot q).2
          (DyadicVec.get 12 halfStepVec r).1 (DyadicVec.get 12 halfStepVec r).2) - wT * hT =
          (toC (fpComplexMul (sectorRot q).1 (sectorRot q).2
            (DyadicVec.get 12 halfStepVec r).1 (DyadicVec.get 12 halfStepVec r).2) - W * H) +
          W * (H - hT) + (W - wT) * hT := by ring
      rw [htri]
      have h2 : ‖W * (H - hT)‖ ≤ (1 + 92 / S_REAL) * (1441 / S_REAL) := by
        rw [norm_mul]; exact mul_le_mul hW_norm hhr (norm_nonneg _) (by positivity)
      have h3 : ‖(W - wT) * hT‖ ≤ 92 / S_REAL := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hw
      have hsum : 2 / S_REAL + (1 + 92 / S_REAL) * (1441 / S_REAL) + 92 / S_REAL ≤ 1572 / S_REAL := by
        rw [S_REAL_eq]; norm_num
      have ha := norm_add_le
        ((toC (fpComplexMul (sectorRot q).1 (sectorRot q).2
          (DyadicVec.get 12 halfStepVec r).1 (DyadicVec.get 12 halfStepVec r).2) - W * H) + W * (H - hT))
        ((W - wT) * hT)
      have hb := norm_add_le
        (toC (fpComplexMul (sectorRot q).1 (sectorRot q).2
          (DyadicVec.get 12 halfStepVec r).1 (DyadicVec.get 12 halfStepVec r).2) - W * H)
        (W * (H - hT))
      linarith

theorem zetaSq12_elem_sound (j : Nat) (hj : j < zetaSq12.length) :
    ‖toC (zetaSq12[j]'hj) - Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (11 - j))‖ ≤
      92 / S_REAL := by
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
        (Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (12 - m))) ^ k‖ ≤ 1441 / S_REAL := by
  have hS := S_REAL_pos
  have hlen : (zetaSq12.take m).length = m := by
    rw [List.length_take]; simp [zetaSq12]; omega
  set ζm : ℂ := Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (12 - m))
  have hζm_norm : ‖ζm‖ = 1 := by rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hsq : ∀ (j : Nat) (hj : j < (zetaSq12.take m).length),
      ‖toC ((zetaSq12.take m)[j]'hj) - ζm ^ (2 ^ ((zetaSq12.take m).length - 1 - j))‖ ≤ 92 / S_REAL := by
    intro j hj
    have hj12 : j < zetaSq12.length := by simp [zetaSq12] at hj ⊢; omega
    rw [List.getElem_take]
    have hpow : ζm ^ (2 ^ ((zetaSq12.take m).length - 1 - j)) =
        Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (11 - j)) := by
      dsimp only [ζm]; rw [← pow_mul, ← pow_add]
      congr 2; rw [hlen]; omega
    rw [hpow]
    exact zetaSq12_elem_sound j hj12
  have h := powVecFromSquares_sound m (zetaSq12.take m) ζm 1 SCALE_INT 0 0 (92 / S_REAL)
    hlen le_rfl (by positivity) hζm_norm norm_one
    (by rw [toC_one, sub_self, norm_zero]) hsq
  intro k hk
  have hk' := h k hk
  rw [one_mul] at hk'
  have hm24 : (m : ℝ) ≤ 12 := by exact_mod_cast hm
  have hpow12 : (1 + 92 / S_REAL) ^ m ≤ (1 + 92 / S_REAL) ^ 12 :=
    pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 92 / S_REAL by positivity]) hm
  have hbd : (0 : ℝ) * (1 + 92 / S_REAL) ^ m + (m : ℝ) * (92 / S_REAL + 2 / S_REAL) * (1 + 92 / S_REAL) ^ m ≤
      1441 / S_REAL := by
    have h1 : (m : ℝ) * (92 / S_REAL + 2 / S_REAL) * (1 + 92 / S_REAL) ^ m ≤
        12 * (92 / S_REAL + 2 / S_REAL) * (1 + 92 / S_REAL) ^ 12 := by
      have ha : (m : ℝ) * (92 / S_REAL + 2 / S_REAL) ≤ 12 * (92 / S_REAL + 2 / S_REAL) :=
        mul_le_mul_of_nonneg_right hm24 (by positivity)
      exact mul_le_mul ha hpow12 (by positivity) (by positivity)
    linarith [pow11_err_le]
  exact le_trans hk' hbd

theorem fftTws13_sound :
    TwiddleTowerApprox 13 (Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I)) fftTws13 (1441 / S_REAL) := by
  have hS := S_REAL_pos
  have hstep : ∀ (m : Nat) (hm : m ≤ 12) (ζ : ℂ),
      ζ = Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (12 - m)) →
      ∀ k < 2 ^ m,
        ‖toC (DyadicVec.get m (powVecFromSquares m (zetaSq12.take m) SCALE_INT 0) k) - ζ ^ k‖ ≤ 1441 / S_REAL := by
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

theorem cosetModVec_sound (r : Nat) (hr : r = 1 ∨ r = 2) :
    ∀ k < 4096,
      ‖toC (DyadicVec.get 12 (cosetModVec r) k) -
        Complex.exp ((((2 * r * k : Nat) : ℝ) * π / 24576 : ℝ) * Complex.I)‖ ≤
        1441 / S_REAL := by
  have hS := S_REAL_pos
  rcases hr with rfl | rfl
  · have h := powVecFromSquares_sound 12 cosetSq1
      (Complex.exp (((π / 12288 : ℝ) : ℂ) * Complex.I)) 1 SCALE_INT 0 0 (92 / S_REAL)
      rfl le_rfl (by positivity) (Complex.norm_exp_ofReal_mul_I _) norm_one
      (by rw [toC_one, sub_self, norm_zero]) (fun j hj => by
        have hlen : cosetSq1.length = 12 := rfl
        have hj12 : j < 12 := hlen ▸ hj
        cases j with
        | zero =>
          rw [hlen]
          simp only [cosetSq1, List.getElem_cons_zero]
          have hpow : Complex.exp (((π / 12288 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (12 - 1 - 0)) =
              Complex.exp (((π / 6 : ℝ) : ℂ) * Complex.I) := by
            rw [exp_nat_mul_I]; congr 1; push_cast; norm_num; ring
          rw [hpow]; exact sectorP6_sound
        | succ j' =>
          have hj'11 : j' < 11 := by omega
          have hget : cosetSq1[j' + 1]'hj = halfStepSq12[j']'(by simp [halfStepSq12]; omega) := by
            simp [cosetSq1, List.getElem_take]
          rw [hget]
          have hpow : Complex.exp (((π / 12288 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (cosetSq1.length - 1 - (j' + 1))) =
              Complex.exp (((π / 24576 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (11 - j')) := by
            rw [exp_nat_mul_I, exp_nat_mul_I, hlen]; congr 1
            have heq : 2 ^ (11 - j') = 2 * 2 ^ (12 - 1 - (j' + 1)) := by
              rw [show 11 - j' = (12 - 1 - (j' + 1)) + 1 by omega, pow_succ]; ring
            rw [heq]; push_cast; ring
          rw [hpow]
          exact halfStepSq12_elem_sound j' (by simp [halfStepSq12]; omega))
    intro k hk
    have h2 := h k hk
    have hexp : (1 : ℂ) * Complex.exp (((π / 12288 : ℝ) : ℂ) * Complex.I) ^ k =
        Complex.exp ((((2 * 1 * k : Nat) : ℝ) * π / 24576 : ℝ) * Complex.I) := by
      rw [one_mul, exp_nat_mul_I]; congr 1; push_cast; ring
    rw [hexp] at h2
    exact le_trans h2 pow11_err_le
  · have h := powVecFromSquares_sound 12 cosetSq2
      (Complex.exp (((π / 6144 : ℝ) : ℂ) * Complex.I)) 1 SCALE_INT 0 0 (92 / S_REAL)
      rfl le_rfl (by positivity) (Complex.norm_exp_ofReal_mul_I _) norm_one
      (by rw [toC_one, sub_self, norm_zero]) (fun j hj => by
        have hlen : cosetSq2.length = 12 := rfl
        have hj12 : j < 12 := hlen ▸ hj
        cases j with
        | zero =>
          rw [hlen]
          simp only [cosetSq2, List.getElem_cons_zero]
          have hpow : Complex.exp (((π / 6144 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (12 - 1 - 0)) =
              Complex.exp (((π / 3 : ℝ) : ℂ) * Complex.I) := by
            rw [exp_nat_mul_I]; congr 1; push_cast; norm_num; ring
          rw [hpow]; exact sectorP3_sound
        | succ j1 =>
          cases j1 with
          | zero =>
            rw [hlen]
            simp only [cosetSq2, List.getElem_cons_succ, List.getElem_cons_zero]
            have hpow : Complex.exp (((π / 6144 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (12 - 1 - 1)) =
                Complex.exp (((π / 6 : ℝ) : ℂ) * Complex.I) := by
              rw [exp_nat_mul_I]; congr 1; push_cast; norm_num; ring
            rw [hpow]; exact sectorP6_sound
          | succ j' =>
            have hj'10 : j' < 10 := by omega
            have hget : cosetSq2[j' + 2]'hj = halfStepSq12[j']'(by simp [halfStepSq12]; omega) := by
              simp [cosetSq2, List.getElem_take]
            rw [hget]
            have hpow : Complex.exp (((π / 6144 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (cosetSq2.length - 1 - (j' + 2))) =
                Complex.exp (((π / 24576 : ℝ) : ℂ) * Complex.I) ^ (2 ^ (11 - j')) := by
              rw [exp_nat_mul_I, exp_nat_mul_I, hlen]; congr 1
              have heq : 2 ^ (11 - j') = 4 * 2 ^ (12 - 1 - (j' + 2)) := by
                rw [show 11 - j' = (12 - 1 - (j' + 2)) + 2 by omega, pow_add]; norm_num; ring
              rw [heq]; push_cast; ring
            rw [hpow]
            exact halfStepSq12_elem_sound j' (by simp [halfStepSq12]; omega))
    intro k hk
    have h2 := h k hk
    have hexp : (1 : ℂ) * Complex.exp (((π / 6144 : ℝ) : ℂ) * Complex.I) ^ k =
        Complex.exp ((((2 * 2 * k : Nat) : ℝ) * π / 24576 : ℝ) * Complex.I) := by
      rw [one_mul, exp_nat_mul_I]; congr 1; push_cast; ring
    rw [hexp] at h2
    exact le_trans h2 pow11_err_le

end ZhangZagierC82a
