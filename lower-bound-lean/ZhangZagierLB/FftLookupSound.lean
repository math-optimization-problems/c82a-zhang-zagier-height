module

public import ZhangZagierLB.FftSoundBridge
import ZhangZagierLB.PolyDerivSound

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


private theorem exp_nat_mul_I (c : ℝ) (n : Nat) :
    Complex.exp ((c : ℂ) * Complex.I) ^ n = Complex.exp ((((n : ℝ) * c : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private theorem shiftRight1Vec_get (cVec : DyadicVec Int 12) :
    ∀ d base k, k < 2 ^ d →
      DyadicVec.get d (shiftRight1Vec cVec d base) k =
        if base + k = 0 then 0 else DyadicVec.get 12 cVec (base + k - 1) := by
  intro d
  induction d with
  | zero =>
    intro base k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [shiftRight1Vec, add_zero]
    by_cases hb : base = 0
    · simp [hb, DyadicVec.get]
    · have hbf : (base == 0) = false := beq_false_of_ne hb
      simp only [hbf, hb, ↓reduceIte, Bool.false_eq_true, DyadicVec.get]
      erw [evalStrictInt_eq]
  | succ d ih =>
    intro base k hk
    simp only [shiftRight1Vec]
    by_cases hk1 : k < 2 ^ d
    · rw [DyadicVec.get_pair_left d _ _ hk1]
      exact ih base k hk1
    · have hk2 : k - 2 ^ d < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      have hkeq : k = (k - 2 ^ d) + 2 ^ d := by omega
      conv_lhs => rw [hkeq]
      rw [DyadicVec.get_pair_right d _ _ hk2]
      have hshift : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
      rw [ih (base + (1 <<< d)) (k - 2 ^ d) hk2, hshift]
      have hadd : base + 2 ^ d + (k - 2 ^ d) = base + k := by omega
      rw [hadd]

private theorem embedRealVec_get : ∀ (d : Nat) (v : DyadicVec Int d) (k : Nat), k < 2 ^ d →
    DyadicVec.get d (embedRealVec d v) k = (DyadicVec.get d v k, 0)
  | 0, x, _, _ => by
    simp only [embedRealVec, DyadicVec.get]
    erw [evalStrictInt_eq]
  | d + 1, (l, r), k, hk => by
    simp only [embedRealVec]
    by_cases hk1 : k < 2 ^ d
    · rw [DyadicVec.get_pair_left d _ _ hk1, DyadicVec.get_pair_left d _ _ hk1]
      exact embedRealVec_get d l k hk1
    · have hk2 : k - 2 ^ d < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      have hkeq : k = (k - 2 ^ d) + 2 ^ d := by omega
      rw [hkeq, DyadicVec.get_pair_right d _ _ hk2, DyadicVec.get_pair_right d _ _ hk2]
      exact embedRealVec_get d r (k - 2 ^ d) hk2

private theorem scaleByModVec_get : ∀ (d : Nat) (c : DyadicVec Int d) (m : DyadicVec (Int × Int) d) (k : Nat),
    k < 2 ^ d →
      DyadicVec.get d (scaleByModVec d c m) k =
        if DyadicVec.get d c k == 0 then (0, 0)
        else (fpMulLo (DyadicVec.get d c k) (DyadicVec.get d m k).1,
              fpMulLo (DyadicVec.get d c k) (DyadicVec.get d m k).2)
  | 0, (cv : Int), (mx, my), _, _ => by
    by_cases hcv : (cv == (0 : Int)) = true
    · simp only [scaleByModVec, DyadicVec.get, hcv, ↓reduceIte]
    · simp only [scaleByModVec, DyadicVec.get, hcv, Bool.false_eq_true, ↓reduceIte]
      erw [evalStrictInt_eq, evalStrictInt_eq]
  | d + 1, (lc, rc), (lm, rm), k, hk => by
    simp only [scaleByModVec]
    by_cases hk1 : k < 2 ^ d
    · rw [DyadicVec.get_pair_left d _ _ hk1, DyadicVec.get_pair_left d _ _ hk1, DyadicVec.get_pair_left d _ _ hk1]
      exact scaleByModVec_get d lc lm k hk1
    · have hk2 : k - 2 ^ d < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      have hkeq : k = (k - 2 ^ d) + 2 ^ d := by omega
      rw [hkeq, DyadicVec.get_pair_right d _ _ hk2, DyadicVec.get_pair_right d _ _ hk2, DyadicVec.get_pair_right d _ _ hk2]
      exact scaleByModVec_get d rc rm (k - 2 ^ d) hk2

theorem radix2FftDIF13_quarter_eq (r : Nat) (cVec : DyadicVec Int 12) :
    radix2FftDIF 13 fftTws13 (buildCosetInput r cVec) =
      ((radix2FftDIF 11 fftTws11 (quarterInput 0 r cVec),
        radix2FftDIF 11 fftTws11 (quarterInput 1 r cVec)),
       (radix2FftDIF 11 fftTws11 (quarterInput 2 r cVec),
        radix2FftDIF 11 fftTws11 (quarterInput 3 r cVec))) := by
  rcases hbc : buildCosetLeft r cVec with ⟨l11, r11⟩
  rcases htw : fftTw0 with ⟨tw0L, tw0R⟩
  have hbf0 := radix2Butterfly_zero_right 12 (l11, r11) (tw0L, tw0R)
  have hbf1e := radix2Butterfly_eq_add_subMul 11 l11 r11 fftTw1
  have hbf1o := radix2Butterfly_eq_add_subMul 11 (mulPairVec 11 l11 tw0L) (mulPairVec 11 r11 tw0R) fftTw1
  unfold buildCosetInput fftTws13 quarterInput
  rw [hbc, htw]
  dsimp only
  simp only [radix2FftDIF, hbf0.1, hbf0.2, mulPairVec, hbf1e.1, hbf1e.2, hbf1o.1, hbf1o.2]
  rfl

theorem quarter_match_re (r : Nat) (cVec : DyadicVec Int 12) (q0 q1 q2 q3 : DyadicVec Int 10)
    (h0 : vecMatchHalfRe 10 (radix2FftDIF 11 fftTws11 (quarterInput 0 r cVec)) q0 = true)
    (h1 : vecMatchHalfRe 10 (radix2FftDIF 11 fftTws11 (quarterInput 1 r cVec)) q1 = true)
    (h2 : vecMatchHalfRe 10 (radix2FftDIF 11 fftTws11 (quarterInput 2 r cVec)) q2 = true)
    (h3 : vecMatchHalfRe 10 (radix2FftDIF 11 fftTws11 (quarterInput 3 r cVec)) q3 = true) :
    ∀ q < 4096,
      DyadicVec.getRev 12 (((q0, q1), (q2, q3)) : DyadicVec Int 12) q =
        (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r cVec)) q).1 := by
  have hfull : vecMatchHalfRe 12 (radix2FftDIF 13 fftTws13 (buildCosetInput r cVec))
      ((q0, q1), (q2, q3)) = true := by
    rw [radix2FftDIF13_quarter_eq r cVec]
    simp [vecMatchHalfRe, h0, h1, h2, h3]
  exact vecMatchHalfRe_getRev 12 _ _ hfull

theorem quarter_match_im (r : Nat) (cVec : DyadicVec Int 12) (q0 q1 q2 q3 : DyadicVec Int 10)
    (h0 : vecMatchHalfIm 10 (radix2FftDIF 11 fftTws11 (quarterInput 0 r cVec)) q0 = true)
    (h1 : vecMatchHalfIm 10 (radix2FftDIF 11 fftTws11 (quarterInput 1 r cVec)) q1 = true)
    (h2 : vecMatchHalfIm 10 (radix2FftDIF 11 fftTws11 (quarterInput 2 r cVec)) q2 = true)
    (h3 : vecMatchHalfIm 10 (radix2FftDIF 11 fftTws11 (quarterInput 3 r cVec)) q3 = true) :
    ∀ q < 4096,
      DyadicVec.getRev 12 (((q0, q1), (q2, q3)) : DyadicVec Int 12) q =
        (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r cVec)) q).2 := by
  have hfull : vecMatchHalfIm 12 (radix2FftDIF 13 fftTws13 (buildCosetInput r cVec))
      ((q0, q1), (q2, q3)) = true := by
    rw [radix2FftDIF13_quarter_eq r cVec]
    simp [vecMatchHalfIm, h0, h1, h2, h3]
  exact vecMatchHalfIm_getRev 12 _ _ hfull

theorem generic_coset_fft_sound (cVec : DyadicVec Int 12) (b : ℕ → ℝ) (L1 : ℝ)
    (hL1 : ∑ k ∈ Finset.Icc 1 4095, |b k| ≤ L1)
    (hc_approx : ∀ k, 1 ≤ k → k ≤ 4095 → |((DyadicVec.get 12 cVec (k - 1) : Int) : ℝ) / S_REAL - b k| ≤ 1 / S_REAL)
    (hc_zero : ∀ k, 4096 ≤ k → k < 4096 → DyadicVec.get 12 cVec (k - 1) = 0)
    (r : Nat) (hr : r < 3) (q : Nat) (_hq : q < 4096) :
    let t : ℝ := ((3 * q + r : Nat) : ℝ) * π / 12288
    ‖toC (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r cVec)) q) -
      ∑ k ∈ Finset.Icc 1 4095, (b k : ℂ) * Complex.exp (((k : ℝ) * t : ℝ) * Complex.I)‖ ≤
      (1 + 1441 / S_REAL) ^ 13 * 13 * (8192 * (2 / S_REAL) + (1441 / S_REAL) * (L1 * (1 + 1441 / S_REAL) + 4095 * (4 / S_REAL))) +
      L1 * (1441 / S_REAL) + 4095 * (4 / S_REAL) := by
  intro t
  have hS := S_REAL_pos
  set ζ : ℂ := Complex.exp (((π / 4096 : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hζ_prim : 13 = 0 ∨ ζ ^ (2 ^ (13 - 1)) = -1 := by
    right; dsimp only [ζ]; rw [exp_nat_mul_I]
    have hpi : (((2 ^ (13 - 1) : Nat) : ℝ) * (π / 4096) : ℝ) = π := by push_cast; ring
    rw [hpi, Complex.exp_mul_I]; simp
  have hfft := radix2FftDIF_sound 13 ζ fftTws13 (buildCosetInput r cVec) (1441 / S_REAL)
    (by positivity) hζ_norm hζ_prim fftTws13_sound q
  have hget_hi : ∀ k, 4096 ≤ k → k < 8192 → DyadicVec.get 13 (buildCosetInput r cVec) k = (0, 0) := by
    intro k hk1 hk2
    have hkeq : k = (k - 4096) + 2 ^ 12 := by omega
    rw [hkeq]; unfold buildCosetInput
    rw [DyadicVec.get_pair_right 12 _ _ (by omega), zeroPairVec_get]
  have hget_lo : ∀ k, k < 4096 → DyadicVec.get 13 (buildCosetInput r cVec) k = DyadicVec.get 12 (buildCosetLeft r cVec) k := by
    intro k hk; unfold buildCosetInput; exact DyadicVec.get_pair_left 12 _ _ hk
  have hleft_err : ∀ k, 1 ≤ k → k ≤ 4095 →
      ‖toC (DyadicVec.get 12 (buildCosetLeft r cVec) k) -
        (b k : ℂ) * Complex.exp ((((2 * r * k : Nat) : ℝ) * π / 24576 : ℝ) * Complex.I)‖ ≤
        |b k| * (1441 / S_REAL) + 4 / S_REAL := by
    intro k hk1 hk2
    have hk4096 : k < 4096 := by omega
    have hsh_get : DyadicVec.get 12 (shiftRight1Vec cVec 12 0) k = DyadicVec.get 12 cVec (k - 1) := by
      rw [shiftRight1Vec_get cVec 12 0 k hk4096]; simp [show k ≠ 0 by omega]
    set ck : Int := DyadicVec.get 12 cVec (k - 1)
    have hck_err : |(ck : ℝ) / S_REAL - b k| ≤ 1 / S_REAL := hc_approx k hk1 hk2
    unfold buildCosetLeft
    by_cases hr0 : r = 0
    · subst hr0
      simp only [beq_self_eq_true, ↓reduceIte, embedRealVec_get 12 _ k hk4096, hsh_get]
      have hexp0 : Complex.exp ((((2 * 0 * k : Nat) : ℝ) * π / 24576 : ℝ) * Complex.I) = 1 := by simp
      rw [hexp0, mul_one]
      have hdiff : toC (ck, 0) - (b k : ℂ) = (((ck : ℝ) / S_REAL - b k : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [toC]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
      have hnn : 0 ≤ |b k| * (1441 / S_REAL) := by positivity
      have h14 : 1 / S_REAL ≤ 4 / S_REAL := by rw [S_REAL_eq]; norm_num
      linarith
    · have hrf : (r == 0) = false := beq_false_of_ne hr0
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      have hcm := cosetModVec_sound r (by omega)
      rw [scaleByModVec_get 12 _ _ k hk4096, hsh_get]
      set mp := DyadicVec.get 12 (cosetModVec r) k
      set wT : ℂ := Complex.exp ((((2 * r * k : Nat) : ℝ) * π / 24576 : ℝ) * Complex.I)
      have hwT_norm : ‖wT‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hmp_err : ‖toC mp - wT‖ ≤ 1441 / S_REAL := hcm k hk4096
      by_cases hck0 : ck = 0
      · have hzb : (ck == 0) = true := by simp [hck0]
        rw [hzb]; simp only [↓reduceIte]
        have hbk_le : |b k| ≤ 1 / S_REAL := by
          rw [hck0] at hck_err; simpa using hck_err
        have h0 : toC (0, 0) = 0 := by apply Complex.ext <;> simp [toC]
        rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, hwT_norm, mul_one]
        have hnn : 0 ≤ |b k| * (1441 / S_REAL) := by positivity
        have h14 : 1 / S_REAL ≤ 4 / S_REAL := by rw [S_REAL_eq]; norm_num
        linarith
      · have hzb : (ck == 0) = false := beq_false_of_ne hck0
        rw [hzb]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hmul_err : ‖toC (fpMulLo ck mp.1, fpMulLo ck mp.2) - (((ck : ℝ) / S_REAL : ℝ) : ℂ) * toC mp‖ ≤ 2 / S_REAL := by
          have hmf : ∀ a b : Int, |(fpMulLo a b : ℝ) / S_REAL - ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL)| ≤ 1 / S_REAL := by
            intro a b
            have hle := divScaleFloor_le_real (a * b)
            have hlt := real_lt_divScaleFloor_add_one (a * b)
            push_cast at hle hlt
            have hmul : ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) = (((a : ℝ) * (b : ℝ)) / S_REAL) / S_REAL := by
              field_simp [hS.ne']
            rw [hmul, abs_le]; unfold fpMulLo
            constructor
            · have h1 := (div_lt_div_iff_of_pos_right hS).mpr (show ((a : ℝ) * (b : ℝ)) / S_REAL - 1 < (divScaleFloor (a * b) : ℝ) by linarith)
              rw [sub_div] at h1; linarith
            · have h1 := (div_le_div_iff_of_pos_right hS).mpr hle
              linarith [show 0 < 1 / S_REAL by positivity]
          calc
            ‖toC (fpMulLo ck mp.1, fpMulLo ck mp.2) - (((ck : ℝ) / S_REAL : ℝ) : ℂ) * toC mp‖
              ≤ |(toC (fpMulLo ck mp.1, fpMulLo ck mp.2) - (((ck : ℝ) / S_REAL : ℝ) : ℂ) * toC mp).re| +
                |(toC (fpMulLo ck mp.1, fpMulLo ck mp.2) - (((ck : ℝ) / S_REAL : ℝ) : ℂ) * toC mp).im| :=
                  Complex.norm_le_abs_re_add_abs_im _
            _ ≤ 1 / S_REAL + 1 / S_REAL := by
                  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
                    Complex.ofReal_re, Complex.ofReal_im, toC_re, toC_im, zero_mul, sub_zero, add_zero]
                  exact add_le_add (hmf ck mp.1) (hmf ck mp.2)
            _ = 2 / S_REAL := by ring
        have hmp_norm : ‖toC mp‖ ≤ 1 + 1441 / S_REAL := by
          have := norm_add_le (toC mp - wT) wT
          rw [sub_add_cancel, hwT_norm] at this; linarith
        have htri : toC (fpMulLo ck mp.1, fpMulLo ck mp.2) - (b k : ℂ) * wT =
            (toC (fpMulLo ck mp.1, fpMulLo ck mp.2) - (((ck : ℝ) / S_REAL : ℝ) : ℂ) * toC mp) +
            ((((ck : ℝ) / S_REAL - b k : ℝ) : ℂ) * toC mp) +
            (b k : ℂ) * (toC mp - wT) := by push_cast; ring
        rw [htri]
        have h1 : ‖((((ck : ℝ) / S_REAL - b k : ℝ) : ℂ) * toC mp)‖ ≤ (1 / S_REAL) * (1 + 1441 / S_REAL) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul hck_err hmp_norm (norm_nonneg _) (by positivity)
        have h2 : ‖(b k : ℂ) * (toC mp - wT)‖ ≤ |b k| * (1441 / S_REAL) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hmp_err (abs_nonneg _)
        have h12 : (1 / S_REAL) * (1 + 1441 / S_REAL) ≤ 2 / S_REAL := by rw [S_REAL_eq]; norm_num
        have h24 : 2 / S_REAL + 2 / S_REAL = 4 / S_REAL := by ring
        have ha := norm_add_le
          ((toC (fpMulLo ck mp.1, fpMulLo ck mp.2) - (((ck : ℝ) / S_REAL : ℝ) : ℂ) * toC mp) +
            ((((ck : ℝ) / S_REAL - b k : ℝ) : ℂ) * toC mp))
          ((b k : ℂ) * (toC mp - wT))
        have hb := norm_add_le
          (toC (fpMulLo ck mp.1, fpMulLo ck mp.2) - (((ck : ℝ) / S_REAL : ℝ) : ℂ) * toC mp)
          ((((ck : ℝ) / S_REAL - b k : ℝ) : ℂ) * toC mp)
        linarith
  have hzero_other : ∀ k, k < 8192 → ¬(1 ≤ k ∧ k ≤ 4095) → DyadicVec.get 13 (buildCosetInput r cVec) k = (0, 0) := by
    intro k hk hnot
    by_cases hk4096 : k < 4096
    · rw [hget_lo k hk4096]
      have hsh0 : DyadicVec.get 12 (shiftRight1Vec cVec 12 0) k = 0 := by
        rw [shiftRight1Vec_get cVec 12 0 k hk4096]
        by_cases hk0 : k = 0
        · simp [hk0]
        · simp only [zero_add, hk0, ↓reduceIte]
          exact hc_zero k (by omega) hk4096
      unfold buildCosetLeft
      by_cases hr0 : r = 0
      · subst hr0; simp [embedRealVec_get 12 _ k hk4096, hsh0]
      · have hrf : (r == 0) = false := beq_false_of_ne hr0
        simp only [hrf, Bool.false_eq_true, ↓reduceIte]
        rw [scaleByModVec_get 12 _ _ k hk4096, hsh0]; rfl
    · exact hget_hi k (by omega) hk
  have hsplit_dft : ∑ k ∈ Finset.range (2 ^ 13), toC (DyadicVec.get 13 (buildCosetInput r cVec) k) * ζ ^ (k * q) =
      ∑ k ∈ Finset.Icc 1 4095, toC (DyadicVec.get 13 (buildCosetInput r cVec) k) * ζ ^ (k * q) := by
    symm
    refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k hk hnot => ?_)
    have h0 := hzero_other k (Finset.mem_range.mp hk) (by intro h; exact hnot (Finset.mem_Icc.mpr h))
    rw [h0]; simp [toC]
  have hdft_sub : ‖exactDFT 13 ζ (buildCosetInput r cVec) q -
      ∑ k ∈ Finset.Icc 1 4095, (b k : ℂ) * Complex.exp (((k : ℝ) * t : ℝ) * Complex.I)‖ ≤
      L1 * (1441 / S_REAL) + 4095 * (4 / S_REAL) := by
    unfold exactDFT
    rw [hsplit_dft, ← Finset.sum_sub_distrib]
    calc
      ‖∑ k ∈ Finset.Icc 1 4095, (toC (DyadicVec.get 13 (buildCosetInput r cVec) k) * ζ ^ (k * q) -
          (b k : ℂ) * Complex.exp (((k : ℝ) * t : ℝ) * Complex.I))‖
        ≤ ∑ k ∈ Finset.Icc 1 4095, ‖toC (DyadicVec.get 13 (buildCosetInput r cVec) k) * ζ ^ (k * q) -
            (b k : ℂ) * Complex.exp (((k : ℝ) * t : ℝ) * Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 4095, (|b k| * (1441 / S_REAL) + 4 / S_REAL) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hkm := Finset.mem_Icc.mp hk
          rw [hget_lo k (by omega)]
          have hexp_eq : Complex.exp (((k : ℝ) * t : ℝ) * Complex.I) =
              Complex.exp ((((2 * r * k : Nat) : ℝ) * π / 24576 : ℝ) * Complex.I) * ζ ^ (k * q) := by
            have hang : (k : ℝ) * t = ((2 * r * k : Nat) : ℝ) * π / 24576 + ((k * q : Nat) : ℝ) * (π / 4096) := by
              dsimp only [t]; push_cast; ring
            rw [hang, Complex.ofReal_add, add_mul, Complex.exp_add]
            have hzq : ζ ^ (k * q) = Complex.exp ((((k * q : Nat) : ℝ) * (π / 4096) : ℝ) * Complex.I) := by
              dsimp only [ζ]; rw [exp_nat_mul_I]
            rw [hzq]
          rw [hexp_eq, ← mul_assoc, ← sub_mul, norm_mul, norm_pow, hζ_norm, one_pow, mul_one]
          exact hleft_err k hkm.1 hkm.2
      _ ≤ L1 * (1441 / S_REAL) + 4095 * (4 / S_REAL) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          norm_num
          exact mul_le_mul_of_nonneg_right hL1 (by positivity)
  have hBin_le : ∑ k ∈ Finset.range (2 ^ 13), ‖toC (DyadicVec.get 13 (buildCosetInput r cVec) k)‖ ≤
      L1 * (1 + 1441 / S_REAL) + 4095 * (4 / S_REAL) := by
    have hsplit' : ∑ k ∈ Finset.range (2 ^ 13), ‖toC (DyadicVec.get 13 (buildCosetInput r cVec) k)‖ =
        ∑ k ∈ Finset.Icc 1 4095, ‖toC (DyadicVec.get 13 (buildCosetInput r cVec) k)‖ := by
      symm
      refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k hk hnot => ?_)
      have h0 := hzero_other k (Finset.mem_range.mp hk) (by intro h; exact hnot (Finset.mem_Icc.mpr h))
      rw [h0]; simp [toC]
    rw [hsplit']
    calc
      ∑ k ∈ Finset.Icc 1 4095, ‖toC (DyadicVec.get 13 (buildCosetInput r cVec) k)‖
        ≤ ∑ k ∈ Finset.Icc 1 4095, (|b k| * (1 + 1441 / S_REAL) + 4 / S_REAL) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hkm := Finset.mem_Icc.mp hk
          rw [hget_lo k (by omega)]
          have he := hleft_err k hkm.1 hkm.2
          have htri := norm_add_le
            (toC (DyadicVec.get 12 (buildCosetLeft r cVec) k) -
              (b k : ℂ) * Complex.exp ((((2 * r * k : Nat) : ℝ) * π / 24576 : ℝ) * Complex.I))
            ((b k : ℂ) * Complex.exp ((((2 * r * k : Nat) : ℝ) * π / 24576 : ℝ) * Complex.I))
          rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_exp_ofReal_mul_I, mul_one] at htri
          linarith
      _ ≤ L1 * (1 + 1441 / S_REAL) + 4095 * (4 / S_REAL) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          norm_num
          exact mul_le_mul_of_nonneg_right hL1 (by positivity)
  have hfft_le : ‖toC (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r cVec)) q) -
      exactDFT 13 ζ (buildCosetInput r cVec) q‖ ≤
      (1 + 1441 / S_REAL) ^ 13 * 13 * (8192 * (2 / S_REAL) + (1441 / S_REAL) * (L1 * (1 + 1441 / S_REAL) + 4095 * (4 / S_REAL))) := by
    have hmul := mul_le_mul_of_nonneg_left hBin_le (show (0 : ℝ) ≤ 1441 / S_REAL by positivity)
    have hfac : 0 ≤ (1 + 1441 / S_REAL) ^ 13 * (13 : ℝ) := by positivity
    have h2 : (1 + 1441 / S_REAL) ^ 13 * ((13 : Nat) : ℝ) * ((2 : ℝ) ^ 13 * (2 / S_REAL) + (1441 / S_REAL) * ∑ k ∈ Finset.range (2 ^ 13), ‖toC (DyadicVec.get 13 (buildCosetInput r cVec) k)‖) ≤
        (1 + 1441 / S_REAL) ^ 13 * 13 * (8192 * (2 / S_REAL) + (1441 / S_REAL) * (L1 * (1 + 1441 / S_REAL) + 4095 * (4 / S_REAL))) := by
      norm_num
      exact mul_le_mul_of_nonneg_left (by linarith) hfac
    exact le_trans hfft h2
  have htri_all := norm_add_le
    (toC (DyadicVec.getRev 13 (radix2FftDIF 13 fftTws13 (buildCosetInput r cVec)) q) - exactDFT 13 ζ (buildCosetInput r cVec) q)
    (exactDFT 13 ζ (buildCosetInput r cVec) q - ∑ k ∈ Finset.Icc 1 4095, (b k : ℂ) * Complex.exp (((k : ℝ) * t : ℝ) * Complex.I))
  rw [sub_add_sub_cancel] at htri_all
  linarith

end ZhangZagierC82a
