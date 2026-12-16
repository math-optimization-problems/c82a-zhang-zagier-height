module

public import ZhangZagierLB.EstrinCoreSoundA
public import ZhangZagierLB.FastLog
import ZhangZagierLB.FftNodeSound

@[expose] public section

namespace ZhangZagierC82a

open Real


private theorem flStep_of {x r pw k x' r' : Nat} (hx : (if x ≥ pw then x / pw else x) = x')
    (hr : (if x ≥ pw then r + k else r) = r') (cont : Nat → Nat → Nat) :
    flStep x r pw k cont = cont x' r' := by
  unfold flStep; simp only [bNat_eq]; rw [← hx, ← hr]; split_ifs <;> rfl

private theorem flStep_inv {x r m : Nat} (hpos : 0 < x) (hlt : x < 2 ^ (2 * m)) :
    let pw := 2 ^ m
    let x' := if x ≥ pw then x / pw else x
    let r' := if x ≥ pw then r + m else r
    0 < x' ∧ x' < 2 ^ m ∧ 2 ^ r' * x' ≤ 2 ^ r * x ∧ 2 ^ r * x < 2 ^ r' * (x' + 1) := by
  intro pw x' r'
  have hpw_pos : 0 < pw := Nat.pow_pos (by omega)
  by_cases hge : x ≥ pw
  · simp only [x', r', hge, ↓reduceIte]
    have h1 : 0 < x / pw := Nat.div_pos hge hpw_pos
    have h2 : x / pw < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul hpw_pos]
      simpa [pw, ← pow_add, show m + m = 2 * m by omega] using hlt
    have h3 : 2 ^ (r + m) * (x / pw) ≤ 2 ^ r * x := by
      rw [pow_add, mul_assoc]
      exact Nat.mul_le_mul_left _ (by simpa [pw, Nat.mul_comm] using Nat.div_mul_le_self x pw)
    have h4 : 2 ^ r * x < 2 ^ (r + m) * (x / pw + 1) := by
      rw [pow_add, mul_assoc]
      refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.pow_pos (by omega))
      have hdm := Nat.div_add_mod x pw
      have hmd := Nat.mod_lt x hpw_pos
      dsimp only [pw] at hdm hmd ⊢; nlinarith
    exact ⟨h1, h2, h3, h4⟩
  · simp only [x', r', hge, ↓reduceIte]
    refine ⟨hpos, by omega, le_rfl, Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))⟩

theorem fastLog2N_spec {x : Nat} (hx0 : 0 < x) (hx115 : x < 2 ^ 115) :
    2 ^ fastLog2N x ≤ x ∧ x < 2 ^ (fastLog2N x + 1) ∧ fastLog2N x < 115 := by
  have hx128 : x < 2 ^ (2 * 64) :=
    lt_of_lt_of_le hx115 (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 := flStep_inv (r := 0) (m := 64) hx0 hx128
  dsimp only at h1
  set x1 := if x ≥ 2 ^ 64 then x / 2 ^ 64 else x
  set r1 := if x ≥ 2 ^ 64 then 0 + 64 else 0
  have h2 := flStep_inv (r := r1) (m := 32) h1.1 (by simpa using h1.2.1)
  dsimp only at h2
  set x2 := if x1 ≥ 2 ^ 32 then x1 / 2 ^ 32 else x1
  set r2 := if x1 ≥ 2 ^ 32 then r1 + 32 else r1
  have h3 := flStep_inv (r := r2) (m := 16) h2.1 (by simpa using h2.2.1)
  dsimp only at h3
  set x3 := if x2 ≥ 2 ^ 16 then x2 / 2 ^ 16 else x2
  set r3 := if x2 ≥ 2 ^ 16 then r2 + 16 else r2
  have h4 := flStep_inv (r := r3) (m := 8) h3.1 (by simpa using h3.2.1)
  dsimp only at h4
  set x4 := if x3 ≥ 2 ^ 8 then x3 / 2 ^ 8 else x3
  set r4 := if x3 ≥ 2 ^ 8 then r3 + 8 else r3
  have h5 := flStep_inv (r := r4) (m := 4) h4.1 (by simpa using h4.2.1)
  dsimp only at h5
  set x5 := if x4 ≥ 2 ^ 4 then x4 / 2 ^ 4 else x4
  set r5 := if x4 ≥ 2 ^ 4 then r4 + 4 else r4
  have h6 := flStep_inv (r := r5) (m := 2) h5.1 (by simpa using h5.2.1)
  dsimp only at h6
  set x6 := if x5 ≥ 2 ^ 2 then x5 / 2 ^ 2 else x5
  set r6 := if x5 ≥ 2 ^ 2 then r5 + 2 else r5
  have hlo6 : 2 ^ r6 * x6 ≤ x := by
    have := le_trans h6.2.2.1 (le_trans h5.2.2.1 (le_trans h4.2.2.1
      (le_trans h3.2.2.1 (le_trans h2.2.2.1 h1.2.2.1))))
    simpa using this
  have hhi6 : x < 2 ^ r6 * (x6 + 1) := by
    have hlt_chain : ∀ a b c : Nat, a < b → b ≤ c → a < c := fun _ _ _ => lt_of_lt_of_le
    have hx_eq : 2 ^ 0 * x = x := by simp
    have h6' := h6.2.2.2
    have h5' := h5.2.2.2; have h4' := h4.2.2.2
    have h3' := h3.2.2.2; have h2' := h2.2.2.2; have h1' := h1.2.2.2
    have hchain : ∀ {a b p q k : Nat}, a < p * (q + 1) → p * q ≤ b → b < p * (q + 1) →
        True := fun _ _ _ => trivial
    have h5u : 2 ^ r5 * (x5 + 1) ≤ 2 ^ r6 * (x6 + 1) := by
      dsimp only [x6, r6]
      split_ifs with hg
      · rw [pow_add, mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        have := Nat.div_add_mod x5 (2 ^ 2); have := Nat.mod_lt x5 (by norm_num : 0 < 2 ^ 2); omega
      · exact le_rfl
    have h4u : 2 ^ r4 * (x4 + 1) ≤ 2 ^ r5 * (x5 + 1) := by
      dsimp only [x5, r5]
      split_ifs with hg
      · rw [pow_add, mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        have := Nat.div_add_mod x4 (2 ^ 4); have := Nat.mod_lt x4 (by norm_num : 0 < 2 ^ 4); omega
      · exact le_rfl
    have h3u : 2 ^ r3 * (x3 + 1) ≤ 2 ^ r4 * (x4 + 1) := by
      dsimp only [x4, r4]
      split_ifs with hg
      · rw [pow_add, mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        have := Nat.div_add_mod x3 (2 ^ 8); have := Nat.mod_lt x3 (by norm_num : 0 < 2 ^ 8); omega
      · exact le_rfl
    have h2u : 2 ^ r2 * (x2 + 1) ≤ 2 ^ r3 * (x3 + 1) := by
      dsimp only [x3, r3]
      split_ifs with hg
      · rw [pow_add, mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        have := Nat.div_add_mod x2 (2 ^ 16); have := Nat.mod_lt x2 (by norm_num : 0 < 2 ^ 16); omega
      · exact le_rfl
    have h1u : 2 ^ r1 * (x1 + 1) ≤ 2 ^ r2 * (x2 + 1) := by
      dsimp only [x2, r2]
      split_ifs with hg
      · rw [pow_add, mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        have := Nat.div_add_mod x1 (2 ^ 32); have := Nat.mod_lt x1 (by norm_num : 0 < 2 ^ 32); omega
      · exact le_rfl
    rw [← hx_eq]
    exact lt_of_lt_of_le h1' (le_trans h1u (le_trans h2u (le_trans h3u (le_trans h4u h5u))))
  have heq : fastLog2N x = if x6 ≥ 2 then r6 + 1 else r6 := by
    unfold fastLog2N
    have c64 : (18446744073709551616 : Nat) = 2 ^ 64 := by norm_num
    have c32 : (4294967296 : Nat) = 2 ^ 32 := by norm_num
    have c16 : (65536 : Nat) = 2 ^ 16 := by norm_num
    have c8 : (256 : Nat) = 2 ^ 8 := by norm_num
    have c4 : (16 : Nat) = 2 ^ 4 := by norm_num
    have c2 : (4 : Nat) = 2 ^ 2 := by norm_num
    rw [flStep_of (x' := x1) (r' := r1) (by rw [c64]) (by rw [c64]),
        flStep_of (x' := x2) (r' := r2) (by rw [c32]) (by rw [c32]),
        flStep_of (x' := x3) (r' := r3) (by rw [c16]) (by rw [c16]),
        flStep_of (x' := x4) (r' := r4) (by rw [c8]) (by rw [c8]),
        flStep_of (x' := x5) (r' := r5) (by rw [c4]) (by rw [c4]),
        flStep_of (x' := x6) (r' := r6) (by rw [c2]) (by rw [c2])]
  rw [heq]
  have hx6_pos : 0 < x6 := h6.1
  have hx6_lt4 : x6 < 4 := by simpa using h6.2.1
  have hbounds : 2 ^ (if x6 ≥ 2 then r6 + 1 else r6) ≤ x ∧
      x < 2 ^ ((if x6 ≥ 2 then r6 + 1 else r6) + 1) := by
    by_cases h2g : x6 ≥ 2
    · simp only [h2g, ↓reduceIte]
      constructor
      · exact le_trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ h2g) hlo6
      · refine lt_of_lt_of_le hhi6 ?_
        rw [show r6 + 1 + 1 = r6 + 2 by omega, pow_add]
        exact Nat.mul_le_mul_left _ (by omega)
    · simp only [h2g, ↓reduceIte]
      have hx6_1 : x6 = 1 := by omega
      rw [hx6_1] at hlo6 hhi6
      exact ⟨by simpa using hlo6, by simpa [pow_succ] using hhi6⟩
  refine ⟨hbounds.1, hbounds.2, ?_⟩
  by_contra hge
  have h115 : 115 ≤ (if x6 ≥ 2 then r6 + 1 else r6) := by omega
  have hp := Nat.pow_le_pow_right (by omega : 0 < 2) h115
  omega

theorem pow2Fast_eq_pow {k : Nat} (hk : k < 64) : pow2Fast k = 2 ^ k := by
  have h := List.all_eq_true.mp pow2Fast_ok k (List.mem_range.mpr hk)
  exact beq_iff_eq.mp h

theorem logLut_bounds {idx : Nat} (hidx : idx < 64) :
    let c := SCALE_NAT + idx * 70368744177664 + 35184372088832
    ((logLutLoFn idx : ℝ) / S_REAL ≤ Real.log ((c : ℝ) / S_REAL)) ∧
    (Real.log ((c : ℝ) / S_REAL) ≤ (logLutHiFn idx : ℝ) / S_REAL) ∧
    logLutHiFn idx ≤ logLutLoFn idx + 160 := by
  intro c
  have h := List.all_eq_true.mp logLut_ok idx (List.mem_range.mpr hidx)
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hc0 : 0 < c := by dsimp only [c]; unfold SCALE_NAT; omega
  have hc115 : c < 2 ^ 115 := by dsimp only [c]; unfold SCALE_NAT; omega
  have hmem := logNat52_contains hc0 hc115
  unfold FpInterval.contains at hmem
  have hlo : (logLutLoFn idx : ℝ) = ((logNat52 c).lo : ℝ) := by
    have : (Int.ofNat (logLutLoFn idx) : ℝ) = ((logNat52 c).lo : ℝ) := by exact_mod_cast h.1.1
    simpa using this
  have hhi : (logLutHiFn idx : ℝ) = ((logNat52 c).hi : ℝ) := by
    have : (Int.ofNat (logLutHiFn idx) : ℝ) = ((logNat52 c).hi : ℝ) := by exact_mod_cast h.1.2
    simpa using this
  exact ⟨by rw [hlo]; exact hmem.1, by rw [hhi]; exact hmem.2, h.2⟩

private theorem bNat_of {α : Type} {x y : Nat} (h : x = y) (k : Nat → α) :
    bNat x k = k y := by rw [h, bNat_eq]

private theorem nat_ceil_div_le (a b : Nat) (hb : 0 < b) : a ≤ ((a + b - 1) / b) * b := by
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hcomm : ((a + b - 1) / b) * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
  omega

private theorem fastLog_series_bounds (diff sum : Nat) (hsum_pos : 0 < sum) (hdiff_256 : 256 * diff ≤ sum) :
    let yLo := (diff * SCALE_NAT) / sum
    let yHi := yLo + 1
    let y2Lo := (yLo * yLo) / SCALE_NAT
    let y2Hi := (yHi * yHi + SCALE_NAT - 1) / SCALE_NAT
    let t3Lo := (y2Lo * yLo) / (3 * SCALE_NAT)
    let t3Hi := (y2Hi * yHi + 3 * SCALE_NAT - 1) / (3 * SCALE_NAT)
    let t5Lo := (y2Lo * y2Lo * yLo) / (5 * SCALE_NAT * SCALE_NAT)
    let t5Hi := (y2Hi * y2Hi * yHi) / (5 * SCALE_NAT * SCALE_NAT) + 2
    let serLo := 2 * (yLo + t3Lo + t5Lo)
    let serHi := 2 * (yHi + t3Hi + t5Hi)
    let y : ℝ := (diff : ℝ) / (sum : ℝ)
    ((serLo : ℝ) / S_REAL - 2 / S_REAL ≤ Real.log ((1 + y) / (1 - y))) ∧
    (Real.log ((1 + y) / (1 - y)) ≤ (serHi : ℝ) / S_REAL + 2 / S_REAL) ∧
    (serHi ≤ serLo + 18) := by
  intro yLo yHi y2Lo y2Hi t3Lo t3Hi t5Lo t5Hi serLo serHi y
  have hS := S_REAL_pos
  have hSnat_pos : 0 < SCALE_NAT := by unfold SCALE_NAT; omega
  have hy_nn : 0 ≤ y := by dsimp only [y]; positivity
  have hy_le : y ≤ 1 / 256 := by
    dsimp only [y]; rw [div_le_iff₀ (Nat.cast_pos.mpr hsum_pos)]
    have hR : (256 : ℝ) * (diff : ℝ) ≤ (sum : ℝ) := by exact_mod_cast hdiff_256
    linarith
  have hyLo_le : (yLo : ℝ) / S_REAL ≤ y := by
    dsimp only [yLo, y]; rw [div_le_div_iff₀ hS (Nat.cast_pos.mpr hsum_pos)]
    have h1 : ((diff * SCALE_NAT) / sum) * sum ≤ diff * SCALE_NAT := Nat.div_mul_le_self _ _
    have hR : ((((diff * SCALE_NAT) / sum : Nat) : ℝ)) * (sum : ℝ) ≤ (diff : ℝ) * S_REAL := by
      unfold S_REAL; exact_mod_cast h1
    linarith
  have hy_le_hi : y ≤ (yHi : ℝ) / S_REAL := by
    dsimp only [yHi, yLo, y]; rw [div_le_div_iff₀ (Nat.cast_pos.mpr hsum_pos) hS]
    have hdiv := Nat.div_add_mod (diff * SCALE_NAT) sum
    have hmod := Nat.mod_lt (diff * SCALE_NAT) hsum_pos
    have h1 : diff * SCALE_NAT ≤ ((diff * SCALE_NAT) / sum + 1) * sum := by nlinarith
    have hR : (diff : ℝ) * S_REAL ≤ ((((diff * SCALE_NAT) / sum + 1 : Nat) : ℝ)) * (sum : ℝ) := by
      unfold S_REAL; exact_mod_cast h1
    linarith
  have hyLo_cap : yLo ≤ SCALE_NAT / 256 := by
    dsimp only [yLo]; rw [Nat.div_le_iff_le_mul_add_pred hsum_pos]
    have h1 : SCALE_NAT = 256 * (SCALE_NAT / 256) := by unfold SCALE_NAT; norm_num
    nlinarith
  have hy2Lo_le : (y2Lo : ℝ) / S_REAL ≤ y ^ 2 := by
    have h1 : ((y2Lo : ℝ) / S_REAL) ≤ ((yLo : ℝ) / S_REAL) ^ 2 := by
      dsimp only [y2Lo]; rw [sq, div_mul_div_comm, div_le_div_iff₀ hS (by positivity)]
      have hdiv : ((yLo * yLo) / SCALE_NAT) * SCALE_NAT ≤ yLo * yLo := Nat.div_mul_le_self _ _
      have hR : (((yLo * yLo) / SCALE_NAT : Nat) : ℝ) * S_REAL ≤ (yLo : ℝ) * (yLo : ℝ) := by
        unfold S_REAL; exact_mod_cast hdiv
      nlinarith
    exact le_trans h1 (pow_le_pow_left₀ (by positivity) hyLo_le 2)
  have hy2_le_hi : y ^ 2 ≤ (y2Hi : ℝ) / S_REAL := by
    have h1 : ((yHi : ℝ) / S_REAL) ^ 2 ≤ (y2Hi : ℝ) / S_REAL := by
      dsimp only [y2Hi]; rw [sq, div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]
      have hle : yHi * yHi ≤ ((yHi * yHi + SCALE_NAT - 1) / SCALE_NAT) * SCALE_NAT :=
        nat_ceil_div_le (yHi * yHi) SCALE_NAT hSnat_pos
      have hR : (yHi : ℝ) * (yHi : ℝ) ≤ (((yHi * yHi + SCALE_NAT - 1) / SCALE_NAT : Nat) : ℝ) * S_REAL := by
        unfold S_REAL; exact_mod_cast hle
      have hm := mul_le_mul_of_nonneg_right hR hS.le
      linarith
    exact le_trans (pow_le_pow_left₀ hy_nn hy_le_hi 2) h1
  have ht3Lo_le : (t3Lo : ℝ) / S_REAL ≤ y ^ 3 / 3 := by
    have h1 : (t3Lo : ℝ) / S_REAL ≤ ((y2Lo : ℝ) / S_REAL) * ((yLo : ℝ) / S_REAL) / 3 := by
      dsimp only [t3Lo]
      have hdiv : ((y2Lo * yLo) / (3 * SCALE_NAT)) * (3 * SCALE_NAT) ≤ y2Lo * yLo := Nat.div_mul_le_self _ _
      have hR : (((y2Lo * yLo) / (3 * SCALE_NAT) : Nat) : ℝ) * (3 * S_REAL) ≤ (y2Lo : ℝ) * (yLo : ℝ) := by
        unfold S_REAL; exact_mod_cast hdiv
      rw [div_mul_div_comm, div_div, div_le_div_iff₀ hS (by positivity)]; nlinarith
    have h2 : ((y2Lo : ℝ) / S_REAL) * ((yLo : ℝ) / S_REAL) ≤ y ^ 3 := by
      rw [show y ^ 3 = y ^ 2 * y by ring]
      exact mul_le_mul hy2Lo_le hyLo_le (by positivity) (sq_nonneg y)
    exact le_trans h1 (div_le_div_of_nonneg_right h2 (by norm_num))
  have ht3_le_hi : y ^ 3 / 3 ≤ (t3Hi : ℝ) / S_REAL := by
    have h1 : ((y2Hi : ℝ) / S_REAL) * ((yHi : ℝ) / S_REAL) / 3 ≤ (t3Hi : ℝ) / S_REAL := by
      dsimp only [t3Hi]
      have hle : y2Hi * yHi ≤ ((y2Hi * yHi + 3 * SCALE_NAT - 1) / (3 * SCALE_NAT)) * (3 * SCALE_NAT) :=
        nat_ceil_div_le (y2Hi * yHi) (3 * SCALE_NAT) (by omega)
      have hR : (y2Hi : ℝ) * (yHi : ℝ) ≤ (((y2Hi * yHi + 3 * SCALE_NAT - 1) / (3 * SCALE_NAT) : Nat) : ℝ) * (3 * S_REAL) := by
        unfold S_REAL; exact_mod_cast hle
      rw [div_mul_div_comm, div_div, div_le_div_iff₀ (by positivity) hS]
      have hm := mul_le_mul_of_nonneg_right hR hS.le
      linarith
    have h2 : y ^ 3 ≤ ((y2Hi : ℝ) / S_REAL) * ((yHi : ℝ) / S_REAL) := by
      rw [show y ^ 3 = y ^ 2 * y by ring]
      exact mul_le_mul hy2_le_hi hy_le_hi hy_nn (by positivity)
    exact le_trans (div_le_div_of_nonneg_right h2 (by norm_num)) h1
  have ht5Lo_le : (t5Lo : ℝ) / S_REAL ≤ y ^ 5 / 5 := by
    have h1 : (t5Lo : ℝ) / S_REAL ≤ ((y2Lo : ℝ) / S_REAL) ^ 2 * ((yLo : ℝ) / S_REAL) / 5 := by
      dsimp only [t5Lo]
      have hdiv : ((y2Lo * y2Lo * yLo) / (5 * SCALE_NAT * SCALE_NAT)) * (5 * SCALE_NAT * SCALE_NAT) ≤
          y2Lo * y2Lo * yLo := Nat.div_mul_le_self _ _
      have hR : (((y2Lo * y2Lo * yLo) / (5 * SCALE_NAT * SCALE_NAT) : Nat) : ℝ) * (5 * S_REAL * S_REAL) ≤
          (y2Lo : ℝ) * (y2Lo : ℝ) * (yLo : ℝ) := by
        unfold S_REAL; exact_mod_cast hdiv
      rw [sq, div_mul_div_comm, div_mul_div_comm, div_div, div_le_div_iff₀ hS (by positivity)]
      nlinarith
    have h2 : ((y2Lo : ℝ) / S_REAL) ^ 2 * ((yLo : ℝ) / S_REAL) ≤ y ^ 5 := by
      rw [show y ^ 5 = (y ^ 2) ^ 2 * y by ring]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hy2Lo_le 2) hyLo_le (by positivity) (by positivity)
    exact le_trans h1 (div_le_div_of_nonneg_right h2 (by norm_num))
  have ht5_le_hi : y ^ 5 / 5 ≤ (t5Hi : ℝ) / S_REAL := by
    have h1 : ((y2Hi : ℝ) / S_REAL) ^ 2 * ((yHi : ℝ) / S_REAL) / 5 ≤ (t5Hi : ℝ) / S_REAL := by
      dsimp only [t5Hi]
      have hden_pos : 0 < 5 * SCALE_NAT * SCALE_NAT := by unfold SCALE_NAT; positivity
      have hdiv := Nat.div_add_mod (y2Hi * y2Hi * yHi) (5 * SCALE_NAT * SCALE_NAT)
      have hmod := Nat.mod_lt (y2Hi * y2Hi * yHi) hden_pos
      have hle : y2Hi * y2Hi * yHi ≤
          ((y2Hi * y2Hi * yHi) / (5 * SCALE_NAT * SCALE_NAT) + 2) * (5 * SCALE_NAT * SCALE_NAT) := by nlinarith
      have hR : (y2Hi : ℝ) * (y2Hi : ℝ) * (yHi : ℝ) ≤
          ((((y2Hi * y2Hi * yHi) / (5 * SCALE_NAT * SCALE_NAT) + 2 : Nat) : ℝ)) * (5 * S_REAL * S_REAL) := by
        unfold S_REAL; exact_mod_cast hle
      rw [sq, div_mul_div_comm, div_mul_div_comm, div_div, div_le_div_iff₀ (by positivity) hS]
      nlinarith
    have h2 : y ^ 5 ≤ ((y2Hi : ℝ) / S_REAL) ^ 2 * ((yHi : ℝ) / S_REAL) := by
      rw [show y ^ 5 = (y ^ 2) ^ 2 * y by ring]
      exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg y) hy2_le_hi 2) hy_le_hi hy_nn (by positivity)
    exact le_trans (div_le_div_of_nonneg_right h2 (by norm_num)) h1
  have hrem3 := abs_log_ratio_sub_partial_sum (y := y) (by rw [abs_of_nonneg hy_nn]; linarith) 3
  have hsum3 : (2 : ℝ) * ∑ j ∈ Finset.range 3, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) =
      2 * (y + y ^ 3 / 3 + y ^ 5 / 5) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; norm_num
  rw [hsum3] at hrem3
  have htail3 : 2 * |y| ^ (2 * 3 + 1) / (((2 * 3 + 1 : ℕ) : ℝ) * (1 - y ^ 2)) ≤ 1 / S_REAL := by
    rw [abs_of_nonneg hy_nn]
    have h1my2 : (1 - (1 / 256 : ℝ) ^ 2) ≤ 1 - y ^ 2 := by nlinarith
    have hy7 : y ^ 7 ≤ (1 / 256 : ℝ) ^ 7 := pow_le_pow_left₀ hy_nn hy_le 7
    have hd_pos : 0 < (7 : ℝ) * (1 - (1 / 256 : ℝ) ^ 2) := by norm_num
    have hle1 : 2 * y ^ 7 / ((7 : ℝ) * (1 - y ^ 2)) ≤ 2 * (1 / 256 : ℝ) ^ 7 / ((7 : ℝ) * (1 - (1 / 256 : ℝ) ^ 2)) :=
      div_le_div₀ (by positivity) (by linarith) hd_pos (by linarith)
    have hnum : 2 * (1 / 256 : ℝ) ^ 7 / ((7 : ℝ) * (1 - (1 / 256 : ℝ) ^ 2)) ≤ 1 / S_REAL := by
      rw [S_REAL_eq]; norm_num
    simpa using le_trans hle1 hnum
  have hserLo_eq : (serLo : ℝ) / S_REAL = 2 * ((yLo : ℝ) / S_REAL + (t3Lo : ℝ) / S_REAL + (t5Lo : ℝ) / S_REAL) := by
    dsimp only [serLo]; push_cast; ring
  have hserHi_eq : (serHi : ℝ) / S_REAL = 2 * ((yHi : ℝ) / S_REAL + (t3Hi : ℝ) / S_REAL + (t5Hi : ℝ) / S_REAL) := by
    dsimp only [serHi]; push_cast; ring
  rcases abs_le.mp (le_trans hrem3 htail3) with ⟨hL, hR⟩
  have hser_w : serHi ≤ serLo + 18 := by
    have hSval : SCALE_NAT = 4503599627370496 := rfl
    have hyLo_le' : yLo ≤ 17592186044416 := by
      have : SCALE_NAT / 256 = 17592186044416 := by rw [hSval]
      omega
    have hy2_w : y2Hi ≤ y2Lo + 2 := by
      dsimp only [y2Hi, y2Lo, yHi]
      have hexp : (yLo + 1) * (yLo + 1) = yLo * yLo + 2 * yLo + 1 := by ring
      have h1 : (yLo + 1) * (yLo + 1) + SCALE_NAT - 1 ≤ yLo * yLo + 2 * SCALE_NAT := by
        rw [hexp, hSval]; omega
      have h2 : ((yLo + 1) * (yLo + 1) + SCALE_NAT - 1) / SCALE_NAT ≤ (yLo * yLo + 2 * SCALE_NAT) / SCALE_NAT :=
        Nat.div_le_div_right h1
      rw [Nat.add_mul_div_right _ _ hSnat_pos] at h2; omega
    have hy2Lo_cap : y2Lo ≤ 68719476736 := by
      dsimp only [y2Lo]
      have hsq : yLo * yLo ≤ 17592186044416 * 17592186044416 := Nat.mul_le_mul hyLo_le' hyLo_le'
      have h2 : (yLo * yLo) / SCALE_NAT ≤ (17592186044416 * 17592186044416) / SCALE_NAT := Nat.div_le_div_right hsq
      have h3 : (17592186044416 * 17592186044416) / SCALE_NAT = 68719476736 := by rw [hSval]
      omega
    have ht3_w : t3Hi ≤ t3Lo + 2 := by
      dsimp only [t3Hi, t3Lo, yHi]
      have hm1 : y2Hi * (yLo + 1) ≤ (y2Lo + 2) * (yLo + 1) := Nat.mul_le_mul_right _ hy2_w
      have hexp : (y2Lo + 2) * (yLo + 1) = y2Lo * yLo + y2Lo + 2 * yLo + 2 := by ring
      have h1 : y2Hi * (yLo + 1) + 3 * SCALE_NAT - 1 ≤ y2Lo * yLo + 2 * (3 * SCALE_NAT) := by
        rw [hexp] at hm1; rw [hSval] at *; omega
      have h2 : (y2Hi * (yLo + 1) + 3 * SCALE_NAT - 1) / (3 * SCALE_NAT) ≤
          (y2Lo * yLo + 2 * (3 * SCALE_NAT)) / (3 * SCALE_NAT) := Nat.div_le_div_right h1
      rw [Nat.add_mul_div_right _ _ (by omega : 0 < 3 * SCALE_NAT)] at h2; omega
    have ht5_w : t5Hi ≤ t5Lo + 3 := by
      dsimp only [t5Hi, t5Lo, yHi]
      have hden_pos : 0 < 5 * SCALE_NAT * SCALE_NAT := by rw [hSval]; omega
      have hm1 : y2Hi * y2Hi * (yLo + 1) ≤ (y2Lo + 2) * (y2Lo + 2) * (yLo + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hy2_w hy2_w)
      have hexp : (y2Lo + 2) * (y2Lo + 2) * (yLo + 1) =
          y2Lo * y2Lo * yLo + y2Lo * y2Lo + 4 * (y2Lo * (yLo + 1)) + 4 * (yLo + 1) := by ring
      have hb1 : y2Lo * y2Lo ≤ 68719476736 * 68719476736 := Nat.mul_le_mul hy2Lo_cap hy2Lo_cap
      have hb2 : y2Lo * (yLo + 1) ≤ 68719476736 * (17592186044416 + 1) := Nat.mul_le_mul hy2Lo_cap (by omega)
      have h1 : y2Hi * y2Hi * (yLo + 1) ≤ y2Lo * y2Lo * yLo + 1 * (5 * SCALE_NAT * SCALE_NAT) := by
        rw [hexp] at hm1; rw [hSval]; omega
      have h2 : (y2Hi * y2Hi * (yLo + 1)) / (5 * SCALE_NAT * SCALE_NAT) ≤
          (y2Lo * y2Lo * yLo + 1 * (5 * SCALE_NAT * SCALE_NAT)) / (5 * SCALE_NAT * SCALE_NAT) :=
        Nat.div_le_div_right h1
      rw [Nat.add_mul_div_right _ _ hden_pos] at h2; omega
    dsimp only [serHi, serLo, yHi]; omega
  have h1S : 1 / S_REAL ≤ 2 / S_REAL := div_le_div_of_nonneg_right (by norm_num) hS.le
  exact ⟨by linarith, by linarith, hser_w⟩

private theorem fastLogNat52_core {x : Nat} (hx0 : 0 < x) (hx115 : x < 2 ^ 115) :
    (fastLogNat52 x).contains (Real.log ((x : ℝ) / S_REAL)) ∧
    (((fastLogNat52 x).hi : ℝ) - ((fastLogNat52 x).lo : ℝ) ≤
      185 + ((if (Int.ofNat (fastLog2N x) - 52) ≥ 0 then (Int.ofNat (fastLog2N x) - 52)
              else -(Int.ofNat (fastLog2N x) - 52) : Int) : ℝ)) := by
  have hS := S_REAL_pos
  have hxne : (x == 0) = false := beq_false_of_ne (by omega)
  rcases fastLog2N_spec hx0 hx115 with ⟨hb_lo, hb_hi, hb_lt115⟩
  let b := fastLog2N x
  have hqDen_eq : (if b ≥ 52 then pow2Fast (b - 52) else 1) = if b ≥ 52 then 2 ^ (b - 52) else 1 := by
    split_ifs with h
    · exact pow2Fast_eq_pow (by omega)
    · rfl
  have hqMul_eq : (if b ≥ 52 then 1 else pow2Fast (52 - b)) = if b ≥ 52 then 1 else 2 ^ (52 - b) := by
    split_ifs with h
    · rfl
    · exact pow2Fast_eq_pow (by omega)
  let qDen := if b ≥ 52 then pow2Fast (b - 52) else 1
  let qMul := if b ≥ 52 then 1 else pow2Fast (52 - b)
  have hqDen_pos : 0 < qDen := by dsimp only [qDen]; rw [hqDen_eq]; split_ifs <;> positivity
  have hqMul_pos : 0 < qMul := by dsimp only [qMul]; rw [hqMul_eq]; split_ifs <;> positivity
  let m := if b ≥ 52 then x / qDen else x * qMul
  have hm_bounds : SCALE_NAT ≤ m ∧ m < 2 * SCALE_NAT := by
    have hS52 : SCALE_NAT = 2 ^ 52 := by unfold SCALE_NAT; norm_num
    dsimp only [m, qDen, qMul]; rw [hqDen_eq, hqMul_eq]
    by_cases hge : b ≥ 52
    · simp only [hge, ↓reduceIte]
      have hpow1 : 2 ^ 52 * 2 ^ (b - 52) = 2 ^ b := by rw [← pow_add]; congr 1; omega
      have hpow2 : 2 * 2 ^ 52 * 2 ^ (b - 52) = 2 ^ (b + 1) := by
        rw [mul_assoc, ← pow_add, show 52 + (b - 52) = b by omega, pow_succ'];
      constructor
      · rw [hS52, Nat.le_div_iff_mul_le (Nat.pow_pos (by omega)), hpow1]; exact hb_lo
      · rw [hS52, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), hpow2]; exact hb_hi
    · simp only [hge, ↓reduceIte]
      have hpow1 : 2 ^ b * 2 ^ (52 - b) = 2 ^ 52 := by rw [← pow_add]; congr 1; omega
      have hpow2 : 2 ^ (b + 1) * 2 ^ (52 - b) = 2 * 2 ^ 52 := by
        rw [pow_succ', mul_assoc, hpow1]
      constructor
      · rw [hS52, ← hpow1]; exact Nat.mul_le_mul_right _ hb_lo
      · rw [hS52, ← hpow2]; exact Nat.mul_lt_mul_of_pos_right hb_hi (Nat.pow_pos (by omega))
  let idx := (m - SCALE_NAT) / 70368744177664
  have hidx_lt : idx < 64 := by
    dsimp only [idx]; have hS64 : SCALE_NAT = 64 * 70368744177664 := by unfold SCALE_NAT; norm_num
    omega
  let c := SCALE_NAT + idx * 70368744177664 + 35184372088832
  let xs := x * qMul
  let cs := c * qDen
  have hxs_pos : 0 < xs := Nat.mul_pos hx0 hqMul_pos
  have hcs_pos : 0 < cs := Nat.mul_pos (by dsimp only [c]; unfold SCALE_NAT; omega) hqDen_pos
  have hxs_m : m * qDen ≤ xs ∧ xs < (m + 1) * qDen := by
    dsimp only [xs, m, qDen, qMul]; rw [hqDen_eq, hqMul_eq]
    by_cases hge : b ≥ 52
    · simp only [hge, ↓reduceIte, mul_one]
      have hdiv := Nat.div_add_mod x (2 ^ (b - 52))
      have hmod := Nat.mod_lt x (Nat.pow_pos (by omega) : 0 < 2 ^ (b - 52))
      constructor
      · simpa [Nat.mul_comm] using Nat.div_mul_le_self x (2 ^ (b - 52))
      · nlinarith
    · simp only [hge, ↓reduceIte, mul_one]; omega
  have hm_c : c - 35184372088832 ≤ m ∧ m + 1 ≤ c + 35184372088832 := by
    dsimp only [c, idx]
    have hdm := Nat.div_add_mod (m - SCALE_NAT) 70368744177664
    have hmd := Nat.mod_lt (m - SCALE_NAT) (by norm_num : 0 < 70368744177664)
    omega
  let diff := if xs ≥ cs then xs - cs else cs - xs
  let sum := xs + cs
  have hsum_pos : 0 < sum := by dsimp only [sum]; omega
  have hdiff_le : diff ≤ 35184372088832 * qDen := by
    dsimp only [diff, cs]
    split_ifs with h
    · have h1 : xs ≤ (c + 35184372088832) * qDen := by
        have := Nat.mul_le_mul_right qDen hm_c.2; omega
      have h2 : (c + 35184372088832) * qDen = c * qDen + 35184372088832 * qDen := by ring
      omega
    · have h1 : (c - 35184372088832) * qDen ≤ xs := le_trans (Nat.mul_le_mul_right qDen hm_c.1) hxs_m.1
      have h2 : (c - 35184372088832) * qDen + 35184372088832 * qDen = c * qDen := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by dsimp only [c]; unfold SCALE_NAT; omega)]
      omega
  have hsum_ge : 2 * SCALE_NAT * qDen ≤ sum := by
    have h1 : SCALE_NAT * qDen ≤ xs := le_trans (Nat.mul_le_mul_right qDen hm_bounds.1) hxs_m.1
    have h2 : SCALE_NAT * qDen ≤ cs := Nat.mul_le_mul_right qDen (by dsimp only [c]; omega)
    dsimp only [sum]; linarith
  have hdiff_256 : 256 * diff ≤ sum := by
    have h1 : 256 * (35184372088832 * qDen) = 2 * SCALE_NAT * qDen := by unfold SCALE_NAT; ring
    have h2 : 256 * diff ≤ 256 * (35184372088832 * qDen) := Nat.mul_le_mul_left 256 hdiff_le
    omega
  let yLo := (diff * SCALE_NAT) / sum
  let yHi := yLo + 1
  let y2Lo := (yLo * yLo) / SCALE_NAT
  let y2Hi := (yHi * yHi + SCALE_NAT - 1) / SCALE_NAT
  let t3Lo := (y2Lo * yLo) / (3 * SCALE_NAT)
  let t3Hi := (y2Hi * yHi + 3 * SCALE_NAT - 1) / (3 * SCALE_NAT)
  let t5Lo := (y2Lo * y2Lo * yLo) / (5 * SCALE_NAT * SCALE_NAT)
  let t5Hi := (y2Hi * y2Hi * yHi) / (5 * SCALE_NAT * SCALE_NAT) + 2
  let serLo := 2 * (yLo + t3Lo + t5Lo)
  let serHi := 2 * (yHi + t3Hi + t5Hi)
  let e : Int := Int.ofNat b - 52
  let bLo := Int.ofNat (logLutLoFn idx) + (if e ≥ 0 then e * ln2Lo52 else e * ln2Hi52)
  let bHi := Int.ofNat (logLutHiFn idx) + (if e ≥ 0 then e * ln2Hi52 else e * ln2Lo52)
  have hfl_eq : fastLogNat52 x =
      if xs ≥ cs then ⟨bLo + Int.ofNat serLo - 2, bHi + Int.ofNat serHi + 2⟩
      else ⟨bLo - Int.ofNat serHi - 2, bHi - Int.ofNat serLo + 2⟩ := by
    unfold fastLogNat52
    simp only [hxne, Bool.false_eq_true, ↓reduceIte]
    rw [bNat_of (y := b) rfl, bNat_of (y := qDen) rfl, bNat_of (y := qMul) rfl,
        bNat_of (y := m) rfl, bNat_of (y := idx) rfl, bNat_of (y := c) rfl,
        bNat_of (y := xs) rfl, bNat_of (y := cs) rfl, bNat_of (y := diff) rfl,
        bNat_of (y := sum) rfl, bNat_of (y := yLo) rfl, bNat_of (y := yHi) rfl,
        bNat_of (y := y2Lo) rfl, bNat_of (y := y2Hi) rfl, bNat_of (y := t3Lo) rfl,
        bNat_of (y := t3Hi) rfl, bNat_of (y := t5Lo) rfl, bNat_of (y := t5Hi) rfl,
        bNat_of (y := serLo) rfl, bNat_of (y := serHi) rfl]
  rw [hfl_eq]
  rcases fastLog_series_bounds diff sum hsum_pos hdiff_256 with ⟨hlog_y_lo, hlog_y_hi, hser_w⟩
  let y : ℝ := (diff : ℝ) / (sum : ℝ)
  have hlog_y_bds : (serLo : ℝ) / S_REAL - 2 / S_REAL ≤ Real.log ((1 + y) / (1 - y)) ∧
      Real.log ((1 + y) / (1 - y)) ≤ (serHi : ℝ) / S_REAL + 2 / S_REAL := ⟨hlog_y_lo, hlog_y_hi⟩
  have hlog_decomp : Real.log ((x : ℝ) / S_REAL) =
      Real.log ((c : ℝ) / S_REAL) + (e : ℝ) * Real.log 2 + Real.log ((xs : ℝ) / (cs : ℝ)) := by
    have hxsR : (0 : ℝ) < (xs : ℝ) := Nat.cast_pos.mpr hxs_pos
    have hcsR : (0 : ℝ) < (cs : ℝ) := Nat.cast_pos.mpr hcs_pos
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by dsimp only [c]; unfold SCALE_NAT; omega)
    have hprod : (x : ℝ) / S_REAL = ((c : ℝ) / S_REAL) * ((2 : ℝ) ^ e) * ((xs : ℝ) / (cs : ℝ)) := by
      dsimp only [xs, cs, qMul, qDen, e]; rw [hqMul_eq, hqDen_eq]
      by_cases hge : b ≥ 52
      · simp only [hge, ↓reduceIte, mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have he_eq : (Int.ofNat b - 52 : Int) = ((b - 52 : Nat) : Int) := by
          rw [Int.ofNat_eq_natCast]; omega
        rw [he_eq, zpow_natCast]; field_simp [hS.ne', hcR.ne', (show (2 : ℝ) ^ (b - 52) ≠ 0 by positivity)]
      · simp only [hge, ↓reduceIte, mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have he_eq : (Int.ofNat b - 52 : Int) = -((52 - b : Nat) : Int) := by
          rw [Int.ofNat_eq_natCast]; omega
        rw [he_eq, zpow_neg, zpow_natCast]
        field_simp [hS.ne', hcR.ne', (show (2 : ℝ) ^ (52 - b) ≠ 0 by positivity)]
    rw [hprod, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_zpow]
  have hratio_eq : Real.log ((xs : ℝ) / (cs : ℝ)) =
      if xs ≥ cs then Real.log ((1 + y) / (1 - y)) else -Real.log ((1 + y) / (1 - y)) := by
    have hxsR : (0 : ℝ) < (xs : ℝ) := Nat.cast_pos.mpr hxs_pos
    have hcsR : (0 : ℝ) < (cs : ℝ) := Nat.cast_pos.mpr hcs_pos
    have hsumR : (sum : ℝ) = (xs : ℝ) + (cs : ℝ) := by dsimp only [sum]; push_cast; rfl
    have hsum_ne : (sum : ℝ) ≠ 0 := by positivity
    by_cases hpos : xs ≥ cs
    · simp only [hpos, ↓reduceIte]
      have hdiffR : (diff : ℝ) = (xs : ℝ) - (cs : ℝ) := by
        dsimp only [diff]; simp only [hpos, ↓reduceIte]; exact Nat.cast_sub hpos
      have h1 : (1 + y) / (1 - y) = (xs : ℝ) / (cs : ℝ) := by
        dsimp only [y]; rw [hdiffR, hsumR]; field_simp [hcsR.ne', (show (xs : ℝ) + (cs : ℝ) ≠ 0 by positivity)]; ring
      rw [h1]
    · simp only [hpos, ↓reduceIte]
      have hdiffR : (diff : ℝ) = (cs : ℝ) - (xs : ℝ) := by
        dsimp only [diff]; simp only [hpos, ↓reduceIte]; exact Nat.cast_sub (by omega)
      have h1 : (1 + y) / (1 - y) = (cs : ℝ) / (xs : ℝ) := by
        dsimp only [y]; rw [hdiffR, hsumR]
        have hne1 : (1 : ℝ) - ((cs : ℝ) - (xs : ℝ)) / ((xs : ℝ) + (cs : ℝ)) ≠ 0 := by
          have heq : 1 - ((cs : ℝ) - (xs : ℝ)) / ((xs : ℝ) + (cs : ℝ)) = 2 * (xs : ℝ) / ((xs : ℝ) + (cs : ℝ)) := by
            field_simp [hsum_ne]; ring
          rw [heq]; positivity
        rw [div_eq_div_iff hne1 hxsR.ne']; field_simp [hsum_ne]; ring
      rw [h1, ← Real.log_inv, inv_div]
  rcases logLut_bounds hidx_lt with ⟨hlut_lo, hlut_hi, hlut_w⟩
  have hln2 := log_two_mem_52
  have heln_bds :
      (((if e ≥ 0 then e * ln2Lo52 else e * ln2Hi52 : Int) : ℝ) / S_REAL ≤ (e : ℝ) * Real.log 2) ∧
      ((e : ℝ) * Real.log 2 ≤ ((if e ≥ 0 then e * ln2Hi52 else e * ln2Lo52 : Int) : ℝ) / S_REAL) ∧
      (((if e ≥ 0 then e * ln2Hi52 else e * ln2Lo52 : Int) : ℝ) -
        ((if e ≥ 0 then e * ln2Lo52 else e * ln2Hi52 : Int) : ℝ) =
        ((if e ≥ 0 then e else -e : Int) : ℝ)) := by
    by_cases he0 : e ≥ 0
    · simp only [he0, ↓reduceIte]
      have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he0
      refine ⟨?_, ?_, ?_⟩
      · rw [Int.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hln2.1.le heR
      · rw [Int.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hln2.2.le heR
      · push_cast; unfold ln2Hi52 ln2Lo52; ring
    · simp only [he0, ↓reduceIte]
      have heR : (e : ℝ) ≤ 0 := by exact_mod_cast (show e ≤ 0 by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [Int.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonpos_left hln2.2.le heR
      · rw [Int.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonpos_left hln2.1.le heR
      · push_cast; unfold ln2Hi52 ln2Lo52; ring
  constructor
  · unfold FpInterval.contains
    by_cases hpos : xs ≥ cs
    · simp only [hpos, ↓reduceIte] at hratio_eq ⊢
      dsimp only [bLo, bHi]
      simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
      rw [sub_div, add_div, add_div, add_div, add_div, add_div, hlog_decomp, hratio_eq]
      exact ⟨by linarith [hlut_lo, heln_bds.1, hlog_y_bds.1], by linarith [hlut_hi, heln_bds.2.1, hlog_y_bds.2]⟩
    · simp only [hpos, ↓reduceIte] at hratio_eq ⊢
      dsimp only [bLo, bHi]
      simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
      rw [sub_div, sub_div, add_div, add_div, sub_div, add_div, hlog_decomp, hratio_eq]
      exact ⟨by linarith [hlut_lo, heln_bds.1, hlog_y_bds.2], by linarith [hlut_hi, heln_bds.2.1, hlog_y_bds.1]⟩
  · have hlut_wR : (logLutHiFn idx : ℝ) - (logLutLoFn idx : ℝ) ≤ 160 := by
      have : (logLutHiFn idx : ℝ) ≤ (logLutLoFn idx : ℝ) + 160 := by exact_mod_cast hlut_w
      linarith
    have hser_wR : (serHi : ℝ) - (serLo : ℝ) ≤ 18 := by
      have : (serHi : ℝ) ≤ (serLo : ℝ) + 18 := by exact_mod_cast hser_w
      linarith
    have heln_w := heln_bds.2.2
    dsimp only [e, b] at heln_w
    simp only [Int.ofNat_eq_natCast] at heln_w
    by_cases hpos : xs ≥ cs
    · simp only [hpos, ↓reduceIte]; dsimp only [bLo, bHi, e, b]
      simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
      linarith [hlut_wR, heln_w, hser_wR]
    · simp only [hpos, ↓reduceIte]; dsimp only [bLo, bHi, e, b]
      simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
      linarith [hlut_wR, heln_w, hser_wR]

theorem fastLogNat52_contains {x : Nat} (hx0 : 0 < x) (hx115 : x < 2 ^ 115) :
    (fastLogNat52 x).contains (Real.log ((x : ℝ) / S_REAL)) :=
  (fastLogNat52_core hx0 hx115).1

theorem fastLogNat52_mid_err {x : Nat} (hx1 : (3 * SCALE_NAT) >>> 2 ≤ x) (hx2 : x < 3 * SCALE_NAT) :
    let l := fastLogNat52 x
    |(intDivFloor (l.lo + l.hi) 2 : ℝ) / S_REAL - Real.log ((x : ℝ) / S_REAL)| ≤ 200 / S_REAL := by
  intro l
  have hS := S_REAL_pos
  have hx0 : 0 < x := by
    have : (3 * SCALE_NAT) >>> 2 = 3377699720527872 := rfl
    omega
  have hx115 : x < 2 ^ 115 := by
    have : 3 * SCALE_NAT < 2 ^ 115 := by unfold SCALE_NAT; norm_num
    omega
  rcases fastLogNat52_core hx0 hx115 with ⟨hmem, hw⟩
  rcases fastLog2N_spec hx0 hx115 with ⟨hb_lo, hb_hi, _⟩
  have hb_range : 51 ≤ fastLog2N x ∧ fastLog2N x ≤ 53 := by
    have h51 : 2 ^ 51 ≤ (3 * SCALE_NAT) >>> 2 := by unfold SCALE_NAT; norm_num
    have h54 : 3 * SCALE_NAT ≤ 2 ^ 54 := by unfold SCALE_NAT; norm_num
    constructor
    · by_contra hlt
      have : fastLog2N x + 1 ≤ 51 := by omega
      have := Nat.pow_le_pow_right (by omega : 0 < 2) this
      omega
    · by_contra hgt
      have : 54 ≤ fastLog2N x := by omega
      have := Nat.pow_le_pow_right (by omega : 0 < 2) this
      omega
  have he_abs : ((if (Int.ofNat (fastLog2N x) - 52) ≥ 0 then (Int.ofNat (fastLog2N x) - 52)
      else -(Int.ofNat (fastLog2N x) - 52) : Int) : ℝ) ≤ 2 := by
    have hZ : (if (Int.ofNat (fastLog2N x) - 52) ≥ 0 then (Int.ofNat (fastLog2N x) - 52)
        else -(Int.ofNat (fastLog2N x) - 52)) ≤ 2 := by
      simp only [Int.ofNat_eq_natCast]; omega
    exact_mod_cast hZ
  have hwidth : (l.hi : ℝ) - (l.lo : ℝ) ≤ 300 := by dsimp only [l]; linarith
  have hfl : |(intDivFloor (l.lo + l.hi) 2 : ℝ) / S_REAL - ((l.lo : ℝ) + (l.hi : ℝ)) / (2 * S_REAL)| ≤ 1 / S_REAL := by
    have hbd := intDivFloor_bounds (l.lo + l.hi) (b := 2) (by omega)
    have h1 : (((intDivFloor (l.lo + l.hi) 2 * 2 : Int) : ℝ)) ≤ ((l.lo + l.hi : Int) : ℝ) := by exact_mod_cast hbd.1
    have h2 : ((l.lo + l.hi : Int) : ℝ) < ((((intDivFloor (l.lo + l.hi) 2 + 1) * 2 : Int) : ℝ)) := by exact_mod_cast hbd.2
    push_cast at h1 h2
    have hq1 : (intDivFloor (l.lo + l.hi) 2 : ℝ) ≤ ((l.lo : ℝ) + (l.hi : ℝ)) / 2 := by linarith
    have hq2 : ((l.lo : ℝ) + (l.hi : ℝ)) / 2 - 1 < (intDivFloor (l.lo + l.hi) 2 : ℝ) := by linarith
    rw [abs_le]
    have hdiv1 := (div_le_div_iff_of_pos_right hS).mpr hq1
    have hdiv2 := (div_lt_div_iff_of_pos_right hS).mpr hq2
    rw [div_div] at hdiv1; rw [sub_div, div_div] at hdiv2
    exact ⟨by linarith, by linarith⟩
  have hmid : ((l.lo : ℝ) + (l.hi : ℝ)) / (2 * S_REAL) - Real.log ((x : ℝ) / S_REAL) ∈
      Set.Icc (-(150 / S_REAL)) (150 / S_REAL) := by
    have h1 := hmem.1; have h2 := hmem.2
    have heq1 : ((l.lo : ℝ) + (l.hi : ℝ)) / (2 * S_REAL) = ((l.lo : ℝ) / S_REAL + (l.hi : ℝ) / S_REAL) / 2 := by ring
    have hw_div : ((l.hi : ℝ) - (l.lo : ℝ)) / (2 * S_REAL) ≤ 150 / S_REAL := by
      have := div_le_div_of_nonneg_right hwidth (by positivity : (0 : ℝ) ≤ 2 * S_REAL)
      linarith [show (300 : ℝ) / (2 * S_REAL) = 150 / S_REAL by ring]
    have hsub_div : ((l.hi : ℝ) / S_REAL - (l.lo : ℝ) / S_REAL) / 2 = ((l.hi : ℝ) - (l.lo : ℝ)) / (2 * S_REAL) := by ring
    rw [heq1]; exact ⟨by linarith, by linarith⟩
  have hmid_abs : |((l.lo : ℝ) + (l.hi : ℝ)) / (2 * S_REAL) - Real.log ((x : ℝ) / S_REAL)| ≤ 150 / S_REAL :=
    abs_le.mpr hmid
  have htri : (intDivFloor (l.lo + l.hi) 2 : ℝ) / S_REAL - Real.log ((x : ℝ) / S_REAL) =
      ((intDivFloor (l.lo + l.hi) 2 : ℝ) / S_REAL - ((l.lo : ℝ) + (l.hi : ℝ)) / (2 * S_REAL)) +
      (((l.lo : ℝ) + (l.hi : ℝ)) / (2 * S_REAL) - Real.log ((x : ℝ) / S_REAL)) := by ring
  rw [htri]
  have h151 : 1 / S_REAL + 150 / S_REAL ≤ 200 / S_REAL := by
    have := div_le_div_of_nonneg_right (by norm_num : (151 : ℝ) ≤ 200) hS.le
    linarith [show 1 / S_REAL + 150 / S_REAL = 151 / S_REAL by ring]
  exact le_trans (abs_add_le _ _) (by linarith)

end ZhangZagierC82a
