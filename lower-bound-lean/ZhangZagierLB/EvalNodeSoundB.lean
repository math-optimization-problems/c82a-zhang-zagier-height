module

public import ZhangZagierLB.BlockCertSoundB

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


private theorem le_chooseDepthAux : ∀ (fuel d rHi : Nat), d ≤ 12 → d ≤ chooseDepthAux fuel d rHi
  | 0, _, _, hd => by simpa [chooseDepthAux] using hd
  | fuel + 1, d, rHi, hd => by
      simp only [chooseDepthAux]
      split_ifs
      · omega
      · exact le_refl d
      · exact le_trans (Nat.le_succ d) (le_chooseDepthAux fuel (d + 1) rHi (by omega))
      · omega

theorem estrin_p2_sound {u : ℂ} (hu1 : ‖u‖ ≤ 1) {ux uy : Int} {e0 : ℝ}
    (he0 : 0 ≤ e0) (he_hi : e0 ≤ 3200 / S_REAL) (hu_err : ‖toC (ux, uy) - u‖ ≤ e0)
    {rHi : Nat} (hur : ‖u‖ ≤ (rHi : ℝ) / S_REAL) :
    let d := chooseDepthAux 7 5 rHi
    let res := evalBlock32Pair d ux uy
    let v := res.1
    let dv := res.2
    ‖toC (fpComplexMul ux uy v.1 v.2) - trigPoly certA 4095 u‖ ≤ 150 * e0 + 20000 / S_REAL ∧
    ‖toC dv - ∑ k ∈ Finset.Icc 1 4095, (certA k : ℂ) * u ^ (k - 1)‖ ≤ 2100 * e0 + 2020000 / S_REAL := by
  have hS := S_REAL_pos
  set d := chooseDepthAux 7 5 rHi
  set res := evalBlock32Pair d ux uy
  set v := res.1
  set dv := res.2
  have hch := chooseDepthAux_sound 7 5 rHi (by omega) (by omega) hu1 hur
  dsimp only at hch
  have hd1 : 5 ≤ d := le_chooseDepthAux 7 5 rHi (by omega)
  have hd2 : d ≤ 12 := hch.2.1
  have hblk := evalBlock32Pair_sound hd1 hd2 hu1 he0 he_hi hu_err
  dsimp only at hblk
  let bVal : Nat → ℝ := fun m => if m < 4095 then certA (m + 1) / ((m + 1 : Nat) : ℝ) else 0
  let bDer : Nat → ℝ := fun m => if m < 4095 then certA (m + 1) else 0
  have h2d_le_nat : 2 ^ d ≤ 4096 := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hd2; norm_num at this; exact this
  have h2d_le : (2 : ℝ) ^ d ≤ 4096 := by exact_mod_cast h2d_le_nat
  have hbVal_approx : ∀ m < 2 ^ d, |((DyadicVec.get 12 aVal52Lit m : Int) : ℝ) / S_REAL - bVal m| ≤ 1 / S_REAL := by
    intro m hm
    rw [aVal52Lit_eq]
    have hm4096 : m < 4096 := lt_of_lt_of_le hm h2d_le_nat
    by_cases hm4095 : m < 4095
    · simp only [bVal, hm4095, ↓reduceIte]
      unfold aVal52Vec
      rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec m hm4096, zero_add, certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega]
      have h := intDivFloor_approx_real (DyadicVec.get 12 aShiftVec m * SCALE_INT) (b := certDenom * (m + 1)) (by unfold certDenom; positivity)
      have hrew : ((DyadicVec.get 12 aShiftVec m * SCALE_INT : Int) : ℝ) / (((certDenom * (m + 1) : Nat) : ℝ) * S_REAL) =
          ((DyadicVec.get 12 aShiftVec m : Int) : ℝ) / (certDenom : ℝ) / ((m + 1 : Nat) : ℝ) := by
        push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num, show ((m + 1 : Nat) : ℝ) ≠ 0 by positivity]
      rwa [hrew] at h
    · simp only [bVal, hm4095, ↓reduceIte, sub_zero]
      unfold aVal52Vec
      rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec m hm4096, zero_add, aShiftVec_tail_zero m (by omega) hm4096]
      simp [intDivFloor]; positivity
  have hbDer_approx : ∀ m < 2 ^ d, |((DyadicVec.get 12 aDer52Lit m : Int) : ℝ) / S_REAL - bDer m| ≤ 1 / S_REAL := by
    intro m hm
    rw [aDer52Lit_eq]
    have hm4096 : m < 4096 := lt_of_lt_of_le hm h2d_le_nat
    by_cases hm4095 : m < 4095
    · simp only [bDer, hm4095, ↓reduceIte]
      unfold aDer52Vec
      rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec m hm4096, certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega]
      have h := intDivFloor_approx_real (DyadicVec.get 12 aShiftVec m * SCALE_INT) (b := certDenom) (by unfold certDenom; positivity)
      have hrew : ((DyadicVec.get 12 aShiftVec m * SCALE_INT : Int) : ℝ) / (((certDenom : Nat) : ℝ) * S_REAL) =
          ((DyadicVec.get 12 aShiftVec m : Int) : ℝ) / (certDenom : ℝ) := by
        push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num]
      rwa [hrew] at h
    · simp only [bDer, hm4095, ↓reduceIte, sub_zero]
      unfold aDer52Vec
      rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec m hm4096, aShiftVec_tail_zero m (by omega) hm4096]
      simp [intDivFloor]; positivity
  have hL1_val : ∑ m ∈ Finset.range (2 ^ d), |bVal m| ≤ 7 / 100 := by
    have h1 : ∑ m ∈ Finset.range (2 ^ d), |bVal m| ≤ ∑ m ∈ Finset.range 4095, |certA (m + 1) / ((m + 1 : Nat) : ℝ)| := by
      have hsub1 : ∑ m ∈ Finset.range (min (2 ^ d) 4095), |bVal m| = ∑ m ∈ Finset.range (2 ^ d), |bVal m| := by
        refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_left _ _)))
          (fun m hm hnot => ?_)
        have hm4095 : ¬(m < 4095) := by
          have hm' := Finset.mem_range.mp hm
          intro h; exact hnot (Finset.mem_range.mpr (lt_min hm' h))
        simp [bVal, hm4095]
      have hsub2 : ∑ m ∈ Finset.range (min (2 ^ d) 4095), |bVal m| =
          ∑ m ∈ Finset.range (min (2 ^ d) 4095), |certA (m + 1) / ((m + 1 : Nat) : ℝ)| := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm4095 : m < 4095 := lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_right _ _)
        simp [bVal, hm4095]
      rw [← hsub1, hsub2]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_right _ _)))
        (fun _ _ _ => abs_nonneg _)
    have hbij : ∑ m ∈ Finset.range 4095, |certA (m + 1) / ((m + 1 : Nat) : ℝ)| = ∑ k ∈ Finset.Icc 1 4095, |certA k / (k : ℝ)| := by
      refine Finset.sum_bij (fun m _ => m + 1) (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun _ _ => rfl)
    linarith [l1_p1_bound]
  have hsplit_head_tail : ∀ (F : Nat → ℂ),
      ∑ k ∈ Finset.Icc 1 4095, F k =
        (∑ m ∈ Finset.range (2 ^ d), (if m < 4095 then F (m + 1) else 0)) +
        ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, F k := fun F => by
    have hdisj : Disjoint (Finset.Icc 1 (min (2 ^ d) 4095)) (Finset.Icc (2 ^ d + 1) 4095) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have h1 := (Finset.mem_Icc.mp hk1).2; have h2 := (Finset.mem_Icc.mp hk2).1
      have hle : min (2 ^ d) 4095 ≤ 2 ^ d := Nat.min_le_left _ _
      omega
    have hunion : Finset.Icc 1 4095 = Finset.Icc 1 (min (2 ^ d) 4095) ∪ Finset.Icc (2 ^ d + 1) 4095 := by
      have h2d_pos : 0 < 2 ^ d := Nat.pow_pos (by omega)
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]
      by_cases h2d : 2 ^ d ≤ 4095
      · rw [Nat.min_eq_left h2d]; omega
      · rw [Nat.min_eq_right (le_of_not_ge h2d)]; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    have hsub1 : ∑ m ∈ Finset.range (min (2 ^ d) 4095), (if m < 4095 then F (m + 1) else 0) =
        ∑ m ∈ Finset.range (2 ^ d), (if m < 4095 then F (m + 1) else 0) := by
      refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_left _ _)))
        (fun m hm hnot => ?_)
      have hm4095 : ¬(m < 4095) := by
        have hm' := Finset.mem_range.mp hm
        intro h; exact hnot (Finset.mem_range.mpr (lt_min hm' h))
      simp [hm4095]
    have hsub2 : ∑ m ∈ Finset.range (min (2 ^ d) 4095), (if m < 4095 then F (m + 1) else 0) =
        ∑ m ∈ Finset.range (min (2 ^ d) 4095), F (m + 1) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm4095 : m < 4095 := lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_right _ _)
      simp [hm4095]
    rw [← hsub1, hsub2]
    refine Finset.sum_bij (fun k _ => k - 1)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k1 hk1 k2 hk2 h => by have h1 := Finset.mem_Icc.mp hk1; have h2 := Finset.mem_Icc.mp hk2; omega)
      (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
      (fun k hk => by have := Finset.mem_Icc.mp hk; rw [show k - 1 + 1 = k by omega])
  constructor
  · set Shead : ℂ := ∑ m ∈ Finset.range (2 ^ d), (bVal m : ℂ) * u ^ m
    have hcoeff_err : ‖(∑ m ∈ Finset.range (2 ^ d), (((DyadicVec.get 12 aVal52Lit m : Int) : ℂ) / S_REAL) * u ^ m) - Shead‖ ≤ 4096 / S_REAL := by
      dsimp only [Shead]; rw [← Finset.sum_sub_distrib]
      refine le_trans (norm_sum_le _ _) ?_
      have hs : ∑ m ∈ Finset.range (2 ^ d), ‖(((DyadicVec.get 12 aVal52Lit m : Int) : ℂ) / S_REAL) * u ^ m - (bVal m : ℂ) * u ^ m‖ ≤
          ∑ _m ∈ Finset.range (2 ^ d), (1 / S_REAL) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [← sub_mul, norm_mul, norm_pow]
        have h1 : ‖(((DyadicVec.get 12 aVal52Lit m : Int) : ℂ) / S_REAL) - (bVal m : ℂ)‖ ≤ 1 / S_REAL := by
          have hof : (((DyadicVec.get 12 aVal52Lit m : Int) : ℂ) / S_REAL) - (bVal m : ℂ) =
              ((((DyadicVec.get 12 aVal52Lit m : Int) : ℝ) / S_REAL - bVal m : ℝ) : ℂ) := by push_cast; rfl
          rw [hof, Complex.norm_real, Real.norm_eq_abs]; exact hbVal_approx m (Finset.mem_range.mp hm)
        exact le_trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg u) hu1) (norm_nonneg _)) (by linarith)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
      have hmul : (2 : ℝ) ^ d * (1 / S_REAL) ≤ 4096 / S_REAL := by
        have := mul_le_mul_of_nonneg_right h2d_le (show (0 : ℝ) ≤ 1 / S_REAL by positivity)
        linarith [show (4096 : ℝ) * (1 / S_REAL) = 4096 / S_REAL by ring]
      linarith
    have hv_err : ‖toC v - Shead‖ ≤ 10 * e0 + 8096 / S_REAL := by
      have htri := norm_add_le (toC v - ∑ m ∈ Finset.range (2 ^ d), (((DyadicVec.get 12 aVal52Lit m : Int) : ℂ) / S_REAL) * u ^ m)
        ((∑ m ∈ Finset.range (2 ^ d), (((DyadicVec.get 12 aVal52Lit m : Int) : ℂ) / S_REAL) * u ^ m) - Shead)
      rw [sub_add_sub_cancel] at htri
      linarith [hblk.1, hcoeff_err, show 4000 / S_REAL + 4096 / S_REAL = 8096 / S_REAL by ring]
    have hShead_norm : ‖Shead‖ ≤ 7 / 100 := by
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun m _ => ?_) hL1_val)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg u) hu1)
    have hu_norm_hi : ‖toC (ux, uy)‖ ≤ 1 + e0 := by
      have := norm_add_le (toC (ux, uy) - u) u
      rw [sub_add_cancel] at this; linarith
    have hpPoly_split : trigPoly certA 4095 u = u * Shead + ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, ((certA k / (k : ℝ) : ℝ) : ℂ) * u ^ k := by
      unfold trigPoly
      rw [hsplit_head_tail (fun k => ((certA k / (k : ℝ) : ℝ) : ℂ) * u ^ k)]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm4095 : m < 4095
      · simp only [bVal, hm4095, ↓reduceIte]; rw [pow_succ]; ring
      · simp [bVal, hm4095]
    have htail_norm : ‖∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, ((certA k / (k : ℝ) : ℝ) : ℂ) * u ^ k‖ ≤ 4000 / S_REAL := by
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun k _ => ?_) hch.2.2.1)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have hcmul := norm_toC_fpComplexMul_sub ux uy v.1 v.2
    have hdecomp : toC (fpComplexMul ux uy v.1 v.2) - trigPoly certA 4095 u =
        (toC (fpComplexMul ux uy v.1 v.2) - toC (ux, uy) * toC v) +
        toC (ux, uy) * (toC v - Shead) +
        (toC (ux, uy) - u) * Shead -
        ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, ((certA k / (k : ℝ) : ℝ) : ℂ) * u ^ k := by
      rw [hpPoly_split]; ring
    rw [hdecomp]
    have ha := norm_sub_le ((toC (fpComplexMul ux uy v.1 v.2) - toC (ux, uy) * toC v) + toC (ux, uy) * (toC v - Shead) + (toC (ux, uy) - u) * Shead)
      (∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, ((certA k / (k : ℝ) : ℝ) : ℂ) * u ^ k)
    have hb := norm_add_le ((toC (fpComplexMul ux uy v.1 v.2) - toC (ux, uy) * toC v) + toC (ux, uy) * (toC v - Shead)) ((toC (ux, uy) - u) * Shead)
    have hc := norm_add_le (toC (fpComplexMul ux uy v.1 v.2) - toC (ux, uy) * toC v) (toC (ux, uy) * (toC v - Shead))
    have ht2 : ‖toC (ux, uy) * (toC v - Shead)‖ ≤ (1 + 3200 / S_REAL) * (10 * e0 + 8096 / S_REAL) := by
      rw [norm_mul]; exact mul_le_mul (by linarith) hv_err (norm_nonneg _) (by positivity)
    have ht3 : ‖(toC (ux, uy) - u) * Shead‖ ≤ e0 * (7 / 100) := by
      rw [norm_mul]; exact mul_le_mul hu_err hShead_norm (norm_nonneg _) he0
    have hcoeff : (1 + 3200 / S_REAL) * 10 + 7 / 100 ≤ 150 := by rw [S_REAL_eq]; norm_num
    have hconst : 2 / S_REAL + (1 + 3200 / S_REAL) * (8096 / S_REAL) + 4000 / S_REAL ≤ 20000 / S_REAL := by
      rw [S_REAL_eq]; norm_num
    have hexp : (1 + 3200 / S_REAL) * (10 * e0 + 8096 / S_REAL) + e0 * (7 / 100) =
        ((1 + 3200 / S_REAL) * 10 + 7 / 100) * e0 + (1 + 3200 / S_REAL) * (8096 / S_REAL) := by ring
    nlinarith
  · set Dhead : ℂ := ∑ m ∈ Finset.range (2 ^ d), (bDer m : ℂ) * u ^ m
    have hcoeff_err : ‖(∑ m ∈ Finset.range (2 ^ d), (((DyadicVec.get 12 aDer52Lit m : Int) : ℂ) / S_REAL) * u ^ m) - Dhead‖ ≤ 4096 / S_REAL := by
      dsimp only [Dhead]; rw [← Finset.sum_sub_distrib]
      refine le_trans (norm_sum_le _ _) ?_
      have hs : ∑ m ∈ Finset.range (2 ^ d), ‖(((DyadicVec.get 12 aDer52Lit m : Int) : ℂ) / S_REAL) * u ^ m - (bDer m : ℂ) * u ^ m‖ ≤
          ∑ _m ∈ Finset.range (2 ^ d), (1 / S_REAL) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [← sub_mul, norm_mul, norm_pow]
        have h1 : ‖(((DyadicVec.get 12 aDer52Lit m : Int) : ℂ) / S_REAL) - (bDer m : ℂ)‖ ≤ 1 / S_REAL := by
          have hof : (((DyadicVec.get 12 aDer52Lit m : Int) : ℂ) / S_REAL) - (bDer m : ℂ) =
              ((((DyadicVec.get 12 aDer52Lit m : Int) : ℝ) / S_REAL - bDer m : ℝ) : ℂ) := by push_cast; rfl
          rw [hof, Complex.norm_real, Real.norm_eq_abs]; exact hbDer_approx m (Finset.mem_range.mp hm)
        exact le_trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg u) hu1) (norm_nonneg _)) (by linarith)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
      have hmul : (2 : ℝ) ^ d * (1 / S_REAL) ≤ 4096 / S_REAL := by
        have := mul_le_mul_of_nonneg_right h2d_le (show (0 : ℝ) ≤ 1 / S_REAL by positivity)
        linarith [show (4096 : ℝ) * (1 / S_REAL) = 4096 / S_REAL by ring]
      linarith
    have hdv_err : ‖toC dv - Dhead‖ ≤ 360 * e0 + 8096 / S_REAL := by
      have htri := norm_add_le (toC dv - ∑ m ∈ Finset.range (2 ^ d), (((DyadicVec.get 12 aDer52Lit m : Int) : ℂ) / S_REAL) * u ^ m)
        ((∑ m ∈ Finset.range (2 ^ d), (((DyadicVec.get 12 aDer52Lit m : Int) : ℂ) / S_REAL) * u ^ m) - Dhead)
      rw [sub_add_sub_cancel] at htri
      linarith [hblk.2, hcoeff_err, show 4000 / S_REAL + 4096 / S_REAL = 8096 / S_REAL by ring]
    have hD_split : ∑ k ∈ Finset.Icc 1 4095, (certA k : ℂ) * u ^ (k - 1) =
        Dhead + ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, (certA k : ℂ) * u ^ (k - 1) := by
      rw [hsplit_head_tail (fun k => (certA k : ℂ) * u ^ (k - 1))]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm4095 : m < 4095 <;> simp [bDer, hm4095]
    have htail_norm : ‖∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, (certA k : ℂ) * u ^ (k - 1)‖ ≤ 2000000 / S_REAL := by
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun k _ => ?_) hch.2.2.2)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    rw [hD_split, show toC dv - (Dhead + ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, (certA k : ℂ) * u ^ (k - 1)) =
      (toC dv - Dhead) - ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, (certA k : ℂ) * u ^ (k - 1) by ring]
    have ha := norm_sub_le (toC dv - Dhead) (∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, (certA k : ℂ) * u ^ (k - 1))
    have hconst : 8096 / S_REAL + 2000000 / S_REAL ≤ 2020000 / S_REAL := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hS.le
    nlinarith

end ZhangZagierC82a
