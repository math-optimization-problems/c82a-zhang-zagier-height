module

public import ZhangZagierLB.EvalNodeSoundA

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


theorem estrin_p2_sound {u : ℂ} (hu1 : ‖u‖ ≤ 1) {ux uy : Int} {e0 : ℝ}
    (he0 : 0 ≤ e0) (he_hi : e0 ≤ 3200 / S_REAL) (hu_err : ‖toC (ux, uy) - u‖ ≤ e0)
    {rHi : Nat} (hur : ‖u‖ ≤ (rHi : ℝ) / S_REAL) :
    let d := chooseDepthAux 8 4 rHi
    let ps := pow2SquaresStrict d ux uy
    let vp := prefixFrom11 d aVal52Lit
    let dp := prefixFrom11 d aDer52Lit
    let v := estrinEval vp.1 ps vp.2
    let dv := estrinEval dp.1 ps dp.2
    ‖toC (fpComplexMul ux uy v.1 v.2) - trigPoly certA 2000 u‖ ≤ 150 * e0 + 16000 / S_REAL ∧
    ‖toC dv - ∑ k ∈ Finset.Icc 1 2000, (certA k : ℂ) * u ^ (k - 1)‖ ≤ 2060 * e0 + 2016000 / S_REAL := by
  have hS := S_REAL_pos
  set d := chooseDepthAux 8 4 rHi
  set ps := pow2SquaresStrict d ux uy
  set vp := prefixFrom11 d aVal52Lit
  set dp := prefixFrom11 d aDer52Lit
  set v := estrinEval vp.1 ps vp.2
  set dv := estrinEval dp.1 ps dp.2
  have hch := chooseDepthAux_sound 8 4 rHi (by omega) (by omega) hu1 hur
  dsimp only at hch
  have hd1 : 4 ≤ d := hch.1
  have hd2 : d ≤ 11 := hch.2.1
  have hvp_d : vp.1 = d := prefixFrom11_fst hd1 hd2 aVal52Lit
  have hdp_d : dp.1 = d := prefixFrom11_fst hd1 hd2 aDer52Lit
  have hps := pow2SquaresStrict_sound u hu1 d ux uy e0 he0 hu_err
  let bVal : Nat → ℝ := fun m => if m < 2000 then certA (m + 1) / ((m + 1 : Nat) : ℝ) else 0
  let bDer : Nat → ℝ := fun m => if m < 2000 then certA (m + 1) else 0
  have hbVal_approx : ∀ m < 2 ^ vp.1, |((DyadicVec.get vp.1 vp.2 m : Int) : ℝ) / S_REAL - bVal (0 + m)| ≤ 1 / S_REAL := by
    intro m hm
    rw [prefixFrom11_get hd1 hd2 aVal52Lit m hm, aVal52Lit_eq, zero_add]
    have hm2048 : m < 2048 := lt_of_lt_of_le (hvp_d ▸ hm) (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hd2; norm_num at this; exact this)
    by_cases hm2000 : m < 2000
    · simp only [bVal, hm2000, ↓reduceIte]
      unfold aVal52Vec
      rw [DyadicVec.mapIdx_get _ 11 0 aShiftVec m hm2048, zero_add, certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega]
      have h := intDivFloor_approx_real (DyadicVec.get 11 aShiftVec m * SCALE_INT) (b := certDenom * (m + 1)) (by unfold certDenom; positivity)
      have hrew : ((DyadicVec.get 11 aShiftVec m * SCALE_INT : Int) : ℝ) / (((certDenom * (m + 1) : Nat) : ℝ) * S_REAL) =
          ((DyadicVec.get 11 aShiftVec m : Int) : ℝ) / (certDenom : ℝ) / ((m + 1 : Nat) : ℝ) := by
        push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num, show ((m + 1 : Nat) : ℝ) ≠ 0 by positivity]
      rwa [hrew] at h
    · simp only [bVal, hm2000, ↓reduceIte, sub_zero]
      unfold aVal52Vec
      rw [DyadicVec.mapIdx_get _ 11 0 aShiftVec m hm2048, zero_add, aShiftVec_tail_zero m (by omega) hm2048]
      simp [intDivFloor]; positivity
  have hbDer_approx : ∀ m < 2 ^ dp.1, |((DyadicVec.get dp.1 dp.2 m : Int) : ℝ) / S_REAL - bDer (0 + m)| ≤ 1 / S_REAL := by
    intro m hm
    rw [prefixFrom11_get hd1 hd2 aDer52Lit m hm, aDer52Lit_eq, zero_add]
    have hm2048 : m < 2048 := lt_of_lt_of_le (hdp_d ▸ hm) (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hd2; norm_num at this; exact this)
    by_cases hm2000 : m < 2000
    · simp only [bDer, hm2000, ↓reduceIte]
      unfold aDer52Vec
      rw [DyadicVec.mapIdx_get _ 11 0 aShiftVec m hm2048, certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega]
      have h := intDivFloor_approx_real (DyadicVec.get 11 aShiftVec m * SCALE_INT) (b := certDenom) (by unfold certDenom; positivity)
      have hrew : ((DyadicVec.get 11 aShiftVec m * SCALE_INT : Int) : ℝ) / (((certDenom : Nat) : ℝ) * S_REAL) =
          ((DyadicVec.get 11 aShiftVec m : Int) : ℝ) / (certDenom : ℝ) := by
        push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num]
      rwa [hrew] at h
    · simp only [bDer, hm2000, ↓reduceIte, sub_zero]
      unfold aDer52Vec
      rw [DyadicVec.mapIdx_get _ 11 0 aShiftVec m hm2048, aShiftVec_tail_zero m (by omega) hm2048]
      simp [intDivFloor]; positivity
  have hv_est := estrinEval_sound u hu1 e0 he0 bVal vp.1 ps vp.2 0 (hvp_d ▸ hps.1) (hvp_d ▸ hps.2) hbVal_approx
  have hdv_est := estrinEval_sound u hu1 e0 he0 bDer dp.1 ps dp.2 0 (hdp_d ▸ hps.1) (hdp_d ▸ hps.2) hbDer_approx
  change ‖toC v - ∑ m ∈ Finset.range (2 ^ vp.1), (bVal (0 + m) : ℂ) * u ^ m‖ ≤
      (∏ j ∈ Finset.range vp.1, (1 + sqErr e0 j)) *
        (((3 * (2 : ℝ) ^ vp.1 - 2) / S_REAL) +
          (∑ m ∈ Finset.range (2 ^ vp.1), |bVal (0 + m)|) * (∑ j ∈ Finset.range vp.1, sqErr e0 j)) at hv_est
  change ‖toC dv - ∑ m ∈ Finset.range (2 ^ dp.1), (bDer (0 + m) : ℂ) * u ^ m‖ ≤
      (∏ j ∈ Finset.range dp.1, (1 + sqErr e0 j)) *
        (((3 * (2 : ℝ) ^ dp.1 - 2) / S_REAL) +
          (∑ m ∈ Finset.range (2 ^ dp.1), |bDer (0 + m)|) * (∑ j ∈ Finset.range dp.1, sqErr e0 j)) at hdv_est
  rw [hvp_d] at hv_est
  rw [hdp_d] at hdv_est
  have hsum_sqErr : ∑ j ∈ Finset.range d, sqErr e0 j ≤ 2048 * (e0 + 3 / S_REAL) := by
    calc
      ∑ j ∈ Finset.range d, sqErr e0 j
        ≤ ∑ j ∈ Finset.range d, ((2 : ℝ) ^ j * (e0 + 3 / S_REAL)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' := Finset.mem_range.mp hj
            linarith [sqErr_le_pow he0 he_hi j (by omega), show (0 : ℝ) < 3 / S_REAL by positivity]
      _ = (∑ j ∈ Finset.range d, (2 : ℝ) ^ j) * (e0 + 3 / S_REAL) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2048 * (e0 + 3 / S_REAL) := by
            have hgeo : ∑ j ∈ Finset.range d, (2 : ℝ) ^ j = (2 : ℝ) ^ d - 1 := by
              have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) d; linarith
            have h2d : (2 : ℝ) ^ d ≤ 2048 := by
              have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hd2
              have hR := Nat.cast_le (α := ℝ).mpr this; norm_num at hR; exact hR
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hprod_sqErr : ∏ j ∈ Finset.range d, (1 + sqErr e0 j) ≤ 1001 / 1000 := by
    have hterm : ∀ j, j < d → 1 + sqErr e0 j ≤ 1 + 2048 * (3203 / S_REAL) := fun j hj => by
      have h1 := sqErr_le_pow he0 he_hi j (by omega)
      have h2j : (2 : ℝ) ^ j ≤ 2048 := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show j ≤ 11 by omega)
        have hR := Nat.cast_le (α := ℝ).mpr this; norm_num at hR; exact hR
      have hmul : (2 : ℝ) ^ j * (e0 + 3 / S_REAL) ≤ 2048 * (3203 / S_REAL) :=
        mul_le_mul h2j (by linarith [show 3200 / S_REAL + 3 / S_REAL = 3203 / S_REAL by ring]) (by positivity) (by norm_num)
      linarith [show (0 : ℝ) < 3 / S_REAL by positivity]
    have hp1 : ∀ n ≤ d, ∏ j ∈ Finset.range n, (1 + sqErr e0 j) ≤ (1 + 2048 * (3203 / S_REAL)) ^ n := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.prod_range_succ, pow_succ]
        have h1 := ih (by omega)
        have h2 := hterm n (by omega)
        have hnn1 : 0 ≤ ∏ j ∈ Finset.range n, (1 + sqErr e0 j) :=
          Finset.prod_nonneg fun j _ => by linarith [sqErr_nonneg he0 j]
        have hnn2 : 0 ≤ 1 + sqErr e0 n := by linarith [sqErr_nonneg he0 n]
        exact mul_le_mul h1 h2 hnn2 (by positivity)
    have hp2 : (1 + 2048 * (3203 / S_REAL)) ^ d ≤ (1 + 2048 * (3203 / S_REAL)) ^ 11 :=
      pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 2048 * (3203 / S_REAL) by positivity]) hd2
    have hp3 : (1 + 2048 * (3203 / S_REAL)) ^ 11 ≤ 1001 / 1000 := by rw [S_REAL_eq]; norm_num
    exact le_trans (hp1 d le_rfl) (le_trans hp2 hp3)
  have h2d_le : (2 : ℝ) ^ d ≤ 2048 := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hd2
    have hR := Nat.cast_le (α := ℝ).mpr this; norm_num at hR; exact hR
  have hL1_val : ∑ m ∈ Finset.range (2 ^ d), |bVal (0 + m)| ≤ 7 / 100 := by
    have h1 : ∑ m ∈ Finset.range (2 ^ d), |bVal (0 + m)| ≤ ∑ m ∈ Finset.range 2000, |certA (m + 1) / ((m + 1 : Nat) : ℝ)| := by
      have hsub1 : ∑ m ∈ Finset.range (min (2 ^ d) 2000), |bVal (0 + m)| = ∑ m ∈ Finset.range (2 ^ d), |bVal (0 + m)| := by
        refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_left _ _)))
          (fun m hm hnot => ?_)
        have hm2000 : ¬(m < 2000) := by
          have hm' := Finset.mem_range.mp hm
          intro h; exact hnot (Finset.mem_range.mpr (lt_min hm' h))
        simp [bVal, hm2000]
      have hsub2 : ∑ m ∈ Finset.range (min (2 ^ d) 2000), |bVal (0 + m)| =
          ∑ m ∈ Finset.range (min (2 ^ d) 2000), |certA (m + 1) / ((m + 1 : Nat) : ℝ)| := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm2000 : m < 2000 := lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_right _ _)
        simp [bVal, hm2000]
      rw [← hsub1, hsub2]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_right _ _)))
        (fun _ _ _ => abs_nonneg _)
    have hbij : ∑ m ∈ Finset.range 2000, |certA (m + 1) / ((m + 1 : Nat) : ℝ)| = ∑ k ∈ Finset.Icc 1 2000, |certA k / (k : ℝ)| := by
      refine Finset.sum_bij (fun m _ => m + 1) (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun _ _ => rfl)
    linarith [l1_p1_bound]
  have hL1_der : ∑ m ∈ Finset.range (2 ^ d), |bDer (0 + m)| ≤ 1 := by
    have h1 : ∑ m ∈ Finset.range (2 ^ d), |bDer (0 + m)| ≤ ∑ m ∈ Finset.range 2000, |certA (m + 1)| := by
      have hsub1 : ∑ m ∈ Finset.range (min (2 ^ d) 2000), |bDer (0 + m)| = ∑ m ∈ Finset.range (2 ^ d), |bDer (0 + m)| := by
        refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_left _ _)))
          (fun m hm hnot => ?_)
        have hm2000 : ¬(m < 2000) := by
          have hm' := Finset.mem_range.mp hm
          intro h; exact hnot (Finset.mem_range.mpr (lt_min hm' h))
        simp [bDer, hm2000]
      have hsub2 : ∑ m ∈ Finset.range (min (2 ^ d) 2000), |bDer (0 + m)| =
          ∑ m ∈ Finset.range (min (2 ^ d) 2000), |certA (m + 1)| := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm2000 : m < 2000 := lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_right _ _)
        simp [bDer, hm2000]
      rw [← hsub1, hsub2]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_right _ _)))
        (fun _ _ _ => abs_nonneg _)
    have hbij : ∑ m ∈ Finset.range 2000, |certA (m + 1)| = ∑ k ∈ Finset.Icc 1 2000, |certA k| := by
      refine Finset.sum_bij (fun m _ => m + 1) (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun _ _ => rfl)
    linarith [l1_d1_bound]
  have hsplit_head_tail : ∀ (F : Nat → ℂ),
      ∑ k ∈ Finset.Icc 1 2000, F k =
        (∑ m ∈ Finset.range (2 ^ d), (if m < 2000 then F (m + 1) else 0)) +
        ∑ k ∈ Finset.Icc (2 ^ d + 1) 2000, F k := fun F => by
    have hdisj : Disjoint (Finset.Icc 1 (min (2 ^ d) 2000)) (Finset.Icc (2 ^ d + 1) 2000) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have h1 := (Finset.mem_Icc.mp hk1).2; have h2 := (Finset.mem_Icc.mp hk2).1
      have hle : min (2 ^ d) 2000 ≤ 2 ^ d := Nat.min_le_left _ _
      omega
    have hunion : Finset.Icc 1 2000 = Finset.Icc 1 (min (2 ^ d) 2000) ∪ Finset.Icc (2 ^ d + 1) 2000 := by
      have h2d_pos : 0 < 2 ^ d := Nat.pow_pos (by omega)
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]
      by_cases h2d : 2 ^ d ≤ 2000
      · rw [Nat.min_eq_left h2d]; omega
      · rw [Nat.min_eq_right (le_of_not_ge h2d)]; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    have hsub1 : ∑ m ∈ Finset.range (min (2 ^ d) 2000), (if m < 2000 then F (m + 1) else 0) =
        ∑ m ∈ Finset.range (2 ^ d), (if m < 2000 then F (m + 1) else 0) := by
      refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_left _ _)))
        (fun m hm hnot => ?_)
      have hm2000 : ¬(m < 2000) := by
        have hm' := Finset.mem_range.mp hm
        intro h; exact hnot (Finset.mem_range.mpr (lt_min hm' h))
      simp [hm2000]
    have hsub2 : ∑ m ∈ Finset.range (min (2 ^ d) 2000), (if m < 2000 then F (m + 1) else 0) =
        ∑ m ∈ Finset.range (min (2 ^ d) 2000), F (m + 1) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm2000 : m < 2000 := lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.min_le_right _ _)
      simp [hm2000]
    rw [← hsub1, hsub2]
    refine Finset.sum_bij (fun k _ => k - 1)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k1 hk1 k2 hk2 h => by have h1 := Finset.mem_Icc.mp hk1; have h2 := Finset.mem_Icc.mp hk2; omega)
      (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
      (fun k hk => by have := Finset.mem_Icc.mp hk; rw [show k - 1 + 1 = k by omega])
  constructor
  · set Shead : ℂ := ∑ m ∈ Finset.range (2 ^ d), (bVal (0 + m) : ℂ) * u ^ m
    have hv_err : ‖toC v - Shead‖ ≤ (1001 / 1000) * (6142 / S_REAL + (7 / 100) * (2048 * (e0 + 3 / S_REAL))) := by
      refine le_trans hv_est ?_
      have hinner : (3 * (2 : ℝ) ^ d - 2) / S_REAL + (∑ m ∈ Finset.range (2 ^ d), |bVal (0 + m)|) * (∑ j ∈ Finset.range d, sqErr e0 j) ≤
          6142 / S_REAL + (7 / 100) * (2048 * (e0 + 3 / S_REAL)) := by
        have h1 : (3 * (2 : ℝ) ^ d - 2) / S_REAL ≤ 6142 / S_REAL := div_le_div_of_nonneg_right (by linarith) hS.le
        have h2 := mul_le_mul hL1_val hsum_sqErr (Finset.sum_nonneg fun j _ => sqErr_nonneg he0 j) (by norm_num)
        linarith
      have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      exact mul_le_mul hprod_sqErr hinner
        (add_nonneg (div_nonneg (by linarith) hS.le)
          (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => sqErr_nonneg he0 _)))
        (by norm_num)
    have hShead_norm : ‖Shead‖ ≤ 7 / 100 := by
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun m _ => ?_) hL1_val)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg u) hu1)
    have hu_norm_hi : ‖toC (ux, uy)‖ ≤ 1 + e0 := by
      have := norm_add_le (toC (ux, uy) - u) u
      rw [sub_add_cancel] at this; linarith
    have hpPoly_split : trigPoly certA 2000 u = u * Shead + ∑ k ∈ Finset.Icc (2 ^ d + 1) 2000, ((certA k / (k : ℝ) : ℝ) : ℂ) * u ^ k := by
      unfold trigPoly
      rw [hsplit_head_tail (fun k => ((certA k / (k : ℝ) : ℝ) : ℂ) * u ^ k)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm2000 : m < 2000
      · simp only [bVal, zero_add, hm2000, ↓reduceIte]; rw [pow_succ]; ring
      · simp [bVal, hm2000]
    have htail_norm : ‖∑ k ∈ Finset.Icc (2 ^ d + 1) 2000, ((certA k / (k : ℝ) : ℝ) : ℂ) * u ^ k‖ ≤ 4000 / S_REAL := by
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun k _ => ?_) hch.2.2.1)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    have hcmul := norm_toC_fpComplexMul_sub ux uy v.1 v.2
    have hdecomp : toC (fpComplexMul ux uy v.1 v.2) - trigPoly certA 2000 u =
        (toC (fpComplexMul ux uy v.1 v.2) - toC (ux, uy) * toC v) +
        toC (ux, uy) * (toC v - Shead) +
        (toC (ux, uy) - u) * Shead -
        ∑ k ∈ Finset.Icc (2 ^ d + 1) 2000, ((certA k / (k : ℝ) : ℝ) : ℂ) * u ^ k := by
      rw [hpPoly_split]; ring
    rw [hdecomp]
    have ha := norm_sub_le ((toC (fpComplexMul ux uy v.1 v.2) - toC (ux, uy) * toC v) + toC (ux, uy) * (toC v - Shead) + (toC (ux, uy) - u) * Shead)
      (∑ k ∈ Finset.Icc (2 ^ d + 1) 2000, ((certA k / (k : ℝ) : ℝ) : ℂ) * u ^ k)
    have hb := norm_add_le ((toC (fpComplexMul ux uy v.1 v.2) - toC (ux, uy) * toC v) + toC (ux, uy) * (toC v - Shead)) ((toC (ux, uy) - u) * Shead)
    have hc := norm_add_le (toC (fpComplexMul ux uy v.1 v.2) - toC (ux, uy) * toC v) (toC (ux, uy) * (toC v - Shead))
    have ht2 : ‖toC (ux, uy) * (toC v - Shead)‖ ≤ (1 + 3200 / S_REAL) * ((1001 / 1000) * (6142 / S_REAL + (7 / 100) * (2048 * (e0 + 3 / S_REAL)))) := by
      rw [norm_mul]
      exact mul_le_mul (by linarith) hv_err (norm_nonneg _) (by positivity)
    have ht3 : ‖(toC (ux, uy) - u) * Shead‖ ≤ e0 * (7 / 100) := by
      rw [norm_mul]; exact mul_le_mul hu_err hShead_norm (norm_nonneg _) he0
    have hcoeff : (1 + 3200 / S_REAL) * (1001 / 1000) * (7 / 100) * 2048 + 7 / 100 ≤ 150 := by rw [S_REAL_eq]; norm_num
    have hconst : 2 / S_REAL + (1 + 3200 / S_REAL) * (1001 / 1000) * (6142 / S_REAL + (7 / 100) * (2048 * (3 / S_REAL))) + 4000 / S_REAL ≤ 16000 / S_REAL := by
      rw [S_REAL_eq]; norm_num
    have hexp : (1 + 3200 / S_REAL) * ((1001 / 1000) * (6142 / S_REAL + (7 / 100) * (2048 * (e0 + 3 / S_REAL)))) + e0 * (7 / 100) =
        ((1 + 3200 / S_REAL) * (1001 / 1000) * (7 / 100) * 2048 + 7 / 100) * e0 +
        (1 + 3200 / S_REAL) * (1001 / 1000) * (6142 / S_REAL + (7 / 100) * (2048 * (3 / S_REAL))) := by ring
    nlinarith
  · set Dhead : ℂ := ∑ m ∈ Finset.range (2 ^ d), (bDer (0 + m) : ℂ) * u ^ m
    have hdv_err : ‖toC dv - Dhead‖ ≤ (1001 / 1000) * (6142 / S_REAL + 1 * (2048 * (e0 + 3 / S_REAL))) := by
      refine le_trans hdv_est ?_
      have hinner : (3 * (2 : ℝ) ^ d - 2) / S_REAL + (∑ m ∈ Finset.range (2 ^ d), |bDer (0 + m)|) * (∑ j ∈ Finset.range d, sqErr e0 j) ≤
          6142 / S_REAL + 1 * (2048 * (e0 + 3 / S_REAL)) := by
        have h1 : (3 * (2 : ℝ) ^ d - 2) / S_REAL ≤ 6142 / S_REAL := div_le_div_of_nonneg_right (by linarith) hS.le
        have h2 := mul_le_mul hL1_der hsum_sqErr (Finset.sum_nonneg fun j _ => sqErr_nonneg he0 j) (by norm_num)
        linarith
      have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      exact mul_le_mul hprod_sqErr hinner
        (add_nonneg (div_nonneg (by linarith) hS.le)
          (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => sqErr_nonneg he0 _)))
        (by norm_num)
    have hD_split : ∑ k ∈ Finset.Icc 1 2000, (certA k : ℂ) * u ^ (k - 1) =
        Dhead + ∑ k ∈ Finset.Icc (2 ^ d + 1) 2000, (certA k : ℂ) * u ^ (k - 1) := by
      rw [hsplit_head_tail (fun k => (certA k : ℂ) * u ^ (k - 1))]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm2000 : m < 2000
      · simp [bDer, hm2000]
      · simp [bDer, hm2000]
    have htail_norm : ‖∑ k ∈ Finset.Icc (2 ^ d + 1) 2000, (certA k : ℂ) * u ^ (k - 1)‖ ≤ 2000000 / S_REAL := by
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun k _ => ?_) hch.2.2.2)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    rw [hD_split, show toC dv - (Dhead + ∑ k ∈ Finset.Icc (2 ^ d + 1) 2000, (certA k : ℂ) * u ^ (k - 1)) =
      (toC dv - Dhead) - ∑ k ∈ Finset.Icc (2 ^ d + 1) 2000, (certA k : ℂ) * u ^ (k - 1) by ring]
    have ha := norm_sub_le (toC dv - Dhead) (∑ k ∈ Finset.Icc (2 ^ d + 1) 2000, (certA k : ℂ) * u ^ (k - 1))
    have hcoeff : (1001 / 1000 : ℝ) * 2048 ≤ 2060 := by norm_num
    have hconst : (1001 / 1000) * (6142 / S_REAL + 2048 * (3 / S_REAL)) + 2000000 / S_REAL ≤ 2016000 / S_REAL := by
      rw [S_REAL_eq]; norm_num
    have hexp : (1001 / 1000) * (6142 / S_REAL + 1 * (2048 * (e0 + 3 / S_REAL))) =
        ((1001 / 1000) * 2048) * e0 + (1001 / 1000) * (6142 / S_REAL + 2048 * (3 / S_REAL)) := by ring
    nlinarith

end ZhangZagierC82a
