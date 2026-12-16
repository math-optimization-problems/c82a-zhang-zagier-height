module

public import ZhangZagierLB.EvalNodeSoundB
public import ZhangZagierLB.FastLogSound

@[expose] public section

namespace ZhangZagierC82a


open Real Complex


theorem ivl_mul_bound {a b : FpInterval} {Ma Mb wa wb : ℝ}
    (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (hwa : 0 ≤ wa) (hwb : 0 ≤ wb)
    (ha_lo : |(a.lo : ℝ)| ≤ Ma) (ha_hi : |(a.hi : ℝ)| ≤ Ma)
    (hb_lo : |(b.lo : ℝ)| ≤ Mb) (hb_hi : |(b.hi : ℝ)| ≤ Mb)
    (haw : |(a.hi : ℝ) - (a.lo : ℝ)| ≤ wa) (hbw : |(b.hi : ℝ) - (b.lo : ℝ)| ≤ wb) :
    (a.mul b).lo ≤ (a.mul b).hi ∧
    |((a.mul b).lo : ℝ)| ≤ Ma * Mb / S_REAL + 1 ∧
    |((a.mul b).hi : ℝ)| ≤ Ma * Mb / S_REAL + 1 ∧
    (((a.mul b).hi : ℝ) - ((a.mul b).lo : ℝ)) ≤ 2 * (wa * Mb + Ma * wb) / S_REAL + 2 := by
  have hS := S_REAL_pos
  unfold FpInterval.mul; dsimp only
  set p1 := a.lo * b.lo; set p2 := a.lo * b.hi; set p3 := a.hi * b.lo; set p4 := a.hi * b.hi
  set mn := min (min p1 p2) (min p3 p4)
  set mx := max (max p1 p2) (max p3 p4)
  have hbound_p : ∀ p : Int, (p = p1 ∨ p = p2 ∨ p = p3 ∨ p = p4) →
      |(p : ℝ)| ≤ Ma * Mb ∧ |(p : ℝ) - (p1 : ℝ)| ≤ wa * Mb + Ma * wb := by
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨by push_cast [p1]; rw [abs_mul]; exact mul_le_mul ha_lo hb_lo (abs_nonneg _) hMa,
        by rw [sub_self, abs_zero]; positivity⟩
    · refine ⟨by push_cast [p2]; rw [abs_mul]; exact mul_le_mul ha_lo hb_hi (abs_nonneg _) hMa, ?_⟩
      have : (p2 : ℝ) - (p1 : ℝ) = (a.lo : ℝ) * ((b.hi : ℝ) - (b.lo : ℝ)) := by push_cast [p1, p2]; ring
      rw [this, abs_mul]
      linarith [mul_le_mul ha_lo hbw (abs_nonneg _) hMa, mul_nonneg hwa hMb]
    · refine ⟨by push_cast [p3]; rw [abs_mul]; exact mul_le_mul ha_hi hb_lo (abs_nonneg _) hMa, ?_⟩
      have : (p3 : ℝ) - (p1 : ℝ) = ((a.hi : ℝ) - (a.lo : ℝ)) * (b.lo : ℝ) := by push_cast [p1, p3]; ring
      rw [this, abs_mul]
      linarith [mul_le_mul haw hb_lo (abs_nonneg _) hwa, mul_nonneg hMa hwb]
    · refine ⟨by push_cast [p4]; rw [abs_mul]; exact mul_le_mul ha_hi hb_hi (abs_nonneg _) hMa, ?_⟩
      have : (p4 : ℝ) - (p1 : ℝ) = ((a.hi : ℝ) - (a.lo : ℝ)) * (b.hi : ℝ) + (a.lo : ℝ) * ((b.hi : ℝ) - (b.lo : ℝ)) := by
        push_cast [p1, p4]; ring
      rw [this]
      exact le_trans (abs_add_le _ _) (by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul haw hb_hi (abs_nonneg _) hwa) (mul_le_mul ha_lo hbw (abs_nonneg _) hMa))
  have hmn_mem : mn = p1 ∨ mn = p2 ∨ mn = p3 ∨ mn = p4 := by
    dsimp only [mn]
    rcases min_choice (min p1 p2) (min p3 p4) with h | h <;> rw [h]
    · rcases min_choice p1 p2 with h2 | h2 <;> simp [h2]
    · rcases min_choice p3 p4 with h2 | h2 <;> simp [h2]
  have hmx_mem : mx = p1 ∨ mx = p2 ∨ mx = p3 ∨ mx = p4 := by
    dsimp only [mx]
    rcases max_choice (max p1 p2) (max p3 p4) with h | h <;> rw [h]
    · rcases max_choice p1 p2 with h2 | h2 <;> simp [h2]
    · rcases max_choice p3 p4 with h2 | h2 <;> simp [h2]
  have hmn_bd := hbound_p mn hmn_mem
  have hmx_bd := hbound_p mx hmx_mem
  have hfl_le := divScaleFloor_le_real mn
  have hfl_lt := real_lt_divScaleFloor_add_one mn
  have hcl_ge := real_le_divScaleCeil mx
  have hcl_lt : (divScaleCeil mx : ℝ) < (mx : ℝ) / S_REAL + 1 := by
    unfold divScaleCeil
    have h2 := real_lt_divScaleFloor_add_one (-mx)
    push_cast at h2 ⊢; rw [neg_div] at h2; linarith
  have hmn_le_mx : (mn : ℝ) ≤ (mx : ℝ) := by
    have hZ : mn ≤ mx :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    exact_mod_cast hZ
  have hfl_le_cl : divScaleFloor mn ≤ divScaleCeil mx := by
    have hR : (divScaleFloor mn : ℝ) ≤ (divScaleCeil mx : ℝ) :=
      le_trans hfl_le (le_trans (div_le_div_of_nonneg_right hmn_le_mx hS.le) hcl_ge)
    exact_mod_cast hR
  have hmn_div : |(mn : ℝ) / S_REAL| ≤ Ma * Mb / S_REAL := by
    rw [abs_div, abs_of_pos hS]; exact div_le_div_of_nonneg_right hmn_bd.1 hS.le
  have hmx_div : |(mx : ℝ) / S_REAL| ≤ Ma * Mb / S_REAL := by
    rw [abs_div, abs_of_pos hS]; exact div_le_div_of_nonneg_right hmx_bd.1 hS.le
  rw [abs_le] at hmn_div hmx_div
  refine ⟨hfl_le_cl, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have hdiff : (mx : ℝ) - (mn : ℝ) ≤ 2 * (wa * Mb + Ma * wb) := by
    linarith [(abs_le.mp hmx_bd.2).2, (abs_le.mp hmn_bd.2).1]
  have hdiff_div : ((mx : ℝ) - (mn : ℝ)) / S_REAL ≤ 2 * (wa * Mb + Ma * wb) / S_REAL :=
    div_le_div_of_nonneg_right hdiff hS.le
  rw [sub_div] at hdiff_div; linarith

theorem logNat52_mid_err {x : Nat} (hx1 : (3 * SCALE_NAT) >>> 2 ≤ x) (hx2 : x < 3 * SCALE_NAT) :
    let l := logNat52 x
    |(intDivFloor (l.lo + l.hi) 2 : ℝ) / S_REAL - Real.log ((x : ℝ) / S_REAL)| ≤ 200 / S_REAL := by
  intro l
  have hS := S_REAL_pos
  have hx0 : 0 < x := by
    have : (3 * SCALE_NAT) >>> 2 = 3377699720527872 := rfl
    omega
  have hx115 : x < 2 ^ 115 := by
    have : 3 * SCALE_NAT < 2 ^ 115 := by unfold SCALE_NAT; norm_num
    omega
  have hmem := logNat52_contains hx0 hx115
  have hwidth : ((logNat52 x).hi : ℝ) - ((logNat52 x).lo : ℝ) ≤ 300 := by
    unfold logNat52 logNat52Opt
    have hxne : (x == 0) = false := beq_false_of_ne (by omega)
    simp only [hxne, Bool.false_eq_true, ↓reduceIte]
    have hlo_eq : (3 * SCALE_NAT) >>> 2 = 3377699720527872 := rfl
    have hhi_eq : (3 * SCALE_NAT) >>> 1 = 6755399441055744 := rfl
    have he_cases : (binaryNormalize 64 x 0).2 = 0 ∨ (binaryNormalize 64 x 0).2 = 1 := by
      by_cases hlt : x < (3 * SCALE_NAT) >>> 1
      · left; have h1 : ¬(x < (3 * SCALE_NAT) >>> 2) := by omega
        have h2 : ¬(x ≥ (3 * SCALE_NAT) >>> 1) := by omega
        simp [binaryNormalize, h1, h2]
      · right; have h1 : ¬(x < (3 * SCALE_NAT) >>> 2) := by omega
        have h2 : x ≥ (3 * SCALE_NAT) >>> 1 := by omega
        have hsh : x >>> 1 = x / 2 := by simp [Nat.shiftRight_eq_div_pow]
        have hx2_lo : ¬(x / 2 < (3 * SCALE_NAT) >>> 2) := by rw [hlo_eq, hhi_eq] at *; omega
        have hx2_hi : ¬(x / 2 ≥ (3 * SCALE_NAT) >>> 1) := by have : 3 * SCALE_NAT = 2 * ((3 * SCALE_NAT) >>> 1) := rfl; omega
        simp [binaryNormalize, h1, h2, hsh, hx2_lo, hx2_hi]
    set e := (binaryNormalize 64 x 0).2
    set pScale : Int := if e ≥ 0 then SCALE_INT <<< e.toNat else SCALE_INT
    set xScale : Int := if e ≥ 0 then Int.ofNat x else Int.ofNat x <<< (-e).toNat
    set num : Int := xScale - pScale
    set den : Nat := (xScale + pScale).toNat
    have hden_ok : 0 < den ∧ 4 * num.natAbs ≤ den := by
      rcases he_cases with he0 | he1
      · have hpS : pScale = SCALE_INT := by simp [pScale, he0]
        have hxS : xScale = (x : Int) := by simp [xScale, he0]
        have hlt : x < (3 * SCALE_NAT) >>> 1 := by
          by_contra hge
          have h1 : ¬(x < (3 * SCALE_NAT) >>> 2) := by omega
          have h2 : x ≥ (3 * SCALE_NAT) >>> 1 := by omega
          have hsh : x >>> 1 = x / 2 := by simp [Nat.shiftRight_eq_div_pow]
          have hx2_lo : ¬(x / 2 < (3 * SCALE_NAT) >>> 2) := by rw [hlo_eq, hhi_eq] at *; omega
          have hx2_hi : ¬(x / 2 ≥ (3 * SCALE_NAT) >>> 1) := by have : 3 * SCALE_NAT = 2 * ((3 * SCALE_NAT) >>> 1) := rfl; omega
          have h1e : (binaryNormalize 64 x 0).2 = 1 := by simp [binaryNormalize, h1, h2, hsh, hx2_lo, hx2_hi]
          omega
        have hS_eq : SCALE_INT = 4503599627370496 := rfl
        rw [hlo_eq] at hx1; rw [hhi_eq] at hlt
        dsimp only [num, den]; rw [hpS, hxS, hS_eq]; omega
      · have hpS : pScale = 2 * SCALE_INT := by simp [pScale, he1, Int.shiftLeft_eq]; ring
        have hxS : xScale = (x : Int) := by simp [xScale, he1]
        have hge : (3 * SCALE_NAT) >>> 1 ≤ x := by
          by_contra hlt
          have h1 : ¬(x < (3 * SCALE_NAT) >>> 2) := by omega
          have h2 : ¬(x ≥ (3 * SCALE_NAT) >>> 1) := by omega
          have h0e : (binaryNormalize 64 x 0).2 = 0 := by simp [binaryNormalize, h1, h2]
          omega
        have hS_eq : SCALE_INT = 4503599627370496 := rfl
        have h3S : 3 * SCALE_NAT = 13510798882111488 := rfl
        rw [hhi_eq] at hge; rw [h3S] at hx2
        dsimp only [num, den]; rw [hpS, hxS, hS_eq]; omega
    have hbad : (den == 0 || decide (4 * num.natAbs > den)) = false := by
      rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, evalStrictIvl_eq, Option.getD_some]
    set yI : FpInterval := ⟨intDivFloor (num <<< SCALE_BITS) den, intDivCeil (num <<< SCALE_BITS) den⟩
    set y2 := yI.mul yI
    have hyI_bd : yI.lo ≤ yI.hi ∧ |(yI.lo : ℝ)| ≤ S_REAL / 4 + 1 ∧ |(yI.hi : ℝ)| ≤ S_REAL / 4 + 1 ∧
        |(yI.hi : ℝ) - (yI.lo : ℝ)| ≤ 1 := by
      have hfl := intDivFloor_bounds (num <<< SCALE_BITS) hden_ok.1
      have hcl_s := intDivFloor_bounds (-(num <<< SCALE_BITS)) hden_ok.1
      have hfl_r : (yI.lo : ℝ) ≤ ((num <<< SCALE_BITS : Int) : ℝ) / (den : ℝ) := intDivFloor_le_real _ hden_ok.1
      have hfl_r2 : ((num <<< SCALE_BITS : Int) : ℝ) / (den : ℝ) < (yI.lo : ℝ) + 1 := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hden_ok.1)]
        have : ((num <<< SCALE_BITS : Int) : ℝ) < (((yI.lo + 1) * (den : Int) : Int) : ℝ) := by exact_mod_cast hfl.2
        push_cast at this; linarith
      have hcl_r : ((num <<< SCALE_BITS : Int) : ℝ) / (den : ℝ) ≤ (yI.hi : ℝ) := real_le_intDivCeil _ hden_ok.1
      have hcl_r2 : (yI.hi : ℝ) - 1 < ((num <<< SCALE_BITS : Int) : ℝ) / (den : ℝ) := by
        rw [lt_div_iff₀ (Nat.cast_pos.mpr hden_ok.1)]
        have h2 : (-(num <<< SCALE_BITS) : ℝ) < (((intDivFloor (-(num <<< SCALE_BITS)) den + 1) * (den : Int) : Int) : ℝ) := by
          exact_mod_cast hcl_s.2
        push_cast at h2
        have hyhi : (yI.hi : ℝ) = -(intDivFloor (-(num <<< SCALE_BITS)) den : ℝ) := by
          dsimp only [yI, intDivCeil]; push_cast; ring
        nlinarith
      have hshift : ((num <<< SCALE_BITS : Int) : ℝ) = (num : ℝ) * S_REAL := by
        rw [Int.shiftLeft_eq]; push_cast; rw [← S_REAL_eq_pow]
      have hnum_le : |(num : ℝ)| / (den : ℝ) ≤ 1 / 4 := by
        have h4 : 4 * (num.natAbs : ℝ) ≤ (den : ℝ) := by exact_mod_cast hden_ok.2
        rw [Nat.cast_natAbs, Int.cast_abs] at h4
        rw [div_le_iff₀ (Nat.cast_pos.mpr hden_ok.1)]; linarith
      have hratio : |((num <<< SCALE_BITS : Int) : ℝ) / (den : ℝ)| ≤ S_REAL / 4 := by
        rw [hshift, mul_div_right_comm, abs_mul, abs_of_pos hS, abs_div,
            abs_of_pos (a := (den : ℝ)) (Nat.cast_pos.mpr hden_ok.1)]
        have := mul_le_mul_of_nonneg_right hnum_le hS.le; linarith
      rw [abs_le] at hratio
      have hhi_int : yI.hi ≤ yI.lo + 1 := by
        have hlt2 : ((yI.hi - yI.lo : Int) : ℝ) < (2 : Int) := by push_cast; linarith
        have hZ : yI.hi - yI.lo < 2 := by exact_mod_cast hlt2
        omega
      have hdiff_le : (yI.hi : ℝ) - (yI.lo : ℝ) ≤ 1 := by
        have : (yI.hi : ℝ) ≤ (yI.lo : ℝ) + 1 := by exact_mod_cast hhi_int
        linarith
      have hlo_le : (yI.lo : ℝ) ≤ (yI.hi : ℝ) := by linarith
      exact ⟨by exact_mod_cast hlo_le, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩, by rw [abs_of_nonneg (by linarith)]; exact hdiff_le⟩
    have hy2_bd : |(y2.lo : ℝ)| ≤ S_REAL / 15 ∧ |(y2.hi : ℝ)| ≤ S_REAL / 15 ∧
        |(y2.hi : ℝ) - (y2.lo : ℝ)| ≤ 4 := by
      have hm := ivl_mul_bound (a := yI) (b := yI) (Ma := S_REAL / 4 + 1) (Mb := S_REAL / 4 + 1)
        (wa := 1) (wb := 1) (by positivity) (by positivity) (by norm_num) (by norm_num)
        hyI_bd.2.1 hyI_bd.2.2.1 hyI_bd.2.1 hyI_bd.2.2.1 hyI_bd.2.2.2 hyI_bd.2.2.2
      have hM : (S_REAL / 4 + 1) * (S_REAL / 4 + 1) / S_REAL + 1 ≤ S_REAL / 15 := by rw [S_REAL_eq]; norm_num
      have hW : 2 * (1 * (S_REAL / 4 + 1) + (S_REAL / 4 + 1) * 1) / S_REAL + 2 ≤ 4 := by rw [S_REAL_eq]; norm_num
      have hleR : (y2.lo : ℝ) ≤ (y2.hi : ℝ) := by exact_mod_cast hm.1
      exact ⟨le_trans hm.2.1 hM, le_trans hm.2.2.1 hM, by rw [abs_of_nonneg (by linarith)]; exact le_trans hm.2.2.2 hW⟩
    have hgo_w : ∀ (fuel k : Nat) (yp acc : FpInterval), 0 < k → yp.lo ≤ yp.hi →
        |(yp.lo : ℝ)| ≤ S_REAL / 3 → |(yp.hi : ℝ)| ≤ S_REAL / 3 → |(yp.hi : ℝ) - (yp.lo : ℝ)| ≤ 10 →
        ((atanhSeriesLoop fuel k y2 yp acc).hi : ℝ) - ((atanhSeriesLoop fuel k y2 yp acc).lo : ℝ) ≤
          ((acc.hi : ℝ) - (acc.lo : ℝ)) + 22 * (fuel : ℝ) := by
      intro fuel
      induction fuel with
      | zero => intro _ _ acc _ _ _ _ _; simp [atanhSeriesLoop]
      | succ fuel ih =>
        intro k yp acc hk hle_yp hlo hhi hw
        simp only [atanhSeriesLoop, evalStrictIvl_eq]
        have hm := ivl_mul_bound (a := yp) (b := y2) (Ma := S_REAL / 3) (Mb := S_REAL / 15)
          (wa := 10) (wb := 4) (by positivity) (by positivity) (by norm_num) (by norm_num)
          hlo hhi hy2_bd.1 hy2_bd.2.1 hw hy2_bd.2.2
        have hM' : (S_REAL / 3) * (S_REAL / 15) / S_REAL + 1 ≤ S_REAL / 3 := by rw [S_REAL_eq]; norm_num
        have hW' : 2 * (10 * (S_REAL / 15) + (S_REAL / 3) * 4) / S_REAL + 2 ≤ 10 := by rw [S_REAL_eq]; norm_num
        have hle'R : ((yp.mul y2).lo : ℝ) ≤ ((yp.mul y2).hi : ℝ) := by exact_mod_cast hm.1
        have hrec := ih (k + 2) (yp.mul y2) (acc.add ⟨intDivFloor (2 * yp.lo) k, intDivCeil (2 * yp.hi) k⟩)
          (by omega) hm.1 (le_trans hm.2.1 hM') (le_trans hm.2.2.1 hM')
          (by rw [abs_of_nonneg (by linarith)]; exact le_trans hm.2.2.2 hW')
        have hterm_w : (intDivCeil (2 * yp.hi) k : ℝ) - (intDivFloor (2 * yp.lo) k : ℝ) ≤ 22 := by
          have hfl := intDivFloor_bounds (2 * yp.lo) hk
          have hcl := intDivFloor_bounds (-(2 * yp.hi)) hk
          have h1 : (2 * (yp.lo : ℝ)) / (k : ℝ) < (intDivFloor (2 * yp.lo) k : ℝ) + 1 := by
            rw [div_lt_iff₀ (Nat.cast_pos.mpr hk)]
            have : ((2 * yp.lo : Int) : ℝ) < (((intDivFloor (2 * yp.lo) k + 1) * (k : Int) : Int) : ℝ) := by exact_mod_cast hfl.2
            push_cast at this; linarith
          have h2 : (intDivCeil (2 * yp.hi) k : ℝ) - 1 < (2 * (yp.hi : ℝ)) / (k : ℝ) := by
            rw [lt_div_iff₀ (Nat.cast_pos.mpr hk)]
            have : ((-(2 * yp.hi) : Int) : ℝ) < (((intDivFloor (-(2 * yp.hi)) k + 1) * (k : Int) : Int) : ℝ) := by exact_mod_cast hcl.2
            push_cast at this
            have hc : (intDivCeil (2 * yp.hi) k : ℝ) = -(intDivFloor (-(2 * yp.hi)) k : ℝ) := by unfold intDivCeil; push_cast; ring
            nlinarith
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hle_ypR : (yp.lo : ℝ) ≤ (yp.hi : ℝ) := by exact_mod_cast hle_yp
          have hdiff : (2 * (yp.hi : ℝ)) / (k : ℝ) - (2 * (yp.lo : ℝ)) / (k : ℝ) ≤ 20 := by
            rw [← sub_div, ← mul_sub]
            have hle10 : (yp.hi : ℝ) - (yp.lo : ℝ) ≤ 10 := (abs_le.mp hw).2
            exact le_trans (div_le_self (by linarith) hk1) (by linarith)
          linarith
        simp only [FpInterval.add] at hrec ⊢
        simp only [Int.cast_add] at hrec
        have hstep : ((acc.hi : ℝ) + (intDivCeil (2 * yp.hi) k : ℝ)) - ((acc.lo : ℝ) + (intDivFloor (2 * yp.lo) k : ℝ)) =
            ((acc.hi : ℝ) - (acc.lo : ℝ)) + ((intDivCeil (2 * yp.hi) k : ℝ) - (intDivFloor (2 * yp.lo) k : ℝ)) := by ring
        have hfuel : (22 : ℝ) * ((fuel + 1 : Nat) : ℝ) = 22 * (fuel : ℝ) + 22 := by push_cast; ring
        linarith
    have hser := hgo_w 12 1 yI ⟨0, 0⟩ (by omega) hyI_bd.1
      (le_trans hyI_bd.2.1 (by rw [S_REAL_eq]; norm_num))
      (le_trans hyI_bd.2.2.1 (by rw [S_REAL_eq]; norm_num))
      (le_trans hyI_bd.2.2.2 (by norm_num))
    simp only [Int.cast_zero, sub_zero, zero_add] at hser
    have heln_w : ((if e ≥ 0 then FpInterval.mk (e * ln2Lo52) (e * ln2Hi52) else FpInterval.mk (e * ln2Hi52) (e * ln2Lo52)).hi : ℝ) -
        ((if e ≥ 0 then FpInterval.mk (e * ln2Lo52) (e * ln2Hi52) else FpInterval.mk (e * ln2Hi52) (e * ln2Lo52)).lo : ℝ) ≤ 1 := by
      rcases he_cases with he0 | he1
      · simp [he0]
      · simp [he1, ln2Lo52, ln2Hi52]; norm_num
    simp only [FpInterval.add, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    have h12 : (22 : ℝ) * ((12 : Nat) : ℝ) = 264 := by norm_num
    linarith
  have hfl := intDivFloor_approx_real (l.lo + l.hi) (b := 2) (by omega)
  push_cast at hfl
  have hmid : ((l.lo : ℝ) + (l.hi : ℝ)) / (2 * S_REAL) - Real.log ((x : ℝ) / S_REAL) ∈ Set.Icc (-(150 / S_REAL)) (150 / S_REAL) := by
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

private theorem evalNode_false_step (zx zy ux uy : Int) (f : Int → Int → NodeVals)
    (hux : SCALE_INT - zx = ux) (huy : -zy = uy) :
    evalStrictInt (if !false then SCALE_INT - zx else intDivFloor ((SCALE_INT - zx) * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat)
      (fun ux' => evalStrictInt (if !false then -zy else intDivFloor (zy * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat)
        (fun uy' => f ux' uy')) = f ux uy := by
  simp only [Bool.not_false, ↓reduceIte, hux, huy, evalStrictInt_eq]

private theorem evalNode_false_simp (j : Nat) (zx zy ux uy : Int) (rHi : Nat)
    (hz : expHalfStep (2 * j) = (zx, zy)) (hux : SCALE_INT - zx = ux) (huy : -zy = uy)
    (hrHi : normCeil52 ux uy + 1600 = rHi) :
    let d := chooseDepthAux 7 5 rHi
    let res := evalBlock32Pair d ux uy
    let v := res.1
    let dv := res.2
    let p2v := (fpComplexMul ux uy v.1 v.2).1
    let p2d := (fpComplexMul zy (-zx) dv.1 dv.2).1
    evalNode false j = ⟨p1Node j + p2v + E_LO_52, d1Node j + p2d, -p2v, -p2d⟩ := by
  let body : Int → Int → Nat → NodeVals := fun ux' uy' rHi' =>
    let d := chooseDepthAux 7 5 rHi'
    evalStrictQuad (evalBlock32Pair d ux' uy') fun vx vy dx dy =>
    evalStrictInt (fpComplexMul ux' uy' vx vy).1 fun p2v =>
    evalStrictInt (fpComplexMul zy (-zx) dx dy).1 fun p2d =>
      ⟨p1Node j + p2v + E_LO_52, d1Node j + p2d, -p2v, -p2d⟩
  have hstep1 : evalNode false j = body ux uy (normCeil52 ux uy + 1600) := by
    unfold evalNode; rw [hz, matchPair_eq]
    exact evalNode_false_step zx zy ux uy (fun ux' uy' => body ux' uy' (normCeil52 ux' uy' + 1600)) hux huy
  rw [hstep1, hrHi]
  dsimp only [body]
  rw [evalStrictQuad_eq, evalStrictInt_eq, evalStrictInt_eq]

private theorem in_p2v_sound {t : ℝ} {ux uy : Int} {v : Int × Int}
    (hv_err : ‖toC (fpComplexMul ux uy v.1 v.2) - trigPoly certA 4095 (1 - circleMap 0 1 t)‖ ≤
      150 * (1572 / S_REAL) + 20000 / S_REAL) :
    |((fpComplexMul ux uy v.1 v.2).1 : ℝ) / S_REAL - p2In certA 4095 t| ≤ 263000 / S_REAL := by
  have hS := S_REAL_pos
  have hre : (toC (fpComplexMul ux uy v.1 v.2) - trigPoly certA 4095 (1 - circleMap 0 1 t)).re =
      ((fpComplexMul ux uy v.1 v.2).1 : ℝ) / S_REAL - p2In certA 4095 t := by
    rw [Complex.sub_re, toC_re]; rfl
  rw [← hre]
  have hnum : 150 * (1572 / S_REAL) + 20000 / S_REAL ≤ 263000 / S_REAL := by
    have : (150 : ℝ) * 1572 + 20000 ≤ 263000 := by norm_num
    have h1 := div_le_div_of_nonneg_right this hS.le
    rw [add_div, mul_div_assoc] at h1; exact h1
  exact le_trans (Complex.abs_re_le_norm _) (le_trans hv_err hnum)

private theorem in_p2d_sound {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ π / 3)
    {zx zy : Int} {dv : Int × Int}
    (hz_err : ‖toC (zx, zy) - circleMap 0 1 t‖ ≤ 1572 / S_REAL)
    (hdv_err : ‖toC dv - ∑ k ∈ Finset.Icc 1 4095, (certA k : ℂ) * (1 - circleMap 0 1 t) ^ (k - 1)‖ ≤
      2100 * (1572 / S_REAL) + 2020000 / S_REAL) :
    |((fpComplexMul zy (-zx) dv.1 dv.2).1 : ℝ) / S_REAL - p2InD1 certA 4095 t| ≤ 5350000 / S_REAL := by
  have hS := S_REAL_pos
  set z : ℂ := circleMap 0 1 t
  set u : ℂ := 1 - z
  have hu1 : ‖u‖ ≤ 1 := norm_one_sub_circleMap_le_one ht0 ht3
  set Dsum : ℂ := ∑ k ∈ Finset.Icc 1 4095, (certA k : ℂ) * u ^ (k - 1)
  have hD_norm : ‖Dsum‖ ≤ 105 / 100 := by
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun k _ => ?_) l1_d1_bound)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg u) hu1)
  have hIZ : toC (zy, -zx) = -Complex.I * toC (zx, zy) := by apply Complex.ext <;> simp [toC, neg_div]
  have hIZ_err : ‖toC (zy, -zx) - (-Complex.I * z)‖ ≤ 1572 / S_REAL := by
    rw [hIZ, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hz_err
  have hIZ_norm : ‖toC (zy, -zx)‖ ≤ 1 + 1572 / S_REAL := by
    have h1 := norm_add_le (toC (zy, -zx) - (-Complex.I * z)) (-Complex.I * z)
    rw [sub_add_cancel, norm_mul, norm_neg, Complex.norm_I, one_mul, show ‖z‖ = 1 by simp [z, circleMap]] at h1; linarith
  have hprod_eq : p2InD1 certA 4095 t = ((-Complex.I * z) * Dsum).re := by
    unfold p2InD1; dsimp only [Dsum, z, u]; rw [Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  have hdecomp : toC (fpComplexMul zy (-zx) dv.1 dv.2) - (-Complex.I * z) * Dsum =
      (toC (fpComplexMul zy (-zx) dv.1 dv.2) - toC (zy, -zx) * toC dv) +
      toC (zy, -zx) * (toC dv - Dsum) + (toC (zy, -zx) - (-Complex.I * z)) * Dsum := by ring
  have hcm := norm_toC_fpComplexMul_sub zy (-zx) dv.1 dv.2
  have ha := norm_add_le ((toC (fpComplexMul zy (-zx) dv.1 dv.2) - toC (zy, -zx) * toC dv) + toC (zy, -zx) * (toC dv - Dsum))
    ((toC (zy, -zx) - (-Complex.I * z)) * Dsum)
  have hb := norm_add_le (toC (fpComplexMul zy (-zx) dv.1 dv.2) - toC (zy, -zx) * toC dv) (toC (zy, -zx) * (toC dv - Dsum))
  have ht2 : ‖toC (zy, -zx) * (toC dv - Dsum)‖ ≤ (1 + 1572 / S_REAL) * (2100 * (1572 / S_REAL) + 2020000 / S_REAL) := by
    rw [norm_mul]; exact mul_le_mul hIZ_norm hdv_err (norm_nonneg _) (by positivity)
  have ht3 : ‖(toC (zy, -zx) - (-Complex.I * z)) * Dsum‖ ≤ 1651 / S_REAL := by
    rw [norm_mul]
    have hmul := mul_le_mul hIZ_err hD_norm (norm_nonneg _) (by positivity)
    have h1 : (1572 : ℝ) * (105 / 100) ≤ 1651 := by norm_num
    have h2 := div_le_div_of_nonneg_right h1 hS.le
    rw [mul_div_right_comm] at h2
    exact le_trans hmul h2
  have htot : 2 / S_REAL + (1 + 1572 / S_REAL) * (2100 * (1572 / S_REAL) + 2020000 / S_REAL) + 1651 / S_REAL ≤ 5350000 / S_REAL := by
    have hsmall : 1 + 1572 / S_REAL ≤ 1001 / 1000 := by rw [S_REAL_eq]; norm_num
    have hmul := mul_le_mul_of_nonneg_right hsmall (show (0 : ℝ) ≤ 2100 * (1572 / S_REAL) + 2020000 / S_REAL by positivity)
    have hnum : (2 : ℝ) + (1001 / 1000) * (2100 * 1572 + 2020000) + 1651 ≤ 5350000 := by norm_num
    have hdiv := div_le_div_of_nonneg_right hnum hS.le
    have hlin : (2 + (1001 / 1000 : ℝ) * (2100 * 1572 + 2020000) + 1651) / S_REAL =
        2 / S_REAL + (1001 / 1000 : ℝ) * (2100 * (1572 / S_REAL) + 2020000 / S_REAL) + 1651 / S_REAL := by ring
    linarith
  have hre : (toC (fpComplexMul zy (-zx) dv.1 dv.2) - (-Complex.I * z) * Dsum).re =
      ((fpComplexMul zy (-zx) dv.1 dv.2).1 : ℝ) / S_REAL - p2InD1 certA 4095 t := by
    rw [Complex.sub_re, toC_re, hprod_eq]
  rw [← hre]; refine le_trans (Complex.abs_re_le_norm _) ?_; rw [hdecomp]; linarith only [ha, hb, hcm, ht2, ht3, htot]

theorem evalNode_in_sound (j : Nat) (hj : j ≤ 4096) :
    let t : ℝ := (j : ℝ) * π / 12288
    let n := evalNode false j
    |(n.gv : ℝ) / S_REAL - (p1Cos certA 4095 t + p2In certA 4095 t + (E_LO_52 : ℝ) / S_REAL)| ≤ 523000 / S_REAL ∧
    |(n.gd : ℝ) / S_REAL - (p1CosD1 certA 4095 t + p2InD1 certA 4095 t)| ≤ 5630000 / S_REAL ∧
    |(n.uv : ℝ) / S_REAL - (-p2In certA 4095 t)| ≤ 263000 / S_REAL ∧
    |(n.ud : ℝ) / S_REAL - (-p2InD1 certA 4095 t)| ≤ 5350000 / S_REAL := by
  intro t n
  have hS := S_REAL_pos
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have ht3 : t ≤ π / 3 := by
    dsimp only [t]
    have hjR : (j : ℝ) ≤ 4096 := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  set z : ℂ := circleMap 0 1 t
  set u : ℂ := 1 - z
  have hz_eq : Complex.exp ((((2 * j : Nat) : ℝ) * π / 24576 : ℝ) * Complex.I) = z := by
    simp only [z, t, circleMap, zero_add, Complex.ofReal_one, one_mul]; push_cast; ring_nf
  have hz_err : ‖toC (expHalfStep (2 * j)) - z‖ ≤ 1572 / S_REAL := by
    rw [← hz_eq]; exact expHalfStep_sound (2 * j) (by omega)
  rcases hz_def : expHalfStep (2 * j) with ⟨zx, zy⟩
  rw [hz_def] at hz_err
  generalize hux_def : SCALE_INT - zx = ux
  generalize huy_def : -zy = uy
  have htoU : toC (ux, uy) = 1 - toC (zx, zy) := by
    rw [← hux_def, ← huy_def]
    apply Complex.ext <;> simp [toC, SCALE_INT_cast, sub_div, div_self hS.ne', neg_div]
  have hu_err : ‖toC (ux, uy) - u‖ ≤ 1572 / S_REAL := by
    rw [htoU, show (1 - toC (zx, zy)) - (1 - z) = -(toC (zx, zy) - z) by ring, norm_neg]; exact hz_err
  generalize hrHi_def : normCeil52 ux uy + 1600 = rHi
  have hur : ‖u‖ ≤ (rHi : ℝ) / S_REAL := by
    have htri := norm_add_le (u - toC (ux, uy)) (toC (ux, uy))
    rw [sub_add_cancel, norm_sub_rev u (toC (ux, uy))] at htri
    have hhyp := norm_toC_le_normCeil52 ux uy
    have h1600 : (rHi : ℝ) / S_REAL = (normCeil52 ux uy : ℝ) / S_REAL + 1600 / S_REAL := by
      rw [← hrHi_def]; push_cast; rw [add_div]
    have h1572 : 1572 / S_REAL ≤ 1600 / S_REAL := div_le_div_of_nonneg_right (by norm_num) hS.le
    linarith [htri, hhyp, hu_err, h1600, h1572]
  have hu1 : ‖u‖ ≤ 1 := norm_one_sub_circleMap_le_one ht0 ht3
  have hest := estrin_p2_sound hu1 (e0 := 1572 / S_REAL) (by positivity)
    (div_le_div_of_nonneg_right (by norm_num) hS.le) hu_err hur
  dsimp only at hest
  generalize hd_def : chooseDepthAux 7 5 rHi = d
  rw [hd_def] at hest
  rcases hres_def : evalBlock32Pair d ux uy with ⟨v, dv⟩
  rw [hres_def] at hest
  let p2v := (fpComplexMul ux uy v.1 v.2).1
  let p2d := (fpComplexMul zy (-zx) dv.1 dv.2).1
  have hp2v_err : |(p2v : ℝ) / S_REAL - p2In certA 4095 t| ≤ 263000 / S_REAL := in_p2v_sound hest.1
  have hp2d_err : |(p2d : ℝ) / S_REAL - p2InD1 certA 4095 t| ≤ 5350000 / S_REAL := in_p2d_sound ht0 ht3 hz_err hest.2
  have hp1 : |(p1Node j : ℝ) / S_REAL - p1Cos certA 4095 t| ≤ 260000 / S_REAL := p1Node_sound j (by omega)
  have hd1 : |(d1Node j : ℝ) / S_REAL - p1CosD1 certA 4095 t| ≤ 280000 / S_REAL := by
    have h := d1Node_sound j (by omega)
    have heq : -∑ k ∈ Finset.Icc 1 4095, certA k * Real.sin ((k : ℝ) * t) = p1CosD1 certA 4095 t := by
      unfold p1CosD1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rwa [heq] at h
  have hn_eq : n = ⟨p1Node j + p2v + E_LO_52, d1Node j + p2d, -p2v, -p2d⟩ := by
    have h0 := evalNode_false_simp j zx zy ux uy rHi hz_def hux_def huy_def hrHi_def
    dsimp only at h0; rw [hd_def, hres_def] at h0; exact h0
  rw [hn_eq]; dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiff : (((p1Node j + p2v + E_LO_52 : Int) : ℝ) / S_REAL) - (p1Cos certA 4095 t + p2In certA 4095 t + (E_LO_52 : ℝ) / S_REAL) =
        ((p1Node j : ℝ) / S_REAL - p1Cos certA 4095 t) + ((p2v : ℝ) / S_REAL - p2In certA 4095 t) := by push_cast; ring
    rw [hdiff]; exact le_trans (abs_add_le _ _) (by linarith [show 260000 / S_REAL + 263000 / S_REAL = 523000 / S_REAL by ring])
  · have hdiff : (((d1Node j + p2d : Int) : ℝ) / S_REAL) - (p1CosD1 certA 4095 t + p2InD1 certA 4095 t) =
        ((d1Node j : ℝ) / S_REAL - p1CosD1 certA 4095 t) + ((p2d : ℝ) / S_REAL - p2InD1 certA 4095 t) := by push_cast; ring
    rw [hdiff]; exact le_trans (abs_add_le _ _) (by linarith [show 280000 / S_REAL + 5350000 / S_REAL = 5630000 / S_REAL by ring])
  · rw [Int.cast_neg, show (-(p2v : ℝ)) / S_REAL - -p2In certA 4095 t = -((p2v : ℝ) / S_REAL - p2In certA 4095 t) by ring, abs_neg]
    exact hp2v_err
  · rw [Int.cast_neg, show (-(p2d : ℝ)) / S_REAL - -p2InD1 certA 4095 t = -((p2d : ℝ) / S_REAL - p2InD1 certA 4095 t) by ring, abs_neg]
    exact hp2d_err

end ZhangZagierC82a
