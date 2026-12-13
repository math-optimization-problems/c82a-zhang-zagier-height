module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import ZhangZagierLB.IntervalSound


@[expose] public section

namespace ZhangZagierC82a

open Real

theorem pi_mem_52 : (piLo52 : ℝ) / S_REAL < π ∧ π < (piHi52 : ℝ) / S_REAL := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  unfold piLo52 piHi52; rw [S_REAL_eq]
  exact ⟨by linarith, by linarith⟩

theorem abs_log_ratio_sub_partial_sum {y : ℝ} (hy : |y| < 1) (N : ℕ) :
    |Real.log ((1 + y) / (1 - y)) - 2 * ∑ j ∈ Finset.range N, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)| ≤
      2 * |y| ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2)) := by
  let g : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) - 2 * ∑ j ∈ Finset.range N, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)
  let B : ℝ → ℝ := fun t => 2 * t ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2))
  have h1my2 : 0 < 1 - y ^ 2 := by nlinarith [abs_lt.mp hy]
  have hgDeriv : ∀ t : ℝ, |t| < 1 → HasDerivAt g (2 * t ^ (2 * N) / (1 - t ^ 2)) t := fun t ht => by
    have h1pt : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
    have h1mt : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have h1mt2Ne : 1 - t ^ 2 ≠ 0 := by nlinarith [abs_lt.mp ht]
    have hdLog : HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
      have hd1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      have hd2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hdRat : HasDerivAt (fun u => (1 + u) / (1 - u)) (2 / (1 - t) ^ 2) t := by
        convert hd1.div hd2 h1mt.ne' using 1; ring
      convert hdRat.log (div_pos h1pt h1mt).ne' using 1
      field_simp [h1pt.ne', h1mt.ne', h1mt2Ne]; ring
    have hdSum : HasDerivAt (fun u => 2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
        (2 * ∑ j ∈ Finset.range N, t ^ (2 * j)) t := by
      refine (HasDerivAt.fun_sum fun j _ => ?_).const_mul 2
      convert (hasDerivAt_pow (2 * j + 1) t).div_const ((2 * j + 1 : ℕ) : ℝ) using 1
      have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show 2 * j + 1 - 1 = 2 * j by omega]; field_simp [hne]
    convert hdLog.sub hdSum using 1
    have hgeom : (∑ j ∈ Finset.range N, t ^ (2 * j)) * (1 - t ^ 2) = 1 - t ^ (2 * N) := by
      have hrw : (∑ j ∈ Finset.range N, t ^ (2 * j)) = ∑ j ∈ Finset.range N, (t ^ 2) ^ j :=
        Finset.sum_congr rfl fun j _ => by rw [← pow_mul]
      rw [hrw, geom_sum_mul_neg (t ^ 2) N, ← pow_mul]
    field_simp [h1mt2Ne]; linear_combination hgeom
  have hBDeriv : ∀ t : ℝ, HasDerivAt B (2 * t ^ (2 * N) / (1 - y ^ 2)) t := fun t => by
    convert ((hasDerivAt_pow (2 * N + 1) t).const_mul 2).div_const (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2)) using 1
    have hne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show 2 * N + 1 - 1 = 2 * N by omega]; field_simp [hne, h1my2.ne']
  have hlt1 : ∀ {t : ℝ}, t ∈ Set.Icc (-|y|) |y| → |t| < 1 := fun ht =>
    abs_lt.mpr ⟨by linarith [ht.1, hy], by linarith [ht.2, hy]⟩
  have hmonoG : MonotoneOn g (Set.Icc (-|y|) |y|) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hgDeriv t (hlt1 ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hgDeriv t (hlt1 (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hlt := hlt1 (interior_subset ht)
        rw [(hgDeriv t hlt).deriv]
        have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.mp hlt]
        have hpow : 0 ≤ t ^ (2 * N) := by rw [pow_mul]; positivity
        positivity)
  have hmonoDiff : MonotoneOn (B - g) (Set.Icc (-|y|) |y|) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => ((hBDeriv t).sub (hgDeriv t (hlt1 ht))).continuousAt.continuousWithinAt)
      (fun t ht => ((hBDeriv t).sub (hgDeriv t (hlt1 (interior_subset ht)))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hmem := interior_subset ht
        have hlt := hlt1 hmem
        rw [((hBDeriv t).sub (hgDeriv t hlt)).deriv]
        have ht2 : t ^ 2 ≤ y ^ 2 := by
          have habs : |t| ≤ |y| := abs_le.mpr hmem
          nlinarith [sq_abs t, sq_abs y, abs_nonneg t, abs_nonneg y]
        have hpow : 0 ≤ t ^ (2 * N) := by rw [pow_mul]; positivity
        have hinv : 1 / (1 - t ^ 2) ≤ 1 / (1 - y ^ 2) := one_div_le_one_div_of_le h1my2 (by linarith)
        have hmul : 2 * t ^ (2 * N) / (1 - t ^ 2) ≤ 2 * t ^ (2 * N) / (1 - y ^ 2) := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 2 * t ^ (2 * N))
        linarith)
  have h0Mem : (0 : ℝ) ∈ Set.Icc (-|y|) |y| := ⟨neg_nonpos.mpr (abs_nonneg y), abs_nonneg y⟩
  have hyMem : y ∈ Set.Icc (-|y|) |y| := ⟨neg_abs_le y, le_abs_self y⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hB0 : B 0 = 0 := by simp [B]
  rcases le_total 0 y with hy0 | hy0
  · have hge0 : 0 ≤ g y := by simpa [hg0] using hmonoG h0Mem hyMem hy0
    have hleB : g y ≤ B y := by
      have hd := hmonoDiff h0Mem hyMem hy0; simp only [Pi.sub_apply, hg0, hB0, sub_zero] at hd; linarith
    rw [abs_of_nonneg hge0]; simpa [B, abs_of_nonneg hy0] using hleB
  · have hle0 : g y ≤ 0 := by simpa [hg0] using hmonoG hyMem h0Mem hy0
    have hgeB : B y ≤ g y := by
      have hd := hmonoDiff hyMem h0Mem hy0; simp only [Pi.sub_apply, hg0, hB0, sub_zero] at hd; linarith
    rw [abs_of_nonpos hle0]
    have hnegB : -B y = 2 * |y| ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - y ^ 2)) := by
      simp only [B, abs_of_nonpos hy0]; rw [Odd.neg_pow ⟨N, rfl⟩ y]; ring
    linarith

theorem log_two_mem_52 : (ln2Lo52 : ℝ) / S_REAL < Real.log 2 ∧ Real.log 2 < (ln2Hi52 : ℝ) / S_REAL := by
  have hrem := abs_log_ratio_sub_partial_sum (y := (1 / 3 : ℝ)) (by norm_num) 18
  rw [show (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 by norm_num] at hrem
  have hsumCast : 2 * ∑ j ∈ Finset.range 18, (1 / 3 : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) =
      ((2 * ∑ j ∈ Finset.range 18, ((1 / 3 : ℚ) ^ (2 * j + 1) / (2 * j + 1 : ℚ)) : ℚ) : ℝ) := by
    push_cast; rfl
  have htail : 2 * |(1 / 3 : ℝ)| ^ (2 * 18 + 1) / (((2 * 18 + 1 : ℕ) : ℝ) * (1 - (1 / 3 : ℝ) ^ 2)) <
      1 / (10 : ℝ) ^ 17 := by norm_num
  have hloQ : (ln2Lo52 : ℚ) / (SCALE_NAT : ℚ) + 1 / (10 : ℚ) ^ 17 <
      2 * ∑ j ∈ Finset.range 18, ((1 / 3 : ℚ) ^ (2 * j + 1) / (2 * j + 1 : ℚ)) := by
    norm_num [ln2Lo52, SCALE_NAT, Finset.sum_range_succ]
  have hhiQ : 2 * ∑ j ∈ Finset.range 18, ((1 / 3 : ℚ) ^ (2 * j + 1) / (2 * j + 1 : ℚ)) + 1 / (10 : ℚ) ^ 17 <
      (ln2Hi52 : ℚ) / (SCALE_NAT : ℚ) := by
    norm_num [ln2Hi52, SCALE_NAT, Finset.sum_range_succ]
  have hloR : (ln2Lo52 : ℝ) / S_REAL + 1 / (10 : ℝ) ^ 17 <
      2 * ∑ j ∈ Finset.range 18, (1 / 3 : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
    rw [hsumCast]; simpa [S_REAL] using Rat.cast_lt (K := ℝ).mpr hloQ
  have hhiR : 2 * ∑ j ∈ Finset.range 18, (1 / 3 : ℝ) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) + 1 / (10 : ℝ) ^ 17 <
      (ln2Hi52 : ℝ) / S_REAL := by
    rw [hsumCast]; simpa [S_REAL] using Rat.cast_lt (K := ℝ).mpr hhiQ
  rcases abs_le.mp hrem with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

theorem atanhSeriesLoop_contains {y : ℝ} {ySq : FpInterval} (hy2 : ySq.contains (y * y)) :
    ∀ (fuel m : Nat) (yp acc : FpInterval) (sAcc : ℝ),
      yp.contains (y ^ (2 * m + 1)) → acc.contains sAcc →
      (atanhSeriesLoop fuel (2 * m + 1) ySq yp acc).contains
        (sAcc + 2 * ∑ j ∈ Finset.range fuel, y ^ (2 * (m + j) + 1) / ((2 * (m + j) + 1 : ℕ) : ℝ))
  | 0, _, _, _, _, _, hacc => by simpa [atanhSeriesLoop] using hacc
  | fuel + 1, m, yp, acc, sAcc, hyp, hacc => by
    have hS := S_REAL_pos
    have hkPos : 0 < 2 * m + 1 := by omega
    have hkR : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hkPos
    have hterm : (FpInterval.mk (intDivFloor (2 * yp.lo) (2 * m + 1))
        (intDivCeil (2 * yp.hi) (2 * m + 1))).contains
        (2 * y ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) := by
      unfold FpInterval.contains at hyp ⊢
      constructor
      · have hfl := (div_le_div_iff_of_pos_right hS).mpr (intDivFloor_le_real (2 * yp.lo) hkPos)
        have hrw : ((2 * yp.lo : Int) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) / S_REAL =
            2 * ((yp.lo : ℝ) / S_REAL) / ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
        exact le_trans hfl (by rw [hrw]; exact div_le_div_of_nonneg_right (by linarith [hyp.1]) hkR.le)
      · have hcl := (div_le_div_iff_of_pos_right hS).mpr (real_le_intDivCeil (2 * yp.hi) hkPos)
        have hrw : ((2 * yp.hi : Int) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) / S_REAL =
            2 * ((yp.hi : ℝ) / S_REAL) / ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
        have hnum : 2 * y ^ (2 * m + 1) ≤ 2 * ((yp.hi : ℝ) / S_REAL) := by linarith [hyp.2]
        exact le_trans (div_le_div_of_nonneg_right hnum hkR.le) (by rwa [hrw] at hcl)
    have hypNext : (yp.mul ySq).contains (y ^ (2 * (m + 1) + 1)) := by
      rw [show y ^ (2 * (m + 1) + 1) = y ^ (2 * m + 1) * (y * y) by ring]
      exact FpInterval.mul_contains hyp hy2
    have hstep := atanhSeriesLoop_contains hy2 fuel (m + 1) (yp.mul ySq)
      (acc.add ⟨intDivFloor (2 * yp.lo) (2 * m + 1), intDivCeil (2 * yp.hi) (2 * m + 1)⟩)
      (sAcc + 2 * y ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ))
      hypNext (FpInterval.add_contains hacc hterm)
    have hshift :
        sAcc + 2 * y ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) +
          2 * ∑ j ∈ Finset.range fuel, y ^ (2 * (m + 1 + j) + 1) / ((2 * (m + 1 + j) + 1 : ℕ) : ℝ) =
        sAcc + 2 * ∑ j ∈ Finset.range (fuel + 1), y ^ (2 * (m + j) + 1) / ((2 * (m + j) + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp_rw [show ∀ j, m + 1 + j = m + (j + 1) by intro j; omega]
      simp only [Nat.add_zero]; ring
    simp only [atanhSeriesLoop, evalStrictIvl_eq, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]
    rwa [hshift] at hstep

theorem logNat52Opt_sound {x : Nat} {ivl : FpInterval} (h : logNat52Opt x = some ivl) :
    ivl.contains (Real.log ((x : ℝ) / S_REAL)) := by
  unfold logNat52Opt at h
  by_cases hx0 : (x == 0) = true
  · simp [hx0] at h
  simp only [hx0, Bool.false_eq_true, ↓reduceIte] at h
  have hxPos : 0 < x := by cases x with | zero => simp at hx0 | succ _ => omega
  set e : Int := (binaryNormalize 64 x 0).2
  set pScale : Int := if e ≥ 0 then SCALE_INT <<< e.toNat else SCALE_INT
  set xScale : Int := if e ≥ 0 then Int.ofNat x else Int.ofNat x <<< (-e).toNat
  set num : Int := xScale - pScale
  set den : Nat := (xScale + pScale).toNat
  by_cases hbad : (den == 0 || decide (4 * num.natAbs > den)) = true
  · simp [hbad] at h
  simp only [hbad, Bool.false_eq_true, ↓reduceIte, evalStrictIvl_eq] at h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
  have hdenPos : 0 < den := by omega
  have hnumLe : 4 * num.natAbs ≤ den := by omega
  have hS := S_REAL_pos
  have hxSPos : 0 < xScale := by
    dsimp only [xScale]; split_ifs
    · exact Int.ofNat_lt.mpr hxPos
    · rw [Int.shiftLeft_eq]; exact Int.mul_pos (Int.ofNat_lt.mpr hxPos) (Int.pow_pos (by omega))
  have hpSPos : 0 < pScale := by
    dsimp only [pScale]; split_ifs
    · rw [Int.shiftLeft_eq]
      exact Int.mul_pos (by unfold SCALE_INT; omega) (Int.pow_pos (by omega))
    · unfold SCALE_INT; omega
  have hdenEq : (den : Int) = xScale + pScale := by dsimp only [den]; omega
  have hlogSplit : Real.log ((x : ℝ) / S_REAL) =
      (e : ℝ) * Real.log 2 + Real.log ((xScale : ℝ) / (pScale : ℝ)) := by
    have hxSR : (0 : ℝ) < (xScale : ℝ) := Int.cast_pos.mpr hxSPos
    have hpSR : (0 : ℝ) < (pScale : ℝ) := Int.cast_pos.mpr hpSPos
    have hpow : (x : ℝ) / S_REAL = (2 : ℝ) ^ e * ((xScale : ℝ) / (pScale : ℝ)) := by
      dsimp only [pScale, xScale]; split_ifs with he
      · have hz : (2 : ℝ) ^ e = (2 : ℝ) ^ e.toNat := by
          conv_lhs => rw [show e = (e.toNat : ℤ) by omega]; exact zpow_natCast 2 e.toNat
        have hxCast : ((Int.ofNat x : Int) : ℝ) = (x : ℝ) := by norm_cast
        rw [hz, Int.shiftLeft_eq]; push_cast; rw [SCALE_INT_cast, hxCast]
        have h2 : (2 : ℝ) ^ e.toNat ≠ 0 := by positivity
        field_simp [hS.ne', h2]
      · have hz : (2 : ℝ) ^ e = ((2 : ℝ) ^ (-e).toNat)⁻¹ := by
          conv_lhs => rw [show e = -((-e).toNat : ℤ) by omega]; rw [zpow_neg, zpow_natCast]
        have hxCast : ((Int.ofNat x <<< (-e).toNat : Int) : ℝ) = (x : ℝ) * (2 : ℝ) ^ (-e).toNat := by
          rw [Int.shiftLeft_eq]; push_cast; norm_cast
        rw [hz, hxCast, SCALE_INT_cast]
        have h2 : (2 : ℝ) ^ (-e).toNat ≠ 0 := by positivity
        field_simp [hS.ne', h2]
    rw [hpow, Real.log_mul (zpow_pos (by norm_num : (0 : ℝ) < 2) e).ne' (div_pos hxSR hpSR).ne',
      Real.log_zpow]
  let y : ℝ := (num : ℝ) / (den : ℝ)
  have hyAbs : |y| ≤ 1 / 4 := by
    have h4 : 4 * |(num : ℝ)| ≤ (den : ℝ) := by rw [← natAbs_cast_real]; exact_mod_cast hnumLe
    have hdR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hdenPos
    rw [abs_div, abs_of_pos hdR, div_le_iff₀ hdR]; linarith
  have hratio : (1 + y) / (1 - y) = (xScale : ℝ) / (pScale : ℝ) := by
    have hdR : (den : ℝ) = (xScale : ℝ) + (pScale : ℝ) := by exact_mod_cast hdenEq
    have hnR : (num : ℝ) = (xScale : ℝ) - (pScale : ℝ) := by push_cast [num]; ring
    have hpNe : (pScale : ℝ) ≠ 0 := (Int.cast_pos.mpr hpSPos).ne'
    have hsumNe : (xScale : ℝ) + (pScale : ℝ) ≠ 0 := by
      have hxSR' : (0 : ℝ) < (xScale : ℝ) := Int.cast_pos.mpr hxSPos
      have hpSR' : (0 : ℝ) < (pScale : ℝ) := Int.cast_pos.mpr hpSPos
      linarith
    dsimp only [y]; rw [hnR, hdR]; field_simp [hpNe, hsumNe]; ring
  let yIvl : FpInterval := ⟨intDivFloor (num <<< SCALE_BITS) den, intDivCeil (num <<< SCALE_BITS) den⟩
  have hyIvl : yIvl.contains y := by
    have hsh : ((num <<< SCALE_BITS : Int) : ℝ) = (num : ℝ) * S_REAL := by
      rw [Int.shiftLeft_eq]; push_cast; rw [← S_REAL_eq_pow]
    have hfl := intDivFloor_le_real (num <<< SCALE_BITS) hdenPos
    have hcl := real_le_intDivCeil (num <<< SCALE_BITS) hdenPos
    rw [hsh, show (num : ℝ) * S_REAL / (den : ℝ) = y * S_REAL by dsimp only [y]; ring] at hfl hcl
    exact ⟨(div_le_iff₀ hS).mpr hfl, (le_div_iff₀ hS).mpr hcl⟩
  have hser : (atanhSeriesLoop 12 1 (yIvl.mul yIvl) yIvl ⟨0, 0⟩).contains
      (2 * ∑ j ∈ Finset.range 12, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
    have h0 := atanhSeriesLoop_contains (FpInterval.mul_contains hyIvl hyIvl) 12 0 yIvl ⟨0, 0⟩ (0 : ℝ)
      (by simpa using hyIvl) (⟨by simp, by simp⟩ : (FpInterval.mk 0 0).contains (0 : ℝ))
    simpa using h0
  let shiftLog : FpInterval := if e ≥ 0 then ⟨e * ln2Lo52, e * ln2Hi52⟩ else ⟨e * ln2Hi52, e * ln2Lo52⟩
  have hshiftLog : shiftLog.contains ((e : ℝ) * Real.log 2) := by
    have hln2 := log_two_mem_52
    dsimp only [shiftLog]; split_ifs with he
    · have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      constructor <;> (push_cast; rw [mul_div_assoc])
      · exact mul_le_mul_of_nonneg_left hln2.1.le heR
      · exact mul_le_mul_of_nonneg_left hln2.2.le heR
    · have heR : (e : ℝ) ≤ 0 := by exact_mod_cast (show e ≤ 0 by omega)
      constructor <;> (push_cast; rw [mul_div_assoc])
      · exact mul_le_mul_of_nonpos_left hln2.2.le heR
      · exact mul_le_mul_of_nonpos_left hln2.1.le heR
  have htot := FpInterval.add_contains hshiftLog hser
  have htail : |Real.log ((1 + y) / (1 - y)) - 2 * ∑ j ∈ Finset.range 12, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)| ≤
      4 / S_REAL := by
    have h1 := abs_log_ratio_sub_partial_sum (lt_of_le_of_lt hyAbs (by norm_num)) 12
    have hy2 : y ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    have hfrac : 2 * |y| ^ (2 * 12 + 1) / (((2 * 12 + 1 : ℕ) : ℝ) * (1 - y ^ 2)) ≤
        (2 * (1 / 4 : ℝ) ^ 25) / (25 * (15 / 16 : ℝ)) :=
      div_le_div₀ (by positivity)
        (by linarith [pow_le_pow_left₀ (abs_nonneg y) hyAbs 25])
        (by positivity) (by push_cast; linarith)
    exact le_trans h1 (le_trans hfrac (by rw [S_REAL_eq]; norm_num))
  change some
      ⟨(shiftLog.add (atanhSeriesLoop 12 1 (yIvl.mul yIvl) yIvl ⟨0, 0⟩)).lo - 4,
       (shiftLog.add (atanhSeriesLoop 12 1 (yIvl.mul yIvl) yIvl ⟨0, 0⟩)).hi + 4⟩ = some ivl at h
  injection h with hivl
  rw [← hivl, hlogSplit, ← hratio]
  rcases abs_le.mp htail with ⟨ht1, ht2⟩
  have hlo : ((shiftLog.add (atanhSeriesLoop 12 1 (yIvl.mul yIvl) yIvl ⟨0, 0⟩)).lo : ℝ) / S_REAL ≤
      (e : ℝ) * Real.log 2 + 2 * ∑ j ∈ Finset.range 12, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := htot.1
  have hhi : (e : ℝ) * Real.log 2 + 2 * ∑ j ∈ Finset.range 12, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) ≤
      ((shiftLog.add (atanhSeriesLoop 12 1 (yIvl.mul yIvl) yIvl ⟨0, 0⟩)).hi : ℝ) / S_REAL := htot.2
  simp only [FpInterval.contains]
  constructor
  · push_cast
    have hdiv : (((shiftLog.add (atanhSeriesLoop 12 1 (yIvl.mul yIvl) yIvl ⟨0, 0⟩)).lo : ℝ) - 4) / S_REAL =
        ((shiftLog.add (atanhSeriesLoop 12 1 (yIvl.mul yIvl) yIvl ⟨0, 0⟩)).lo : ℝ) / S_REAL - 4 / S_REAL :=
      sub_div _ _ _
    linarith
  · push_cast
    have hdiv : (((shiftLog.add (atanhSeriesLoop 12 1 (yIvl.mul yIvl) yIvl ⟨0, 0⟩)).hi : ℝ) + 4) / S_REAL =
        ((shiftLog.add (atanhSeriesLoop 12 1 (yIvl.mul yIvl) yIvl ⟨0, 0⟩)).hi : ℝ) / S_REAL + 4 / S_REAL :=
      add_div _ _ _
    linarith

end ZhangZagierC82a
