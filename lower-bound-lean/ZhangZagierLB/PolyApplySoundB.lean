module

public import ZhangZagierLB.PolyApplySoundA

@[expose] public section

namespace ZhangZagierC82a

open Real Complex Polynomial


private theorem poly_q_pert_bound
    {v0 A : ℂ} {v0x v0y ax ay eA_int qn : Int} {ev0 av0LoN : Nat} {eA_extra : ℝ}
    (havN_pos : 0 < av0LoN) (hden_pos : 0 < v0x * v0x + v0y * v0y)
    (hv0_ne : v0 ≠ 0) (hv0h_ne : toC (v0x, v0y) ≠ 0)
    (hv0_lb : (av0LoN : ℝ) / S_REAL ≤ ‖v0‖)
    (hv0_err : ‖toC (v0x, v0y) - v0‖ ≤ (ev0 : ℝ) / S_REAL)
    (hv0_ratio : ‖toC (v0x, v0y) / v0‖ ≤ 4 / 3)
    (hA_err : ‖A - toC (ax, ay)‖ ≤ (eA_int : ℝ) / S_REAL + eA_extra)
    (hqn : ‖toC (intDivFloor ((ax * v0x + ay * v0y) * SCALE_INT) (v0x * v0x + v0y * v0y).toNat,
                 intDivFloor ((ay * v0x - ax * v0y) * SCALE_INT) (v0x * v0x + v0y * v0y).toNat)‖ ≤ (qn : ℝ) / S_REAL) :
    let den := (v0x * v0x + v0y * v0y).toNat
    let qx := intDivFloor ((ax * v0x + ay * v0y) * SCALE_INT) den
    let qy := intDivFloor ((ay * v0x - ax * v0y) * SCALE_INT) den
    ‖A / v0 - toC (qx, qy)‖ ≤
      ((intDivCeil ((eA_int + fpMulHi qn (Int.ofNat ev0)) * SCALE_INT) av0LoN + 2 : Int) : ℝ) / S_REAL +
        eA_extra / ((av0LoN : ℝ) / S_REAL) := by
  intro den qx qy
  have hS := S_REAL_pos
  set v0h := toC (v0x, v0y)
  have hid : A / v0 - toC (qx, qy) =
      (A - toC (ax, ay)) / v0 + (v0h - v0) * toC (qx, qy) / v0 + (v0h / v0) * (toC (ax, ay) / v0h - toC (qx, qy)) := by
    field_simp [hv0_ne, hv0h_ne]; ring
  rw [hid]
  have hcd := cdiv_approx (ax := ax) (ay := ay) hden_pos
  have h1 : ‖(A - toC (ax, ay)) / v0‖ ≤ ((eA_int : ℝ) / S_REAL + eA_extra) / ((av0LoN : ℝ) / S_REAL) := by
    rw [norm_div]
    exact div_le_div₀ (le_trans (norm_nonneg _) hA_err) hA_err (div_pos (Nat.cast_pos.mpr havN_pos) hS) hv0_lb
  have h2 : ‖(v0h - v0) * toC (qx, qy) / v0‖ ≤ ((fpMulHi qn (Int.ofNat ev0) : ℝ) / S_REAL) / ((av0LoN : ℝ) / S_REAL) := by
    rw [norm_div, norm_mul]
    have hnum : ‖v0h - v0‖ * ‖toC (qx, qy)‖ ≤ (fpMulHi qn (Int.ofNat ev0) : ℝ) / S_REAL := by
      have hm := mul_le_mul hv0_err hqn (norm_nonneg _) (by positivity)
      have hmc := real_le_fpMulHi qn (Int.ofNat ev0)
      rw [Int.ofNat_eq_natCast, Int.cast_natCast] at hmc
      rw [mul_comm ((ev0 : ℝ) / S_REAL)] at hm
      exact le_trans hm hmc
    exact div_le_div₀ (le_trans (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hnum) hnum (div_pos (Nat.cast_pos.mpr havN_pos) hS) hv0_lb
  have h3 : ‖(v0h / v0) * (toC (ax, ay) / v0h - toC (qx, qy))‖ ≤ 2 / S_REAL := by
    rw [norm_mul, norm_sub_rev]
    exact le_trans (mul_le_mul hv0_ratio hcd (norm_nonneg _) (by norm_num))
      (by linarith [show (4 / 3 : ℝ) * (3 / (2 * S_REAL)) = 2 / S_REAL by ring])
  have hceil := real_le_intDivCeil_S ((eA_int + fpMulHi qn (Int.ofNat ev0)) * SCALE_INT) havN_pos
  have hrew : ((((eA_int + fpMulHi qn (Int.ofNat ev0)) * SCALE_INT : Int) : ℝ) / S_REAL) / (av0LoN : ℝ) =
      ((eA_int : ℝ) / S_REAL + (fpMulHi qn (Int.ofNat ev0) : ℝ) / S_REAL) / ((av0LoN : ℝ) / S_REAL) := by
    push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', (Nat.cast_pos.mpr havN_pos).ne']
  rw [hrew] at hceil
  have ha := norm_add_le ((A - toC (ax, ay)) / v0 + (v0h - v0) * toC (qx, qy) / v0) ((v0h / v0) * (toC (ax, ay) / v0h - toC (qx, qy)))
  have hb := norm_add_le ((A - toC (ax, ay)) / v0) ((v0h - v0) * toC (qx, qy) / v0)
  have hadd_goal : ((intDivCeil ((eA_int + fpMulHi qn (Int.ofNat ev0)) * SCALE_INT) av0LoN + 2 : Int) : ℝ) / S_REAL =
      (intDivCeil ((eA_int + fpMulHi qn (Int.ofNat ev0)) * SCALE_INT) av0LoN : ℝ) / S_REAL + 2 / S_REAL := by
    rw [Int.cast_add, add_div]; norm_num
  have hsplit : ((eA_int : ℝ) / S_REAL + eA_extra) / ((av0LoN : ℝ) / S_REAL) +
      ((fpMulHi qn (Int.ofNat ev0) : ℝ) / S_REAL) / ((av0LoN : ℝ) / S_REAL) =
      ((eA_int : ℝ) / S_REAL + (fpMulHi qn (Int.ofNat ev0) : ℝ) / S_REAL) / ((av0LoN : ℝ) / S_REAL) +
      eA_extra / ((av0LoN : ℝ) / S_REAL) := by ring
  rw [hadd_goal]; linarith

private theorem poly_a1_bound {v1 : ℂ} {v1x v1y hHi hMid : Int} {ev1 : Nat} {h : ℝ}
    (hh_pos : 0 < h) (hh_le : h ≤ (hHi : ℝ) / S_REAL)
    (hhMid_lo : (hMid : ℝ) / S_REAL ≤ h) (hhMid_err : h - (hMid : ℝ) / S_REAL ≤ 1 / S_REAL)
    (hv1_err : ‖toC (v1x, v1y) - v1‖ ≤ (ev1 : ℝ) / S_REAL) :
    ‖v1 * (h : ℂ) - toC (fpMulLo v1x hMid, fpMulLo v1y hMid)‖ ≤
      ((fpMulHi (Int.ofNat ev1) hHi + intDivCeil (Int.ofNat (normCeil52 v1x v1y)) SCALE_NAT + 4 : Int) : ℝ) / S_REAL + 0 := by
  have hS := S_REAL_pos
  have htri : v1 * (h : ℂ) - toC (fpMulLo v1x hMid, fpMulLo v1y hMid) =
      (v1 - toC (v1x, v1y)) * (h : ℂ) +
      toC (v1x, v1y) * ((h - (hMid : ℝ) / S_REAL : ℝ) : ℂ) +
      (toC (v1x, v1y) * (((hMid : ℝ) / S_REAL : ℝ) : ℂ) - toC (fpMulLo v1x hMid, fpMulLo v1y hMid)) := by push_cast; ring
  rw [htri]
  have ht1 : ‖(v1 - toC (v1x, v1y)) * (h : ℂ)‖ ≤ (fpMulHi (Int.ofNat ev1) hHi : ℝ) / S_REAL := by
    rw [norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
    have hm := mul_le_mul hv1_err hh_le hh_pos.le (by positivity)
    have hmc := real_le_fpMulHi (Int.ofNat ev1) hHi
    rw [Int.ofNat_eq_natCast, Int.cast_natCast] at hmc; exact le_trans hm hmc
  have ht2 : ‖toC (v1x, v1y) * ((h - (hMid : ℝ) / S_REAL : ℝ) : ℂ)‖ ≤ (intDivCeil (Int.ofNat (normCeil52 v1x v1y)) SCALE_NAT : ℝ) / S_REAL := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hm := mul_le_mul (norm_toC_le_normCeil52 v1x v1y) hhMid_err (by linarith) (by positivity)
    have hc := real_le_intDivCeil_S (Int.ofNat (normCeil52 v1x v1y)) (b := SCALE_NAT) (by unfold SCALE_NAT; positivity)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast] at hc
    have hrew : ((normCeil52 v1x v1y : ℝ) / S_REAL) / (SCALE_NAT : ℝ) = ((normCeil52 v1x v1y : ℝ) / S_REAL) * (1 / S_REAL) := by
      rw [show (SCALE_NAT : ℝ) = S_REAL from rfl]; ring
    exact le_trans hm (by rw [← hrew]; exact hc)
  have ht3 : ‖toC (v1x, v1y) * (((hMid : ℝ) / S_REAL : ℝ) : ℂ) - toC (fpMulLo v1x hMid, fpMulLo v1y hMid)‖ ≤ 4 / S_REAL := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    have hre : |(toC (v1x, v1y) * (((hMid : ℝ) / S_REAL : ℝ) : ℂ) - toC (fpMulLo v1x hMid, fpMulLo v1y hMid)).re| ≤ 1 / S_REAL := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, toC_re]
      rw [abs_le]; exact ⟨by linarith [fpMulLo_le_real v1x hMid], by linarith [fpMulLo_ge_real_sub v1x hMid]⟩
    have him : |(toC (v1x, v1y) * (((hMid : ℝ) / S_REAL : ℝ) : ℂ) - toC (fpMulLo v1x hMid, fpMulLo v1y hMid)).im| ≤ 1 / S_REAL := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, toC_im]
      rw [abs_le]; exact ⟨by linarith [fpMulLo_le_real v1y hMid], by linarith [fpMulLo_ge_real_sub v1y hMid]⟩
    have h24 : 1 / S_REAL + 1 / S_REAL ≤ 4 / S_REAL := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hS.le
    exact le_trans (add_le_add hre him) h24
  have ha := norm_add_le ((v1 - toC (v1x, v1y)) * (h : ℂ) + toC (v1x, v1y) * ((h - (hMid : ℝ) / S_REAL : ℝ) : ℂ))
      (toC (v1x, v1y) * (((hMid : ℝ) / S_REAL : ℝ) : ℂ) - toC (fpMulLo v1x hMid, fpMulLo v1y hMid))
  have hb := norm_add_le ((v1 - toC (v1x, v1y)) * (h : ℂ)) (toC (v1x, v1y) * ((h - (hMid : ℝ) / S_REAL : ℝ) : ℂ))
  have hgoal_eq : ((fpMulHi (Int.ofNat ev1) hHi + intDivCeil (Int.ofNat (normCeil52 v1x v1y)) SCALE_NAT + 4 : Int) : ℝ) / S_REAL =
      (fpMulHi (Int.ofNat ev1) hHi : ℝ) / S_REAL + (intDivCeil (Int.ofNat (normCeil52 v1x v1y)) SCALE_NAT : ℝ) / S_REAL + 4 / S_REAL := by
    rw [Int.cast_add, Int.cast_add, add_div, add_div]; norm_num
  rw [hgoal_eq, add_zero]; linarith

private theorem poly_ak_bound {vk : ℂ} {vkx vky hkHi hPrevHi hkMid : Int} {evk divFac mulFac : Nat} {hk Mk : ℝ}
    (hdiv_pos : 0 < divFac) (hhk_nn : 0 ≤ hk) (hhk_le : hk ≤ (hkHi : ℝ) / S_REAL) (hprev_nn : 0 ≤ (hPrevHi : ℝ) / S_REAL)
    (hvk_err : ‖toC (vkx, vky) - vk‖ ≤ (evk : ℝ) / S_REAL) (hvk_norm : ‖vk‖ ≤ Mk) :
    ‖vk * ((hk / (divFac : ℝ) : ℝ) : ℂ) - toC (intDivFloor (fpMulLo vkx hkMid) divFac, intDivFloor (fpMulLo vky hkMid) divFac)‖ ≤
      ((intDivCeil (fpMulHi (Int.ofNat evk) hkHi + (mulFac : Int) * intDivCeil (fpMulHi (Int.ofNat (normCeil52 vkx vky)) hPrevHi) SCALE_NAT) divFac + 4 : Int) : ℝ) / S_REAL +
      (Mk + (evk : ℝ) / S_REAL) * |hk - (hkMid : ℝ) / S_REAL| / (divFac : ℝ) := by
  have hS := S_REAL_pos
  have hdR : (0 : ℝ) < (divFac : ℝ) := Nat.cast_pos.mpr hdiv_pos
  have htri : vk * ((hk / (divFac : ℝ) : ℝ) : ℂ) - toC (intDivFloor (fpMulLo vkx hkMid) divFac, intDivFloor (fpMulLo vky hkMid) divFac) =
      (vk - toC (vkx, vky)) * ((hk / (divFac : ℝ) : ℝ) : ℂ) +
      toC (vkx, vky) * (((hk - (hkMid : ℝ) / S_REAL) / (divFac : ℝ) : ℝ) : ℂ) +
      (toC (vkx, vky) * ((((hkMid : ℝ) / S_REAL) / (divFac : ℝ) : ℝ) : ℂ) -
        toC (intDivFloor (fpMulLo vkx hkMid) divFac, intDivFloor (fpMulLo vky hkMid) divFac)) := by push_cast; ring
  rw [htri]
  have ht1 : ‖(vk - toC (vkx, vky)) * ((hk / (divFac : ℝ) : ℝ) : ℂ)‖ ≤
      (intDivCeil (fpMulHi (Int.ofNat evk) hkHi + (mulFac : Int) * intDivCeil (fpMulHi (Int.ofNat (normCeil52 vkx vky)) hPrevHi) SCALE_NAT) divFac : ℝ) / S_REAL := by
    rw [norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hhk_nn hdR.le)]
    have hm := mul_le_mul hvk_err hhk_le hhk_nn (by positivity)
    have hmc := real_le_fpMulHi (Int.ofNat evk) hkHi; rw [Int.ofNat_eq_natCast, Int.cast_natCast] at hmc
    have hnn : (0 : ℝ) ≤ ((mulFac : Int) * intDivCeil (fpMulHi (Int.ofNat (normCeil52 vkx vky)) hPrevHi) SCALE_NAT : ℝ) / S_REAL := by
      have h1 : 0 ≤ (fpMulHi (Int.ofNat (normCeil52 vkx vky)) hPrevHi : ℝ) / S_REAL := by
        have h1a := real_le_fpMulHi (Int.ofNat (normCeil52 vkx vky)) hPrevHi
        rw [Int.ofNat_eq_natCast, Int.cast_natCast] at h1a
        exact le_trans (mul_nonneg (by positivity) hprev_nn) h1a
      have h2 := real_le_intDivCeil_S (fpMulHi (Int.ofNat (normCeil52 vkx vky)) hPrevHi) (b := SCALE_NAT) (by unfold SCALE_NAT; positivity)
      have h3 : 0 ≤ (intDivCeil (fpMulHi (Int.ofNat (normCeil52 vkx vky)) hPrevHi) SCALE_NAT : ℝ) / S_REAL :=
        le_trans (div_nonneg h1 (by positivity)) h2
      rw [Int.cast_natCast, mul_div_assoc]; exact mul_nonneg (Nat.cast_nonneg _) h3
    have hc := real_le_intDivCeil_S (fpMulHi (Int.ofNat evk) hkHi + (mulFac : Int) * intDivCeil (fpMulHi (Int.ofNat (normCeil52 vkx vky)) hPrevHi) SCALE_NAT) hdiv_pos
    rw [Int.cast_add, add_div] at hc
    have hdiv_le : ‖toC (vkx, vky) - vk‖ * (hk / (divFac : ℝ)) ≤ ((fpMulHi (Int.ofNat evk) hkHi : ℝ) / S_REAL) / (divFac : ℝ) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_trans hm hmc) hdR.le
    have hadd_le : ((fpMulHi (Int.ofNat evk) hkHi : ℝ) / S_REAL) / (divFac : ℝ) ≤
        ((fpMulHi (Int.ofNat evk) hkHi : ℝ) / S_REAL + ((mulFac : Int) * intDivCeil (fpMulHi (Int.ofNat (normCeil52 vkx vky)) hPrevHi) SCALE_NAT : ℝ) / S_REAL) / (divFac : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hdR.le
    rw [Int.cast_mul] at hc
    exact le_trans hdiv_le (le_trans hadd_le hc)
  have ht2 : ‖toC (vkx, vky) * (((hk - (hkMid : ℝ) / S_REAL) / (divFac : ℝ) : ℝ) : ℂ)‖ ≤
      (Mk + (evk : ℝ) / S_REAL) * |hk - (hkMid : ℝ) / S_REAL| / (divFac : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hdR]
    have hv_bd : ‖toC (vkx, vky)‖ ≤ Mk + (evk : ℝ) / S_REAL := by
      have := norm_add_le (toC (vkx, vky) - vk) vk; rw [sub_add_cancel] at this; linarith
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hv_bd (by positivity)
  have ht3 : ‖toC (vkx, vky) * ((((hkMid : ℝ) / S_REAL) / (divFac : ℝ) : ℝ) : ℂ) -
      toC (intDivFloor (fpMulLo vkx hkMid) divFac, intDivFloor (fpMulLo vky hkMid) divFac)‖ ≤ 4 / S_REAL := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    have hcomp : ∀ x : Int, |((x : ℝ) / S_REAL) * (((hkMid : ℝ) / S_REAL) / (divFac : ℝ)) - (intDivFloor (fpMulLo x hkMid) divFac : ℝ) / S_REAL| ≤ 2 / S_REAL := fun x => by
      have h1 := fpMulLo_le_real x hkMid; have h2 := fpMulLo_ge_real_sub x hkMid
      have h3 := intDivFloor_le_S (fpMulLo x hkMid) hdiv_pos; have h4 := intDivFloor_ge_S_sub (fpMulLo x hkMid) hdiv_pos
      have hd1 : (1 : ℝ) ≤ (divFac : ℝ) := by exact_mod_cast hdiv_pos
      have hdiv_1 : (1 / S_REAL) / (divFac : ℝ) ≤ 1 / S_REAL := div_le_self (by positivity) hd1
      have hlo : (fpMulLo x hkMid : ℝ) / S_REAL / (divFac : ℝ) ≤ (((x : ℝ) / S_REAL) * ((hkMid : ℝ) / S_REAL)) / (divFac : ℝ) :=
        div_le_div_of_nonneg_right h1 hdR.le
      have hhi : (((x : ℝ) / S_REAL) * ((hkMid : ℝ) / S_REAL)) / (divFac : ℝ) - (1 / S_REAL) / (divFac : ℝ) ≤ (fpMulLo x hkMid : ℝ) / S_REAL / (divFac : ℝ) := by
        have := div_le_div_of_nonneg_right h2 hdR.le; rwa [sub_div] at this
      have h2S : 1 / S_REAL + 1 / S_REAL = 2 / S_REAL := by ring
      have hS_nn : 0 ≤ 1 / S_REAL := by positivity
      rw [← mul_div_assoc, abs_le]; constructor <;> linarith only [hlo, hhi, h3, h4, hdiv_1, h2S, hS_nn]
    have hre : |(toC (vkx, vky) * ((((hkMid : ℝ) / S_REAL) / (divFac : ℝ) : ℝ) : ℂ) -
        toC (intDivFloor (fpMulLo vkx hkMid) divFac, intDivFloor (fpMulLo vky hkMid) divFac)).re| ≤ 2 / S_REAL := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, toC_re]; exact hcomp vkx
    have him : |(toC (vkx, vky) * ((((hkMid : ℝ) / S_REAL) / (divFac : ℝ) : ℝ) : ℂ) -
        toC (intDivFloor (fpMulLo vkx hkMid) divFac, intDivFloor (fpMulLo vky hkMid) divFac)).im| ≤ 2 / S_REAL := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, toC_im]; exact hcomp vky
    linarith [show 2 / S_REAL + 2 / S_REAL = 4 / S_REAL by ring]
  have ha := norm_add_le ((vk - toC (vkx, vky)) * ((hk / (divFac : ℝ) : ℝ) : ℂ) + toC (vkx, vky) * (((hk - (hkMid : ℝ) / S_REAL) / (divFac : ℝ) : ℝ) : ℂ))
      (toC (vkx, vky) * ((((hkMid : ℝ) / S_REAL) / (divFac : ℝ) : ℝ) : ℂ) - toC (intDivFloor (fpMulLo vkx hkMid) divFac, intDivFloor (fpMulLo vky hkMid) divFac))
  have hb := norm_add_le ((vk - toC (vkx, vky)) * ((hk / (divFac : ℝ) : ℝ) : ℂ))
      (toC (vkx, vky) * (((hk - (hkMid : ℝ) / S_REAL) / (divFac : ℝ) : ℝ) : ℂ))
  have hgoal_eq : ((intDivCeil (fpMulHi (Int.ofNat evk) hkHi + (mulFac : Int) * intDivCeil (fpMulHi (Int.ofNat (normCeil52 vkx vky)) hPrevHi) SCALE_NAT) divFac + 4 : Int) : ℝ) / S_REAL =
      (intDivCeil (fpMulHi (Int.ofNat evk) hkHi + (mulFac : Int) * intDivCeil (fpMulHi (Int.ofNat (normCeil52 vkx vky)) hPrevHi) SCALE_NAT) divFac : ℝ) / S_REAL + 4 / S_REAL := by
    rw [Int.cast_add, add_div]; norm_num
  rw [hgoal_eq]; linarith

theorem applyOnePoly_errQ_sound
    {zx zy hHi hMid h2Hi h3Hi rad4Hi h2Mid h3Mid : Int} {ps : PolySpec} {w tm h u : ℝ} {Q : Polynomial ℤ}
    (hps : PolySpecSound ps w Q)
    (hz_err : ‖toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ 2000 / S_REAL)
    (hh_pos : 0 < h) (hh_le : h ≤ (hHi : ℝ) / S_REAL) (hh2_le : h ^ 2 ≤ (h2Hi : ℝ) / S_REAL) (hh3_le : h ^ 3 ≤ (h3Hi : ℝ) / S_REAL)
    (hhMid_lo : (hMid : ℝ) / S_REAL ≤ h) (hhMid_err : h - (hMid : ℝ) / S_REAL ≤ 1 / S_REAL)
    (hslack : (ps.m4 : ℝ) * (h / 2) ^ 4 / 24 +
        ((∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2) + (ps.ev2 : ℝ) / S_REAL) *
          |h ^ 2 - (h2Mid : ℝ) / S_REAL| / 8 +
        ((ps.m3 : ℝ) + (ps.ev3 : ℝ) / S_REAL) * |h ^ 3 - (h3Mid : ℝ) / S_REAL| / 48 ≤
        (ps.m4 : ℝ) * ((rad4Hi : ℝ) / S_REAL) / 24)
    (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2)
    (hav_ge : ¬(Int.ofNat (normFloor52 (evalPolyLoop zx zy ps.coeffs 0 SCALE_INT 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩).v0x
        (evalPolyLoop zx zy ps.coeffs 0 SCALE_INT 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩).v0y) - Int.ofNat ps.ev0 < AV_THRESH)) :
    let v := evalPolyLoop zx zy ps.coeffs 0 SCALE_INT 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    let av0Lo : Int := Int.ofNat (normFloor52 v.v0x v.v0y) - Int.ofNat ps.ev0
    let av0LoN : Nat := av0Lo.toNat
    let den : Nat := (v.v0x * v.v0x + v.v0y * v.v0y).toNat
    let a1x := fpMulLo v.v1x hMid; let a1y := fpMulLo v.v1y hMid
    let a2x := intDivFloor (fpMulLo v.v2x h2Mid) 2; let a2y := intDivFloor (fpMulLo v.v2y h2Mid) 2
    let a3x := intDivFloor (fpMulLo v.v3x h3Mid) 6; let a3y := intDivFloor (fpMulLo v.v3y h3Mid) 6
    let q1x := intDivFloor ((a1x * v.v0x + a1y * v.v0y) * SCALE_INT) den
    let q1y := intDivFloor ((a1y * v.v0x - a1x * v.v0y) * SCALE_INT) den
    let q2x := intDivFloor ((a2x * v.v0x + a2y * v.v0y) * SCALE_INT) den
    let q2y := intDivFloor ((a2y * v.v0x - a2x * v.v0y) * SCALE_INT) den
    let q3x := intDivFloor ((a3x * v.v0x + a3y * v.v0y) * SCALE_INT) den
    let q3y := intDivFloor ((a3y * v.v0x - a3x * v.v0y) * SCALE_INT) den
    let q1n : Int := Int.ofNat (normCeil52 q1x q1y)
    let q2n : Int := Int.ofNat (normCeil52 q2x q2y)
    let q3n : Int := Int.ofNat (normCeil52 q3x q3y)
    let errA1 := fpMulHi (Int.ofNat ps.ev1) hHi + intDivCeil (Int.ofNat (normCeil52 v.v1x v.v1y)) SCALE_NAT + 4
    let errA2 := intDivCeil (fpMulHi (Int.ofNat ps.ev2) h2Hi + 2 * intDivCeil (fpMulHi (Int.ofNat (normCeil52 v.v2x v.v2y)) hHi) SCALE_NAT) 2 + 4
    let errA3 := intDivCeil (fpMulHi (Int.ofNat ps.ev3) h3Hi + 3 * intDivCeil (fpMulHi (Int.ofNat (normCeil52 v.v3x v.v3y)) h2Hi) SCALE_NAT) 6 + 4
    let eq1 := intDivCeil ((errA1 + fpMulHi q1n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    let eq2 := intDivCeil ((errA2 + fpMulHi q2n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    let eq3 := intDivCeil ((errA3 + fpMulHi q3n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    let errQ := intDivCeil (Int.ofNat ps.m4 * rad4Hi * SCALE_INT) (24 * av0LoN) +
      intDivCeil eq1 2 + intDivCeil eq2 4 + intDivCeil eq3 8
    polyEvalDeriv ps.coeffs 0 tm ≠ 0 ∧
    ‖((symPoly Q).map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + u * h)) / polyEvalDeriv ps.coeffs 0 tm -
      (1 + toC (q1x, q1y) * (u : ℂ) + toC (q2x, q2y) * ((u : ℂ) ^ 2) + toC (q3x, q3y) * ((u : ℂ) ^ 3))‖ ≤
      (errQ : ℝ) / S_REAL := by
  intro v av0Lo av0LoN den a1x a1y a2x a2y a3x a3y q1x q1y q2x q2y q3x q3y q1n q2n q3n errA1 errA2 errA3 eq1 eq2 eq3 errQ
  have hS := S_REAL_pos
  have hev := evalPolyLoop_sound ps.coeffs hps.hlen zx zy tm hz_err
  dsimp only at hev
  have hv0_err : ‖toC (v.v0x, v.v0y) - polyEvalDeriv ps.coeffs 0 tm‖ ≤ (ps.ev0 : ℝ) / S_REAL :=
    le_trans hev.1 (by have := div_le_div_of_nonneg_right hps.hev0 hS.le; linarith [show (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ)) * (2003 / S_REAL) = ((∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ)) * 2003) / S_REAL by ring])
  have hv1_err : ‖toC (v.v1x, v.v1y) - polyEvalDeriv ps.coeffs 1 tm‖ ≤ (ps.ev1 : ℝ) / S_REAL :=
    le_trans hev.2.1 (by have := div_le_div_of_nonneg_right hps.hev1 hS.le; linarith [show (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2) * (2003 / S_REAL) = ((∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2) * 2003) / S_REAL by ring])
  have hv2_err : ‖toC (v.v2x, v.v2y) - polyEvalDeriv ps.coeffs 2 tm‖ ≤ (ps.ev2 : ℝ) / S_REAL :=
    le_trans hev.2.2.1 (by have := div_le_div_of_nonneg_right hps.hev2 hS.le; linarith [show (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 3) * (2003 / S_REAL) = ((∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 3) * 2003) / S_REAL by ring])
  have hv3_err : ‖toC (v.v3x, v.v3y) - polyEvalDeriv ps.coeffs 3 tm‖ ≤ (ps.ev3 : ℝ) / S_REAL :=
    le_trans hev.2.2.2 (by have := div_le_div_of_nonneg_right hps.hev3 hS.le; linarith [show (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 4) * (2003 / S_REAL) = ((∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 4) * 2003) / S_REAL by ring])
  have hav_pos : AV_THRESH ≤ av0Lo := by dsimp only [av0Lo, v]; omega
  have hAV_pos : 0 < AV_THRESH.toNat := by unfold AV_THRESH; decide
  have havN_ge : AV_THRESH.toNat ≤ av0LoN := by dsimp only [av0LoN]; unfold AV_THRESH at hav_pos ⊢; omega
  have havN_pos : 0 < av0LoN := by omega
  have havN_cast : (av0LoN : ℝ) = (av0Lo : ℝ) := by
    have hZ : (av0LoN : Int) = av0Lo := by dsimp only [av0LoN]; unfold AV_THRESH at hav_pos; omega
    exact_mod_cast hZ
  have hv0_lb : (av0LoN : ℝ) / S_REAL ≤ ‖polyEvalDeriv ps.coeffs 0 tm‖ := by
    have hfl := normFloor52_le_norm_toC v.v0x v.v0y
    have htri := norm_add_le (toC (v.v0x, v.v0y) - polyEvalDeriv ps.coeffs 0 tm) (polyEvalDeriv ps.coeffs 0 tm)
    rw [sub_add_cancel] at htri
    rw [havN_cast]; dsimp only [av0Lo]; rw [Int.cast_sub, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_natCast, sub_div]; linarith
  have hv0_ne : polyEvalDeriv ps.coeffs 0 tm ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr havN_pos) hS) hv0_lb)
  have hfp_pos : 0 < normFloor52 v.v0x v.v0y := by
    have h1 : (AV_THRESH : Int) ≤ (normFloor52 v.v0x v.v0y : Int) - (ps.ev0 : Int) := by
      simpa [av0Lo] using hav_pos
    unfold AV_THRESH at h1; omega
  have hv0h_ne : toC (v.v0x, v.v0y) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hfp_pos) hS) (normFloor52_le_norm_toC v.v0x v.v0y))
  have hden_pos : 0 < v.v0x * v.v0x + v.v0y * v.v0y := by
    have hfl := normFloor52_sq_le v.v0x v.v0y
    have hsq : 0 < v.v0x.natAbs * v.v0x.natAbs + v.v0y.natAbs * v.v0y.natAbs := by nlinarith
    have hZ : ((v.v0x.natAbs * v.v0x.natAbs + v.v0y.natAbs * v.v0y.natAbs : Nat) : Int) = v.v0x * v.v0x + v.v0y * v.v0y := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Int.natAbs_mul_self', Int.natAbs_mul_self']
    omega
  have hv0_ratio : ‖toC (v.v0x, v.v0y) / polyEvalDeriv ps.coeffs 0 tm‖ ≤ 4 / 3 := by
    have h1 : ‖toC (v.v0x, v.v0y)‖ ≤ ‖polyEvalDeriv ps.coeffs 0 tm‖ + (ps.ev0 : ℝ) / S_REAL := by
      have := norm_add_le (toC (v.v0x, v.v0y) - polyEvalDeriv ps.coeffs 0 tm) (polyEvalDeriv ps.coeffs 0 tm)
      rw [sub_add_cancel] at this; linarith
    have hev0_tiny : (ps.ev0 : ℝ) / S_REAL ≤ (1 / 3) * ((av0LoN : ℝ) / S_REAL) := by
      have h1' : (ps.ev0 : ℝ) ≤ 50000000 := by exact_mod_cast hps.hev0_cap
      have h2' : (AV_THRESH.toNat : ℝ) ≤ (av0LoN : ℝ) := by exact_mod_cast havN_ge
      have h3' : (50000000 : ℝ) ≤ (1 / 3) * (AV_THRESH.toNat : ℝ) := by unfold AV_THRESH; norm_num
      have := div_le_div_of_nonneg_right (show (ps.ev0 : ℝ) ≤ (1 / 3) * (av0LoN : ℝ) by linarith) hS.le
      linarith [show (1 / 3) * (av0LoN : ℝ) / S_REAL = (1 / 3) * ((av0LoN : ℝ) / S_REAL) by ring]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hv0_ne)]; linarith
  have hA1 := poly_a1_bound hh_pos hh_le hhMid_lo hhMid_err hv1_err
  have hA2 := poly_ak_bound (divFac := 2) (mulFac := 2) (by omega) (by positivity) hh2_le (le_trans hh_pos.le hh_le)
    hv2_err (norm_polyEvalDeriv_le ps.coeffs 2 tm) (hkMid := h2Mid)
  have hA3 := poly_ak_bound (divFac := 6) (mulFac := 3) (by omega) (by positivity) hh3_le (le_trans (by positivity) hh2_le)
    hv3_err (le_trans (norm_polyEvalDeriv_le ps.coeffs 3 tm) hps.hm3) (hkMid := h3Mid)
  have hq1 := poly_q_pert_bound (qn := q1n) havN_pos hden_pos hv0_ne hv0h_ne hv0_lb hv0_err hv0_ratio hA1
    (by change ‖toC (q1x, q1y)‖ ≤ ((Int.ofNat (normCeil52 q1x q1y) : Int) : ℝ) / S_REAL
        rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact norm_toC_le_normCeil52 q1x q1y)
  have hq2 := poly_q_pert_bound (qn := q2n) havN_pos hden_pos hv0_ne hv0h_ne hv0_lb hv0_err hv0_ratio hA2
    (by change ‖toC (q2x, q2y)‖ ≤ ((Int.ofNat (normCeil52 q2x q2y) : Int) : ℝ) / S_REAL
        rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact norm_toC_le_normCeil52 q2x q2y)
  have hq3 := poly_q_pert_bound (qn := q3n) havN_pos hden_pos hv0_ne hv0h_ne hv0_lb hv0_err hv0_ratio hA3
    (by change ‖toC (q3x, q3y)‖ ≤ ((Int.ofNat (normCeil52 q3x q3y) : Int) : ℝ) / S_REAL
        rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact norm_toC_le_normCeil52 q3x q3y)
  dsimp only at hq1 hq2 hq3
  have htay := complex_taylor_rem (n := 4) (M := (ps.m4 : ℝ)) (by positivity)
    (f := polyEvalDeriv ps.coeffs) (fun j _ t => hasDerivAt_polyEvalDeriv ps.coeffs j t)
    (continuous_polyEvalDeriv ps.coeffs 4)
    (fun t => le_trans (norm_polyEvalDeriv_le ps.coeffs 4 t) hps.hm4) tm (u * h)
  have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu1, hu2⟩
  have huh : |u * h| ≤ h / 2 := by rw [abs_mul, abs_of_pos hh_pos]; nlinarith
  refine ⟨hv0_ne, ?_⟩
  rw [hps.heval]
  set v0 := polyEvalDeriv ps.coeffs 0 tm
  set M2 : ℝ := ∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2
  have htay_div : ‖polyEvalDeriv ps.coeffs 0 (tm + u * h) / v0 -
      (1 + (polyEvalDeriv ps.coeffs 1 tm * (h : ℂ)) / v0 * (u : ℂ) +
       (polyEvalDeriv ps.coeffs 2 tm * ((h ^ 2 / 2 : ℝ) : ℂ)) / v0 * ((u : ℂ) ^ 2) +
       (polyEvalDeriv ps.coeffs 3 tm * ((h ^ 3 / 6 : ℝ) : ℂ)) / v0 * ((u : ℂ) ^ 3))‖ ≤
      ((ps.m4 : ℝ) * (h / 2) ^ 4 / 24) / ((av0LoN : ℝ) / S_REAL) := by
    have hsum4 : ∑ j ∈ Finset.range 4, polyEvalDeriv ps.coeffs j tm * (((u * h : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) =
        v0 * (1 + (polyEvalDeriv ps.coeffs 1 tm * (h : ℂ)) / v0 * (u : ℂ) +
          (polyEvalDeriv ps.coeffs 2 tm * ((h ^ 2 / 2 : ℝ) : ℂ)) / v0 * ((u : ℂ) ^ 2) +
          (polyEvalDeriv ps.coeffs 3 tm * ((h ^ 3 / 6 : ℝ) : ℂ)) / v0 * ((u : ℂ) ^ 3)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, zero_add]
      simp only [Nat.factorial_zero, Nat.factorial_one, show (2 : Nat).factorial = 2 by decide,
          show (3 : Nat).factorial = 6 by decide, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one]
      push_cast; field_simp [hv0_ne]; ring
    have heq : polyEvalDeriv ps.coeffs 0 (tm + u * h) / v0 -
        (1 + (polyEvalDeriv ps.coeffs 1 tm * (h : ℂ)) / v0 * (u : ℂ) +
          (polyEvalDeriv ps.coeffs 2 tm * ((h ^ 2 / 2 : ℝ) : ℂ)) / v0 * ((u : ℂ) ^ 2) +
          (polyEvalDeriv ps.coeffs 3 tm * ((h ^ 3 / 6 : ℝ) : ℂ)) / v0 * ((u : ℂ) ^ 3)) =
        (polyEvalDeriv ps.coeffs 0 (tm + u * h) - ∑ j ∈ Finset.range 4, polyEvalDeriv ps.coeffs j tm * (((u * h : ℝ) : ℂ) ^ j / (j.factorial : ℂ))) / v0 := by
      rw [hsum4]; field_simp [hv0_ne]
    rw [heq, norm_div]
    have hnum : ‖polyEvalDeriv ps.coeffs 0 (tm + u * h) - ∑ j ∈ Finset.range 4, polyEvalDeriv ps.coeffs j tm * (((u * h : ℝ) : ℂ) ^ j / (j.factorial : ℂ))‖ ≤
        (ps.m4 : ℝ) * (h / 2) ^ 4 / 24 := by
      have hfac4 : ((4 : Nat).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hfac4] at htay
      exact le_trans htay (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) huh 4) (Nat.cast_nonneg _)) (by norm_num))
    exact div_le_div₀ (by positivity) hnum (div_pos (Nat.cast_pos.mpr havN_pos) hS) hv0_lb
  have hn1 : ‖((polyEvalDeriv ps.coeffs 1 tm * (h : ℂ)) / v0 - toC (q1x, q1y)) * (u : ℂ)‖ ≤ (intDivCeil eq1 2 : ℝ) / S_REAL := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hq1' : ‖(polyEvalDeriv ps.coeffs 1 tm * (h : ℂ)) / v0 - toC (q1x, q1y)‖ ≤ (eq1 : ℝ) / S_REAL := by
      simpa only [eq1, errA1, q1n, q1x, q1y, a1x, a1y, den, v0, zero_div, add_zero] using hq1
    have h1 := mul_le_mul hq1' hu_abs (abs_nonneg _) (le_trans (norm_nonneg _) hq1')
    have h2 := real_le_intDivCeil_S eq1 (b := 2) (by omega)
    rw [Nat.cast_ofNat] at h2
    have hrew : (eq1 : ℝ) / S_REAL * (1 / 2) = (eq1 : ℝ) / S_REAL / 2 := by ring
    linarith only [h1, h2, hrew]
  have hn2 : ‖((polyEvalDeriv ps.coeffs 2 tm * ((h ^ 2 / 2 : ℝ) : ℂ)) / v0 - toC (q2x, q2y)) * ((u : ℂ) ^ 2)‖ ≤
      (intDivCeil eq2 4 : ℝ) / S_REAL + ((M2 + (ps.ev2 : ℝ) / S_REAL) * |h ^ 2 - (h2Mid : ℝ) / S_REAL| / 8) / ((av0LoN : ℝ) / S_REAL) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hu2' : |u| ^ 2 ≤ 1 / 4 := by nlinarith only [hu_abs, abs_nonneg u]
    have hq2' : ‖(polyEvalDeriv ps.coeffs 2 tm * ((h ^ 2 / 2 : ℝ) : ℂ)) / v0 - toC (q2x, q2y)‖ ≤
        (eq2 : ℝ) / S_REAL + ((M2 + (ps.ev2 : ℝ) / S_REAL) * |h ^ 2 - (h2Mid : ℝ) / S_REAL| / 2) / ((av0LoN : ℝ) / S_REAL) := by
      simpa only [eq2, errA2, q2n, q2x, q2y, a2x, a2y, den, v0, M2, Nat.cast_ofNat] using hq2
    have h1 := mul_le_mul hq2' hu2' (by positivity) (le_trans (norm_nonneg _) hq2')
    have h2 := real_le_intDivCeil_S eq2 (b := 4) (by omega)
    rw [Nat.cast_ofNat] at h2
    have hrew : ((eq2 : ℝ) / S_REAL + ((M2 + (ps.ev2 : ℝ) / S_REAL) * |h ^ 2 - (h2Mid : ℝ) / S_REAL| / 2) / ((av0LoN : ℝ) / S_REAL)) * (1 / 4) =
        ((eq2 : ℝ) / S_REAL) / 4 + ((M2 + (ps.ev2 : ℝ) / S_REAL) * |h ^ 2 - (h2Mid : ℝ) / S_REAL| / 8) / ((av0LoN : ℝ) / S_REAL) := by ring
    linarith only [h1, h2, hrew]
  have hn3 : ‖((polyEvalDeriv ps.coeffs 3 tm * ((h ^ 3 / 6 : ℝ) : ℂ)) / v0 - toC (q3x, q3y)) * ((u : ℂ) ^ 3)‖ ≤
      (intDivCeil eq3 8 : ℝ) / S_REAL + (((ps.m3 : ℝ) + (ps.ev3 : ℝ) / S_REAL) * |h ^ 3 - (h3Mid : ℝ) / S_REAL| / 48) / ((av0LoN : ℝ) / S_REAL) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hu3' : |u| ^ 3 ≤ 1 / 8 := by nlinarith only [hu_abs, abs_nonneg u, sq_nonneg |u|]
    have hq3' : ‖(polyEvalDeriv ps.coeffs 3 tm * ((h ^ 3 / 6 : ℝ) : ℂ)) / v0 - toC (q3x, q3y)‖ ≤
        (eq3 : ℝ) / S_REAL + (((ps.m3 : ℝ) + (ps.ev3 : ℝ) / S_REAL) * |h ^ 3 - (h3Mid : ℝ) / S_REAL| / 6) / ((av0LoN : ℝ) / S_REAL) := by
      simpa only [eq3, errA3, q3n, q3x, q3y, a3x, a3y, den, v0, Nat.cast_ofNat] using hq3
    have h1 := mul_le_mul hq3' hu3' (by positivity) (le_trans (norm_nonneg _) hq3')
    have h2 := real_le_intDivCeil_S eq3 (b := 8) (by omega)
    rw [Nat.cast_ofNat] at h2
    have hrew : ((eq3 : ℝ) / S_REAL + (((ps.m3 : ℝ) + (ps.ev3 : ℝ) / S_REAL) * |h ^ 3 - (h3Mid : ℝ) / S_REAL| / 6) / ((av0LoN : ℝ) / S_REAL)) * (1 / 8) =
        ((eq3 : ℝ) / S_REAL) / 8 + (((ps.m3 : ℝ) + (ps.ev3 : ℝ) / S_REAL) * |h ^ 3 - (h3Mid : ℝ) / S_REAL| / 48) / ((av0LoN : ℝ) / S_REAL) := by ring
    linarith only [h1, h2, hrew]
  have hslack_div : ((ps.m4 : ℝ) * (h / 2) ^ 4 / 24 +
        (M2 + (ps.ev2 : ℝ) / S_REAL) * |h ^ 2 - (h2Mid : ℝ) / S_REAL| / 8 +
        ((ps.m3 : ℝ) + (ps.ev3 : ℝ) / S_REAL) * |h ^ 3 - (h3Mid : ℝ) / S_REAL| / 48) / ((av0LoN : ℝ) / S_REAL) ≤
      (intDivCeil (Int.ofNat ps.m4 * rad4Hi * SCALE_INT) (24 * av0LoN) : ℝ) / S_REAL := by
    have h1 := div_le_div_of_nonneg_right hslack (div_pos (Nat.cast_pos.mpr havN_pos) hS).le
    have h2 := real_le_intDivCeil_S (Int.ofNat ps.m4 * rad4Hi * SCALE_INT) (b := 24 * av0LoN) (by omega)
    have hrew : ((((Int.ofNat ps.m4 * rad4Hi * SCALE_INT : Int) : ℝ) / S_REAL) / ((24 * av0LoN : Nat) : ℝ)) =
        ((ps.m4 : ℝ) * ((rad4Hi : ℝ) / S_REAL) / 24) / ((av0LoN : ℝ) / S_REAL) := by
      rw [Int.cast_mul, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, SCALE_INT_cast, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hS.ne', (Nat.cast_pos.mpr havN_pos).ne']
    linarith only [h1, h2, hrew]
  have hdiff_split :
      polyEvalDeriv ps.coeffs 0 (tm + u * h) / v0 -
        (1 + toC (q1x, q1y) * (u : ℂ) + toC (q2x, q2y) * ((u : ℂ) ^ 2) + toC (q3x, q3y) * ((u : ℂ) ^ 3)) =
      (polyEvalDeriv ps.coeffs 0 (tm + u * h) / v0 -
        (1 + (polyEvalDeriv ps.coeffs 1 tm * (h : ℂ)) / v0 * (u : ℂ) +
          (polyEvalDeriv ps.coeffs 2 tm * ((h ^ 2 / 2 : ℝ) : ℂ)) / v0 * ((u : ℂ) ^ 2) +
          (polyEvalDeriv ps.coeffs 3 tm * ((h ^ 3 / 6 : ℝ) : ℂ)) / v0 * ((u : ℂ) ^ 3))) +
      (((polyEvalDeriv ps.coeffs 1 tm * (h : ℂ)) / v0 - toC (q1x, q1y)) * (u : ℂ) +
       ((polyEvalDeriv ps.coeffs 2 tm * ((h ^ 2 / 2 : ℝ) : ℂ)) / v0 - toC (q2x, q2y)) * ((u : ℂ) ^ 2) +
       ((polyEvalDeriv ps.coeffs 3 tm * ((h ^ 3 / 6 : ℝ) : ℂ)) / v0 - toC (q3x, q3y)) * ((u : ℂ) ^ 3)) := by ring
  rw [hdiff_split]
  have ha := norm_add_le
      (polyEvalDeriv ps.coeffs 0 (tm + u * h) / v0 -
        (1 + (polyEvalDeriv ps.coeffs 1 tm * (h : ℂ)) / v0 * (u : ℂ) +
          (polyEvalDeriv ps.coeffs 2 tm * ((h ^ 2 / 2 : ℝ) : ℂ)) / v0 * ((u : ℂ) ^ 2) +
          (polyEvalDeriv ps.coeffs 3 tm * ((h ^ 3 / 6 : ℝ) : ℂ)) / v0 * ((u : ℂ) ^ 3)))
      (((polyEvalDeriv ps.coeffs 1 tm * (h : ℂ)) / v0 - toC (q1x, q1y)) * (u : ℂ) +
       ((polyEvalDeriv ps.coeffs 2 tm * ((h ^ 2 / 2 : ℝ) : ℂ)) / v0 - toC (q2x, q2y)) * ((u : ℂ) ^ 2) +
       ((polyEvalDeriv ps.coeffs 3 tm * ((h ^ 3 / 6 : ℝ) : ℂ)) / v0 - toC (q3x, q3y)) * ((u : ℂ) ^ 3))
  have hb := norm_add_le (((polyEvalDeriv ps.coeffs 1 tm * (h : ℂ)) / v0 - toC (q1x, q1y)) * (u : ℂ) +
      ((polyEvalDeriv ps.coeffs 2 tm * ((h ^ 2 / 2 : ℝ) : ℂ)) / v0 - toC (q2x, q2y)) * ((u : ℂ) ^ 2))
      (((polyEvalDeriv ps.coeffs 3 tm * ((h ^ 3 / 6 : ℝ) : ℂ)) / v0 - toC (q3x, q3y)) * ((u : ℂ) ^ 3))
  have hc := norm_add_le (((polyEvalDeriv ps.coeffs 1 tm * (h : ℂ)) / v0 - toC (q1x, q1y)) * (u : ℂ))
      (((polyEvalDeriv ps.coeffs 2 tm * ((h ^ 2 / 2 : ℝ) : ℂ)) / v0 - toC (q2x, q2y)) * ((u : ℂ) ^ 2))
  have herrQ_eq : (errQ : ℝ) / S_REAL =
      (intDivCeil (Int.ofNat ps.m4 * rad4Hi * SCALE_INT) (24 * av0LoN) : ℝ) / S_REAL +
      (intDivCeil eq1 2 : ℝ) / S_REAL + (intDivCeil eq2 4 : ℝ) / S_REAL + (intDivCeil eq3 8 : ℝ) / S_REAL := by
    dsimp only [errQ]; rw [Int.cast_add, Int.cast_add, Int.cast_add, add_div, add_div, add_div]
  rw [herrQ_eq]
  have hsum_div : ((ps.m4 : ℝ) * (h / 2) ^ 4 / 24) / ((av0LoN : ℝ) / S_REAL) +
      ((M2 + (ps.ev2 : ℝ) / S_REAL) * |h ^ 2 - (h2Mid : ℝ) / S_REAL| / 8) / ((av0LoN : ℝ) / S_REAL) +
      (((ps.m3 : ℝ) + (ps.ev3 : ℝ) / S_REAL) * |h ^ 3 - (h3Mid : ℝ) / S_REAL| / 48) / ((av0LoN : ℝ) / S_REAL) =
      ((ps.m4 : ℝ) * (h / 2) ^ 4 / 24 +
        (M2 + (ps.ev2 : ℝ) / S_REAL) * |h ^ 2 - (h2Mid : ℝ) / S_REAL| / 8 +
        ((ps.m3 : ℝ) + (ps.ev3 : ℝ) / S_REAL) * |h ^ 3 - (h3Mid : ℝ) / S_REAL| / 48) / ((av0LoN : ℝ) / S_REAL) := by ring
  linarith only [ha, hb, hc, htay_div, hn1, hn2, hn3, hslack_div, hsum_div]

theorem fpMulLo_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ fpMulLo a b := by
  have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
  unfold fpMulLo divScaleFloor intDivFloor
  cases h : a * b with
  | ofNat n => exact Int.natCast_nonneg _
  | negSucc n => omega

theorem fpMulHi_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ fpMulHi a b := by
  have hS := S_REAL_pos
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hnn : (0 : ℝ) ≤ (fpMulHi a b : ℝ) / S_REAL := le_trans (by positivity) (real_le_fpMulHi a b)
  have hR : (0 : ℝ) ≤ (fpMulHi a b : ℝ) := by
    have := mul_nonneg hnn hS.le
    rwa [div_mul_cancel₀ _ hS.ne'] at this
  exact_mod_cast hR

theorem intDivCeil_nonneg_of_nonneg {a : Int} {b : Nat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ intDivCeil a b := by
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hR : (0 : ℝ) ≤ (intDivCeil a b : ℝ) :=
    le_trans (div_nonneg haR hbR.le) (real_le_intDivCeil a hb)
  exact_mod_cast hR

end ZhangZagierC82a
