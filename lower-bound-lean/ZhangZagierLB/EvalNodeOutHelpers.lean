module

public import ZhangZagierLB.EvalNodeMainA

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


theorem out_u_sound {t : ℝ} (ht3 : π / 3 ≤ t) (htpi : t ≤ π) {zx zy : Int}
    (hz_err : ‖toC (zx, zy) - circleMap 0 1 t‖ ≤ 1572 / S_REAL) :
    let ux := intDivFloor ((SCALE_INT - zx) * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat
    let uy := intDivFloor (zy * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat
    ‖toC (ux, uy) - (1 - circleMap 0 1 t)⁻¹‖ ≤ 3147 / S_REAL := by
  intro ux uy
  have hS := S_REAL_pos
  have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin (t / 2) := by
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := t / 2)
      (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rwa [Real.sin_pi_div_six] at this
  have hcos_t_le : Real.cos t ≤ 1 / 2 := by
    have h := Real.cos_two_mul' (t / 2); rw [show 2 * (t / 2) = t by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hzx_err : |(zx : ℝ) / S_REAL - Real.cos t| ≤ 1572 / S_REAL := by
    have hre : (toC (zx, zy) - circleMap 0 1 t).re = (zx : ℝ) / S_REAL - Real.cos t := by
      simp [circleMap, toC_re, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    rw [← hre]; exact le_trans (Complex.abs_re_le_norm _) hz_err
  have h2e : 2 * (1572 / S_REAL) = 3144 / S_REAL := by ring
  have hden_ge : 1 - 3144 / S_REAL ≤ 2 - 2 * ((zx : ℝ) / S_REAL) := by linarith [(abs_le.mp hzx_err).2]
  have hden_pos_Z : 0 < 2 * SCALE_INT - 2 * zx := by
    have h1 : (0 : ℝ) < (2 * SCALE_INT - 2 * zx : Int) := by
      have h2 := mul_le_mul_of_nonneg_right hden_ge hS.le
      have heq : (2 - 2 * ((zx : ℝ) / S_REAL)) * S_REAL = 2 * S_REAL - 2 * (zx : ℝ) := by field_simp [hS.ne']
      have hpos : (0 : ℝ) < (1 - 3144 / S_REAL) * S_REAL := by rw [S_REAL_eq]; norm_num
      push_cast; rw [SCALE_INT_cast]; linarith
    exact_mod_cast h1
  have hden_nat : 0 < (2 * SCALE_INT - 2 * zx).toNat := by omega
  have hden_cast : (((2 * SCALE_INT - 2 * zx).toNat : Nat) : ℝ) = 2 * S_REAL - 2 * (zx : ℝ) := by
    have hZ : ((2 * SCALE_INT - 2 * zx).toNat : Int) = 2 * SCALE_INT - 2 * zx := by omega
    have hR : (((2 * SCALE_INT - 2 * zx).toNat : Nat) : ℝ) = ((2 * SCALE_INT - 2 * zx : Int) : ℝ) := by exact_mod_cast hZ
    rw [hR]; push_cast; rw [SCALE_INT_cast]
  set u : ℂ := (1 - circleMap 0 1 t)⁻¹
  have hct : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul' (t / 2); rw [show 2 * (t / 2) = t by ring] at this; nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hst : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
  have hsn : Real.sin (t / 2) ≠ 0 := by linarith
  have hu_re_im : u.re = 1 / 2 ∧ u.im = Real.cos (t / 2) / (2 * Real.sin (t / 2)) := by
    set c : ℝ := Real.cos (t / 2) / (2 * Real.sin (t / 2))
    have hmul : (1 - circleMap 0 1 t) * (((1 / 2 : ℝ) : ℂ) + (c : ℂ) * Complex.I) = 1 := by
      have hre_z : (circleMap 0 1 t).re = Real.cos t := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
          Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero]
      have him_z : (circleMap 0 1 t).im = Real.sin t := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
          Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im, Complex.sin_ofReal_re, zero_add]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, hre_z, him_z]
        dsimp only [c]; rw [hct, hst]; field_simp [hsn]
        linear_combination (2 * Real.sin (t / 2)) * Real.sin_sq_add_cos_sq (t / 2)
      · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, hre_z, him_z]
        dsimp only [c]; rw [hct, hst]; field_simp [hsn]; ring
    have hu_eq : u = ((1 / 2 : ℝ) : ℂ) + (c : ℂ) * Complex.I :=
      (eq_inv_of_mul_eq_one_right hmul).symm
    rw [hu_eq]
    constructor
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have h2ne : 2 * S_REAL - 2 * (zx : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (2 * SCALE_INT - 2 * zx : Int) := by exact_mod_cast hden_pos_Z
    push_cast at this; rw [SCALE_INT_cast] at this; linarith
  have hux_err : |(ux : ℝ) / S_REAL - u.re| ≤ 1 / S_REAL := by
    have h := intDivFloor_approx_real ((SCALE_INT - zx) * SCALE_INT) hden_nat
    have hrew : (((SCALE_INT - zx) * SCALE_INT : Int) : ℝ) / ((((2 * SCALE_INT - 2 * zx).toNat : Nat) : ℝ) * S_REAL) = 1 / 2 := by
      rw [hden_cast]; push_cast; rw [SCALE_INT_cast]
      have hne : (2 * S_REAL - 2 * (zx : ℝ)) * S_REAL ≠ 0 := mul_ne_zero h2ne hS.ne'
      rw [div_eq_div_iff hne (by norm_num)]; ring
    rw [hrew, ← hu_re_im.1] at h; exact h
  have huy_err : |(uy : ℝ) / S_REAL - u.im| ≤ 3146 / S_REAL := by
    have hfl := intDivFloor_approx_real (zy * SCALE_INT) hden_nat
    have hdiv_pos : 0 < 2 - 2 * ((zx : ℝ) / S_REAL) := by
      have : (0 : ℝ) < 1 - 3144 / S_REAL := by rw [S_REAL_eq]; norm_num
      linarith
    have hrew : ((zy * SCALE_INT : Int) : ℝ) / ((((2 * SCALE_INT - 2 * zx).toNat : Nat) : ℝ) * S_REAL) =
        ((zy : ℝ) / S_REAL) / (2 - 2 * ((zx : ℝ) / S_REAL)) := by
      rw [hden_cast]; push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', h2ne, hdiv_pos.ne']
    rw [hrew] at hfl
    have hcot_sq : (2 * u.im) ^ 2 ≤ 3 := by
      rw [hu_re_im.2, show 2 * (Real.cos (t / 2) / (2 * Real.sin (t / 2))) = Real.cos (t / 2) / Real.sin (t / 2) by ring,
          div_pow, div_le_iff₀ (sq_pos_of_pos (by linarith))]
      nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hsin_id : Real.sin t = u.im * (2 - 2 * Real.cos t) := by
      rw [hu_re_im.2, hct, hst]; field_simp [hsn]; ring
    set dx := (zx : ℝ) / S_REAL - Real.cos t
    set dy := (zy : ℝ) / S_REAL - Real.sin t
    have hcs : |dy + 2 * u.im * dx| ≤ 3144 / S_REAL := by
      have hd2 : dx ^ 2 + dy ^ 2 ≤ (1572 / S_REAL) ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hz_err 2
        rw [Complex.sq_norm, Complex.normSq_apply] at hsq
        have hre : (toC (zx, zy) - circleMap 0 1 t).re = dx := by
          simp [dx, circleMap, toC_re, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
        have him : (toC (zx, zy) - circleMap 0 1 t).im = dy := by
          simp [dy, circleMap, toC_im, Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
        rw [hre, him] at hsq; linarith
      have hcs2 : (dy + 2 * u.im * dx) ^ 2 ≤ (1 + (2 * u.im) ^ 2) * (dx ^ 2 + dy ^ 2) := by
        nlinarith [sq_nonneg (2 * u.im * dy - dx)]
      have h4 : (dy + 2 * u.im * dx) ^ 2 ≤ (3144 / S_REAL) ^ 2 := by
        have h1 := mul_le_mul (show 1 + (2 * u.im) ^ 2 ≤ 4 by linarith) hd2 (by positivity) (by norm_num)
        linarith [show 4 * (1572 / S_REAL) ^ 2 = (3144 / S_REAL) ^ 2 by ring]
      rw [← sq_abs] at h4
      nlinarith [abs_nonneg (dy + 2 * u.im * dx), show (0 : ℝ) ≤ 3144 / S_REAL by positivity]
    have hquot : ((zy : ℝ) / S_REAL) / (2 - 2 * ((zx : ℝ) / S_REAL)) - u.im =
        (dy + 2 * u.im * dx) / (2 - 2 * ((zx : ℝ) / S_REAL)) := by
      have hnum : (zy : ℝ) / S_REAL - u.im * (2 - 2 * ((zx : ℝ) / S_REAL)) = dy + 2 * u.im * dx := by
        dsimp only [dx, dy]; linear_combination hsin_id
      rw [← hnum, sub_div, mul_div_cancel_right₀ _ hdiv_pos.ne']
    have hq_err : |((zy : ℝ) / S_REAL) / (2 - 2 * ((zx : ℝ) / S_REAL)) - u.im| ≤ 3145 / S_REAL := by
      rw [hquot, abs_div, abs_of_pos hdiv_pos]
      have hm_pos : 0 < 1 - 3144 / S_REAL := by rw [S_REAL_eq]; norm_num
      exact le_trans (div_le_div₀ (by positivity) hcs hm_pos hden_ge) (by rw [S_REAL_eq]; norm_num)
    have htri : (uy : ℝ) / S_REAL - u.im =
        ((uy : ℝ) / S_REAL - ((zy : ℝ) / S_REAL) / (2 - 2 * ((zx : ℝ) / S_REAL))) +
        (((zy : ℝ) / S_REAL) / (2 - 2 * ((zx : ℝ) / S_REAL)) - u.im) := by ring
    rw [htri]; exact le_trans (abs_add_le _ _) (by linarith [show 1 / S_REAL + 3145 / S_REAL = 3146 / S_REAL by ring])
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  rw [Complex.sub_re, Complex.sub_im, toC_re, toC_im]
  linarith [show 1 / S_REAL + 3146 / S_REAL = 3147 / S_REAL by ring]

theorem out_log_sound {t : ℝ} (ht3 : π / 3 ≤ t) (htpi : t ≤ π) {hh : Int × Int}
    (hhh_err : ‖toC hh - Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 1572 / S_REAL) :
    let l2s := fastLogNat52 (2 * hh.2.toNat)
    let pl := intDivFloor (l2s.lo + l2s.hi) 2
    let pld := intDivFloor (hh.1 * SCALE_INT) (2 * hh.2).toNat
    |(pl : ℝ) / S_REAL - Real.log (2 * Real.sin (t / 2))| ≤ 3345 / S_REAL ∧
    |(pld : ℝ) / S_REAL - Real.cos (t / 2) / (2 * Real.sin (t / 2))| ≤ 3146 / S_REAL := by
  intro l2s pl pld
  have hS := S_REAL_pos
  have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin (t / 2) := by
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := t / 2)
      (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rwa [Real.sin_pi_div_six] at this
  have hsin_le : Real.sin (t / 2) ≤ 1 := Real.sin_le_one _
  have hh2_err : |(hh.2 : ℝ) / S_REAL - Real.sin (t / 2)| ≤ 1572 / S_REAL := by
    have him : (toC hh - Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I)).im = (hh.2 : ℝ) / S_REAL - Real.sin (t / 2) := by
      simp only [Complex.sub_im, toC_im, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
        Complex.mul_I_im, Complex.sin_ofReal_re, zero_add]
    rw [← him]; exact le_trans (Complex.abs_im_le_norm _) hhh_err
  have h2e : 2 * (1572 / S_REAL) = 3144 / S_REAL := by ring
  have hh2_lo : 1 / 2 - 1572 / S_REAL ≤ (hh.2 : ℝ) / S_REAL := by linarith [(abs_le.mp hh2_err).1]
  have hh2_hi : (hh.2 : ℝ) / S_REAL ≤ 1 + 1572 / S_REAL := by linarith [(abs_le.mp hh2_err).2]
  have hh2_pos : 0 < hh.2 := by
    have : (0 : ℝ) < (hh.2 : ℝ) := by
      have h0 : 0 < (1 / 2 - 1572 / S_REAL) * S_REAL := by rw [S_REAL_eq]; norm_num
      have h1 := mul_le_mul_of_nonneg_right hh2_lo hS.le
      rw [div_mul_cancel₀ _ hS.ne'] at h1; linarith
    exact_mod_cast this
  have h2hh2_cast : ((2 * hh.2.toNat : Nat) : ℝ) = 2 * (hh.2 : ℝ) := by
    have hZ : (hh.2.toNat : Int) = hh.2 := by omega
    have hR : (hh.2.toNat : ℝ) = (hh.2 : ℝ) := by exact_mod_cast hZ
    push_cast; rw [hR]
  have hx_range : (3 * SCALE_NAT) >>> 2 ≤ 2 * hh.2.toNat ∧ 2 * hh.2.toNat < 3 * SCALE_NAT := by
    have hlo_R : (((3 * SCALE_NAT) >>> 2 : Nat) : ℝ) ≤ ((2 * hh.2.toNat : Nat) : ℝ) := by
      rw [h2hh2_cast]
      have h1 := mul_le_mul_of_nonneg_right hh2_lo hS.le; rw [div_mul_cancel₀ _ hS.ne'] at h1
      have hnum : (((3 * SCALE_NAT) >>> 2 : Nat) : ℝ) ≤ 2 * ((1 / 2 - 1572 / S_REAL) * S_REAL) := by
        rw [show (3 * SCALE_NAT) >>> 2 = 3377699720527872 by rfl, S_REAL_eq]; norm_num
      linarith
    have hhi_R : ((2 * hh.2.toNat : Nat) : ℝ) < ((3 * SCALE_NAT : Nat) : ℝ) := by
      rw [h2hh2_cast]
      have h1 := mul_le_mul_of_nonneg_right hh2_hi hS.le; rw [div_mul_cancel₀ _ hS.ne'] at h1
      have hnum : 2 * ((1 + 1572 / S_REAL) * S_REAL) < ((3 * SCALE_NAT : Nat) : ℝ) := by
        unfold SCALE_NAT; rw [S_REAL_eq]; norm_num
      linarith
    exact ⟨by exact_mod_cast hlo_R, by exact_mod_cast hhi_R⟩
  constructor
  · have hmid := fastLogNat52_mid_err hx_range.1 hx_range.2
    set a := ((2 * hh.2.toNat : Nat) : ℝ) / S_REAL
    set b := 2 * Real.sin (t / 2)
    have ha_ge : 1 - 3144 / S_REAL ≤ a := by dsimp only [a]; rw [h2hh2_cast, mul_div_assoc]; linarith
    have hb_ge : 1 - 3144 / S_REAL ≤ b := by dsimp only [b]; linarith [show (0 : ℝ) < 3144 / S_REAL by positivity]
    have hab_diff : |a - b| ≤ 3144 / S_REAL := by
      dsimp only [a, b]; rw [h2hh2_cast, mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hm_pos : 0 < 1 - 3144 / S_REAL := by rw [S_REAL_eq]; norm_num
    have hlog_le : ∀ x y : ℝ, 1 - 3144 / S_REAL ≤ x → x ≤ y → Real.log y - Real.log x ≤ (y - x) / (1 - 3144 / S_REAL) := by
      intro x y hx hxy
      have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx
      have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
      rw [← Real.log_div hy_pos.ne' hx_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
      rw [show y / x - 1 = (y - x) / x by field_simp [hx_pos.ne']] at h1
      exact le_trans h1 (div_le_div_of_nonneg_left (by linarith) hm_pos hx)
    have hlog_lip : |Real.log a - Real.log b| ≤ |a - b| / (1 - 3144 / S_REAL) := by
      rcases le_total a b with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) h)), neg_sub,
            abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hlog_le a b ha_ge h
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) h)),
            abs_of_nonneg (sub_nonneg.mpr h)]; exact hlog_le b a hb_ge h
    have hlog_err : |Real.log a - Real.log b| ≤ 3145 / S_REAL :=
      le_trans (le_trans hlog_lip (div_le_div_of_nonneg_right hab_diff hm_pos.le)) (by rw [S_REAL_eq]; norm_num)
    have htri : (pl : ℝ) / S_REAL - Real.log b = ((pl : ℝ) / S_REAL - Real.log a) + (Real.log a - Real.log b) := by ring
    rw [htri]; exact le_trans (abs_add_le _ _) (by linarith [show 200 / S_REAL + 3145 / S_REAL = 3345 / S_REAL by ring])
  · have h2hh2_nat : 0 < (2 * hh.2).toNat := by omega
    have h2hh2_cast' : (((2 * hh.2).toNat : Nat) : ℝ) = 2 * (hh.2 : ℝ) := by
      have hZ : ((2 * hh.2).toNat : Int) = 2 * hh.2 := by omega
      have hR : (((2 * hh.2).toNat : Nat) : ℝ) = ((2 * hh.2 : Int) : ℝ) := by exact_mod_cast hZ
      rw [hR]; push_cast; rfl
    have hfl := intDivFloor_approx_real (hh.1 * SCALE_INT) h2hh2_nat
    have hrew : ((hh.1 * SCALE_INT : Int) : ℝ) / ((((2 * hh.2).toNat : Nat) : ℝ) * S_REAL) =
        ((hh.1 : ℝ) / S_REAL) / (2 * ((hh.2 : ℝ) / S_REAL)) := by
      rw [h2hh2_cast']; push_cast; rw [SCALE_INT_cast]
      have h2ne : (hh.2 : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (hh.2 : ℝ) := by exact_mod_cast hh2_pos
        linarith
      field_simp [hS.ne', h2ne]
    rw [hrew] at hfl
    set dc := (hh.1 : ℝ) / S_REAL - Real.cos (t / 2)
    set ds := (hh.2 : ℝ) / S_REAL - Real.sin (t / 2)
    set cot_ := Real.cos (t / 2) / Real.sin (t / 2)
    have hcot2 : cot_ ^ 2 ≤ 3 := by
      dsimp only [cot_]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos (by linarith))]
      nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hcs : |dc - cot_ * ds| ≤ 3144 / S_REAL := by
      have hd2 : dc ^ 2 + ds ^ 2 ≤ (1572 / S_REAL) ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hhh_err 2
        rw [Complex.sq_norm, Complex.normSq_apply] at hsq
        have hre : (toC hh - Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I)).re = dc := by
          simp only [dc, Complex.sub_re, toC_re, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
            Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero]
        have him : (toC hh - Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I)).im = ds := by
          simp only [ds, Complex.sub_im, toC_im, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
            Complex.mul_I_im, Complex.sin_ofReal_re, zero_add]
        rw [hre, him] at hsq; linarith
      have hcs2 : (dc - cot_ * ds) ^ 2 ≤ (1 + cot_ ^ 2) * (dc ^ 2 + ds ^ 2) := by nlinarith [sq_nonneg (cot_ * dc + ds)]
      have h4 : (dc - cot_ * ds) ^ 2 ≤ (3144 / S_REAL) ^ 2 := by
        have h1 := mul_le_mul (show 1 + cot_ ^ 2 ≤ 4 by linarith) hd2 (by positivity) (by norm_num)
        linarith [show 4 * (1572 / S_REAL) ^ 2 = (3144 / S_REAL) ^ 2 by ring]
      rw [← sq_abs] at h4
      nlinarith [abs_nonneg (dc - cot_ * ds), show (0 : ℝ) ≤ 3144 / S_REAL by positivity]
    have hden_pos : 0 < 2 * ((hh.2 : ℝ) / S_REAL) := by
      have : (0 : ℝ) < (hh.2 : ℝ) := by exact_mod_cast hh2_pos
      positivity
    have hquot : ((hh.1 : ℝ) / S_REAL) / (2 * ((hh.2 : ℝ) / S_REAL)) - Real.cos (t / 2) / (2 * Real.sin (t / 2)) =
        (dc - cot_ * ds) / (2 * ((hh.2 : ℝ) / S_REAL)) := by
      dsimp only [dc, ds, cot_]; field_simp [hden_pos.ne', (show Real.sin (t / 2) ≠ 0 by linarith)]; ring
    have hq_err : |((hh.1 : ℝ) / S_REAL) / (2 * ((hh.2 : ℝ) / S_REAL)) - Real.cos (t / 2) / (2 * Real.sin (t / 2))| ≤ 3145 / S_REAL := by
      rw [hquot, abs_div, abs_of_pos hden_pos]
      have hm_pos : 0 < 1 - 3144 / S_REAL := by rw [S_REAL_eq]; norm_num
      exact le_trans (div_le_div₀ (by positivity) hcs hm_pos (by linarith)) (by rw [S_REAL_eq]; norm_num)
    have htri : (pld : ℝ) / S_REAL - Real.cos (t / 2) / (2 * Real.sin (t / 2)) =
        ((pld : ℝ) / S_REAL - ((hh.1 : ℝ) / S_REAL) / (2 * ((hh.2 : ℝ) / S_REAL))) +
        (((hh.1 : ℝ) / S_REAL) / (2 * ((hh.2 : ℝ) / S_REAL)) - Real.cos (t / 2) / (2 * Real.sin (t / 2))) := by ring
    rw [htri]; exact le_trans (abs_add_le _ _) (by linarith [show 1 / S_REAL + 3145 / S_REAL = 3146 / S_REAL by ring])

end ZhangZagierC82a
