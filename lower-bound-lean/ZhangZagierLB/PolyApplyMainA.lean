module

public import ZhangZagierLB.PolyCubicLog
public import ZhangZagierLB.PolyApplyCubicHelpers

@[expose] public section

namespace ZhangZagierC82a

open Real Complex Polynomial


private theorem cubic_remLog_step {u1 u3 remU A B uMax : Int}
    {u1_r u3_r A_r B_r rem_u_r U_max_r : ℝ}
    (hu1_eq : u1_r = (u1 : ℝ) / S_REAL)
    (hu3_abs_bd : |u3_r| ≤ ((intAbs u3 + 4 : Int) : ℝ) / S_REAL)
    (hA_le : A_r ≤ (A : ℝ) / S_REAL) (hB_le : B_r ≤ (B : ℝ) / S_REAL)
    (hremU_le : rem_u_r ≤ (remU : ℝ) / S_REAL) (hUmax_le : U_max_r ≤ (uMax : ℝ) / S_REAL)
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B)
    (hAR_nn : 0 ≤ A_r) (hBR_nn : 0 ≤ B_r) (hremU_r_nn : 0 ≤ rem_u_r) (hU_nn : 0 ≤ U_max_r) :
    let AB := A + B
    let ab3mA3 := fpMulHi (fpMulHi AB AB) AB - fpMulLo (fpMulLo A A) A
    let uRound := intDivCeil (intAbs u1 * 4) SCALE_NAT + 32
    let remLog := fpMulHi (SCALE_INT + uMax + fpMulHi uMax uMax) remU +
      intDivCeil (fpMulHi (intAbs u1) (intAbs u3 + 4)) 16 + intDivCeil ab3mA3 3 + uRound
    let rem_log_r : ℝ := (1 + U_max_r + U_max_r ^ 2) * rem_u_r + |u1_r| * |u3_r| / 16 + ((A_r + B_r) ^ 3 - A_r ^ 3) / 3
    rem_log_r + (uRound : ℝ) / S_REAL ≤ (remLog : ℝ) / S_REAL ∧ 0 ≤ (remLog : ℝ) / S_REAL := by
  intro AB ab3mA3 uRound remLog rem_log_r
  have hS := S_REAL_pos
  have hab3_le : (A_r + B_r) ^ 3 - A_r ^ 3 ≤ (ab3mA3 : ℝ) / S_REAL := by
    have hAB_eq : (A : ℝ) / S_REAL + (B : ℝ) / S_REAL = (AB : ℝ) / S_REAL := by dsimp only [AB]; push_cast; rw [add_div]
    have hmono : (A_r + B_r) ^ 3 - A_r ^ 3 ≤ ((AB : ℝ) / S_REAL) ^ 3 - ((A : ℝ) / S_REAL) ^ 3 := by
      rw [← hAB_eq]
      have hid1 : (A_r + B_r) ^ 3 - A_r ^ 3 = 3 * A_r ^ 2 * B_r + 3 * A_r * B_r ^ 2 + B_r ^ 3 := by ring
      have hid2 : ((A : ℝ) / S_REAL + (B : ℝ) / S_REAL) ^ 3 - ((A : ℝ) / S_REAL) ^ 3 =
          3 * ((A : ℝ) / S_REAL) ^ 2 * ((B : ℝ) / S_REAL) + 3 * ((A : ℝ) / S_REAL) * ((B : ℝ) / S_REAL) ^ 2 + ((B : ℝ) / S_REAL) ^ 3 := by ring
      rw [hid1, hid2]
      have h1 : A_r ^ 2 * B_r ≤ ((A : ℝ) / S_REAL) ^ 2 * ((B : ℝ) / S_REAL) :=
        mul_le_mul (pow_le_pow_left₀ hAR_nn hA_le 2) hB_le hBR_nn (by positivity)
      have h2 : A_r * B_r ^ 2 ≤ ((A : ℝ) / S_REAL) * ((B : ℝ) / S_REAL) ^ 2 :=
        mul_le_mul hA_le (pow_le_pow_left₀ hBR_nn hB_le 2) (by positivity) (div_nonneg (by exact_mod_cast hA_nn) hS.le)
      have h3 : B_r ^ 3 ≤ ((B : ℝ) / S_REAL) ^ 3 := pow_le_pow_left₀ hBR_nn hB_le 3
      linarith only [h1, h2, h3]
    have hAB_nn : (0 : ℝ) ≤ (AB : ℝ) / S_REAL := div_nonneg (by dsimp only [AB]; exact_mod_cast (show 0 ≤ A + B by omega)) hS.le
    have hAB3 : ((AB : ℝ) / S_REAL) ^ 3 ≤ (fpMulHi (fpMulHi AB AB) AB : ℝ) / S_REAL := by
      have h2 : ((AB : ℝ) / S_REAL) ^ 2 ≤ (fpMulHi AB AB : ℝ) / S_REAL := by rw [sq]; exact real_le_fpMulHi AB AB
      have h3 : ((AB : ℝ) / S_REAL) ^ 3 ≤ ((fpMulHi AB AB : ℝ) / S_REAL) * ((AB : ℝ) / S_REAL) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 hAB_nn
      exact le_trans h3 (real_le_fpMulHi (fpMulHi AB AB) AB)
    have hA3 : (fpMulLo (fpMulLo A A) A : ℝ) / S_REAL ≤ ((A : ℝ) / S_REAL) ^ 3 := by
      have h2 : (fpMulLo A A : ℝ) / S_REAL ≤ ((A : ℝ) / S_REAL) ^ 2 := by rw [sq]; exact fpMulLo_le_real A A
      have h3 : ((fpMulLo A A : ℝ) / S_REAL) * ((A : ℝ) / S_REAL) ≤ ((A : ℝ) / S_REAL) ^ 3 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 (div_nonneg (by exact_mod_cast hA_nn) hS.le)
      exact le_trans (fpMulLo_le_real (fpMulLo A A) A) h3
    dsimp only [ab3mA3]; rw [Int.cast_sub, sub_div]; linarith only [hmono, hAB3, hA3]
  have hremLog_ge : rem_log_r + (uRound : ℝ) / S_REAL ≤ (remLog : ℝ) / S_REAL := by
    have hU2 : U_max_r ^ 2 ≤ (fpMulHi uMax uMax : ℝ) / S_REAL := by
      have hsq : U_max_r ^ 2 ≤ ((uMax : ℝ) / S_REAL) ^ 2 := pow_le_pow_left₀ hU_nn hUmax_le 2
      have hmul := real_le_fpMulHi uMax uMax; rw [← sq] at hmul; exact le_trans hsq hmul
    have ht1 : (1 + U_max_r + U_max_r ^ 2) * rem_u_r ≤ (fpMulHi (SCALE_INT + uMax + fpMulHi uMax uMax) remU : ℝ) / S_REAL := by
      have hfac : 1 + U_max_r + U_max_r ^ 2 ≤ ((SCALE_INT + uMax + fpMulHi uMax uMax : Int) : ℝ) / S_REAL := by
        push_cast; rw [add_div, add_div, SCALE_INT_cast, div_self hS.ne']; linarith only [hUmax_le, hU2]
      have hfac_nn : 0 ≤ 1 + U_max_r + U_max_r ^ 2 := by linarith only [hU_nn, sq_nonneg U_max_r]
      exact le_trans (mul_le_mul hfac hremU_le hremU_r_nn (by linarith only [hfac, hfac_nn]))
        (real_le_fpMulHi (SCALE_INT + uMax + fpMulHi uMax uMax) remU)
    have ht2 : |u1_r| * |u3_r| / 16 ≤ (intDivCeil (fpMulHi (intAbs u1) (intAbs u3 + 4)) 16 : ℝ) / S_REAL := by
      have hu1_c : |u1_r| = (intAbs u1 : ℝ) / S_REAL := by rw [hu1_eq, abs_div, abs_of_pos hS, intAbs_cast]
      have hm := le_trans (mul_le_mul (le_of_eq hu1_c) hu3_abs_bd (abs_nonneg _) (by rw [← hu1_c]; exact abs_nonneg _))
        (real_le_fpMulHi (intAbs u1) (intAbs u3 + 4))
      exact le_trans (div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 16))
        (real_le_intDivCeil_S (fpMulHi (intAbs u1) (intAbs u3 + 4)) (b := 16) (by omega))
    have ht3 : ((A_r + B_r) ^ 3 - A_r ^ 3) / 3 ≤ (intDivCeil ab3mA3 3 : ℝ) / S_REAL :=
      le_trans (div_le_div_of_nonneg_right hab3_le (by norm_num : (0 : ℝ) ≤ 3))
        (real_le_intDivCeil_S ab3mA3 (b := 3) (by omega))
    dsimp only [rem_log_r, remLog]; push_cast; rw [add_div, add_div, add_div]; linarith only [ht1, ht2, ht3]
  refine ⟨hremLog_ge, ?_⟩
  have h3 : 0 ≤ (A_r + B_r) ^ 3 - A_r ^ 3 := by
    rw [show (A_r + B_r) ^ 3 - A_r ^ 3 = 3 * A_r ^ 2 * B_r + 3 * A_r * B_r ^ 2 + B_r ^ 3 by ring]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg A_r)) hBR_nn)
      (mul_nonneg (mul_nonneg (by norm_num) hAR_nn) (sq_nonneg B_r))) (pow_nonneg hBR_nn 3)
  have h1 : 0 ≤ rem_log_r :=
    add_nonneg (add_nonneg (mul_nonneg (by linarith only [hU_nn, sq_nonneg U_max_r]) hremU_r_nn)
      (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num))) (div_nonneg h3 (by norm_num))
  have h2 : 0 ≤ (uRound : ℝ) / S_REAL := by
    have hu1n : (0 : Int) ≤ intAbs u1 := Int.natCast_nonneg _
    have hce := intDivCeil_nonneg_of_nonneg (show 0 ≤ intAbs u1 * 4 by omega) (b := SCALE_NAT) (by unfold SCALE_NAT; positivity)
    dsimp only [uRound]
    exact div_nonneg (by exact_mod_cast (show 0 ≤ intDivCeil (intAbs u1 * 4) SCALE_NAT + 32 by omega)) hS.le
  linarith only [h1, h2, hremLog_ge]

private theorem cubic_weight_step {l1 l2 l3 remLog wLo wHi : Int} {av0Hi : Nat} {v0 Rval : ℂ} {w u : ℝ}
    (hv0 : v0 ≠ 0) (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2)
    (hv0_le : ‖v0‖ ≤ (av0Hi : ℝ) / S_REAL) (hav_pos : 0 < av0Hi) (hav_lt : av0Hi < 2 ^ 115)
    (hwLo : 0 < wLo) (hwHi_eq : wHi = wLo + 1) (hw_lo : (wLo : ℝ) / S_REAL ≤ w) (hw_hi : w ≤ (wHi : ℝ) / S_REAL)
    (hremLog_nn : 0 ≤ (remLog : ℝ) / S_REAL)
    (hlog_step : Real.log ‖Rval‖ ≤ Real.log ‖v0‖ +
      (((l1 : ℝ) / S_REAL) * u + ((l2 : ℝ) / S_REAL) * u ^ 2 + ((l3 : ℝ) / S_REAL) * u ^ 3 + (remLog : ℝ) / S_REAL) / 2) :
    let lav0 := fastLogNat52 av0Hi
    let wLog0 := if lav0.hi ≥ 0 then fpMulHi wHi lav0.hi else fpMulHi wLo lav0.hi
    let dl1 := intDivFloor (fpMulLo wLo l1) 2
    let dl2 := intDivFloor (fpMulLo wLo l2) 2
    let dl3 := intDivFloor (fpMulLo wLo l3) 2
    let wCoeffErr := intDivCeil (intAbs l1 + 4) 2 + intDivCeil (intAbs l2 + 4) 4 + intDivCeil (intAbs l3 + 4) 8
    let dRem := intDivCeil (fpMulHi wHi remLog) 2 + intDivCeil wCoeffErr SCALE_NAT + 8
    w * Real.log ‖Rval‖ ≤
      ((wLog0 : ℝ) + (dl1 : ℝ) * u + (dl2 : ℝ) * u ^ 2 + (dl3 : ℝ) * u ^ 3 + (dRem : ℝ)) / S_REAL := by
  intro lav0 wLog0 dl1 dl2 dl3 wCoeffErr dRem
  have hS := S_REAL_pos
  have hw_pos : 0 < w := lt_of_lt_of_le (div_pos (by exact_mod_cast hwLo) hS) hw_lo
  have hlogv0 : w * Real.log ‖v0‖ ≤ (wLog0 : ℝ) / S_REAL :=
    wLog_ub hwLo hw_lo hw_hi (le_trans (Real.log_le_log (norm_pos_iff.mpr hv0) hv0_le) (fastLogNat52_contains hav_pos hav_lt).2)
  have hrem_w : w * ((remLog : ℝ) / S_REAL) / 2 ≤ (intDivCeil (fpMulHi wHi remLog) 2 : ℝ) / S_REAL := by
    have hm := le_trans (mul_le_mul hw_hi le_rfl hremLog_nn (by linarith only [hw_pos, hw_hi])) (real_le_fpMulHi wHi remLog)
    exact le_trans (div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 2))
      (real_le_intDivCeil_S (fpMulHi wHi remLog) (b := 2) (by omega))
  have hw_poly_err := cubic_w_poly_err (l1 := l1) (l2 := l2) (l3 := l3) hu1 hu2 hwHi_eq hw_lo hw_hi
  have hw_step := mul_le_mul_of_nonneg_left hlog_step hw_pos.le
  have hdRem_eq : (dRem : ℝ) / S_REAL = (intDivCeil (fpMulHi wHi remLog) 2 : ℝ) / S_REAL +
      (intDivCeil wCoeffErr SCALE_NAT : ℝ) / S_REAL + 8 / S_REAL := by
    dsimp only [dRem]; push_cast; rw [add_div, add_div]
  have hgoal_rew : ((wLog0 : ℝ) + (dl1 : ℝ) * u + (dl2 : ℝ) * u ^ 2 + (dl3 : ℝ) * u ^ 3 + (dRem : ℝ)) / S_REAL =
      (wLog0 : ℝ) / S_REAL + ((dl1 : ℝ) * u + (dl2 : ℝ) * u ^ 2 + (dl3 : ℝ) * u ^ 3) / S_REAL + (dRem : ℝ) / S_REAL := by ring
  rw [hgoal_rew, hdRem_eq]
  have hexp : w * (Real.log ‖v0‖ + (((l1 : ℝ) / S_REAL) * u + ((l2 : ℝ) / S_REAL) * u ^ 2 + ((l3 : ℝ) / S_REAL) * u ^ 3 + (remLog : ℝ) / S_REAL) / 2) =
      w * Real.log ‖v0‖ + w * (((l1 : ℝ) / S_REAL) * u + ((l2 : ℝ) / S_REAL) * u ^ 2 + ((l3 : ℝ) / S_REAL) * u ^ 3) / 2 +
      w * ((remLog : ℝ) / S_REAL) / 2 := by ring
  dsimp only at hw_poly_err; linarith only [hw_step, hexp, hlogv0, hw_poly_err, hrem_w]

theorem applyOnePoly_cubic_step
    {q1x q1y q2x q2y q3x q3y errQ wLo wHi : Int} {av0Hi : Nat} {v0 Rval : ℂ} {w u : ℝ}
    (hv0 : v0 ≠ 0) (hRne : Rval ≠ 0)
    (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2)
    (herrQ_nn : 0 ≤ errQ)
    (htaylor : ‖Rval / v0 - (1 + toC (q1x, q1y) * (u : ℂ) + toC (q2x, q2y) * ((u : ℂ) ^ 2) +
      toC (q3x, q3y) * ((u : ℂ) ^ 3))‖ ≤ (errQ : ℝ) / S_REAL)
    (hv0_le : ‖v0‖ ≤ (av0Hi : ℝ) / S_REAL) (hav_pos : 0 < av0Hi) (hav_lt : av0Hi < 2 ^ 115)
    (hwLo : 0 < wLo) (hwHi_eq : wHi = wLo + 1) (hw_lo : (wLo : ℝ) / S_REAL ≤ w) (hw_hi : w ≤ (wHi : ℝ) / S_REAL) :
    let q1n : Int := Int.ofNat (normCeil52 q1x q1y)
    let q2n : Int := Int.ofNat (normCeil52 q2x q2y)
    let q3n : Int := Int.ofNat (normCeil52 q3x q3y)
    let u1 := 2 * q1x
    let u2 := 2 * q2x + fpMulLo q1x q1x + fpMulLo q1y q1y
    let u3 := 2 * q3x + 2 * (fpMulLo q1x q2x + fpMulLo q1y q2y)
    let qMax := intDivCeil q1n 2 + intDivCeil q2n 4 + intDivCeil q3n 8 + errQ
    let q23 := intDivCeil q2n 4 + intDivCeil q3n 8
    let remU := fpMulHi q23 q23 + intDivCeil (2 * fpMulHi q1n q3n) 16 + 2 * fpMulHi (SCALE_INT + qMax) errQ + 8
    let A := intDivCeil (intAbs u1) 2
    let B := intDivCeil (intAbs u2 + 2) 4 + intDivCeil (intAbs u3 + 4) 8
    let uMax := A + B + remU
    let l1 := u1
    let l2 := u2 - intDivFloor (fpMulLo u1 u1) 2
    let l3 := u3 - fpMulLo u1 u2 + intDivFloor (fpMulLo (fpMulLo u1 u1) u1) 3
    let AB := A + B
    let ab3mA3 := fpMulHi (fpMulHi AB AB) AB - fpMulLo (fpMulLo A A) A
    let uRound := intDivCeil (intAbs u1 * 4) SCALE_NAT + 32
    let remLog := fpMulHi (SCALE_INT + uMax + fpMulHi uMax uMax) remU +
      intDivCeil (fpMulHi (intAbs u1) (intAbs u3 + 4)) 16 + intDivCeil ab3mA3 3 + uRound
    let lav0 := fastLogNat52 av0Hi
    let wLog0 := if lav0.hi ≥ 0 then fpMulHi wHi lav0.hi else fpMulHi wLo lav0.hi
    let dl1 := intDivFloor (fpMulLo wLo l1) 2
    let dl2 := intDivFloor (fpMulLo wLo l2) 2
    let dl3 := intDivFloor (fpMulLo wLo l3) 2
    let wCoeffErr := intDivCeil (intAbs l1 + 4) 2 + intDivCeil (intAbs l2 + 4) 4 + intDivCeil (intAbs l3 + 4) 8
    let dRem := intDivCeil (fpMulHi wHi remLog) 2 + intDivCeil wCoeffErr SCALE_NAT + 8
    w * Real.log ‖Rval‖ ≤
      ((wLog0 : ℝ) + (dl1 : ℝ) * u + (dl2 : ℝ) * u ^ 2 + (dl3 : ℝ) * u ^ 3 + (dRem : ℝ)) / S_REAL := by
  intro q1n q2n q3n u1 u2 u3 qMax q23 remU A B uMax l1 l2 l3 AB ab3mA3 uRound remLog lav0 wLog0 dl1 dl2 dl3 wCoeffErr dRem
  have hS := S_REAL_pos
  have herrQ_R : (0 : ℝ) ≤ (errQ : ℝ) / S_REAL := div_nonneg (by exact_mod_cast herrQ_nn) hS.le
  have hcub := complex_cubic_log_ub hv0 hRne hu1 hu2 herrQ_R htaylor
  dsimp only at hcub
  set q1 : ℂ := toC (q1x, q1y); set q2 : ℂ := toC (q2x, q2y); set q3 : ℂ := toC (q3x, q3y)
  set u1_r : ℝ := 2 * q1.re
  set u2_r : ℝ := 2 * q2.re + ‖q1‖ ^ 2
  set u3_r : ℝ := 2 * q3.re + 2 * (q1.re * q2.re + q1.im * q2.im)
  set q_max_r : ℝ := ‖q1‖ / 2 + ‖q2‖ / 4 + ‖q3‖ / 8 + (errQ : ℝ) / S_REAL
  set rem_u_r : ℝ := (‖q2‖ / 4 + ‖q3‖ / 8) ^ 2 + 2 * ‖q1‖ * ‖q3‖ / 16 + 2 * (1 + q_max_r) * ((errQ : ℝ) / S_REAL)
  set A_r : ℝ := |u1_r| / 2
  set B_r : ℝ := |u2_r| / 4 + |u3_r| / 8
  set U_max_r : ℝ := A_r + B_r + rem_u_r
  have hu1_eq : u1_r = (u1 : ℝ) / S_REAL := by dsimp only [u1_r, u1, q1]; rw [toC_re]; push_cast; ring
  have hq1_sq : ‖q1‖ ^ 2 = ((q1x : ℝ) / S_REAL) * ((q1x : ℝ) / S_REAL) + ((q1y : ℝ) / S_REAL) * ((q1y : ℝ) / S_REAL) := by
    dsimp only [q1]; rw [Complex.sq_norm, Complex.normSq_apply, toC_re, toC_im]
  have hu2_diff : 0 ≤ u2_r - (u2 : ℝ) / S_REAL ∧ u2_r - (u2 : ℝ) / S_REAL ≤ 2 / S_REAL := by
    have hx1 := fpMulLo_le_real q1x q1x; have hx2 := fpMulLo_ge_real_sub q1x q1x
    have hy1 := fpMulLo_le_real q1y q1y; have hy2 := fpMulLo_ge_real_sub q1y q1y
    have heq : u2_r - (u2 : ℝ) / S_REAL =
        (((q1x : ℝ) / S_REAL) * ((q1x : ℝ) / S_REAL) - (fpMulLo q1x q1x : ℝ) / S_REAL) +
        (((q1y : ℝ) / S_REAL) * ((q1y : ℝ) / S_REAL) - (fpMulLo q1y q1y : ℝ) / S_REAL) := by
      dsimp only [u2_r, u2, q2]; rw [toC_re, hq1_sq]; push_cast; ring
    rw [heq]; constructor <;> linarith only [hx1, hx2, hy1, hy2, show 1 / S_REAL + 1 / S_REAL = 2 / S_REAL by ring]
  have hu3_diff : 0 ≤ u3_r - (u3 : ℝ) / S_REAL ∧ u3_r - (u3 : ℝ) / S_REAL ≤ 4 / S_REAL := by
    have hx1 := fpMulLo_le_real q1x q2x; have hx2 := fpMulLo_ge_real_sub q1x q2x
    have hy1 := fpMulLo_le_real q1y q2y; have hy2 := fpMulLo_ge_real_sub q1y q2y
    have heq : u3_r - (u3 : ℝ) / S_REAL =
        2 * ((((q1x : ℝ) / S_REAL) * ((q2x : ℝ) / S_REAL) - (fpMulLo q1x q2x : ℝ) / S_REAL) +
             (((q1y : ℝ) / S_REAL) * ((q2y : ℝ) / S_REAL) - (fpMulLo q1y q2y : ℝ) / S_REAL)) := by
      dsimp only [u3_r, u3, q1, q2, q3]; rw [toC_re, toC_re, toC_re, toC_im, toC_im]; push_cast; ring
    rw [heq]; constructor <;> linarith only [hx1, hx2, hy1, hy2, show 2 * (1 / S_REAL + 1 / S_REAL) = 4 / S_REAL by ring]
  have hq1_le : ‖q1‖ ≤ (q1n : ℝ) / S_REAL := by simpa [q1n, q1] using norm_toC_le_normCeil52 q1x q1y
  have hq2_le : ‖q2‖ ≤ (q2n : ℝ) / S_REAL := by simpa [q2n, q2] using norm_toC_le_normCeil52 q2x q2y
  have hq3_le : ‖q3‖ ≤ (q3n : ℝ) / S_REAL := by simpa [q3n, q3] using norm_toC_le_normCeil52 q3x q3y
  have hq1n_nn : 0 ≤ q1n := Int.natCast_nonneg _
  have hq2n_nn : 0 ≤ q2n := Int.natCast_nonneg _
  have hq3n_nn : 0 ≤ q3n := Int.natCast_nonneg _
  have hq23_le : ‖q2‖ / 4 + ‖q3‖ / 8 ≤ (q23 : ℝ) / S_REAL := by
    have h2 := le_trans (div_le_div_of_nonneg_right hq2_le (by norm_num : (0 : ℝ) ≤ 4)) (real_le_intDivCeil_S q2n (b := 4) (by omega))
    have h3 := le_trans (div_le_div_of_nonneg_right hq3_le (by norm_num : (0 : ℝ) ≤ 8)) (real_le_intDivCeil_S q3n (b := 8) (by omega))
    dsimp only [q23]; push_cast; rw [add_div]; linarith only [h2, h3]
  have hqmax_le : q_max_r ≤ (qMax : ℝ) / S_REAL := by
    have h1 := le_trans (div_le_div_of_nonneg_right hq1_le (by norm_num : (0 : ℝ) ≤ 2)) (real_le_intDivCeil_S q1n (b := 2) (by omega))
    dsimp only [q_max_r, qMax]; push_cast; rw [add_div, add_div, add_div]
    have hq23_eq : (q23 : ℝ) / S_REAL = (intDivCeil q2n 4 : ℝ) / S_REAL + (intDivCeil q3n 8 : ℝ) / S_REAL := by
      dsimp only [q23]; push_cast; rw [add_div]
    linarith only [h1, hq23_le, hq23_eq]
  have hremU_le : rem_u_r ≤ (remU : ℝ) / S_REAL := by
    have ht1 : (‖q2‖ / 4 + ‖q3‖ / 8) ^ 2 ≤ (fpMulHi q23 q23 : ℝ) / S_REAL := by
      have hsq : (‖q2‖ / 4 + ‖q3‖ / 8) ^ 2 ≤ ((q23 : ℝ) / S_REAL) ^ 2 := pow_le_pow_left₀ (by positivity) hq23_le 2
      have hmul := real_le_fpMulHi q23 q23; rw [← sq] at hmul; exact le_trans hsq hmul
    have ht2 : 2 * ‖q1‖ * ‖q3‖ / 16 ≤ (intDivCeil (2 * fpMulHi q1n q3n) 16 : ℝ) / S_REAL := by
      have hm := le_trans (mul_le_mul hq1_le hq3_le (norm_nonneg _) (div_nonneg (by exact_mod_cast hq1n_nn) hS.le)) (real_le_fpMulHi q1n q3n)
      have hc := real_le_intDivCeil_S (2 * fpMulHi q1n q3n) (b := 16) (by omega)
      push_cast at hc
      linarith only [hm, hc, show 2 * ‖q1‖ * ‖q3‖ / 16 = (1 / 8) * (‖q1‖ * ‖q3‖) by ring,
        show 2 * (fpMulHi q1n q3n : ℝ) / S_REAL / 16 = (1 / 8) * ((fpMulHi q1n q3n : ℝ) / S_REAL) by ring]
    have ht3 : 2 * (1 + q_max_r) * ((errQ : ℝ) / S_REAL) ≤ (2 * fpMulHi (SCALE_INT + qMax) errQ : ℝ) / S_REAL := by
      have h1q : 1 + q_max_r ≤ ((SCALE_INT + qMax : Int) : ℝ) / S_REAL := by
        push_cast; rw [add_div, SCALE_INT_cast, div_self hS.ne']; linarith only [hqmax_le]
      have h1q_nn : 0 ≤ 1 + q_max_r := by dsimp only [q_max_r]; positivity
      have hm := le_trans (mul_le_mul h1q le_rfl herrQ_R (by linarith only [h1q, h1q_nn])) (real_le_fpMulHi (SCALE_INT + qMax) errQ)
      rw [mul_div_assoc]; linarith only [hm]
    dsimp only [rem_u_r, remU]; push_cast; rw [add_div, add_div, add_div]
    have h8 : (0 : ℝ) ≤ 8 / S_REAL := by positivity
    linarith only [ht1, ht2, ht3, h8]
  have hA_le : A_r ≤ (A : ℝ) / S_REAL := by
    dsimp only [A_r, A]; rw [hu1_eq, abs_div, abs_of_pos hS, ← intAbs_cast]
    exact real_le_intDivCeil_S (intAbs u1) (b := 2) (by omega)
  have hu2_abs : |u2_r| ≤ ((intAbs u2 + 2 : Int) : ℝ) / S_REAL := by
    have htri : |u2_r| ≤ |(u2 : ℝ) / S_REAL| + |u2_r - (u2 : ℝ) / S_REAL| := by
      have := abs_add_le ((u2 : ℝ) / S_REAL) (u2_r - (u2 : ℝ) / S_REAL); rwa [add_sub_cancel] at this
    rw [abs_div, abs_of_pos hS, ← intAbs_cast, abs_of_nonneg hu2_diff.1] at htri
    push_cast; rw [add_div]; linarith only [htri, hu2_diff.2]
  have hu3_abs_bd : |u3_r| ≤ ((intAbs u3 + 4 : Int) : ℝ) / S_REAL := by
    have htri : |u3_r| ≤ |(u3 : ℝ) / S_REAL| + |u3_r - (u3 : ℝ) / S_REAL| := by
      have := abs_add_le ((u3 : ℝ) / S_REAL) (u3_r - (u3 : ℝ) / S_REAL); rwa [add_sub_cancel] at this
    rw [abs_div, abs_of_pos hS, ← intAbs_cast, abs_of_nonneg hu3_diff.1] at htri
    push_cast; rw [add_div]; linarith only [htri, hu3_diff.2]
  have hB_le : B_r ≤ (B : ℝ) / S_REAL := by
    have h2 := le_trans (div_le_div_of_nonneg_right hu2_abs (by norm_num : (0 : ℝ) ≤ 4)) (real_le_intDivCeil_S (intAbs u2 + 2) (b := 4) (by omega))
    have h3 := le_trans (div_le_div_of_nonneg_right hu3_abs_bd (by norm_num : (0 : ℝ) ≤ 8)) (real_le_intDivCeil_S (intAbs u3 + 4) (b := 8) (by omega))
    dsimp only [B_r, B]; push_cast; rw [add_div]; linarith only [h2, h3]
  have hA_nn : 0 ≤ A := intDivCeil_nonneg_of_nonneg (Int.natCast_nonneg _) (b := 2) (by omega)
  have hB_nn : 0 ≤ B := by
    have hu2n : (0 : Int) ≤ intAbs u2 := Int.natCast_nonneg _
    have hu3n : (0 : Int) ≤ intAbs u3 := Int.natCast_nonneg _
    have h1 := intDivCeil_nonneg_of_nonneg (show 0 ≤ intAbs u2 + 2 by omega) (b := 4) (by omega)
    have h2 := intDivCeil_nonneg_of_nonneg (show 0 ≤ intAbs u3 + 4 by omega) (b := 8) (by omega)
    dsimp only [B]; omega
  have hUmax_le : U_max_r ≤ (uMax : ℝ) / S_REAL := by
    dsimp only [U_max_r, uMax]; push_cast; rw [add_div, add_div]; linarith only [hA_le, hB_le, hremU_le]
  have hAR_nn : 0 ≤ A_r := by dsimp only [A_r]; positivity
  have hBR_nn : 0 ≤ B_r := by dsimp only [B_r]; positivity
  have hremU_r_nn : 0 ≤ rem_u_r := by dsimp only [rem_u_r, q_max_r]; positivity
  have hU_nn : 0 ≤ U_max_r := by dsimp only [U_max_r]; linarith only [hAR_nn, hBR_nn, hremU_r_nn]
  have hrl := cubic_remLog_step hu1_eq hu3_abs_bd hA_le hB_le hremU_le hUmax_le hA_nn hB_nn hAR_nn hBR_nn hremU_r_nn hU_nn
  have hl_poly_err := cubic_l_poly_err hu1 hu2 hu1_eq hu2_diff hu3_diff
  have hrl1 : ((1 + U_max_r + U_max_r ^ 2) * rem_u_r + |u1_r| * |u3_r| / 16 + ((A_r + B_r) ^ 3 - A_r ^ 3) / 3) +
      (uRound : ℝ) / S_REAL ≤ (remLog : ℝ) / S_REAL := hrl.1
  have hl1 : (u1_r * u + (u2_r - u1_r ^ 2 / 2) * u ^ 2 + (u3_r - u1_r * u2_r + u1_r ^ 3 / 3) * u ^ 3) -
      (((l1 : ℝ) / S_REAL) * u + ((l2 : ℝ) / S_REAL) * u ^ 2 + ((l3 : ℝ) / S_REAL) * u ^ 3) ≤
      (uRound : ℝ) / S_REAL := hl_poly_err
  have hcub' : Real.log ‖Rval‖ ≤ Real.log ‖v0‖ +
      (u1_r * u + (u2_r - u1_r ^ 2 / 2) * u ^ 2 + (u3_r - u1_r * u2_r + u1_r ^ 3 / 3) * u ^ 3 +
        ((1 + U_max_r + U_max_r ^ 2) * rem_u_r + |u1_r| * |u3_r| / 16 + ((A_r + B_r) ^ 3 - A_r ^ 3) / 3)) / 2 := hcub
  have hnum : (u1_r * u + (u2_r - u1_r ^ 2 / 2) * u ^ 2 + (u3_r - u1_r * u2_r + u1_r ^ 3 / 3) * u ^ 3 +
      ((1 + U_max_r + U_max_r ^ 2) * rem_u_r + |u1_r| * |u3_r| / 16 + ((A_r + B_r) ^ 3 - A_r ^ 3) / 3)) ≤
      (((l1 : ℝ) / S_REAL) * u + ((l2 : ℝ) / S_REAL) * u ^ 2 + ((l3 : ℝ) / S_REAL) * u ^ 3 + (remLog : ℝ) / S_REAL) := by
    linarith only [hl1, hrl1]
  have hlog_step : Real.log ‖Rval‖ ≤ Real.log ‖v0‖ +
      (((l1 : ℝ) / S_REAL) * u + ((l2 : ℝ) / S_REAL) * u ^ 2 + ((l3 : ℝ) / S_REAL) * u ^ 3 + (remLog : ℝ) / S_REAL) / 2 :=
    le_trans hcub' (add_le_add le_rfl (div_le_div_of_nonneg_right hnum (by norm_num : (0 : ℝ) ≤ 2)))
  exact cubic_weight_step hv0 hu1 hu2 hv0_le hav_pos hav_lt hwLo hwHi_eq hw_lo hw_hi hrl.2 hlog_step

end ZhangZagierC82a
