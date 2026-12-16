module

public import ZhangZagierLB.HermiteCubic
import ZhangZagierLB.CircleFourthDerivA


@[expose] public section

namespace ZhangZagierC82a

open Real Complex

private theorem cubicLog_poly_bound
    (u1 u2 u3 rem_u A B U_max l1 l2 l3 rem_log u : ℝ)
    (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2) (hremNn : 0 ≤ rem_u)
    (hA : A = |u1| / 2) (hB : B = |u2| / 4 + |u3| / 8) (hUmax : U_max = A + B + rem_u)
    (hl1 : l1 = u1) (hl2 : l2 = u2 - u1 ^ 2 / 2) (hl3 : l3 = u3 - u1 * u2 + u1 ^ 3 / 3)
    (hremLog : rem_log = (1 + U_max + U_max ^ 2) * rem_u + |u1| * |u3| / 16 + ((A + B) ^ 3 - A ^ 3) / 3) :
    cubicLog (u1 * u + u2 * u ^ 2 + u3 * u ^ 3 + rem_u) ≤
      l1 * u + l2 * u ^ 2 + l3 * u ^ 3 + rem_log := by
  have huAbs : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu1, hu2⟩
  have hu2Le : u ^ 2 ≤ 1 / 4 := by nlinarith only [huAbs, sq_abs u, abs_nonneg u]
  have hu3Abs : |u ^ 3| ≤ 1 / 8 := by rw [abs_pow]; nlinarith only [huAbs, sq_abs u, abs_nonneg u]
  have hu4Le : u ^ 4 ≤ 1 / 16 := by nlinarith only [hu2Le, sq_nonneg (u ^ 2)]
  set U_poly : ℝ := u1 * u + u2 * u ^ 2 + u3 * u ^ 3
  have h1u : |u1 * u| ≤ A := by rw [abs_mul, hA]; nlinarith only [huAbs, abs_nonneg u1]
  have h2u : |u2 * u ^ 2| ≤ |u2| / 4 := by rw [abs_mul, abs_pow, sq_abs]; nlinarith only [hu2Le, abs_nonneg u2]
  have h3u : |u3 * u ^ 3| ≤ |u3| / 8 := by rw [abs_mul]; nlinarith only [hu3Abs, abs_nonneg u3]
  have hUpolyAbs : |U_poly| ≤ A + B :=
    le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl) (by linarith only [h1u, h2u, h3u, hB]))
  have hshiftRem : cubicLog (U_poly + rem_u) - cubicLog U_poly ≤ (1 + U_max + U_max ^ 2) * rem_u := by
    unfold cubicLog
    rw [show ((U_poly + rem_u) - (U_poly + rem_u) ^ 2 / 2 + (U_poly + rem_u) ^ 3 / 3) -
        (U_poly - U_poly ^ 2 / 2 + U_poly ^ 3 / 3) =
        rem_u * (1 - U_poly - rem_u / 2 + U_poly ^ 2 + U_poly * rem_u + rem_u ^ 2 / 3) by ring, mul_comm]
    have h4 : |U_poly| + rem_u ≤ U_max := by linarith only [hUpolyAbs, hUmax]
    have h5 : (|U_poly| + rem_u) ^ 2 ≤ U_max ^ 2 := by nlinarith only [h4, abs_nonneg U_poly, hremNn]
    have hfac : 1 - U_poly - rem_u / 2 + U_poly ^ 2 + U_poly * rem_u + rem_u ^ 2 / 3 ≤
        1 + U_max + U_max ^ 2 := by
      have h1 : -U_poly ≤ |U_poly| := neg_le_abs U_poly
      have h2 : U_poly * rem_u ≤ |U_poly| * rem_u := mul_le_mul_of_nonneg_right (le_abs_self U_poly) hremNn
      have h3 : U_poly ^ 2 = |U_poly| ^ 2 := (sq_abs U_poly).symm
      nlinarith only [h1, h2, h3, h4, h5, sq_nonneg rem_u, abs_nonneg U_poly, hremNn]
    exact mul_le_mul_of_nonneg_right hfac hremNn
  have hsqRem : -(U_poly ^ 2 / 2) - (-(u1 ^ 2 / 2) * u ^ 2 - (u1 * u2) * u ^ 3) ≤ |u1| * |u3| / 16 := by
    rw [show -(U_poly ^ 2 / 2) - (-(u1 ^ 2 / 2) * u ^ 2 - (u1 * u2) * u ^ 3) =
        -(u2 * u ^ 2 + u3 * u ^ 3) ^ 2 / 2 - u1 * u3 * u ^ 4 by dsimp only [U_poly]; ring]
    have hneg : -(u2 * u ^ 2 + u3 * u ^ 3) ^ 2 / 2 ≤ 0 := by nlinarith only [sq_nonneg (u2 * u ^ 2 + u3 * u ^ 3)]
    have ha : -(u1 * u3) ≤ |u1| * |u3| := by rw [← abs_mul]; exact neg_le_abs _
    have h1 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ u ^ 4)
    have h2 := mul_le_mul_of_nonneg_left hu4Le (mul_nonneg (abs_nonneg u1) (abs_nonneg u3))
    linarith only [hneg, h1, h2]
  have hcuRem : U_poly ^ 3 / 3 - (u1 ^ 3 / 3) * u ^ 3 ≤ ((A + B) ^ 3 - A ^ 3) / 3 := by
    set X := u1 * u
    set Y := u2 * u ^ 2 + u3 * u ^ 3
    have hYle : |Y| ≤ B := le_trans (abs_add_le _ _) (by linarith only [h2u, h3u, hB])
    have hdiff : U_poly ^ 3 - (u1 ^ 3) * u ^ 3 = 3 * X ^ 2 * Y + 3 * X * Y ^ 2 + Y ^ 3 := by
      dsimp only [U_poly, X, Y]; ring
    have hAnn : 0 ≤ A := le_trans (abs_nonneg X) h1u
    have hBnn : 0 ≤ B := le_trans (abs_nonneg Y) hYle
    have hX2 : X ^ 2 ≤ A ^ 2 := by nlinarith only [h1u, sq_abs X, abs_nonneg X]
    have hY2 : Y ^ 2 ≤ B ^ 2 := by nlinarith only [hYle, sq_abs Y, abs_nonneg Y]
    have h1 : 3 * X ^ 2 * Y ≤ 3 * A ^ 2 * B :=
      le_trans (mul_le_mul_of_nonneg_left (le_trans (le_abs_self Y) hYle) (by positivity : 0 ≤ 3 * X ^ 2))
        (mul_le_mul_of_nonneg_right (by linarith only [hX2]) hBnn)
    have h2 : 3 * X * Y ^ 2 ≤ 3 * A * B ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith only [le_trans (le_abs_self X) h1u]) (sq_nonneg Y))
        (mul_le_mul_of_nonneg_left hY2 (by linarith only [hAnn]))
    have h3 : Y ^ 3 ≤ B ^ 3 := by
      have hY3 : Y ^ 3 ≤ |Y| ^ 3 := by have := le_abs_self (Y ^ 3); rwa [abs_pow] at this
      exact le_trans hY3 (pow_le_pow_left₀ (abs_nonneg Y) hYle 3)
    have hAB : (A + B) ^ 3 - A ^ 3 = 3 * A ^ 2 * B + 3 * A * B ^ 2 + B ^ 3 := by ring
    linarith only [hdiff, h1, h2, h3, hAB]
  have hpolyEq : U_poly + (-(u1 ^ 2 / 2) * u ^ 2 - (u1 * u2) * u ^ 3) + (u1 ^ 3 / 3) * u ^ 3 =
      l1 * u + l2 * u ^ 2 + l3 * u ^ 3 := by rw [hl1, hl2, hl3]; dsimp only [U_poly]; ring
  have hdecomp : cubicLog (U_poly + rem_u) =
      (cubicLog (U_poly + rem_u) - cubicLog U_poly) +
      (U_poly + (-(u1 ^ 2 / 2) * u ^ 2 - (u1 * u2) * u ^ 3) + (u1 ^ 3 / 3) * u ^ 3) +
      (-(U_poly ^ 2 / 2) - (-(u1 ^ 2 / 2) * u ^ 2 - (u1 * u2) * u ^ 3)) +
      (U_poly ^ 3 / 3 - (u1 ^ 3 / 3) * u ^ 3) := by unfold cubicLog; ring
  linarith only [hdecomp, hpolyEq, hshiftRem, hsqRem, hcuRem, hremLog]

theorem complex_cubic_log_ub
    {v0 Rval q1 q2 q3 : ℂ} {u err_q : ℝ}
    (hv0 : v0 ≠ 0) (hRne : Rval ≠ 0) (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2) (herrQ : 0 ≤ err_q)
    (htaylor : ‖Rval / v0 - (1 + q1 * (u : ℂ) + q2 * ((u : ℂ) ^ 2) + q3 * ((u : ℂ) ^ 3))‖ ≤ err_q) :
    let u1 := 2 * q1.re
    let u2 := 2 * q2.re + ‖q1‖ ^ 2
    let u3 := 2 * q3.re + 2 * (q1.re * q2.re + q1.im * q2.im)
    let q_max := ‖q1‖ / 2 + ‖q2‖ / 4 + ‖q3‖ / 8 + err_q
    let rem_u := (‖q2‖ / 4 + ‖q3‖ / 8) ^ 2 + 2 * ‖q1‖ * ‖q3‖ / 16 + 2 * (1 + q_max) * err_q
    let A := |u1| / 2
    let B := |u2| / 4 + |u3| / 8
    let U_max := A + B + rem_u
    let l1 := u1
    let l2 := u2 - u1 ^ 2 / 2
    let l3 := u3 - u1 * u2 + u1 ^ 3 / 3
    let rem_log := (1 + U_max + U_max ^ 2) * rem_u + |u1| * |u3| / 16 + ((A + B) ^ 3 - A ^ 3) / 3
    Real.log ‖Rval‖ ≤ Real.log ‖v0‖ + (l1 * u + l2 * u ^ 2 + l3 * u ^ 3 + rem_log) / 2 := by
  intro u1 u2 u3 q_max rem_u A B U_max l1 l2 l3 rem_log
  have hv0Pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0
  have hRPos : 0 < ‖Rval‖ := norm_pos_iff.mpr hRne
  have huAbs : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu1, hu2⟩
  have hu2Le : u ^ 2 ≤ 1 / 4 := by nlinarith only [huAbs, sq_abs u, abs_nonneg u]
  have hu3Abs : |u ^ 3| ≤ 1 / 8 := by rw [abs_pow]; nlinarith only [huAbs, sq_abs u, abs_nonneg u]
  have hu4Le : u ^ 4 ≤ 1 / 16 := by nlinarith only [hu2Le, sq_nonneg (u ^ 2)]
  set P : ℂ := q1 * (u : ℂ) + q2 * ((u : ℂ) ^ 2) + q3 * ((u : ℂ) ^ 3)
  set δ : ℂ := Rval / v0 - (1 + P)
  have hδLe : ‖δ‖ ≤ err_q := by simpa [δ, P, add_assoc] using htaylor
  have hq2Le : ‖q2 * ((u : ℂ) ^ 2)‖ ≤ ‖q2‖ / 4 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; nlinarith only [hu2Le, norm_nonneg q2]
  have hq3Le : ‖q3 * ((u : ℂ) ^ 3)‖ ≤ ‖q3‖ / 8 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← abs_pow]; nlinarith only [hu3Abs, norm_nonneg q3]
  have hPLe : ‖P‖ ≤ ‖q1‖ / 2 + ‖q2‖ / 4 + ‖q3‖ / 8 := by
    have hq1Le : ‖q1 * (u : ℂ)‖ ≤ ‖q1‖ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; nlinarith only [huAbs, norm_nonneg q1]
    exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl)
      (by linarith only [hq1Le, hq2Le, hq3Le]))
  set U_real : ℝ := ‖Rval / v0‖ ^ 2 - 1
  have hUgt : -1 < U_real := by
    have : 0 < ‖Rval / v0‖ ^ 2 := sq_pos_of_pos (by rw [norm_div]; exact div_pos hRPos hv0Pos)
    linarith only [this]
  have hUle : U_real ≤ u1 * u + u2 * u ^ 2 + u3 * u ^ 3 + rem_u := by
    have h1Psq : ‖1 + P‖ ^ 2 = 1 + 2 * P.re + ‖P‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]; ring
    have hnormDiff : ‖1 + P + δ‖ ^ 2 - ‖1 + P‖ ^ 2 ≤ 2 * (1 + q_max) * err_q := by
      have htri : ‖1 + P + δ‖ ≤ ‖1 + P‖ + ‖δ‖ := norm_add_le _ _
      have h1Ple : ‖1 + P‖ ≤ 1 + ‖P‖ := by simpa using norm_add_le (1 : ℂ) P
      have hsq : ‖1 + P + δ‖ ^ 2 - ‖1 + P‖ ^ 2 ≤ 2 * ‖1 + P‖ * ‖δ‖ + ‖δ‖ ^ 2 := by
        nlinarith only [htri, norm_nonneg (1 + P + δ), norm_nonneg (1 + P), norm_nonneg δ]
      have h2q : 2 * ‖1 + P‖ + ‖δ‖ ≤ 2 * (1 + q_max) := by
        have hqm : q_max = ‖q1‖ / 2 + ‖q2‖ / 4 + ‖q3‖ / 8 + err_q := rfl
        linarith only [h1Ple, hPLe, hδLe, hqm, norm_nonneg δ]
      nlinarith only [hsq, h2q, hδLe, norm_nonneg δ, norm_nonneg (1 + P)]
    have hPre : P.re = q1.re * u + q2.re * u ^ 2 + q3.re * u ^ 3 := by
      have h2 : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      have h3 : ((u : ℂ) ^ 3) = ((u ^ 3 : ℝ) : ℂ) := by push_cast; rfl
      simp only [P, h2, h3, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    have hPsq : ‖P‖ ^ 2 - (‖q1‖ ^ 2 * u ^ 2 + 2 * (q1.re * q2.re + q1.im * q2.im) * u ^ 3) ≤
        (‖q2‖ / 4 + ‖q3‖ / 8) ^ 2 + 2 * ‖q1‖ * ‖q3‖ / 16 := by
      set Q23 : ℂ := q2 * ((u : ℂ) ^ 2) + q3 * ((u : ℂ) ^ 3)
      have hQ23Le : ‖Q23‖ ≤ ‖q2‖ / 4 + ‖q3‖ / 8 := le_trans (norm_add_le _ _) (add_le_add hq2Le hq3Le)
      have hexpSq : ‖P‖ ^ 2 = ‖q1‖ ^ 2 * u ^ 2 + 2 * (q1.re * q2.re + q1.im * q2.im) * u ^ 3 +
          2 * (q1.re * q3.re + q1.im * q3.im) * u ^ 4 + ‖Q23‖ ^ 2 := by
        rw [show P = q1 * (u : ℂ) + Q23 by dsimp only [P, Q23]; ring,
          Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        have h1re : (q1 * (u : ℂ)).re = q1.re * u := by simp
        have h1im : (q1 * (u : ℂ)).im = q1.im * u := by simp
        have h2c : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        have h3c : ((u : ℂ) ^ 3) = ((u ^ 3 : ℝ) : ℂ) := by push_cast; rfl
        have h2re : Q23.re = q2.re * u ^ 2 + q3.re * u ^ 3 := by
          simp only [Q23, h2c, h3c, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
        have h2im : Q23.im = q2.im * u ^ 2 + q3.im * u ^ 3 := by
          simp only [Q23, h2c, h3c, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add]
        rw [Complex.add_re, Complex.add_im, h1re, h1im]
        linear_combination (2 * q1.re * u) * h2re + (2 * q1.im * u) * h2im
      have hcs13 : q1.re * q3.re + q1.im * q3.im ≤ ‖q1‖ * ‖q3‖ := by
        have h1 : (q1.re * q3.re + q1.im * q3.im) ^ 2 ≤ (‖q1‖ * ‖q3‖) ^ 2 := by
          rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          nlinarith only [sq_nonneg (q1.re * q3.im - q1.im * q3.re)]
        have hnn : 0 ≤ ‖q1‖ * ‖q3‖ := mul_nonneg (norm_nonneg q1) (norm_nonneg q3)
        nlinarith only [h1, hnn, sq_nonneg (‖q1‖ * ‖q3‖ - (q1.re * q3.re + q1.im * q3.im))]
      have hterm13 : 2 * (q1.re * q3.re + q1.im * q3.im) * u ^ 4 ≤ 2 * ‖q1‖ * ‖q3‖ / 16 := by
        have h1 := mul_le_mul_of_nonneg_right hcs13 (by positivity : 0 ≤ u ^ 4)
        have h2 := mul_le_mul_of_nonneg_left hu4Le (mul_nonneg (norm_nonneg q1) (norm_nonneg q3))
        linarith only [h1, h2]
      have hQ23Sq : ‖Q23‖ ^ 2 ≤ (‖q2‖ / 4 + ‖q3‖ / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg Q23) hQ23Le 2
      linarith only [hexpSq, hterm13, hQ23Sq]
    have hUeq : U_real = ‖1 + P + δ‖ ^ 2 - 1 := by
      dsimp only [U_real]; rw [show Rval / v0 = 1 + P + δ by dsimp only [δ]; ring]
    calc U_real = (‖1 + P + δ‖ ^ 2 - ‖1 + P‖ ^ 2) + (2 * P.re + ‖P‖ ^ 2) := by rw [hUeq, h1Psq]; ring
      _ ≤ 2 * (1 + q_max) * err_q +
          (2 * (q1.re * u + q2.re * u ^ 2 + q3.re * u ^ 3) +
            (‖q1‖ ^ 2 * u ^ 2 + 2 * (q1.re * q2.re + q1.im * q2.im) * u ^ 3 +
              ((‖q2‖ / 4 + ‖q3‖ / 8) ^ 2 + 2 * ‖q1‖ * ‖q3‖ / 16))) := by
        rw [hPre]; linarith only [hnormDiff, hPsq]
      _ = u1 * u + u2 * u ^ 2 + u3 * u ^ 3 + rem_u := by dsimp only [u1, u2, u3, rem_u]; ring
  have hlogStep : Real.log (‖Rval / v0‖ ^ 2) ≤ cubicLog (u1 * u + u2 * u ^ 2 + u3 * u ^ 3 + rem_u) := by
    rw [show ‖Rval / v0‖ ^ 2 = 1 + U_real by dsimp only [U_real]; ring]
    exact le_trans (log_one_add_le_cubicLog hUgt) (cubicLog_mono hUle)
  have hpolyBd := cubicLog_poly_bound u1 u2 u3 rem_u A B U_max l1 l2 l3 rem_log u
    hu1 hu2 (by dsimp only [rem_u, q_max]; positivity) rfl rfl rfl rfl rfl rfl rfl
  have hlogLhs : Real.log (‖Rval / v0‖ ^ 2) = 2 * (Real.log ‖Rval‖ - Real.log ‖v0‖) := by
    rw [Real.log_pow, norm_div, Real.log_div hRPos.ne' hv0Pos.ne']; push_cast; ring
  linarith only [le_trans hlogStep hpolyBd, hlogLhs]

end ZhangZagierC82a
