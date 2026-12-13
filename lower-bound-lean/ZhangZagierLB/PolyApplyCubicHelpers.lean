module

public import ZhangZagierLB.PolyApplySoundB

@[expose] public section

namespace ZhangZagierC82a

open Real


theorem cubic_l_poly_err {u1 u2 u3 : Int} {u1_r u2_r u3_r u : ℝ}
    (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2)
    (hu1_eq : u1_r = (u1 : ℝ) / S_REAL)
    (hu2_diff : 0 ≤ u2_r - (u2 : ℝ) / S_REAL ∧ u2_r - (u2 : ℝ) / S_REAL ≤ 2 / S_REAL)
    (hu3_diff : 0 ≤ u3_r - (u3 : ℝ) / S_REAL ∧ u3_r - (u3 : ℝ) / S_REAL ≤ 4 / S_REAL) :
    let l1 := u1
    let l2 := u2 - intDivFloor (fpMulLo u1 u1) 2
    let l3 := u3 - fpMulLo u1 u2 + intDivFloor (fpMulLo (fpMulLo u1 u1) u1) 3
    let uRound := intDivCeil (intAbs u1 * 4) SCALE_NAT + 32
    let l1_r : ℝ := u1_r
    let l2_r : ℝ := u2_r - u1_r ^ 2 / 2
    let l3_r : ℝ := u3_r - u1_r * u2_r + u1_r ^ 3 / 3
    (l1_r * u + l2_r * u ^ 2 + l3_r * u ^ 3) -
      (((l1 : ℝ) / S_REAL) * u + ((l2 : ℝ) / S_REAL) * u ^ 2 + ((l3 : ℝ) / S_REAL) * u ^ 3) ≤
      (uRound : ℝ) / S_REAL := by
  intro l1 l2 l3 uRound l1_r l2_r l3_r
  have hS := S_REAL_pos
  have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu1, hu2⟩
  have hu2_le : u ^ 2 ≤ 1 / 4 := by nlinarith [hu_abs, sq_abs u, abs_nonneg u]
  have hu3_abs : |u ^ 3| ≤ 1 / 8 := by rw [abs_pow]; nlinarith [hu_abs, sq_abs u, abs_nonneg u]
  have hl2_err : |l2_r - (l2 : ℝ) / S_REAL| ≤ 2 / S_REAL := by
    have hm1 := fpMulLo_le_real u1 u1; have hm2 := fpMulLo_ge_real_sub u1 u1
    have hd1 := intDivFloor_le_S (fpMulLo u1 u1) (b := 2) (by omega)
    have hd2 := intDivFloor_ge_S_sub (fpMulLo u1 u1) (b := 2) (by omega)
    push_cast at hd1 hd2
    rw [← hu1_eq, ← sq] at hm1 hm2
    have heq : l2_r - (l2 : ℝ) / S_REAL =
        (u2_r - (u2 : ℝ) / S_REAL) + ((intDivFloor (fpMulLo u1 u1) 2 : ℝ) / S_REAL - u1_r ^ 2 / 2) := by
      dsimp only [l2_r, l2]; rw [Int.cast_sub, sub_div]; ring
    have hS1 : 0 < 1 / S_REAL := by positivity
    have h2S : 2 / S_REAL = 2 * (1 / S_REAL) := by ring
    rw [heq, abs_le]; constructor <;> linarith
  have hl3_err : |l3_r - (l3 : ℝ) / S_REAL| ≤ (19 / 3) / S_REAL + (7 / 3) * |u1_r| / S_REAL := by
    have hu12_err : |(fpMulLo u1 u2 : ℝ) / S_REAL - u1_r * u2_r| ≤ 1 / S_REAL + 2 * |u1_r| / S_REAL := by
      have hm1 := fpMulLo_le_real u1 u2; have hm2 := fpMulLo_ge_real_sub u1 u2
      rw [← hu1_eq] at hm1 hm2
      have htri : (fpMulLo u1 u2 : ℝ) / S_REAL - u1_r * u2_r =
          ((fpMulLo u1 u2 : ℝ) / S_REAL - u1_r * ((u2 : ℝ) / S_REAL)) - u1_r * (u2_r - (u2 : ℝ) / S_REAL) := by ring
      rw [htri]
      have ha : |(fpMulLo u1 u2 : ℝ) / S_REAL - u1_r * ((u2 : ℝ) / S_REAL)| ≤ 1 / S_REAL := abs_le.mpr ⟨by linarith, by linarith⟩
      have hb : |u1_r * (u2_r - (u2 : ℝ) / S_REAL)| ≤ 2 * |u1_r| / S_REAL := by
        rw [abs_mul, abs_of_nonneg hu2_diff.1]
        have := mul_le_mul_of_nonneg_left hu2_diff.2 (abs_nonneg u1_r)
        linarith [show |u1_r| * (2 / S_REAL) = 2 * |u1_r| / S_REAL by ring]
      exact le_trans (abs_sub _ _) (by linarith)
    have hu13_err : |u1_r ^ 3 / 3 - (intDivFloor (fpMulLo (fpMulLo u1 u1) u1) 3 : ℝ) / S_REAL| ≤
        (4 / 3) / S_REAL + |u1_r| / (3 * S_REAL) := by
      have hm1 := fpMulLo_le_real u1 u1; have hm2 := fpMulLo_ge_real_sub u1 u1
      rw [← hu1_eq, ← sq] at hm1 hm2
      have hm3 := fpMulLo_le_real (fpMulLo u1 u1) u1; have hm4 := fpMulLo_ge_real_sub (fpMulLo u1 u1) u1
      rw [← hu1_eq] at hm3 hm4
      have hsq_err : |(fpMulLo u1 u1 : ℝ) / S_REAL - u1_r ^ 2| ≤ 1 / S_REAL := abs_le.mpr ⟨by linarith, by linarith⟩
      have hcub_err : |(fpMulLo (fpMulLo u1 u1) u1 : ℝ) / S_REAL - u1_r ^ 3| ≤ 1 / S_REAL + |u1_r| / S_REAL := by
        have htri : (fpMulLo (fpMulLo u1 u1) u1 : ℝ) / S_REAL - u1_r ^ 3 =
            ((fpMulLo (fpMulLo u1 u1) u1 : ℝ) / S_REAL - ((fpMulLo u1 u1 : ℝ) / S_REAL) * u1_r) +
            ((fpMulLo u1 u1 : ℝ) / S_REAL - u1_r ^ 2) * u1_r := by ring
        rw [htri]
        have ha : |(fpMulLo (fpMulLo u1 u1) u1 : ℝ) / S_REAL - ((fpMulLo u1 u1 : ℝ) / S_REAL) * u1_r| ≤ 1 / S_REAL :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hb : |((fpMulLo u1 u1 : ℝ) / S_REAL - u1_r ^ 2) * u1_r| ≤ |u1_r| / S_REAL := by
          rw [abs_mul]; have := mul_le_mul_of_nonneg_right hsq_err (abs_nonneg u1_r)
          linarith [show 1 / S_REAL * |u1_r| = |u1_r| / S_REAL by ring]
        exact le_trans (abs_add_le _ _) (by linarith)
      have hd1 := intDivFloor_le_S (fpMulLo (fpMulLo u1 u1) u1) (b := 3) (by omega)
      have hd2 := intDivFloor_ge_S_sub (fpMulLo (fpMulLo u1 u1) u1) (b := 3) (by omega)
      push_cast at hd1 hd2
      have hd_err : |(intDivFloor (fpMulLo (fpMulLo u1 u1) u1) 3 : ℝ) / S_REAL - ((fpMulLo (fpMulLo u1 u1) u1 : ℝ) / S_REAL) / 3| ≤ 1 / S_REAL :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have htri : u1_r ^ 3 / 3 - (intDivFloor (fpMulLo (fpMulLo u1 u1) u1) 3 : ℝ) / S_REAL =
          (u1_r ^ 3 - (fpMulLo (fpMulLo u1 u1) u1 : ℝ) / S_REAL) / 3 +
          (((fpMulLo (fpMulLo u1 u1) u1 : ℝ) / S_REAL) / 3 - (intDivFloor (fpMulLo (fpMulLo u1 u1) u1) 3 : ℝ) / S_REAL) := by ring
      rw [htri]
      have ha : |(u1_r ^ 3 - (fpMulLo (fpMulLo u1 u1) u1 : ℝ) / S_REAL) / 3| ≤ (1 / S_REAL + |u1_r| / S_REAL) / 3 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sub_comm]
        exact div_le_div_of_nonneg_right hcub_err (by norm_num)
      rw [abs_sub_comm] at hd_err
      exact le_trans (abs_add_le _ _) (by linarith [show (1 / S_REAL + |u1_r| / S_REAL) / 3 + 1 / S_REAL = (4 / 3) / S_REAL + |u1_r| / (3 * S_REAL) by ring])
    have hdecomp : l3_r - (l3 : ℝ) / S_REAL =
        (u3_r - (u3 : ℝ) / S_REAL) + ((fpMulLo u1 u2 : ℝ) / S_REAL - u1_r * u2_r) +
        (u1_r ^ 3 / 3 - (intDivFloor (fpMulLo (fpMulLo u1 u1) u1) 3 : ℝ) / S_REAL) := by
      dsimp only [l3_r, l3]; push_cast; ring
    rw [hdecomp]
    have ha := abs_add_le ((u3_r - (u3 : ℝ) / S_REAL) + ((fpMulLo u1 u2 : ℝ) / S_REAL - u1_r * u2_r))
        (u1_r ^ 3 / 3 - (intDivFloor (fpMulLo (fpMulLo u1 u1) u1) 3 : ℝ) / S_REAL)
    have hb := abs_add_le (u3_r - (u3 : ℝ) / S_REAL) ((fpMulLo u1 u2 : ℝ) / S_REAL - u1_r * u2_r)
    have h3abs : |u3_r - (u3 : ℝ) / S_REAL| ≤ 4 / S_REAL := by rw [abs_of_nonneg hu3_diff.1]; exact hu3_diff.2
    linarith [show 4 / S_REAL + (1 / S_REAL + 2 * |u1_r| / S_REAL) + ((4 / 3) / S_REAL + |u1_r| / (3 * S_REAL)) =
      (19 / 3) / S_REAL + (7 / 3) * |u1_r| / S_REAL by ring]
  have hdiff : (l1_r * u + l2_r * u ^ 2 + l3_r * u ^ 3) -
      (((l1 : ℝ) / S_REAL) * u + ((l2 : ℝ) / S_REAL) * u ^ 2 + ((l3 : ℝ) / S_REAL) * u ^ 3) =
      (l2_r - (l2 : ℝ) / S_REAL) * u ^ 2 + (l3_r - (l3 : ℝ) / S_REAL) * u ^ 3 := by
    dsimp only [l1_r, l1]; rw [hu1_eq]; ring
  rw [hdiff]
  have ht2 : (l2_r - (l2 : ℝ) / S_REAL) * u ^ 2 ≤ (2 / S_REAL) * (1 / 4) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg u))
      (mul_le_mul hl2_err hu2_le (sq_nonneg u) (by positivity))
  have ht3 : (l3_r - (l3 : ℝ) / S_REAL) * u ^ 3 ≤ ((19 / 3) / S_REAL + (7 / 3) * |u1_r| / S_REAL) * (1 / 8) := by
    calc (l3_r - (l3 : ℝ) / S_REAL) * u ^ 3 ≤ |(l3_r - (l3 : ℝ) / S_REAL) * u ^ 3| := le_abs_self _
      _ = |l3_r - (l3 : ℝ) / S_REAL| * |u ^ 3| := abs_mul _ _
      _ ≤ ((19 / 3) / S_REAL + (7 / 3) * |u1_r| / S_REAL) * (1 / 8) :=
          mul_le_mul hl3_err hu3_abs (abs_nonneg _) (by positivity)
  have huR_lb : (4 * |u1_r| + 32) / S_REAL ≤ (uRound : ℝ) / S_REAL := by
    have hc := real_le_intDivCeil_S (intAbs u1 * 4) (b := SCALE_NAT) (by unfold SCALE_NAT; positivity)
    have hrew : ((intAbs u1 * 4 : Int) : ℝ) / S_REAL / (SCALE_NAT : ℝ) = 4 * |u1_r| / S_REAL := by
      rw [hu1_eq, abs_div, abs_of_pos hS, ← intAbs_cast, show (SCALE_NAT : ℝ) = S_REAL from rfl]; push_cast; ring
    dsimp only [uRound]; push_cast; rw [add_div, add_div]; linarith
  have hnn_u1 : 0 ≤ |u1_r| / S_REAL := by positivity
  have hS1 : 0 < 1 / S_REAL := by positivity
  linarith [show (2 / S_REAL) * (1 / 4) + ((19 / 3) / S_REAL + (7 / 3) * |u1_r| / S_REAL) * (1 / 8) =
    (31 / 24) * (1 / S_REAL) + (7 / 24) * (|u1_r| / S_REAL) by ring,
    show (4 * |u1_r| + 32) / S_REAL = 4 * (|u1_r| / S_REAL) + 32 * (1 / S_REAL) by ring]

theorem cubic_w_poly_err {l1 l2 l3 wLo wHi : Int} {w u : ℝ}
    (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2)
    (hwHi_eq : wHi = wLo + 1) (hw_lo : (wLo : ℝ) / S_REAL ≤ w) (hw_hi : w ≤ (wHi : ℝ) / S_REAL) :
    let dl1 := intDivFloor (fpMulLo wLo l1) 2
    let dl2 := intDivFloor (fpMulLo wLo l2) 2
    let dl3 := intDivFloor (fpMulLo wLo l3) 2
    let wCoeffErr := intDivCeil (intAbs l1 + 4) 2 + intDivCeil (intAbs l2 + 4) 4 + intDivCeil (intAbs l3 + 4) 8
    w * (((l1 : ℝ) / S_REAL) * u + ((l2 : ℝ) / S_REAL) * u ^ 2 + ((l3 : ℝ) / S_REAL) * u ^ 3) / 2 -
      (((dl1 : ℝ) * u + (dl2 : ℝ) * u ^ 2 + (dl3 : ℝ) * u ^ 3) / S_REAL) ≤
      (intDivCeil wCoeffErr SCALE_NAT : ℝ) / S_REAL + 8 / S_REAL := by
  intro dl1 dl2 dl3 wCoeffErr
  have hS := S_REAL_pos
  have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu1, hu2⟩
  have hu2_le : u ^ 2 ≤ 1 / 4 := by nlinarith [hu_abs, sq_abs u, abs_nonneg u]
  have hu3_abs : |u ^ 3| ≤ 1 / 8 := by rw [abs_pow]; nlinarith [hu_abs, sq_abs u, abs_nonneg u]
  have hdl_err : ∀ (li : Int), |w * ((li : ℝ) / S_REAL) / 2 - (intDivFloor (fpMulLo wLo li) 2 : ℝ) / S_REAL| ≤
      (|(li : ℝ)| / S_REAL + 3) / (2 * S_REAL) := by
    intro li
    have hw_gap : 0 ≤ w - (wLo : ℝ) / S_REAL ∧ w - (wLo : ℝ) / S_REAL ≤ 1 / S_REAL := by
      have : (wHi : ℝ) / S_REAL = (wLo : ℝ) / S_REAL + 1 / S_REAL := by rw [hwHi_eq]; push_cast; rw [add_div]
      constructor <;> linarith
    have hm1 := fpMulLo_le_real wLo li; have hm2 := fpMulLo_ge_real_sub wLo li
    have hd1 := intDivFloor_le_S (fpMulLo wLo li) (b := 2) (by omega)
    have hd2 := intDivFloor_ge_S_sub (fpMulLo wLo li) (b := 2) (by omega)
    push_cast at hd1 hd2
    have hdecomp : w * ((li : ℝ) / S_REAL) / 2 - (intDivFloor (fpMulLo wLo li) 2 : ℝ) / S_REAL =
        ((w - (wLo : ℝ) / S_REAL) * ((li : ℝ) / S_REAL) / 2) +
        (((wLo : ℝ) / S_REAL) * ((li : ℝ) / S_REAL) - (fpMulLo wLo li : ℝ) / S_REAL) / 2 +
        (((fpMulLo wLo li : ℝ) / S_REAL) / 2 - (intDivFloor (fpMulLo wLo li) 2 : ℝ) / S_REAL) := by ring
    rw [hdecomp]
    have ht1 : |(w - (wLo : ℝ) / S_REAL) * ((li : ℝ) / S_REAL) / 2| ≤ (|(li : ℝ)| / S_REAL) / (2 * S_REAL) := by
      rw [abs_div, abs_mul, abs_of_nonneg hw_gap.1, abs_div, abs_of_pos hS, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := mul_le_mul_of_nonneg_right hw_gap.2 (div_nonneg (abs_nonneg (li : ℝ)) hS.le)
      have hrew : 1 / S_REAL * (|(li : ℝ)| / S_REAL) / 2 = (|(li : ℝ)| / S_REAL) / (2 * S_REAL) := by ring
      linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2)]
    have ht2 : |(((wLo : ℝ) / S_REAL) * ((li : ℝ) / S_REAL) - (fpMulLo wLo li : ℝ) / S_REAL) / 2| ≤ 1 / (2 * S_REAL) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (by linarith)]
      have := div_le_div_of_nonneg_right
        (show ((wLo : ℝ) / S_REAL) * ((li : ℝ) / S_REAL) - (fpMulLo wLo li : ℝ) / S_REAL ≤ 1 / S_REAL by linarith)
        (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show 1 / S_REAL / 2 = 1 / (2 * S_REAL) by ring]
    have ht3 : |((fpMulLo wLo li : ℝ) / S_REAL) / 2 - (intDivFloor (fpMulLo wLo li) 2 : ℝ) / S_REAL| ≤ 1 / S_REAL := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have ha := abs_add_le (((w - (wLo : ℝ) / S_REAL) * ((li : ℝ) / S_REAL) / 2) +
        (((wLo : ℝ) / S_REAL) * ((li : ℝ) / S_REAL) - (fpMulLo wLo li : ℝ) / S_REAL) / 2)
        (((fpMulLo wLo li : ℝ) / S_REAL) / 2 - (intDivFloor (fpMulLo wLo li) 2 : ℝ) / S_REAL)
    have hb := abs_add_le ((w - (wLo : ℝ) / S_REAL) * ((li : ℝ) / S_REAL) / 2)
        ((((wLo : ℝ) / S_REAL) * ((li : ℝ) / S_REAL) - (fpMulLo wLo li : ℝ) / S_REAL) / 2)
    linarith [show (|(li : ℝ)| / S_REAL) / (2 * S_REAL) + 1 / (2 * S_REAL) + 1 / S_REAL = (|(li : ℝ)| / S_REAL + 3) / (2 * S_REAL) by ring]
  have hsplit : w * (((l1 : ℝ) / S_REAL) * u + ((l2 : ℝ) / S_REAL) * u ^ 2 + ((l3 : ℝ) / S_REAL) * u ^ 3) / 2 -
      (((dl1 : ℝ) * u + (dl2 : ℝ) * u ^ 2 + (dl3 : ℝ) * u ^ 3) / S_REAL) =
      (w * ((l1 : ℝ) / S_REAL) / 2 - (dl1 : ℝ) / S_REAL) * u +
      (w * ((l2 : ℝ) / S_REAL) / 2 - (dl2 : ℝ) / S_REAL) * u ^ 2 +
      (w * ((l3 : ℝ) / S_REAL) / 2 - (dl3 : ℝ) / S_REAL) * u ^ 3 := by ring
  rw [hsplit]
  have ht1 : (w * ((l1 : ℝ) / S_REAL) / 2 - (dl1 : ℝ) / S_REAL) * u ≤ ((|(l1 : ℝ)| / S_REAL + 3) / (2 * S_REAL)) * (1 / 2) := by
    calc _ ≤ |(w * ((l1 : ℝ) / S_REAL) / 2 - (dl1 : ℝ) / S_REAL) * u| := le_abs_self _
      _ = |w * ((l1 : ℝ) / S_REAL) / 2 - (dl1 : ℝ) / S_REAL| * |u| := abs_mul _ _
      _ ≤ ((|(l1 : ℝ)| / S_REAL + 3) / (2 * S_REAL)) * (1 / 2) := mul_le_mul (hdl_err l1) hu_abs (abs_nonneg _) (by positivity)
  have ht2 : (w * ((l2 : ℝ) / S_REAL) / 2 - (dl2 : ℝ) / S_REAL) * u ^ 2 ≤ ((|(l2 : ℝ)| / S_REAL + 3) / (2 * S_REAL)) * (1 / 4) := by
    calc _ ≤ |w * ((l2 : ℝ) / S_REAL) / 2 - (dl2 : ℝ) / S_REAL| * u ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg u)
      _ ≤ ((|(l2 : ℝ)| / S_REAL + 3) / (2 * S_REAL)) * (1 / 4) := mul_le_mul (hdl_err l2) hu2_le (sq_nonneg u) (by positivity)
  have ht3 : (w * ((l3 : ℝ) / S_REAL) / 2 - (dl3 : ℝ) / S_REAL) * u ^ 3 ≤ ((|(l3 : ℝ)| / S_REAL + 3) / (2 * S_REAL)) * (1 / 8) := by
    calc _ ≤ |(w * ((l3 : ℝ) / S_REAL) / 2 - (dl3 : ℝ) / S_REAL) * u ^ 3| := le_abs_self _
      _ = |w * ((l3 : ℝ) / S_REAL) / 2 - (dl3 : ℝ) / S_REAL| * |u ^ 3| := abs_mul _ _
      _ ≤ ((|(l3 : ℝ)| / S_REAL + 3) / (2 * S_REAL)) * (1 / 8) := mul_le_mul (hdl_err l3) hu3_abs (abs_nonneg _) (by positivity)
  have hwc_lb : (|(l1 : ℝ)| / 2 + |(l2 : ℝ)| / 4 + |(l3 : ℝ)| / 8) / (S_REAL * S_REAL) ≤ (intDivCeil wCoeffErr SCALE_NAT : ℝ) / S_REAL := by
    have hc1 := real_le_intDivCeil_S (intAbs l1 + 4) (b := 2) (by omega)
    have hc2 := real_le_intDivCeil_S (intAbs l2 + 4) (b := 4) (by omega)
    have hc3 := real_le_intDivCeil_S (intAbs l3 + 4) (b := 8) (by omega)
    rw [Int.cast_add, intAbs_cast, Int.cast_ofNat, Nat.cast_ofNat] at hc1 hc2 hc3
    have hsum : (|(l1 : ℝ)| / 2 + |(l2 : ℝ)| / 4 + |(l3 : ℝ)| / 8) / S_REAL ≤ (wCoeffErr : ℝ) / S_REAL := by
      dsimp only [wCoeffErr]; push_cast; rw [add_div, add_div, add_div, add_div]
      have h4 : (0 : ℝ) ≤ 4 / S_REAL := by positivity
      have ha1 : (|(l1 : ℝ)| / 2) / S_REAL ≤ ((|(l1 : ℝ)| + 4) / S_REAL) / 2 := by
        linarith [show ((|(l1 : ℝ)| + 4) / S_REAL) / 2 - (|(l1 : ℝ)| / 2) / S_REAL = (4 / S_REAL) / 2 by ring]
      have ha2 : (|(l2 : ℝ)| / 4) / S_REAL ≤ ((|(l2 : ℝ)| + 4) / S_REAL) / 4 := by
        linarith [show ((|(l2 : ℝ)| + 4) / S_REAL) / 4 - (|(l2 : ℝ)| / 4) / S_REAL = (4 / S_REAL) / 4 by ring]
      have ha3 : (|(l3 : ℝ)| / 8) / S_REAL ≤ ((|(l3 : ℝ)| + 4) / S_REAL) / 8 := by
        linarith [show ((|(l3 : ℝ)| + 4) / S_REAL) / 8 - (|(l3 : ℝ)| / 8) / S_REAL = (4 / S_REAL) / 8 by ring]
      linarith
    have hdiv := div_le_div_of_nonneg_right hsum hS.le
    have hceil := real_le_intDivCeil_S wCoeffErr (b := SCALE_NAT) (by unfold SCALE_NAT; positivity)
    rw [show (SCALE_NAT : ℝ) = S_REAL from rfl] at hceil
    have hrew : (|(l1 : ℝ)| / 2 + |(l2 : ℝ)| / 4 + |(l3 : ℝ)| / 8) / S_REAL / S_REAL =
        (|(l1 : ℝ)| / 2 + |(l2 : ℝ)| / 4 + |(l3 : ℝ)| / 8) / (S_REAL * S_REAL) := by ring
    linarith
  have hnn_wc : 0 ≤ (|(l1 : ℝ)| / 2 + |(l2 : ℝ)| / 4 + |(l3 : ℝ)| / 8) / (S_REAL * S_REAL) := by positivity
  have hS1 : 0 < 1 / S_REAL := by positivity
  linarith [show ((|(l1 : ℝ)| / S_REAL + 3) / (2 * S_REAL)) * (1 / 2) +
      ((|(l2 : ℝ)| / S_REAL + 3) / (2 * S_REAL)) * (1 / 4) +
      ((|(l3 : ℝ)| / S_REAL + 3) / (2 * S_REAL)) * (1 / 8) =
      ((|(l1 : ℝ)| / 2 + |(l2 : ℝ)| / 4 + |(l3 : ℝ)| / 8) / (S_REAL * S_REAL)) / 2 + (21 / 16) * (1 / S_REAL) by ring,
    show 8 / S_REAL = 8 * (1 / S_REAL) by ring]

end ZhangZagierC82a
