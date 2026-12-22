module

public import ZhangZagierLB.CertAssemblyA

@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory


noncomputable def pwUAll (t : ℝ) : ℝ :=
  if t < π / 3 then pwHermiteU false t else pwHermiteU true t

private theorem pwUAll_approx (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) π) :
    |unitCirclePot certA 4095 (1 - circleMap 0 1 t) - pwUAll t| ≤ 90 / 100000000000 := by
  have hS := S_REAL_pos
  have hpi := Real.pi_pos
  have hpi_hi : π ≤ (piHi52 : ℝ) / S_REAL := pi_mem_52.2.le
  set h : ℝ := π / 24576
  have hh_ub : h ≤ 1 / 7800 := by
    dsimp only [h]; unfold piHi52 at hpi_hi; rw [S_REAL_eq] at hpi_hi; linarith
  have h4 : h ^ 4 ≤ ((piHi52 : ℝ) / S_REAL / 24576) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hpi_hi (by norm_num)) 4
  unfold pwUAll
  split_ifs with ht3
  · set j : Nat := Nat.floor (t * 24576 / π)
    have hlt8192 : t * 24576 / π < 8192 := by rw [div_lt_iff₀ hpi]; linarith
    have hj_lt : j < 8192 := (Nat.floor_lt (by have := ht.1; positivity)).mpr hlt8192
    have hmin : min 24575 (Nat.floor (t * 24576 / π)) = j := by dsimp only [j]; omega
    set x0 : ℝ := (j : ℝ) * π / 24576
    set x1 : ℝ := ((j + 1 : Nat) : ℝ) * π / 24576
    have hdx : x1 - x0 = h := by dsimp only [x0, x1, h]; push_cast; ring
    have h01 : x0 < x1 := by rw [← sub_pos, hdx]; dsimp only [h]; positivity
    have hx0_le : x0 ≤ t := by
      have := Nat.floor_le (show 0 ≤ t * 24576 / π by have := ht.1; positivity)
      dsimp only [x0, j]; rw [le_div_iff₀ hpi] at this; linarith
    have ht_le_x1 : t ≤ x1 := by
      have := (Nat.lt_floor_add_one (t * 24576 / π)).le
      dsimp only [x1, j]; push_cast; rw [div_le_iff₀ hpi] at this; linarith
    have hx0_nn : 0 ≤ x0 := by dsimp only [x0]; positivity
    have hx1_le : x1 ≤ π / 3 := by
      dsimp only [x1]; have : ((j + 1 : Nat) : ℝ) ≤ 8192 := by exact_mod_cast (show j + 1 ≤ 8192 by omega)
      nlinarith
    have hpw : pwHermiteU false t =
        hermiteCubic x0 x1 (((evalNode false j).uv : ℝ) / S_REAL) (((evalNode false (j + 1)).uv : ℝ) / S_REAL)
          (((evalNode false j).ud : ℝ) / S_REAL) (((evalNode false (j + 1)).ud : ℝ) / S_REAL) t := by
      unfold pwHermiteU; dsimp only; rw [hmin]
    rw [hpw, unitCirclePot_one_sub_in certA 4095 ht.1 ht3.le]
    have he0 := evalNode_in_sound j (by omega); dsimp only at he0
    have he1 := evalNode_in_sound (j + 1) (by omega); dsimp only at he1
    have hpert := hermiteCubic_perturb h01 hx0_le ht_le_x1 he0.2.2.1 he1.2.2.1 he0.2.2.2 he1.2.2.2
    rw [hdx] at hpert
    have hherm := p2In_hermite_err certA 4095 hx0_nn h01 hx1_le hx0_le ht_le_x1
    rw [hdx, m4_cert_bounds.1] at hherm
    have hHneg : hermiteCubic x0 x1 (-p2In certA 4095 x0) (-p2In certA 4095 x1) (-p2InD1 certA 4095 x0) (-p2InD1 certA 4095 x1) t =
        -hermiteCubic x0 x1 (p2In certA 4095 x0) (p2In certA 4095 x1) (p2InD1 certA 4095 x0) (p2InD1 certA 4095 x1) t := by
      unfold hermiteCubic; ring
    have htri : -p2In certA 4095 t -
        hermiteCubic x0 x1 (((evalNode false j).uv : ℝ) / S_REAL) (((evalNode false (j + 1)).uv : ℝ) / S_REAL)
          (((evalNode false j).ud : ℝ) / S_REAL) (((evalNode false (j + 1)).ud : ℝ) / S_REAL) t =
        -(p2In certA 4095 t - hermiteCubic x0 x1 (p2In certA 4095 x0) (p2In certA 4095 x1) (p2InD1 certA 4095 x0) (p2InD1 certA 4095 x1) t) -
        (hermiteCubic x0 x1 (((evalNode false j).uv : ℝ) / S_REAL) (((evalNode false (j + 1)).uv : ℝ) / S_REAL)
          (((evalNode false j).ud : ℝ) / S_REAL) (((evalNode false (j + 1)).ud : ℝ) / S_REAL) t -
         hermiteCubic x0 x1 (-p2In certA 4095 x0) (-p2In certA 4095 x1) (-p2InD1 certA 4095 x0) (-p2InD1 certA 4095 x1) t) := by
      rw [hHneg]; ring
    rw [htri]
    have hm4_nn : 0 ≤ (m4P1Int : ℝ) / (certDenom : ℝ) / 384 := by unfold m4P1Int certDenom; positivity
    have h4m : ((m4P1Int : ℝ) / (certDenom : ℝ)) * h ^ 4 / 384 ≤
        ((m4P1Int : ℝ) / (certDenom : ℝ)) * ((piHi52 : ℝ) / S_REAL / 24576) ^ 4 / 384 := by
      have := mul_le_mul_of_nonneg_left h4 hm4_nn; linarith
    have hhd : h / 4 * (5350000 / S_REAL) ≤ (1 / 7800 / 4) * (5350000 / S_REAL) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh_ub (by norm_num)) (by positivity)
    have hnum : ((m4P1Int : ℝ) / (certDenom : ℝ)) * ((piHi52 : ℝ) / S_REAL / 24576) ^ 4 / 384 +
        (263000 / S_REAL + (1 / 7800 / 4) * (5350000 / S_REAL)) ≤ 90 / 100000000000 := by
      unfold m4P1Int certDenom piHi52; rw [S_REAL_eq]; norm_num
    have hab := abs_sub
      (-(p2In certA 4095 t - hermiteCubic x0 x1 (p2In certA 4095 x0) (p2In certA 4095 x1) (p2InD1 certA 4095 x0) (p2InD1 certA 4095 x1) t))
      (hermiteCubic x0 x1 (((evalNode false j).uv : ℝ) / S_REAL) (((evalNode false (j + 1)).uv : ℝ) / S_REAL)
        (((evalNode false j).ud : ℝ) / S_REAL) (((evalNode false (j + 1)).ud : ℝ) / S_REAL) t -
       hermiteCubic x0 x1 (-p2In certA 4095 x0) (-p2In certA 4095 x1) (-p2InD1 certA 4095 x0) (-p2InD1 certA 4095 x1) t)
    rw [abs_neg] at hab
    linarith
  · push Not at ht3
    set j : Nat := min 24575 (Nat.floor (t * 24576 / π))
    have hge8192 : (8192 : ℝ) ≤ t * 24576 / π := by rw [le_div_iff₀ hpi]; linarith
    have hj_ge : 8192 ≤ j := by
      have hfl : 8192 ≤ Nat.floor (t * 24576 / π) := Nat.le_floor hge8192
      dsimp only [j]; omega
    have hj_lt : j < 24576 := by dsimp only [j]; omega
    set x0 : ℝ := (j : ℝ) * π / 24576
    set x1 : ℝ := ((j + 1 : Nat) : ℝ) * π / 24576
    have hdx : x1 - x0 = h := by dsimp only [x0, x1, h]; push_cast; ring
    have h01 : x0 < x1 := by rw [← sub_pos, hdx]; dsimp only [h]; positivity
    have hx0_le : x0 ≤ t := by
      have hle_fl : (j : ℝ) ≤ (Nat.floor (t * 24576 / π) : ℝ) := by exact_mod_cast min_le_right 24575 _
      have hfl := Nat.floor_le (show 0 ≤ t * 24576 / π by have := ht.1; positivity)
      have : (j : ℝ) ≤ t * 24576 / π := le_trans hle_fl hfl
      dsimp only [x0]; rw [le_div_iff₀ hpi] at this; linarith
    have ht_le_x1 : t ≤ x1 := by
      by_cases hfl24575 : Nat.floor (t * 24576 / π) ≤ 24575
      · have hj_eq : j = Nat.floor (t * 24576 / π) := by dsimp only [j]; omega
        have := (Nat.lt_floor_add_one (t * 24576 / π)).le
        dsimp only [x1]; rw [hj_eq]; push_cast; rw [div_le_iff₀ hpi] at this; linarith
      · have hj_eq : j = 24575 := by dsimp only [j]; omega
        dsimp only [x1]; rw [hj_eq]; push_cast; linarith [ht.2]
    have hx0_ge : π / 3 ≤ x0 := by
      dsimp only [x0]; have : (8192 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge
      nlinarith
    have hx1_le : x1 ≤ π := by
      dsimp only [x1]; have : ((j + 1 : Nat) : ℝ) ≤ 24576 := by exact_mod_cast (show j + 1 ≤ 24576 by omega)
      nlinarith
    have hpw : pwHermiteU true t =
        hermiteCubic x0 x1 (((evalNode true j).uv : ℝ) / S_REAL) (((evalNode true (j + 1)).uv : ℝ) / S_REAL)
          (((evalNode true j).ud : ℝ) / S_REAL) (((evalNode true (j + 1)).ud : ℝ) / S_REAL) t := rfl
    rw [hpw, unitCirclePot_one_sub_out certA 4095 ht3 ht.2]
    have he0 := evalNode_out_sound j hj_ge (by omega); dsimp only at he0
    have he1 := evalNode_out_sound (j + 1) (by omega) (by omega); dsimp only at he1
    have hpert := hermiteCubic_perturb h01 hx0_le ht_le_x1 he0.2.2.1 he1.2.2.1 he0.2.2.2 he1.2.2.2
    rw [hdx] at hpert
    have hloge := logTwoSinHalf_hermite_err hx0_ge h01 hx1_le hx0_le ht_le_x1
    have hp2e := p2Out_hermite_err certA 4095 hx0_ge h01 hx1_le hx0_le ht_le_x1
    rw [hdx] at hloge; rw [hdx, m4_cert_bounds.2] at hp2e
    have ha0_nn : 0 ≤ certA 0 := by unfold certA certANum certA0Num certDenom; norm_num
    have hHlin : hermiteCubic x0 x1
          (certA 0 * Real.log (2 * Real.sin (x0 / 2)) - p2Out certA 4095 x0)
          (certA 0 * Real.log (2 * Real.sin (x1 / 2)) - p2Out certA 4095 x1)
          (certA 0 * (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) - p2OutD1 certA 4095 x0)
          (certA 0 * (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) - p2OutD1 certA 4095 x1) t =
        certA 0 * hermiteCubic x0 x1 (Real.log (2 * Real.sin (x0 / 2))) (Real.log (2 * Real.sin (x1 / 2)))
          (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) t -
        hermiteCubic x0 x1 (p2Out certA 4095 x0) (p2Out certA 4095 x1) (p2OutD1 certA 4095 x0) (p2OutD1 certA 4095 x1) t := by
      unfold hermiteCubic; ring
    have hherm_tot : |certA 0 * Real.log (2 * Real.sin (t / 2)) - p2Out certA 4095 t -
        hermiteCubic x0 x1
          (certA 0 * Real.log (2 * Real.sin (x0 / 2)) - p2Out certA 4095 x0)
          (certA 0 * Real.log (2 * Real.sin (x1 / 2)) - p2Out certA 4095 x1)
          (certA 0 * (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) - p2OutD1 certA 4095 x0)
          (certA 0 * (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) - p2OutD1 certA 4095 x1) t| ≤
        (certA 0 * 5 + (m4P2OutInt : ℝ) / (certDenom : ℝ)) * h ^ 4 / 384 := by
      rw [hHlin]
      rw [show certA 0 * Real.log (2 * Real.sin (t / 2)) - p2Out certA 4095 t -
          (certA 0 * hermiteCubic x0 x1 (Real.log (2 * Real.sin (x0 / 2))) (Real.log (2 * Real.sin (x1 / 2)))
            (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) t -
           hermiteCubic x0 x1 (p2Out certA 4095 x0) (p2Out certA 4095 x1) (p2OutD1 certA 4095 x0) (p2OutD1 certA 4095 x1) t) =
          certA 0 * (Real.log (2 * Real.sin (t / 2)) - hermiteCubic x0 x1 (Real.log (2 * Real.sin (x0 / 2))) (Real.log (2 * Real.sin (x1 / 2)))
            (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) t) -
          (p2Out certA 4095 t - hermiteCubic x0 x1 (p2Out certA 4095 x0) (p2Out certA 4095 x1) (p2OutD1 certA 4095 x0) (p2OutD1 certA 4095 x1) t) by ring]
      have hlogm : |certA 0 * (Real.log (2 * Real.sin (t / 2)) - hermiteCubic x0 x1 (Real.log (2 * Real.sin (x0 / 2))) (Real.log (2 * Real.sin (x1 / 2)))
          (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) t)| ≤
          certA 0 * 5 * h ^ 4 / 384 := by
        rw [abs_mul, abs_of_nonneg ha0_nn]
        have := mul_le_mul_of_nonneg_left hloge ha0_nn; linarith
      exact le_trans (abs_sub _ _) (by linarith)
    have htri : certA 0 * Real.log (2 * Real.sin (t / 2)) - p2Out certA 4095 t -
        hermiteCubic x0 x1 (((evalNode true j).uv : ℝ) / S_REAL) (((evalNode true (j + 1)).uv : ℝ) / S_REAL)
          (((evalNode true j).ud : ℝ) / S_REAL) (((evalNode true (j + 1)).ud : ℝ) / S_REAL) t =
        (certA 0 * Real.log (2 * Real.sin (t / 2)) - p2Out certA 4095 t -
          hermiteCubic x0 x1
            (certA 0 * Real.log (2 * Real.sin (x0 / 2)) - p2Out certA 4095 x0)
            (certA 0 * Real.log (2 * Real.sin (x1 / 2)) - p2Out certA 4095 x1)
            (certA 0 * (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) - p2OutD1 certA 4095 x0)
            (certA 0 * (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) - p2OutD1 certA 4095 x1) t) -
        (hermiteCubic x0 x1 (((evalNode true j).uv : ℝ) / S_REAL) (((evalNode true (j + 1)).uv : ℝ) / S_REAL)
          (((evalNode true j).ud : ℝ) / S_REAL) (((evalNode true (j + 1)).ud : ℝ) / S_REAL) t -
         hermiteCubic x0 x1
           (certA 0 * Real.log (2 * Real.sin (x0 / 2)) - p2Out certA 4095 x0)
           (certA 0 * Real.log (2 * Real.sin (x1 / 2)) - p2Out certA 4095 x1)
           (certA 0 * (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) - p2OutD1 certA 4095 x0)
           (certA 0 * (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) - p2OutD1 certA 4095 x1) t) := by ring
    rw [htri]
    have hm4_nn : 0 ≤ (certA 0 * 5 + (m4P2OutInt : ℝ) / (certDenom : ℝ)) / 384 := by unfold m4P2OutInt certDenom; positivity
    have h4m : (certA 0 * 5 + (m4P2OutInt : ℝ) / (certDenom : ℝ)) * h ^ 4 / 384 ≤
        (certA 0 * 5 + (m4P2OutInt : ℝ) / (certDenom : ℝ)) * ((piHi52 : ℝ) / S_REAL / 24576) ^ 4 / 384 := by
      have := mul_le_mul_of_nonneg_left h4 hm4_nn; linarith
    have hhd : h / 4 * (8714000 / S_REAL) ≤ (1 / 7800 / 4) * (8714000 / S_REAL) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh_ub (by norm_num)) (by positivity)
    have hnum : (certA 0 * 5 + (m4P2OutInt : ℝ) / (certDenom : ℝ)) * ((piHi52 : ℝ) / S_REAL / 24576) ^ 4 / 384 +
        (509000 / S_REAL + (1 / 7800 / 4) * (8714000 / S_REAL)) ≤ 90 / 100000000000 := by
      have ha0 : certA 0 = (certA0Num : ℝ) / (certDenom : ℝ) := by unfold certA certANum; simp
      rw [ha0]; unfold certA0Num m4P2OutInt certDenom piHi52; rw [S_REAL_eq]; norm_num
    exact le_trans (abs_sub _ _) (by linarith)

theorem selfEnergy_ge_E_LO : (E_LO_52 : ℝ) / S_REAL ≤ selfEnergy certA 4095 := by
  have hS := S_REAL_pos
  have hpi := Real.pi_pos
  have hpi_hi : π ≤ (piHi52 : ℝ) / S_REAL := pi_mem_52.2.le
  have hIn := allIn_ok
  have hOut := allOut_ok
  unfold RangeOk at hIn hOut
  dsimp only at hIn hOut
  have h0_eq : ((0 : Nat) : ℝ) * π / 24576 = 0 := by norm_num
  have hp3_eq : ((8192 : Nat) : ℝ) * π / 24576 = π / 3 := by push_cast; ring
  have hpi_eq : ((24576 : Nat) : ℝ) * π / 24576 = π := by push_cast; ring
  rw [h0_eq, hp3_eq] at hIn
  rw [hp3_eq, hpi_eq] at hOut
  have hIn_congr : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) (π / 3) →
      cosineDensity certA 4095 t * pwHermiteU false t = cosineDensity certA 4095 t * pwUAll t := by
    have hae : ∀ᵐ t ∂volume, t ≠ π / 3 := ae_iff.mpr (by simp)
    filter_upwards [hae] with t hne ht
    rw [Set.uIoc_of_le (by linarith : (0 : ℝ) ≤ π / 3)] at ht
    have hlt : t < π / 3 := lt_of_le_of_ne ht.2 hne
    simp [pwUAll, hlt]
  have hOut_congr : ∀ᵐ t ∂volume, t ∈ Set.uIoc (π / 3) π →
      cosineDensity certA 4095 t * pwHermiteU true t = cosineDensity certA 4095 t * pwUAll t := by
    filter_upwards with t ht
    rw [Set.uIoc_of_le (by linarith : π / 3 ≤ π)] at ht
    have hnot : ¬(t < π / 3) := not_lt.mpr ht.1.le
    simp [pwUAll, hnot]
  have hint_in_eq := intervalIntegral.integral_congr_ae hIn_congr
  have hint_out_eq := intervalIntegral.integral_congr_ae hOut_congr
  have hi_in : IntervalIntegrable (fun t => cosineDensity certA 4095 t * pwUAll t) volume 0 (π / 3) :=
    hIn.2.2.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hIn_congr)
  have hi_out : IntervalIntegrable (fun t => cosineDensity certA 4095 t * pwUAll t) volume (π / 3) π :=
    hOut.2.2.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hOut_congr)
  have hi_all : IntervalIntegrable (fun t => cosineDensity certA 4095 t * pwUAll t) volume 0 π :=
    hi_in.trans hi_out
  have hint_sum := intervalIntegral.integral_add_adjacent_intervals hi_in hi_out
  have hf1_0 : f1Osc certA 4095 0 = 0 := by simp [f1Osc]
  have hf1_pi : f1Osc certA 4095 π = 0 := by
    unfold f1Osc; rw [Finset.sum_eq_zero (fun k _ => by rw [Real.sin_nat_mul_pi, mul_zero]), mul_zero]
  have hud_0 : (evalNode false 0).ud = 0 := beq_iff_eq.mp (of_decide_eq_true evalNode_in_0_ud_ok)
  have hud_pi : (evalNode true 24576).ud = 0 := beq_iff_eq.mp (of_decide_eq_true evalNode_out_24576_ud_ok)
  have huv_diff : |((evalNode false 8192).uv : ℝ) / S_REAL - ((evalNode true 8192).uv : ℝ) / S_REAL| ≤ 1000 / S_REAL := by
    have hle := of_decide_eq_true evalNode_8192_uv_diff_ok
    have hR : (((evalNode false 8192).uv - (evalNode true 8192).uv).natAbs : ℝ) ≤ 1000 := by exact_mod_cast hle
    rw [← sub_div, abs_div, abs_of_pos hS, ← Int.cast_sub, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact div_le_div_of_nonneg_right hR hS.le
  have hud_diff : ((evalNode false 8192).ud : ℝ) / S_REAL - ((evalNode true 8192).ud : ℝ) / S_REAL =
      (-26738929992 : ℝ) / S_REAL := by
    have heq := beq_iff_eq.mp (of_decide_eq_true evalNode_8192_ud_diff_ok)
    have hR : (((evalNode false 8192).ud - (evalNode true 8192).ud : Int) : ℝ) = (-26738929992 : ℝ) := by
      exact_mod_cast heq
    rw [← sub_div, ← Int.cast_sub, hR]
  have hf1_p3_bd : |f1Osc certA 4095 (π / 3)| ≤ 1 / 10 := by
    have hf1 := f1AtP3Raw_sound
    have hsqrt3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have htri := abs_add_le (f1Osc certA 4095 (π / 3) - (f1AtP3Raw : ℝ) / S_REAL * Real.sqrt 3)
      ((f1AtP3Raw : ℝ) / S_REAL * Real.sqrt 3)
    rw [sub_add_cancel, abs_sub_comm] at htri
    have h1 : |(f1AtP3Raw : ℝ) / S_REAL * Real.sqrt 3| ≤ (f1AtP3Raw : ℝ) / S_REAL * 2 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3), abs_of_nonneg (by unfold f1AtP3Raw; rw [S_REAL_eq]; norm_num)]
      exact mul_le_mul_of_nonneg_left hsqrt3 (by unfold f1AtP3Raw; rw [S_REAL_eq]; norm_num)
    have h2 : 4095 * Real.sqrt 3 / S_REAL ≤ 4095 * 2 / S_REAL :=
      div_le_div_of_nonneg_right (by linarith) hS.le
    have hnum : 4095 * 2 / S_REAL + (f1AtP3Raw : ℝ) / S_REAL * 2 ≤ 1 / 10 := by
      unfold f1AtP3Raw; rw [S_REAL_eq]; norm_num
    linarith
  have hf1_term : |f1Osc certA 4095 (π / 3) * (((evalNode false 8192).uv : ℝ) / S_REAL - ((evalNode true 8192).uv : ℝ) / S_REAL)| ≤ 100 / S_REAL := by
    rw [abs_mul]
    have h := mul_le_mul hf1_p3_bd huv_diff (abs_nonneg _) (by norm_num)
    linarith [show (1 / 10 : ℝ) * (1000 / S_REAL) = 100 / S_REAL by ring]
  have hf2_term : ((-(f2AtP3Sum : ℝ)) + 4095) / S_REAL * ((-26738929992 : ℝ) / S_REAL) ≤
      -(f2Osc certA 4095 (π / 3) * (((evalNode false 8192).ud : ℝ) / S_REAL - ((evalNode true 8192).ud : ℝ) / S_REAL)) := by
    have hf2 := (abs_le.mp f2AtP3Sum_sound).2
    rw [hud_diff]
    have hle : -f2Osc certA 4095 (π / 3) ≤ ((-(f2AtP3Sum : ℝ)) + 4095) / S_REAL := by rw [add_div, neg_div]; linarith
    have hmul := mul_le_mul_of_nonpos_right hle (show ((-26738929992 : ℝ) / S_REAL) ≤ 0 by rw [S_REAL_eq]; norm_num)
    linarith [show -(f2Osc certA 4095 (π / 3) * ((-26738929992 : ℝ) / S_REAL)) =
      (-f2Osc certA 4095 (π / 3)) * ((-26738929992 : ℝ) / S_REAL) by ring]
  have hint_pw_lb : (19279139685569 : ℝ) / S_REAL - 100 / S_REAL +
      ((-(f2AtP3Sum : ℝ)) + 4095) / S_REAL * ((-26738929992 : ℝ) / S_REAL) ≤
      ∫ t in (0 : ℝ)..π, cosineDensity certA 4095 t * pwUAll t := by
    have h1 := hIn.2.1; have h2 := hOut.2.1
    rw [hint_in_eq, hf1_0, hud_0] at h1
    rw [hint_out_eq, hf1_pi, hud_pi] at h2
    simp only [zero_mul, Int.cast_zero, zero_div, mul_zero, sub_zero, zero_sub] at h1 h2
    have hcomb : (((-2632381464243 : Int) : ℝ) / S_REAL) + (((21911521149812 : Int) : ℝ) / S_REAL) =
        (19279139685569 : ℝ) / S_REAL := by push_cast; ring
    have hf1_lb := (abs_le.mp hf1_term).1
    rw [mul_sub] at hf1_lb
    have hf2_t := hf2_term
    rw [mul_sub] at hf2_t
    linarith
  have hi_u : IntervalIntegrable (fun t => cosineDensity certA 4095 t * unitCirclePot certA 4095 (1 - circleMap 0 1 t)) volume 0 π := by
    refine Continuous.intervalIntegrable ?_ 0 π
    exact (continuous_cosineDensity certA 4095).mul ((continuous_unitCirclePot certA 4095).comp (continuous_const.sub (continuous_circleMap 0 1)))
  have hi_err : IntervalIntegrable (fun t => cosineDensity certA 4095 t * (unitCirclePot certA 4095 (1 - circleMap 0 1 t) - pwUAll t)) volume 0 π := by
    have hfun : (fun t => cosineDensity certA 4095 t * (unitCirclePot certA 4095 (1 - circleMap 0 1 t) - pwUAll t)) =
        (fun t => cosineDensity certA 4095 t * unitCirclePot certA 4095 (1 - circleMap 0 1 t) - cosineDensity certA 4095 t * pwUAll t) := by
      ext t; ring
    rw [hfun]; exact hi_u.sub hi_all
  have hcs := abs_integral_cosineDensity_mul_err_le certA 4095 (by norm_num : (0 : ℝ) ≤ 90 / 100000000000) hi_err pwUAll_approx
  have hcs_ub : |∫ t in (0 : ℝ)..π, cosineDensity certA 4095 t * (unitCirclePot certA 4095 (1 - circleMap 0 1 t) - pwUAll t)| ≤
      ((piHi52 : ℝ) / S_REAL) * (16027 / 100000) * (90 / 100000000000) := by
    refine le_trans hcs ?_
    have h1 := mul_le_mul hpi_hi normDSq_sqrt_bound (Real.sqrt_nonneg _) (by unfold piHi52; rw [S_REAL_eq]; norm_num)
    exact mul_le_mul_of_nonneg_right h1 (by norm_num)
  have hint_sub : (∫ t in (0 : ℝ)..π, cosineDensity certA 4095 t * unitCirclePot certA 4095 (1 - circleMap 0 1 t)) -
      (∫ t in (0 : ℝ)..π, cosineDensity certA 4095 t * pwUAll t) =
      ∫ t in (0 : ℝ)..π, cosineDensity certA 4095 t * (unitCirclePot certA 4095 (1 - circleMap 0 1 t) - pwUAll t) := by
    rw [← intervalIntegral.integral_sub hi_u hi_all]
    exact intervalIntegral.integral_congr (fun t _ => by ring)
  set intULb : ℝ := (19279139685569 : ℝ) / S_REAL - 100 / S_REAL +
      ((-(f2AtP3Sum : ℝ)) + 4095) / S_REAL * ((-26738929992 : ℝ) / S_REAL) -
      ((piHi52 : ℝ) / S_REAL) * (16027 / 100000) * (90 / 100000000000)
  have hint_u_ge : intULb ≤ ∫ t in (0 : ℝ)..π, cosineDensity certA 4095 t * unitCirclePot certA 4095 (1 - circleMap 0 1 t) := by
    have hneg := (abs_le.mp hcs_ub).1
    dsimp only [intULb]; linarith
  have hint_u_pos : 0 < intULb := by
    dsimp only [intULb]; unfold f2AtP3Sum piHi52; rw [S_REAL_eq]; norm_num
  have hpi_inv_ge : intULb / ((piHi52 : ℝ) / S_REAL) ≤
      π⁻¹ * ∫ t in (0 : ℝ)..π, cosineDensity certA 4095 t * unitCirclePot certA 4095 (1 - circleMap 0 1 t) := by
    have h1 : intULb / ((piHi52 : ℝ) / S_REAL) ≤ intULb / π :=
      div_le_div_of_nonneg_left hint_u_pos.le hpi hpi_hi
    have h2 : intULb / π ≤ π⁻¹ * ∫ t in (0 : ℝ)..π, cosineDensity certA 4095 t * unitCirclePot certA 4095 (1 - circleMap 0 1 t) := by
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hint_u_ge hpi.le
    exact le_trans h1 h2
  unfold selfEnergy
  have ha0_eq : certA 0 = (certA0Num : ℝ) / (certDenom : ℝ) := by unfold certA certANum; simp
  have ha0_pos : 0 < 2 * certA 0 := by rw [ha0_eq]; unfold certA0Num certDenom; norm_num
  rw [le_div_iff₀ ha0_pos]
  have hsum_bd := sumA2OverK_bound
  have hnum : (E_LO_52 : ℝ) / S_REAL * (2 * ((certA0Num : ℝ) / (certDenom : ℝ))) ≤
      -((6135456327651 : ℝ) / S_REAL) + intULb / ((piHi52 : ℝ) / S_REAL) := by
    dsimp only [intULb]; unfold E_LO_52 certA0Num certDenom f2AtP3Sum piHi52; rw [S_REAL_eq]; norm_num
  rw [ha0_eq]; linarith

theorem circle_auxPotential_ge_target :
    ∀ t ∈ Set.Icc (0 : ℝ) π, circleMap 0 1 t ∉ symZeroSet certPolys →
      c82aTarget ≤ auxPotential certA 4095 certPolys (circleMap 0 1 t) := by
  intro t ht hnotz
  have htarget : c82aTarget ≤ (target52 : ℝ) / S_REAL := by
    unfold c82aTarget target52; rw [S_REAL_eq]; norm_num
  have hE := selfEnergy_ge_E_LO
  have h0_eq : ((0 : Nat) : ℝ) * π / 24576 = 0 := by norm_num
  have hp3_eq : ((8192 : Nat) : ℝ) * π / 24576 = π / 3 := by push_cast; ring
  have hpi_eq : ((24576 : Nat) : ℝ) * π / 24576 = π := by push_cast; ring
  rcases le_total t (π / 3) with hle | hge
  · have hF := auxPotential_eq_panelG_sub (isOut := false) (t := t)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨ht.1, hle⟩)
    have hIn := allIn_ok.1 t (by rw [h0_eq, hp3_eq]; exact ⟨ht.1, hle⟩) hnotz
    linarith
  · have hF := auxPotential_eq_panelG_sub (isOut := true) (t := t)
      (by simp only [↓reduceIte]; exact ⟨hge, ht.2⟩)
    have hOut := allOut_ok.1 t (by rw [hp3_eq, hpi_eq]; exact ⟨hge, ht.2⟩) hnotz
    linarith

end ZhangZagierC82a
