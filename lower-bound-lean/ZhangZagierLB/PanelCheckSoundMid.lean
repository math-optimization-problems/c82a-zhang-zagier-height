module

public import ZhangZagierLB.PanelCheckSoundMidA

@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory


private theorem checkOnePanelAux_eq_true (checkP : Nat → Int → Int → Int → Int → CubicState → Bool)
    (isOut : Bool) (j : Nat) (n0 n1 : NodeVals) (res : Int)
    (hok : checkOnePanelAux checkP isOut j n0 n1 = (true, res)) :
    let g0 := intDivFloor (n0.gv + n1.gv) 2 + intDivFloor (fpMulLo hMid52 (n0.gd - n1.gd)) 8
    let g1 := intDivFloor (3 * (n1.gv - n0.gv)) 2 - intDivFloor (fpMulLo hMid52 (n0.gd + n1.gd)) 4
    let g2 := intDivFloor (fpMulLo hMid52 (n1.gd - n0.gd)) 2
    let g3 := 2 * (n0.gv - n1.gv) + fpMulLo hMid52 (n0.gd + n1.gd)
    let rem0 := if isOut then REM_OUT_52 else REM_IN_52
    let zm := expHalfStep (2 * j + 1)
    checkP 3 zm.1 zm.2 hLo52 hHi52 ⟨g0, g1, g2, g3, rem0⟩ = true ∧
    ibpPanelLo j n0.uv n1.uv n0.ud n1.ud = res := by
  intro g0 g1 g2 g3 rem0 zm
  unfold checkOnePanelAux at hok
  simp only [evalStrictInt_eq, matchPair_eq] at hok
  cases hc : checkP 3 zm.1 zm.2 hLo52 hHi52 ⟨g0, g1, g2, g3, rem0⟩
  · rw [hc] at hok; simp at hok
  · rw [hc] at hok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at hok
    exact ⟨rfl, hok⟩

private theorem panel_rem_budget (isOut : Bool) {j : Nat} {t : ℝ} {n0 n1 : NodeVals}
    (hj : if isOut then 8192 ≤ j ∧ j < 24576 else j < 8192)
    (ht : t ∈ Set.Icc ((j : ℝ) * π / 24576) (((j + 1 : Nat) : ℝ) * π / 24576))
    (hh_ub : π / 24576 ≤ 1 / 7800)
    (hpert : |hermiteCubic ((j : ℝ) * π / 24576) (((j + 1 : Nat) : ℝ) * π / 24576)
        ((n0.gv : ℝ) / S_REAL) ((n1.gv : ℝ) / S_REAL) ((n0.gd : ℝ) / S_REAL) ((n1.gd : ℝ) / S_REAL) t -
        hermiteCubic ((j : ℝ) * π / 24576) (((j + 1 : Nat) : ℝ) * π / 24576)
        (panelG isOut ((j : ℝ) * π / 24576)) (panelG isOut (((j + 1 : Nat) : ℝ) * π / 24576))
        (panelGD1 isOut ((j : ℝ) * π / 24576)) (panelGD1 isOut (((j + 1 : Nat) : ℝ) * π / 24576)) t| ≤
      (if isOut then 769000 else 523000) / S_REAL + (π / 24576 / 4) * ((if isOut then 8994000 else 5630000) / S_REAL)) :
    hermiteCubic ((j : ℝ) * π / 24576) (((j + 1 : Nat) : ℝ) * π / 24576)
      ((n0.gv : ℝ) / S_REAL) ((n1.gv : ℝ) / S_REAL) ((n0.gd : ℝ) / S_REAL) ((n1.gd : ℝ) / S_REAL) t -
      panelG isOut t + 20 / S_REAL ≤ ((if isOut then REM_OUT_52 else REM_IN_52 : Int) : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  set x0 : ℝ := (j : ℝ) * π / 24576
  set x1 : ℝ := ((j + 1 : Nat) : ℝ) * π / 24576
  set h : ℝ := π / 24576
  have hdx : x1 - x0 = h := by dsimp only [x0, x1, h]; push_cast; ring
  have h01 : x0 < x1 := by rw [← sub_pos, hdx]; dsimp only [h]; positivity
  have hpi_hi : π ≤ (piHi52 : ℝ) / S_REAL := pi_mem_52.2.le
  have h4 : h ^ 4 ≤ ((piHi52 : ℝ) / S_REAL / 24576) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hpi_hi (by norm_num)) 4
  cases isOut with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hj hpert ⊢
    have hx0_nn : 0 ≤ x0 := by dsimp only [x0]; positivity
    have hj1 : ((j + 1 : Nat) : ℝ) ≤ 8192 := by exact_mod_cast (show j + 1 ≤ 8192 by omega)
    have hx1_le : x1 ≤ π / 3 := by dsimp only [x1]; nlinarith [Real.pi_pos]
    have hp1e := p1Cos_hermite_err certA 4095 h01 ht.1 ht.2
    have hp2e := p2In_hermite_err certA 4095 hx0_nn h01 hx1_le ht.1 ht.2
    have hHlin : hermiteCubic x0 x1 (panelG false x0) (panelG false x1) (panelGD1 false x0) (panelGD1 false x1) t =
        hermiteCubic x0 x1 (p1Cos certA 4095 x0) (p1Cos certA 4095 x1) (p1CosD1 certA 4095 x0) (p1CosD1 certA 4095 x1) t +
        hermiteCubic x0 x1 (p2In certA 4095 x0) (p2In certA 4095 x1) (p2InD1 certA 4095 x0) (p2InD1 certA 4095 x1) t +
        (E_LO_52 : ℝ) / S_REAL := by
      unfold panelG panelGD1 hermiteCubic; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    have hherm_err : |panelG false t - hermiteCubic x0 x1 (panelG false x0) (panelG false x1) (panelGD1 false x0) (panelGD1 false x1) t| ≤
        2 * ((m4P1Int : ℝ) / (certDenom : ℝ)) * h ^ 4 / 384 := by
      rw [hHlin]; unfold panelG; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show p1Cos certA 4095 t + p2In certA 4095 t + (E_LO_52 : ℝ) / S_REAL -
          (hermiteCubic x0 x1 (p1Cos certA 4095 x0) (p1Cos certA 4095 x1) (p1CosD1 certA 4095 x0) (p1CosD1 certA 4095 x1) t +
           hermiteCubic x0 x1 (p2In certA 4095 x0) (p2In certA 4095 x1) (p2InD1 certA 4095 x0) (p2InD1 certA 4095 x1) t +
           (E_LO_52 : ℝ) / S_REAL) =
          (p1Cos certA 4095 t - hermiteCubic x0 x1 (p1Cos certA 4095 x0) (p1Cos certA 4095 x1) (p1CosD1 certA 4095 x0) (p1CosD1 certA 4095 x1) t) +
          (p2In certA 4095 t - hermiteCubic x0 x1 (p2In certA 4095 x0) (p2In certA 4095 x1) (p2InD1 certA 4095 x0) (p2InD1 certA 4095 x1) t) by ring]
      rw [hdx, m4_cert_bounds.1] at hp1e hp2e
      exact le_trans (abs_add_le _ _) (by linarith only [hp1e, hp2e])
    have hnum : 2 * ((m4P1Int : ℝ) / (certDenom : ℝ)) * ((piHi52 : ℝ) / S_REAL / 24576) ^ 4 / 384 +
        (523000 / S_REAL + (1 / 7800 / 4) * (5630000 / S_REAL)) + 20 / S_REAL ≤ (REM_IN_52 : ℝ) / S_REAL := by
      unfold m4P1Int certDenom piHi52 REM_IN_52; rw [S_REAL_eq]; norm_num
    have hm4_nn : 0 ≤ 2 * ((m4P1Int : ℝ) / (certDenom : ℝ)) / 384 := by unfold m4P1Int certDenom; positivity
    have h4mul : 2 * ((m4P1Int : ℝ) / (certDenom : ℝ)) * h ^ 4 / 384 ≤
        2 * ((m4P1Int : ℝ) / (certDenom : ℝ)) * ((piHi52 : ℝ) / S_REAL / 24576) ^ 4 / 384 := by
      have hm := mul_le_mul_of_nonneg_left h4 hm4_nn
      linarith only [hm]
    have h1' := (abs_le.mp hpert).2
    have h2' : h / 4 * (5630000 / S_REAL) ≤ (1 / 7800 / 4) * (5630000 / S_REAL) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh_ub (by norm_num)) (by positivity)
    linarith only [h1', h2', (abs_le.mp hherm_err).1, h4mul, hnum]
  | true =>
    simp only [↓reduceIte] at hj hpert ⊢
    have hj0 : (8192 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hj1 : ((j + 1 : Nat) : ℝ) ≤ 24576 := by exact_mod_cast (show j + 1 ≤ 24576 by omega)
    have hx0_ge : π / 3 ≤ x0 := by dsimp only [x0]; nlinarith [Real.pi_pos]
    have hx1_le : x1 ≤ π := by dsimp only [x1]; nlinarith [Real.pi_pos]
    have hp1e := p1Cos_hermite_err certA 4095 h01 ht.1 ht.2
    have hp2e := p2Out_hermite_err certA 4095 hx0_ge h01 hx1_le ht.1 ht.2
    have hloge := logTwoSinHalf_hermite_err hx0_ge h01 hx1_le ht.1 ht.2
    have hHlin : hermiteCubic x0 x1 (panelG true x0) (panelG true x1) (panelGD1 true x0) (panelGD1 true x1) t =
        (1 - certA 0) * hermiteCubic x0 x1 (Real.log (2 * Real.sin (x0 / 2))) (Real.log (2 * Real.sin (x1 / 2)))
          (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) t +
        hermiteCubic x0 x1 (p1Cos certA 4095 x0) (p1Cos certA 4095 x1) (p1CosD1 certA 4095 x0) (p1CosD1 certA 4095 x1) t +
        hermiteCubic x0 x1 (p2Out certA 4095 x0) (p2Out certA 4095 x1) (p2OutD1 certA 4095 x0) (p2OutD1 certA 4095 x1) t +
        (E_LO_52 : ℝ) / S_REAL := by
      unfold panelG panelGD1 hermiteCubic; simp only [↓reduceIte]; ring
    have ha0 : 0 ≤ 1 - certA 0 ∧ 1 - certA 0 ≤ 1 := by unfold certA certANum certA0Num certDenom; norm_num
    have hherm_err : |panelG true t - hermiteCubic x0 x1 (panelG true x0) (panelG true x1) (panelGD1 true x0) (panelGD1 true x1) t| ≤
        (5 + (m4P1Int : ℝ) / (certDenom : ℝ) + (m4P2OutInt : ℝ) / (certDenom : ℝ)) * h ^ 4 / 384 := by
      rw [hHlin]; unfold panelG; simp only [↓reduceIte]
      rw [show (1 - certA 0) * Real.log (2 * Real.sin (t / 2)) + p1Cos certA 4095 t + p2Out certA 4095 t + (E_LO_52 : ℝ) / S_REAL -
          ((1 - certA 0) * hermiteCubic x0 x1 (Real.log (2 * Real.sin (x0 / 2))) (Real.log (2 * Real.sin (x1 / 2)))
            (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) t +
           hermiteCubic x0 x1 (p1Cos certA 4095 x0) (p1Cos certA 4095 x1) (p1CosD1 certA 4095 x0) (p1CosD1 certA 4095 x1) t +
           hermiteCubic x0 x1 (p2Out certA 4095 x0) (p2Out certA 4095 x1) (p2OutD1 certA 4095 x0) (p2OutD1 certA 4095 x1) t +
           (E_LO_52 : ℝ) / S_REAL) =
          (1 - certA 0) * (Real.log (2 * Real.sin (t / 2)) - hermiteCubic x0 x1 (Real.log (2 * Real.sin (x0 / 2))) (Real.log (2 * Real.sin (x1 / 2)))
            (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) t) +
          (p1Cos certA 4095 t - hermiteCubic x0 x1 (p1Cos certA 4095 x0) (p1Cos certA 4095 x1) (p1CosD1 certA 4095 x0) (p1CosD1 certA 4095 x1) t) +
          (p2Out certA 4095 t - hermiteCubic x0 x1 (p2Out certA 4095 x0) (p2Out certA 4095 x1) (p2OutD1 certA 4095 x0) (p2OutD1 certA 4095 x1) t) by ring]
      rw [hdx, m4_cert_bounds.1] at hp1e; rw [hdx, m4_cert_bounds.2] at hp2e; rw [hdx] at hloge
      have hlog_mul : |(1 - certA 0) * (Real.log (2 * Real.sin (t / 2)) - hermiteCubic x0 x1 (Real.log (2 * Real.sin (x0 / 2))) (Real.log (2 * Real.sin (x1 / 2)))
          (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) t)| ≤ 5 * h ^ 4 / 384 := by
        rw [abs_mul, abs_of_nonneg ha0.1]
        exact le_trans (mul_le_mul ha0.2 hloge (abs_nonneg _) (by norm_num)) (by linarith only)
      have ha := abs_add_le
          ((1 - certA 0) * (Real.log (2 * Real.sin (t / 2)) - hermiteCubic x0 x1 (Real.log (2 * Real.sin (x0 / 2))) (Real.log (2 * Real.sin (x1 / 2)))
            (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) t) +
          (p1Cos certA 4095 t - hermiteCubic x0 x1 (p1Cos certA 4095 x0) (p1Cos certA 4095 x1) (p1CosD1 certA 4095 x0) (p1CosD1 certA 4095 x1) t))
          (p2Out certA 4095 t - hermiteCubic x0 x1 (p2Out certA 4095 x0) (p2Out certA 4095 x1) (p2OutD1 certA 4095 x0) (p2OutD1 certA 4095 x1) t)
      have hb := abs_add_le ((1 - certA 0) * (Real.log (2 * Real.sin (t / 2)) - hermiteCubic x0 x1 (Real.log (2 * Real.sin (x0 / 2))) (Real.log (2 * Real.sin (x1 / 2)))
          (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2))) (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) t))
          (p1Cos certA 4095 t - hermiteCubic x0 x1 (p1Cos certA 4095 x0) (p1Cos certA 4095 x1) (p1CosD1 certA 4095 x0) (p1CosD1 certA 4095 x1) t)
      linarith only [ha, hb, hlog_mul, hp1e, hp2e]
    have hnum : (5 + (m4P1Int : ℝ) / (certDenom : ℝ) + (m4P2OutInt : ℝ) / (certDenom : ℝ)) * ((piHi52 : ℝ) / S_REAL / 24576) ^ 4 / 384 +
        (769000 / S_REAL + (1 / 7800 / 4) * (8994000 / S_REAL)) + 20 / S_REAL ≤ (REM_OUT_52 : ℝ) / S_REAL := by
      unfold m4P1Int m4P2OutInt certDenom piHi52 REM_OUT_52; rw [S_REAL_eq]; norm_num
    have hm4_nn : 0 ≤ (5 + (m4P1Int : ℝ) / (certDenom : ℝ) + (m4P2OutInt : ℝ) / (certDenom : ℝ)) / 384 := by
      unfold m4P1Int m4P2OutInt certDenom; positivity
    have h4mul : (5 + (m4P1Int : ℝ) / (certDenom : ℝ) + (m4P2OutInt : ℝ) / (certDenom : ℝ)) * h ^ 4 / 384 ≤
        (5 + (m4P1Int : ℝ) / (certDenom : ℝ) + (m4P2OutInt : ℝ) / (certDenom : ℝ)) * ((piHi52 : ℝ) / S_REAL / 24576) ^ 4 / 384 := by
      have hm := mul_le_mul_of_nonneg_left h4 hm4_nn
      linarith only [hm]
    have h1' := (abs_le.mp hpert).2
    have h2' : h / 4 * (8994000 / S_REAL) ≤ (1 / 7800 / 4) * (8994000 / S_REAL) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh_ub (by norm_num)) (by positivity)
    linarith only [h1', h2', (abs_le.mp hherm_err).1, h4mul, hnum]

theorem checkOnePanel_sound {isOut : Bool} {j : Nat} {res : Int}
    (hj : if isOut then 8192 ≤ j ∧ j < 24576 else j < 8192)
    (hok : checkOnePanel isOut j (evalNode isOut j) (evalNode isOut (j + 1)) = (true, res)) :
    let x0 : ℝ := (j : ℝ) * π / 24576
    let x1 : ℝ := ((j + 1 : Nat) : ℝ) * π / 24576
    let n0 := evalNode isOut j; let n1 := evalNode isOut (j + 1)
    (∀ t ∈ Set.Icc x0 x1, circleMap 0 1 t ∉ symZeroSet certPolys →
      (target52 : ℝ) / S_REAL ≤ panelG isOut t -
        (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t)‖)).sum) ∧
    ((res : ℝ) / S_REAL ≤
      (∫ t in x0..x1, cosineDensity certA 4095 t * hermiteCubic x0 x1 ((n0.uv : ℝ) / S_REAL) ((n1.uv : ℝ) / S_REAL) ((n0.ud : ℝ) / S_REAL) ((n1.ud : ℝ) / S_REAL) t) -
      (f1Osc certA 4095 x1 * ((n1.uv : ℝ) / S_REAL) - f1Osc certA 4095 x0 * ((n0.uv : ℝ) / S_REAL)) +
      (f2Osc certA 4095 x1 * ((n1.ud : ℝ) / S_REAL) - f2Osc certA 4095 x0 * ((n0.ud : ℝ) / S_REAL))) := by
  intro x0 x1 n0 n1
  have hS := S_REAL_pos
  have hj24576 : j < 24576 := by cases isOut <;> simp at hj <;> omega
  have hdx : x1 - x0 = π / 24576 := by dsimp only [x0, x1]; push_cast; ring
  have h01 : x0 < x1 := by rw [← sub_pos, hdx]; positivity
  set tm : ℝ := (x0 + x1) / 2
  set h : ℝ := π / 24576
  have htm_eq : (((2 * j + 1 : Nat) : ℝ) * π / 49152 : ℝ) = tm := by dsimp only [tm, x0, x1]; push_cast; ring
  rcases checkOnePanelAux_eq_true checkPanel52 isOut j n0 n1 res hok with ⟨hfail, hibp⟩
  have hB0_1 : hLo52 = (hBoundsAt (3 - 3)).1 := rfl
  have hB0_2 : hHi52 = (hBoundsAt (3 - 3)).2 := rfl
  rw [hB0_1, hB0_2] at hfail
  constructor
  · intro t ht hnotz
    set u : ℝ := (t - tm) / h
    have ht1 : x0 ≤ t := ht.1
    have ht2 : t ≤ x1 := ht.2
    have hu1 : -(1 / 2 : ℝ) ≤ u := by
      dsimp only [u, tm]; rw [le_div_iff₀ (by dsimp only [h]; positivity), ← hdx]; linarith only [ht1]
    have hu2 : u ≤ 1 / 2 := by
      dsimp only [u, tm]; rw [div_le_iff₀ (by dsimp only [h]; positivity), ← hdx]; linarith only [ht2]
    have ht_eq : tm + u * (π / 24576) = t := by
      dsimp only [u, h]; field_simp [(by positivity : (0 : ℝ) < π / 24576).ne']; ring
    have hzm_err : ‖toC (expHalfStep (2 * j + 1)) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ (1572 + 131 * ((3 - 3 : Nat) : ℝ)) / S_REAL := by
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
      rw [← htm_eq]; exact expHalfStep_sound (2 * j + 1) (by omega)
    have hchk := checkPanel52_sound 3 le_rfl hzm_err hfail u hu1 hu2 (by rwa [Nat.sub_self, pow_zero, mul_one, ht_eq])
    simp only [Nat.sub_self, pow_zero, mul_one, ht_eq] at hchk
    have hh_bds : (hMid52 : ℝ) / S_REAL ≤ h ∧ h - (hMid52 : ℝ) / S_REAL ≤ 1 / S_REAL ∧ h ≤ 1 / 7800 := by
      have hpi := pi_mem_52
      have hlo := hpi.1.le; have hhi := hpi.2.le
      unfold piLo52 at hlo; unfold piHi52 at hhi; unfold hMid52
      dsimp only [h]; rw [S_REAL_eq] at hlo hhi ⊢; norm_num at hlo hhi ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    have h0 := panel_node_gd_bound isOut j (by cases isOut <;> simp at hj ⊢ <;> omega)
    have h1 := panel_node_gd_bound isOut (j + 1) (by cases isOut <;> simp at hj ⊢ <;> omega)
    have hd0_abs : |(n0.gd : ℝ) / S_REAL| ≤ 4 := by
      have htri := abs_add_le ((n0.gd : ℝ) / S_REAL - panelGD1 isOut x0) (panelGD1 isOut x0)
      rw [sub_add_cancel] at htri
      have hsmall : ((if isOut then 8994000 else 5630000 : ℝ) / S_REAL) ≤ 1 / 2 := by cases isOut <;> (rw [S_REAL_eq]; norm_num)
      linarith only [htri, h0.1, h0.2.1, hsmall]
    have hd1_abs : |(n1.gd : ℝ) / S_REAL| ≤ 4 := by
      have htri := abs_add_le ((n1.gd : ℝ) / S_REAL - panelGD1 isOut x1) (panelGD1 isOut x1)
      rw [sub_add_cancel] at htri
      have hsmall : ((if isOut then 8994000 else 5630000 : ℝ) / S_REAL) ≤ 1 / 2 := by cases isOut <;> (rw [S_REAL_eq]; norm_num)
      linarith only [htri, h1.1, h1.2.1, hsmall]
    have hround := panel_hermite_round_bound (u := u) (n0 := n0) (n1 := n1) hdx rfl hu1 hu2 hh_bds.1 hh_bds.2.1 hd0_abs hd1_abs
    have hpert := hermiteCubic_perturb h01 ht.1 ht.2 h0.2.2 h1.2.2 h0.2.1 h1.2.1
    rw [hdx] at hpert
    have hbudget : hermiteCubic x0 x1 ((n0.gv : ℝ) / S_REAL) ((n1.gv : ℝ) / S_REAL) ((n0.gd : ℝ) / S_REAL) ((n1.gd : ℝ) / S_REAL) t -
        panelG isOut t + 20 / S_REAL ≤ ((if isOut then REM_OUT_52 else REM_IN_52 : Int) : ℝ) / S_REAL :=
      panel_rem_budget isOut (n0 := n0) (n1 := n1) hj ht hh_bds.2.2 hpert
    have hev_eq : evalCubic ⟨intDivFloor (n0.gv + n1.gv) 2 + intDivFloor (fpMulLo hMid52 (n0.gd - n1.gd)) 8,
        intDivFloor (3 * (n1.gv - n0.gv)) 2 - intDivFloor (fpMulLo hMid52 (n0.gd + n1.gd)) 4,
        intDivFloor (fpMulLo hMid52 (n1.gd - n0.gd)) 2, 2 * (n0.gv - n1.gv) + fpMulLo hMid52 (n0.gd + n1.gd),
        if isOut then REM_OUT_52 else REM_IN_52⟩ u =
        ((intDivFloor (n0.gv + n1.gv) 2 + intDivFloor (fpMulLo hMid52 (n0.gd - n1.gd)) 8 : Int) : ℝ) / S_REAL +
        ((intDivFloor (3 * (n1.gv - n0.gv)) 2 - intDivFloor (fpMulLo hMid52 (n0.gd + n1.gd)) 4 : Int) : ℝ) / S_REAL * u +
        ((intDivFloor (fpMulLo hMid52 (n1.gd - n0.gd)) 2 : Int) : ℝ) / S_REAL * u ^ 2 +
        ((2 * (n0.gv - n1.gv) + fpMulLo hMid52 (n0.gd + n1.gd) : Int) : ℝ) / S_REAL * u ^ 3 -
        ((if isOut then REM_OUT_52 else REM_IN_52 : Int) : ℝ) / S_REAL := by
      unfold evalCubic; ring
    rw [hev_eq] at hchk
    have hcomb : ((intDivFloor (n0.gv + n1.gv) 2 + intDivFloor (fpMulLo hMid52 (n0.gd - n1.gd)) 8 : Int) : ℝ) / S_REAL +
        ((intDivFloor (3 * (n1.gv - n0.gv)) 2 - intDivFloor (fpMulLo hMid52 (n0.gd + n1.gd)) 4 : Int) : ℝ) / S_REAL * u +
        ((intDivFloor (fpMulLo hMid52 (n1.gd - n0.gd)) 2 : Int) : ℝ) / S_REAL * u ^ 2 +
        ((2 * (n0.gv - n1.gv) + fpMulLo hMid52 (n0.gd + n1.gd) : Int) : ℝ) / S_REAL * u ^ 3 -
        ((if isOut then REM_OUT_52 else REM_IN_52 : Int) : ℝ) / S_REAL ≤ panelG isOut t := by
      linarith only [hround, hbudget]
    exact le_trans hchk (sub_le_sub_right hcomb _)
  · rw [← hibp]
    exact ibpPanelLo_sound j n0.uv n1.uv n0.ud n1.ud
      (by simpa [mul_comm] using f3Node_sound j (by omega))
      (by simpa [mul_comm] using f3Node_sound (j + 1) (by omega))
      (by simpa [mul_comm] using f4Node_sound j (by omega))
      (by simpa [mul_comm] using f4Node_sound (j + 1) (by omega))

end ZhangZagierC82a
