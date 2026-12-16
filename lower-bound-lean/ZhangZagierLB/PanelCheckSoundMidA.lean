module

public import ZhangZagierLB.PanelCheckSoundA

@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory


theorem m4_cert_bounds :
    (∑ k ∈ Finset.Icc 1 4095, |certA k| * (k : ℝ) ^ 3 = (m4P1Int : ℝ) / (certDenom : ℝ)) ∧
    (∑ k ∈ Finset.Icc 1 4095, |certA k| * ((k : ℝ) ^ 3 + 12 * (k : ℝ) ^ 2 + 37 * (k : ℝ) + 26) =
      (m4P2OutInt : ℝ) / (certDenom : ℝ)) := by
  have hdenR : (0 : ℝ) < (certDenom : ℝ) := by unfold certDenom; positivity
  have hbij : ∀ (g : Nat → ℝ),
      ∑ k ∈ Finset.Icc 1 4095, |certA k| * g k =
      ∑ m ∈ Finset.range (2 ^ 12), (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * g (m + 1)) / (certDenom : ℝ) := by
    intro g
    have h1 : ∑ k ∈ Finset.Icc 1 4095, |certA k| * g k = ∑ m ∈ Finset.range 4095, |certA (m + 1)| * g (m + 1) := by
      refine Finset.sum_bij (fun k _ => k - 1)
        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k1 hk1 k2 hk2 h => by have := Finset.mem_Icc.mp hk1; have := Finset.mem_Icc.mp hk2; omega)
        (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
        (fun k hk => by have := Finset.mem_Icc.mp hk; rw [show k - 1 + 1 = k by omega])
    rw [h1]
    have h2 : ∑ m ∈ Finset.range 4095, |certA (m + 1)| * g (m + 1) =
        ∑ m ∈ Finset.range 4095, (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * g (m + 1)) / (certDenom : ℝ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm2000 : m < 4095 := Finset.mem_range.mp hm
      rw [certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega, abs_div, abs_of_pos hdenR,
          ← Int.cast_abs, ← Nat.cast_natAbs]; ring
    rw [h2]
    refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
      fun m hm hnot => ?_
    have hlt4096 : m < 4096 := by have := Finset.mem_range.mp hm; norm_num at this; exact this
    have hm1 : 4095 ≤ m := by by_contra h; exact hnot (Finset.mem_range.mpr (by omega))
    rw [aShiftVec_tail_zero m hm1 hlt4096]; simp
  constructor
  · have hok := of_decide_eq_true m4P1_ok
    rw [DyadicVec.sumIdxNat_eq _ 12 0 aShiftVec] at hok; simp only [zero_add] at hok
    have hR : (∑ m ∈ Finset.range (2 ^ 12),
        (((DyadicVec.get 12 aShiftVec m).natAbs * (m + 1) * (m + 1) * (m + 1) : Nat) : ℝ)) = (m4P1Int : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hok; simpa only [Nat.cast_sum] using this
    rw [hbij, ← Finset.sum_div, ← hR]
    exact congrArg (· / (certDenom : ℝ)) (Finset.sum_congr rfl fun m _ => by push_cast; ring)
  · have hok := of_decide_eq_true m4P2Out_ok
    rw [DyadicVec.sumIdxNat_eq _ 12 0 aShiftVec] at hok; simp only [zero_add] at hok
    have hR : (∑ m ∈ Finset.range (2 ^ 12),
        (((DyadicVec.get 12 aShiftVec m).natAbs * ((m + 1) * (m + 1) * (m + 1) + 12 * (m + 1) * (m + 1) +
          37 * (m + 1) + 26) : Nat) : ℝ)) = (m4P2OutInt : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) hok; simpa only [Nat.cast_sum] using this
    rw [hbij, ← Finset.sum_div, ← hR]
    exact congrArg (· / (certDenom : ℝ)) (Finset.sum_congr rfl fun m _ => by push_cast; ring)

noncomputable def panelG (isOut : Bool) (t : ℝ) : ℝ :=
  if isOut then (1 - certA 0) * Real.log (2 * Real.sin (t / 2)) + p1Cos certA 4095 t + p2Out certA 4095 t + (E_LO_52 : ℝ) / S_REAL
  else p1Cos certA 4095 t + p2In certA 4095 t + (E_LO_52 : ℝ) / S_REAL

noncomputable def panelGD1 (isOut : Bool) (t : ℝ) : ℝ :=
  if isOut then (1 - certA 0) * (Real.cos (t / 2) / (2 * Real.sin (t / 2))) + p1CosD1 certA 4095 t + p2OutD1 certA 4095 t
  else p1CosD1 certA 4095 t + p2InD1 certA 4095 t

theorem auxPotential_eq_panelG_sub {isOut : Bool} {t : ℝ}
    (ht : if isOut then π / 3 ≤ t ∧ t ≤ π else 0 ≤ t ∧ t ≤ π / 3) :
    auxPotential certA 4095 certPolys (circleMap 0 1 t) =
      panelG isOut t + (selfEnergy certA 4095 - (E_LO_52 : ℝ) / S_REAL) -
      (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t)‖)).sum := by
  have hz1 : ‖circleMap (0 : ℂ) 1 t‖ = 1 := by simp [circleMap]
  have hpos1 : Real.posLog ‖circleMap (0 : ℂ) 1 t‖ = 0 := by rw [hz1]; simp [Real.posLog]
  have hinv1 : circleReflect (circleMap 0 1 t) = circleMap 0 1 t := by unfold circleReflect; simp [hz1]
  have hp1 : (trigPoly certA 4095 (circleMap 0 1 t)).re = p1Cos certA 4095 t :=
    trigPoly_circleMap_re_eq_p1Cos certA 4095 t
  cases isOut with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    have hle := norm_one_sub_circleMap_le_one ht.1 ht.2
    have hpos2 : Real.posLog ‖1 - circleMap 0 1 t‖ = 0 := by
      unfold Real.posLog; exact max_eq_left (Real.log_nonpos (norm_nonneg _) hle)
    have hinv2 : circleReflect (1 - circleMap 0 1 t) = 1 - circleMap 0 1 t := by unfold circleReflect; simp [hle]
    unfold auxPotential panelG; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hpos1, hpos2, hinv1, hinv2, hp1]; unfold p2In; ring
  | true =>
    simp only [↓reduceIte] at ht
    have hge := one_le_norm_one_sub_circleMap ht.1 ht.2
    have hnorm := norm_one_sub_circleMap_eq (by linarith [Real.pi_pos]) ht.2
    have hpos2 : Real.posLog ‖1 - circleMap 0 1 t‖ = Real.log (2 * Real.sin (t / 2)) := by
      unfold Real.posLog; rw [max_eq_right (Real.log_nonneg hge), hnorm]
    have hp2 : (trigPoly certA 4095 (circleReflect (1 - circleMap 0 1 t))).re = p2Out certA 4095 t := by
      have hu := unitCirclePot_one_sub_out certA 4095 ht.1 ht.2
      unfold unitCirclePot at hu; rw [hpos2] at hu; linarith
    unfold auxPotential panelG; simp only [↓reduceIte]
    rw [hpos1, hpos2, hinv1, hp1, hp2]; ring

theorem panel_node_gd_bound (isOut : Bool) (k : Nat)
    (hk : if isOut then 4096 ≤ k ∧ k ≤ 12288 else k ≤ 4096) :
    |panelGD1 isOut ((k : ℝ) * π / 12288)| ≤ 7 / 2 ∧
    |((evalNode isOut k).gd : ℝ) / S_REAL - panelGD1 isOut ((k : ℝ) * π / 12288)| ≤ (if isOut then 8994000 else 5630000) / S_REAL ∧
    |((evalNode isOut k).gv : ℝ) / S_REAL - panelG isOut ((k : ℝ) * π / 12288)| ≤ (if isOut then 769000 else 523000) / S_REAL := by
  have hp1_bd : |p1CosD1 certA 4095 ((k : ℝ) * π / 12288)| ≤ 105 / 100 := by
    unfold p1CosD1
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun m _ => ?_) l1_d1_bound)
    rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  cases isOut with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
    have hev := evalNode_in_sound k hk; dsimp only at hev
    have hp2_bd : |p2InD1 certA 4095 ((k : ℝ) * π / 12288)| ≤ 105 / 100 := by
      unfold p2InD1
      refine le_trans (Complex.abs_re_le_norm _) (le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun m _ => ?_) l1_d1_bound))
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I, one_mul,
          show ‖circleMap (0 : ℂ) 1 ((k : ℝ) * π / 12288)‖ = 1 by rw [norm_circleMap_zero]; norm_num, mul_one, norm_pow]
      have ht0 : 0 ≤ (k : ℝ) * π / 12288 := by positivity
      have hkR : (k : ℝ) ≤ 4096 := by exact_mod_cast hk
      have ht3 : (k : ℝ) * π / 12288 ≤ π / 3 := by nlinarith [Real.pi_pos]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_one_sub_circleMap_le_one ht0 ht3))
    refine ⟨?_, hev.2.1, hev.1⟩
    unfold panelGD1; simp only [Bool.false_eq_true, ↓reduceIte]
    exact le_trans (abs_add_le _ _) (by linarith)
  | true =>
    simp only [↓reduceIte] at hk ⊢
    have hev := evalNode_out_sound k hk.1 hk.2; dsimp only at hev
    have hk1R : (4096 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk2R : (k : ℝ) ≤ 12288 := by exact_mod_cast hk.2
    have ht3 : π / 3 ≤ (k : ℝ) * π / 12288 := by nlinarith [Real.pi_pos]
    have htpi : (k : ℝ) * π / 12288 ≤ π := by nlinarith [Real.pi_pos]
    have hp2_bd : |p2OutD1 certA 4095 ((k : ℝ) * π / 12288)| ≤ 105 / 100 := by
      unfold p2OutD1
      refine le_trans (Complex.abs_re_le_norm _) (le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun m _ => ?_) l1_d1_bound))
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul,
          show ‖circleMap (0 : ℂ) 1 ((k : ℝ) * π / 12288)‖ = 1 by rw [norm_circleMap_zero]; norm_num, mul_one, norm_pow, norm_inv]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_norm_one_sub_circleMap ht3 htpi)))
    have hcot_bd : |(1 - certA 0) * (Real.cos ((k : ℝ) * π / 12288 / 2) / (2 * Real.sin ((k : ℝ) * π / 12288 / 2)))| ≤ 1 := by
      have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin ((k : ℝ) * π / 12288 / 2) := by
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := (k : ℝ) * π / 12288 / 2)
          (by linarith [Real.pi_pos]) (by linarith) (by linarith)
        rwa [Real.sin_pi_div_six] at this
      have hcos_nn : 0 ≤ Real.cos ((k : ℝ) * π / 12288 / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
      have hcos_le : Real.cos ((k : ℝ) * π / 12288 / 2) ≤ 1 := Real.cos_le_one _
      have ha0 : 0 ≤ 1 - certA 0 ∧ 1 - certA 0 ≤ 1 := by unfold certA certANum certA0Num certDenom; norm_num
      have hdiv_le : Real.cos ((k : ℝ) * π / 12288 / 2) / (2 * Real.sin ((k : ℝ) * π / 12288 / 2)) ≤ 1 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      rw [abs_mul, abs_of_nonneg ha0.1, abs_of_nonneg (div_nonneg hcos_nn (by linarith))]
      calc (1 - certA 0) * (Real.cos ((k : ℝ) * π / 12288 / 2) / (2 * Real.sin ((k : ℝ) * π / 12288 / 2)))
          ≤ 1 * 1 := mul_le_mul ha0.2 hdiv_le (div_nonneg hcos_nn (by linarith)) (by norm_num)
        _ = 1 := one_mul 1
    refine ⟨?_, hev.2.1, hev.1⟩
    unfold panelGD1; simp only [↓reduceIte]
    have ha := abs_add_le ((1 - certA 0) * (Real.cos ((k : ℝ) * π / 12288 / 2) / (2 * Real.sin ((k : ℝ) * π / 12288 / 2))) +
      p1CosD1 certA 4095 ((k : ℝ) * π / 12288)) (p2OutD1 certA 4095 ((k : ℝ) * π / 12288))
    have hb := abs_add_le ((1 - certA 0) * (Real.cos ((k : ℝ) * π / 12288 / 2) / (2 * Real.sin ((k : ℝ) * π / 12288 / 2))))
      (p1CosD1 certA 4095 ((k : ℝ) * π / 12288))
    linarith

theorem panel_hermite_round_bound {x0 x1 t u : ℝ} {n0 n1 : NodeVals}
    (hdx : x1 - x0 = π / 12288)
    (hu_eq : u = (t - (x0 + x1) / 2) / (π / 12288))
    (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2)
    (hh_lo : (hMid52 : ℝ) / S_REAL ≤ π / 12288)
    (hh_err : π / 12288 - (hMid52 : ℝ) / S_REAL ≤ 1 / S_REAL)
    (hd0_abs : |(n0.gd : ℝ) / S_REAL| ≤ 4) (hd1_abs : |(n1.gd : ℝ) / S_REAL| ≤ 4) :
    ((intDivFloor (n0.gv + n1.gv) 2 + intDivFloor (fpMulLo hMid52 (n0.gd - n1.gd)) 8 : Int) : ℝ) / S_REAL +
    ((intDivFloor (3 * (n1.gv - n0.gv)) 2 - intDivFloor (fpMulLo hMid52 (n0.gd + n1.gd)) 4 : Int) : ℝ) / S_REAL * u +
    ((intDivFloor (fpMulLo hMid52 (n1.gd - n0.gd)) 2 : Int) : ℝ) / S_REAL * u ^ 2 +
    ((2 * (n0.gv - n1.gv) + fpMulLo hMid52 (n0.gd + n1.gd) : Int) : ℝ) / S_REAL * u ^ 3 -
    hermiteCubic x0 x1 ((n0.gv : ℝ) / S_REAL) ((n1.gv : ℝ) / S_REAL) ((n0.gd : ℝ) / S_REAL) ((n1.gd : ℝ) / S_REAL) t ≤
    20 / S_REAL := by
  have hS := S_REAL_pos
  set h : ℝ := π / 12288
  have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu1, hu2⟩
  have hu2_le : u ^ 2 ≤ 1 / 4 := by nlinarith [hu_abs, sq_abs u, abs_nonneg u]
  have hu3_abs : |u ^ 3| ≤ 1 / 8 := by rw [abs_pow]; nlinarith [hu_abs, sq_abs u, abs_nonneg u]
  have hmul_err : ∀ (d : Int), |(d : ℝ) / S_REAL| ≤ 8 →
      |(fpMulLo hMid52 d : ℝ) / S_REAL - h * ((d : ℝ) / S_REAL)| ≤ 9 / S_REAL := by
    intro d hd
    have hm1 := fpMulLo_le_real hMid52 d; have hm2 := fpMulLo_ge_real_sub hMid52 d
    have htri : (fpMulLo hMid52 d : ℝ) / S_REAL - h * ((d : ℝ) / S_REAL) =
        ((fpMulLo hMid52 d : ℝ) / S_REAL - ((hMid52 : ℝ) / S_REAL) * ((d : ℝ) / S_REAL)) -
        (h - (hMid52 : ℝ) / S_REAL) * ((d : ℝ) / S_REAL) := by ring
    rw [htri]
    have ha : |(fpMulLo hMid52 d : ℝ) / S_REAL - ((hMid52 : ℝ) / S_REAL) * ((d : ℝ) / S_REAL)| ≤ 1 / S_REAL :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hb : |(h - (hMid52 : ℝ) / S_REAL) * ((d : ℝ) / S_REAL)| ≤ 8 / S_REAL := by
      rw [abs_mul, abs_of_nonneg (by linarith [hh_lo])]
      have := mul_le_mul hh_err hd (abs_nonneg _) (by positivity)
      linarith [show 1 / S_REAL * 8 = 8 / S_REAL by ring]
    exact le_trans (abs_sub _ _) (by linarith [show 1 / S_REAL + 8 / S_REAL = 9 / S_REAL by ring])
  have hd_sub : |((n0.gd - n1.gd : Int) : ℝ) / S_REAL| ≤ 8 := by
    push_cast; rw [sub_div]; exact le_trans (abs_sub _ _) (by linarith)
  have hd_sub' : |((n1.gd - n0.gd : Int) : ℝ) / S_REAL| ≤ 8 := by
    push_cast; rw [sub_div]; exact le_trans (abs_sub _ _) (by linarith)
  have hd_add : |((n0.gd + n1.gd : Int) : ℝ) / S_REAL| ≤ 8 := by
    push_cast; rw [add_div]; exact le_trans (abs_add_le _ _) (by linarith)
  have hm_sub := hmul_err (n0.gd - n1.gd) hd_sub
  have hm_sub' := hmul_err (n1.gd - n0.gd) hd_sub'
  have hm_add := hmul_err (n0.gd + n1.gd) hd_add
  have he0 : ((intDivFloor (n0.gv + n1.gv) 2 + intDivFloor (fpMulLo hMid52 (n0.gd - n1.gd)) 8 : Int) : ℝ) / S_REAL -
      (((n0.gv : ℝ) / S_REAL + (n1.gv : ℝ) / S_REAL) / 2 + h * ((n0.gd : ℝ) / S_REAL - (n1.gd : ℝ) / S_REAL) / 8) ≤ 2 / S_REAL := by
    have hf1 := intDivFloor_le_S (n0.gv + n1.gv) (b := 2) (by omega)
    have hf2 := intDivFloor_le_S (fpMulLo hMid52 (n0.gd - n1.gd)) (b := 8) (by omega)
    push_cast at hf1 hf2 hm_sub ⊢
    rw [add_div] at hf1; rw [sub_div] at hm_sub; rw [add_div]
    have hS1 : 0 < 1 / S_REAL := by positivity
    linarith [(abs_le.mp hm_sub).2, show 9 / S_REAL = 9 * (1 / S_REAL) by ring, show 2 / S_REAL = 2 * (1 / S_REAL) by ring]
  have he1 : |((intDivFloor (3 * (n1.gv - n0.gv)) 2 - intDivFloor (fpMulLo hMid52 (n0.gd + n1.gd)) 4 : Int) : ℝ) / S_REAL -
      (3 * ((n1.gv : ℝ) / S_REAL - (n0.gv : ℝ) / S_REAL) / 2 - h * ((n0.gd : ℝ) / S_REAL + (n1.gd : ℝ) / S_REAL) / 4)| ≤ 5 / S_REAL := by
    have hf1 := intDivFloor_le_S (3 * (n1.gv - n0.gv)) (b := 2) (by omega)
    have hg1 := intDivFloor_ge_S_sub (3 * (n1.gv - n0.gv)) (b := 2) (by omega)
    have hf2 := intDivFloor_le_S (fpMulLo hMid52 (n0.gd + n1.gd)) (b := 4) (by omega)
    have hg2 := intDivFloor_ge_S_sub (fpMulLo hMid52 (n0.gd + n1.gd)) (b := 4) (by omega)
    push_cast at hf1 hg1 hf2 hg2 hm_add ⊢; rw [add_div] at hm_add; rw [sub_div]
    have hS1 : 0 < 1 / S_REAL := by positivity
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hm_add).1, (abs_le.mp hm_add).2,
      show 3 * ((n1.gv : ℝ) - (n0.gv : ℝ)) / S_REAL / 2 = 3 * ((n1.gv : ℝ) / S_REAL - (n0.gv : ℝ) / S_REAL) / 2 by ring,
      show 9 / S_REAL = 9 * (1 / S_REAL) by ring, show 5 / S_REAL = 5 * (1 / S_REAL) by ring]
  have he2 : |((intDivFloor (fpMulLo hMid52 (n1.gd - n0.gd)) 2 : Int) : ℝ) / S_REAL -
      h * ((n1.gd : ℝ) / S_REAL - (n0.gd : ℝ) / S_REAL) / 2| ≤ 6 / S_REAL := by
    have hf := intDivFloor_le_S (fpMulLo hMid52 (n1.gd - n0.gd)) (b := 2) (by omega)
    have hg := intDivFloor_ge_S_sub (fpMulLo hMid52 (n1.gd - n0.gd)) (b := 2) (by omega)
    push_cast at hf hg hm_sub'; rw [sub_div] at hm_sub'
    have hS1 : 0 < 1 / S_REAL := by positivity
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hm_sub').1, (abs_le.mp hm_sub').2,
      show 9 / S_REAL = 9 * (1 / S_REAL) by ring, show 6 / S_REAL = 6 * (1 / S_REAL) by ring]
  have he3 : |((2 * (n0.gv - n1.gv) + fpMulLo hMid52 (n0.gd + n1.gd) : Int) : ℝ) / S_REAL -
      (2 * ((n0.gv : ℝ) / S_REAL - (n1.gv : ℝ) / S_REAL) + h * ((n0.gd : ℝ) / S_REAL + (n1.gd : ℝ) / S_REAL))| ≤ 9 / S_REAL := by
    push_cast at hm_add ⊢; rw [add_div] at hm_add
    rw [show (2 * ((n0.gv : ℝ) - (n1.gv : ℝ)) + (fpMulLo hMid52 (n0.gd + n1.gd) : ℝ)) / S_REAL -
        (2 * ((n0.gv : ℝ) / S_REAL - (n1.gv : ℝ) / S_REAL) + h * ((n0.gd : ℝ) / S_REAL + (n1.gd : ℝ) / S_REAL)) =
        (fpMulLo hMid52 (n0.gd + n1.gd) : ℝ) / S_REAL - h * ((n0.gd : ℝ) / S_REAL + (n1.gd : ℝ) / S_REAL) by ring]
    exact hm_add
  have hH_eq : hermiteCubic x0 x1 ((n0.gv : ℝ) / S_REAL) ((n1.gv : ℝ) / S_REAL) ((n0.gd : ℝ) / S_REAL) ((n1.gd : ℝ) / S_REAL) t =
      (((n0.gv : ℝ) / S_REAL + (n1.gv : ℝ) / S_REAL) / 2 + h * ((n0.gd : ℝ) / S_REAL - (n1.gd : ℝ) / S_REAL) / 8) +
      (3 * ((n1.gv : ℝ) / S_REAL - (n0.gv : ℝ) / S_REAL) / 2 - h * ((n0.gd : ℝ) / S_REAL + (n1.gd : ℝ) / S_REAL) / 4) * u +
      (h * ((n1.gd : ℝ) / S_REAL - (n0.gd : ℝ) / S_REAL) / 2) * u ^ 2 +
      (2 * ((n0.gv : ℝ) / S_REAL - (n1.gv : ℝ) / S_REAL) + h * ((n0.gd : ℝ) / S_REAL + (n1.gd : ℝ) / S_REAL)) * u ^ 3 := by
    unfold hermiteCubic; rw [hdx, hu_eq]
  rw [hH_eq]
  have ht1 : (((intDivFloor (3 * (n1.gv - n0.gv)) 2 - intDivFloor (fpMulLo hMid52 (n0.gd + n1.gd)) 4 : Int) : ℝ) / S_REAL -
      (3 * ((n1.gv : ℝ) / S_REAL - (n0.gv : ℝ) / S_REAL) / 2 - h * ((n0.gd : ℝ) / S_REAL + (n1.gd : ℝ) / S_REAL) / 4)) * u ≤ (5 / S_REAL) * (1 / 2) :=
    le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul he1 hu_abs (abs_nonneg _) (by positivity))
  have ht2 : (((intDivFloor (fpMulLo hMid52 (n1.gd - n0.gd)) 2 : Int) : ℝ) / S_REAL -
      h * ((n1.gd : ℝ) / S_REAL - (n0.gd : ℝ) / S_REAL) / 2) * u ^ 2 ≤ (6 / S_REAL) * (1 / 4) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg u)) (mul_le_mul he2 hu2_le (sq_nonneg u) (by positivity))
  have ht3 : (((2 * (n0.gv - n1.gv) + fpMulLo hMid52 (n0.gd + n1.gd) : Int) : ℝ) / S_REAL -
      (2 * ((n0.gv : ℝ) / S_REAL - (n1.gv : ℝ) / S_REAL) + h * ((n0.gd : ℝ) / S_REAL + (n1.gd : ℝ) / S_REAL))) * u ^ 3 ≤ (9 / S_REAL) * (1 / 8) :=
    le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul he3 hu3_abs (abs_nonneg _) (by positivity))
  have hS1 : 0 < 1 / S_REAL := by positivity
  linarith [show 2 / S_REAL + (5 / S_REAL) * (1 / 2) + (6 / S_REAL) * (1 / 4) + (9 / S_REAL) * (1 / 8) = (57 / 8) * (1 / S_REAL) by ring,
    show 20 / S_REAL = 20 * (1 / S_REAL) by ring]

end ZhangZagierC82a
