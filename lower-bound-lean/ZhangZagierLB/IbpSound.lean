module

public import ZhangZagierLB.PanelCore
public import ZhangZagierLB.SelfEnergyIBP
public import ZhangZagierLB.FftSound

@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory


noncomputable def f1Osc (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ)) * Real.sin ((k : ℝ) * t)

noncomputable def f2Osc (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  -2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 2) * Real.cos ((k : ℝ) * t)

noncomputable def f3Osc (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  -2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 3) * Real.sin ((k : ℝ) * t)

noncomputable def f4Osc (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 4) * Real.cos ((k : ℝ) * t)

theorem integral_hermiteCubic {x0 x1 : ℝ} (h01 : x0 < x1) (y0 y1 d0 d1 : ℝ) :
    ∫ t in x0..x1, hermiteCubic x0 x1 y0 y1 d0 d1 t =
      (x1 - x0) / 2 * (y0 + y1) + (x1 - x0) ^ 2 / 12 * (d0 - d1) := by
  set h := x1 - x0
  have hne : h ≠ 0 := (sub_pos.mpr h01).ne'
  set g0 := (y0 + y1) / 2 + h * (d0 - d1) / 8
  set g1 := 3 * (y1 - y0) / 2 - h * (d0 + d1) / 4
  set g2 := h * (d1 - d0) / 2
  set g3 := 2 * (y0 - y1) + h * (d0 + d1)
  let P : ℝ → ℝ := fun t =>
    let u := (t - (x0 + x1) / 2) / h
    h * (g0 * u + g1 * u ^ 2 / 2 + g2 * u ^ 3 / 3 + g3 * u ^ 4 / 4)
  have hP : ∀ t, HasDerivAt P (hermiteCubic x0 x1 y0 y1 d0 d1 t) t := fun t => by
    have hu : HasDerivAt (fun x : ℝ => (x - (x0 + x1) / 2) / h) (1 / h) t := by
      convert ((hasDerivAt_id' t).sub_const ((x0 + x1) / 2)).div_const h using 1
    have h1 := hu.const_mul g0
    have h2 := ((hu.pow 2).const_mul g1).div_const 2
    have h3 := ((hu.pow 3).const_mul g2).div_const 3
    have h4 := ((hu.pow 4).const_mul g3).div_const 4
    have hall := (((h1.add h2).add h3).add h4).const_mul h
    convert hall using 1
    have hL : hermiteCubic x0 x1 y0 y1 d0 d1 t =
        g0 + g1 * ((t - (x0 + x1) / 2) / h) + g2 * ((t - (x0 + x1) / 2) / h) ^ 2 +
        g3 * ((t - (x0 + x1) / 2) / h) ^ 3 := rfl
    rw [hL]; clear_value h g0 g1 g2 g3
    generalize (t - (x0 + x1) / 2) / h = u
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hne]
  have hint : IntervalIntegrable (hermiteCubic x0 x1 y0 y1 d0 d1) volume x0 x1 :=
    (continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_hermiteCubic h01 y0 y1 d0 d1 t).continuousAt)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hP t) hint]
  dsimp only [P]
  have hu0 : (x0 - (x0 + x1) / 2) / h = -(1 / 2 : ℝ) := by dsimp only [h]; field_simp [hne]; ring
  have hu1 : (x1 - (x0 + x1) / 2) / h = (1 / 2 : ℝ) := by dsimp only [h]; field_simp [hne]; ring
  rw [hu0, hu1]; dsimp only [g0, g1, g2, g3]; ring

theorem integral_cosineDensity_mul_hermiteCubic_split (a : ℕ → ℝ) (K : ℕ) {x0 x1 : ℝ} (h01 : x0 < x1)
    (y0 y1 d0 d1 : ℝ) :
    ∫ t in x0..x1, cosineDensity a K t * hermiteCubic x0 x1 y0 y1 d0 d1 t =
      a 0 * ((x1 - x0) / 2 * (y0 + y1) + (x1 - x0) ^ 2 / 12 * (d0 - d1)) +
      (f1Osc a K x1 * y1 - f1Osc a K x0 * y0) -
      (f2Osc a K x1 * d1 - f2Osc a K x0 * d0) +
      (f3Osc a K x1 * hermiteCubicD2 x0 x1 y0 y1 d0 d1 x1 -
       f3Osc a K x0 * hermiteCubicD2 x0 x1 y0 y1 d0 d1 x0) -
      (f4Osc a K x1 - f4Osc a K x0) * hermiteCubicD3 x0 x1 y0 y1 d0 d1 := by
  let a' : ℕ → ℝ := fun k => if k = 0 then 0 else a k
  have hD : ∀ t, cosineDensity a K t = a 0 + cosineDensity a' K t := fun t => by
    unfold cosineDensity
    have hsum : ∑ k ∈ Finset.Icc 1 K, a' k * Real.cos ((k : ℝ) * t) =
        ∑ k ∈ Finset.Icc 1 K, a k * Real.cos ((k : ℝ) * t) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk1 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [a', hk1]
    rw [hsum]; simp [a']
  have hf1 : ∀ t, antideriv1 a' K t = f1Osc a K t := fun t => by
    unfold antideriv1 f1Osc; simp only [a', ↓reduceIte, zero_mul, zero_add]
    congr 1; refine Finset.sum_congr rfl (fun k hk => by simp [show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega])
  have hf2 : ∀ t, antideriv2 a' K t = f2Osc a K t := fun t => by
    unfold antideriv2 f2Osc; simp only [a', ↓reduceIte, zero_mul, zero_div, zero_sub]
    have : -(2 * ∑ k ∈ Finset.Icc 1 K, ((if k = 0 then 0 else a k) / (k : ℝ) ^ 2) * Real.cos ((k : ℝ) * t)) =
        -2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 2) * Real.cos ((k : ℝ) * t) := by
      rw [neg_mul]; congr 2; refine Finset.sum_congr rfl (fun k hk => by simp [show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega])
    exact this
  have hf3 : ∀ t, antideriv3 a' K t = f3Osc a K t := fun t => by
    unfold antideriv3 f3Osc; simp only [a', ↓reduceIte, zero_mul, zero_div, zero_sub]
    have : -(2 * ∑ k ∈ Finset.Icc 1 K, ((if k = 0 then 0 else a k) / (k : ℝ) ^ 3) * Real.sin ((k : ℝ) * t)) =
        -2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 3) * Real.sin ((k : ℝ) * t) := by
      rw [neg_mul]; congr 2; refine Finset.sum_congr rfl (fun k hk => by simp [show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega])
    exact this
  have hf4 : ∀ t, antideriv4 a' K t = f4Osc a K t := fun t => by
    unfold antideriv4 f4Osc; simp only [a', ↓reduceIte, zero_mul, zero_div, zero_add]
    congr 1; refine Finset.sum_congr rfl (fun k hk => by simp [show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega])
  have hcH : Continuous (hermiteCubic x0 x1 y0 y1 d0 d1) :=
    continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_hermiteCubic h01 y0 y1 d0 d1 t).continuousAt)
  have hsplit : (fun t => cosineDensity a K t * hermiteCubic x0 x1 y0 y1 d0 d1 t) =
      (fun t => a 0 * hermiteCubic x0 x1 y0 y1 d0 d1 t + cosineDensity a' K t * hermiteCubic x0 x1 y0 y1 d0 d1 t) := by
    ext t; rw [hD t]; ring
  rw [hsplit, intervalIntegral.integral_add
      (f := fun t => a 0 * hermiteCubic x0 x1 y0 y1 d0 d1 t)
      (g := fun t => cosineDensity a' K t * hermiteCubic x0 x1 y0 y1 d0 d1 t)
      ((continuous_const.mul hcH).intervalIntegrable x0 x1)
      (((continuous_cosineDensity a' K).mul hcH).intervalIntegrable x0 x1),
      intervalIntegral.integral_const_mul, integral_hermiteCubic h01,
      integral_cosineDensity_mul_hermiteCubic a' K h01, hf1, hf1, hf2, hf2, hf3, hf3, hf4, hf4]
  ring

private theorem a0_mem_ivl : (⟨a0Lo52, a0Hi52⟩ : FpInterval).contains (certA 0) := by
  have hS := S_REAL_pos
  have ha0 : certA 0 = (certA0Num : ℝ) / (certDenom : ℝ) := by unfold certA certANum; simp
  have hden : 0 < certDenom := by unfold certDenom; positivity
  rw [ha0]; unfold FpInterval.contains
  rw [a0Ivl_eq.1, a0Ivl_eq.2.1]
  have hfl := intDivFloor_le_real (certA0Num * SCALE_INT) hden
  have hcl := real_le_intDivCeil (certA0Num * SCALE_INT) hden
  push_cast at hfl hcl; rw [SCALE_INT_cast] at hfl hcl
  constructor
  · rw [div_le_iff₀ hS]; have : (certA0Num : ℝ) * S_REAL / (certDenom : ℝ) = (certA0Num : ℝ) / (certDenom : ℝ) * S_REAL := by ring
    linarith
  · rw [le_div_iff₀ hS]; have : (certA0Num : ℝ) * S_REAL / (certDenom : ℝ) = (certA0Num : ℝ) / (certDenom : ℝ) * S_REAL := by ring
    linarith

private theorem piIvl_mem : piIvl.contains π := ⟨pi_mem_52.1.le, pi_mem_52.2.le⟩

private theorem pi2Ivl_mem : pi2Ivl.contains (π ^ 2) := by
  rw [hPiConsts_eq.2.2.2.1, sq]
  exact FpInterval.mul_contains piIvl_mem piIvl_mem

private theorem pi3Ivl_mem : pi3Ivl.contains (π ^ 3) := by
  rw [hPiConsts_eq.2.2.2.2.1, pow_succ]
  exact FpInterval.mul_contains pi2Ivl_mem piIvl_mem

private theorem facH2Ivl_mem : facH2Ivl.contains (2 * (N_PANELS : ℝ) / π ^ 2) := by
  have hS := S_REAL_pos
  have hpi2 := pi2Ivl_mem
  have hlo_pos : (0 : ℝ) < (pi2Ivl.lo : ℝ) / S_REAL := by
    unfold pi2Ivl; rw [S_REAL_eq]; norm_num
  have hlo_nat : 0 < pi2Ivl.lo.toNat := by unfold pi2Ivl; decide
  have hhi_nat : 0 < pi2Ivl.hi.toNat := by unfold pi2Ivl; decide
  have hlo_cast : (pi2Ivl.lo.toNat : ℝ) = (pi2Ivl.lo : ℝ) := by unfold pi2Ivl; norm_num
  have hhi_cast : (pi2Ivl.hi.toNat : ℝ) = (pi2Ivl.hi : ℝ) := by unfold pi2Ivl; norm_num
  have hpi2_pos : 0 < π ^ 2 := pow_pos Real.pi_pos 2
  rw [hPiConsts_eq.2.2.2.2.2.1]; unfold FpInterval.contains
  constructor
  · have hfl := intDivFloor_le_real (2 * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT) hhi_nat
    have h1 := (div_le_div_iff_of_pos_right hS).mpr hfl
    have hrew : ((2 * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT : Int) : ℝ) / (pi2Ivl.hi.toNat : ℝ) / S_REAL =
        2 * (N_PANELS : ℝ) / ((pi2Ivl.hi : ℝ) / S_REAL) := by
      simp only [Int.ofNat_eq_natCast]; push_cast; rw [SCALE_INT_cast, hhi_cast]
      have hhi_ne : (pi2Ivl.hi : ℝ) ≠ 0 := by unfold pi2Ivl; norm_num
      field_simp [hS.ne', hhi_ne]
    rw [hrew] at h1
    exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) hpi2_pos hpi2.2)
  · have hcl := real_le_intDivCeil (2 * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT) hlo_nat
    have h1 := (div_le_div_iff_of_pos_right hS).mpr hcl
    have hrew : ((2 * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT : Int) : ℝ) / (pi2Ivl.lo.toNat : ℝ) / S_REAL =
        2 * (N_PANELS : ℝ) / ((pi2Ivl.lo : ℝ) / S_REAL) := by
      simp only [Int.ofNat_eq_natCast]; push_cast; rw [SCALE_INT_cast, hlo_cast]
      have hlo_ne : (pi2Ivl.lo : ℝ) ≠ 0 := by unfold pi2Ivl; norm_num
      field_simp [hS.ne', hlo_ne]
    rw [hrew] at h1
    exact le_trans (div_le_div_of_nonneg_left (by positivity) hlo_pos hpi2.1) h1

private theorem facH3Ivl_mem : facH3Ivl.contains (6 * (N_PANELS : ℝ) ^ 2 / π ^ 3) := by
  have hS := S_REAL_pos
  have hpi3 := pi3Ivl_mem
  have hlo_pos : (0 : ℝ) < (pi3Ivl.lo : ℝ) / S_REAL := by
    unfold pi3Ivl; rw [S_REAL_eq]; norm_num
  have hlo_nat : 0 < pi3Ivl.lo.toNat := by unfold pi3Ivl; decide
  have hhi_nat : 0 < pi3Ivl.hi.toNat := by unfold pi3Ivl; decide
  have hlo_cast : (pi3Ivl.lo.toNat : ℝ) = (pi3Ivl.lo : ℝ) := by unfold pi3Ivl; norm_num
  have hhi_cast : (pi3Ivl.hi.toNat : ℝ) = (pi3Ivl.hi : ℝ) := by unfold pi3Ivl; norm_num
  have hpi3_pos : 0 < π ^ 3 := pow_pos Real.pi_pos 3
  rw [hPiConsts_eq.2.2.2.2.2.2]; unfold FpInterval.contains
  constructor
  · have hfl := intDivFloor_le_real (6 * Int.ofNat N_PANELS * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT) hhi_nat
    have h1 := (div_le_div_iff_of_pos_right hS).mpr hfl
    have hrew : ((6 * Int.ofNat N_PANELS * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT : Int) : ℝ) / (pi3Ivl.hi.toNat : ℝ) / S_REAL =
        6 * (N_PANELS : ℝ) ^ 2 / ((pi3Ivl.hi : ℝ) / S_REAL) := by
      simp only [Int.ofNat_eq_natCast]; push_cast; rw [SCALE_INT_cast, hhi_cast]
      have hhi_ne : (pi3Ivl.hi : ℝ) ≠ 0 := by unfold pi3Ivl; norm_num
      field_simp [hS.ne', hhi_ne]
    rw [hrew] at h1
    exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) hpi3_pos hpi3.2)
  · have hcl := real_le_intDivCeil (6 * Int.ofNat N_PANELS * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT) hlo_nat
    have h1 := (div_le_div_iff_of_pos_right hS).mpr hcl
    have hrew : ((6 * Int.ofNat N_PANELS * Int.ofNat N_PANELS * SCALE_INT * SCALE_INT : Int) : ℝ) / (pi3Ivl.lo.toNat : ℝ) / S_REAL =
        6 * (N_PANELS : ℝ) ^ 2 / ((pi3Ivl.lo : ℝ) / S_REAL) := by
      simp only [Int.ofNat_eq_natCast]; push_cast; rw [SCALE_INT_cast, hlo_cast]
      have hlo_ne : (pi3Ivl.lo : ℝ) ≠ 0 := by unfold pi3Ivl; norm_num
      field_simp [hS.ne', hlo_ne]
    rw [hrew] at h1
    exact le_trans (div_le_div_of_nonneg_left (by positivity) hlo_pos hpi3.1) h1

private theorem ivl_divNat_mem {v : FpInterval} {x : ℝ} {d : Nat} (hd : 0 < d) (hv : v.contains x) :
    (⟨intDivFloor v.lo d, intDivCeil v.hi d⟩ : FpInterval).contains (x / (d : ℝ)) := by
  have hS := S_REAL_pos
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold FpInterval.contains at hv ⊢
  constructor
  · have hfl := (div_le_div_iff_of_pos_right hS).mpr (intDivFloor_le_real v.lo hd)
    rw [div_right_comm] at hfl
    exact le_trans hfl (div_le_div_of_nonneg_right hv.1 hdR.le)
  · have hcl := (div_le_div_iff_of_pos_right hS).mpr (real_le_intDivCeil v.hi hd)
    rw [div_right_comm] at hcl
    exact le_trans (div_le_div_of_nonneg_right hv.2 hdR.le) hcl

theorem ibpPanelLo_sound (j : Nat) (y0 y1 d0 d1 : Int)
    (hf3_0 : |(f3Node j : ℝ) / S_REAL - f3Osc certA 4095 ((j : ℝ) * π / 24576) * (F34_SCALE : ℝ)| ≤ (F3_ERR_SC : ℝ) / S_REAL)
    (hf3_1 : |(f3Node (j + 1) : ℝ) / S_REAL - f3Osc certA 4095 (((j + 1 : Nat) : ℝ) * π / 24576) * (F34_SCALE : ℝ)| ≤ (F3_ERR_SC : ℝ) / S_REAL)
    (hf4_0 : |(f4Node j : ℝ) / S_REAL - f4Osc certA 4095 ((j : ℝ) * π / 24576) * (F34_SCALE : ℝ)| ≤ (F4_ERR_SC : ℝ) / S_REAL)
    (hf4_1 : |(f4Node (j + 1) : ℝ) / S_REAL - f4Osc certA 4095 (((j + 1 : Nat) : ℝ) * π / 24576) * (F34_SCALE : ℝ)| ≤ (F4_ERR_SC : ℝ) / S_REAL) :
    let x0 : ℝ := (j : ℝ) * π / 24576
    let x1 : ℝ := ((j + 1 : Nat) : ℝ) * π / 24576
    let y0R : ℝ := (y0 : ℝ) / S_REAL; let y1R : ℝ := (y1 : ℝ) / S_REAL
    let d0R : ℝ := (d0 : ℝ) / S_REAL; let d1R : ℝ := (d1 : ℝ) / S_REAL
    (ibpPanelLo j y0 y1 d0 d1 : ℝ) / S_REAL ≤
      (∫ t in x0..x1, cosineDensity certA 4095 t * hermiteCubic x0 x1 y0R y1R d0R d1R t) -
      (f1Osc certA 4095 x1 * y1R - f1Osc certA 4095 x0 * y0R) +
      (f2Osc certA 4095 x1 * d1R - f2Osc certA 4095 x0 * d0R) := by
  intro x0 x1 y0R y1R d0R d1R
  have hS := S_REAL_pos
  have hN : (N_PANELS : ℝ) = 24576 := by unfold N_PANELS; norm_num
  have hdx : x1 - x0 = π / 24576 := by dsimp only [x0, x1]; push_cast; ring
  have h01 : x0 < x1 := by rw [← sub_pos, hdx]; positivity
  rw [integral_cosineDensity_mul_hermiteCubic_split certA 4095 h01]
  have hsimp_rhs :
      certA 0 * ((x1 - x0) / 2 * (y0R + y1R) + (x1 - x0) ^ 2 / 12 * (d0R - d1R)) +
        (f1Osc certA 4095 x1 * y1R - f1Osc certA 4095 x0 * y0R) -
        (f2Osc certA 4095 x1 * d1R - f2Osc certA 4095 x0 * d0R) +
        (f3Osc certA 4095 x1 * hermiteCubicD2 x0 x1 y0R y1R d0R d1R x1 -
          f3Osc certA 4095 x0 * hermiteCubicD2 x0 x1 y0R y1R d0R d1R x0) -
        (f4Osc certA 4095 x1 - f4Osc certA 4095 x0) * hermiteCubicD3 x0 x1 y0R y1R d0R d1R -
        (f1Osc certA 4095 x1 * y1R - f1Osc certA 4095 x0 * y0R) +
        (f2Osc certA 4095 x1 * d1R - f2Osc certA 4095 x0 * d0R) =
      certA 0 * (π * (y0R + y1R) / (2 * (N_PANELS : ℝ)) + π ^ 2 * (d0R - d1R) / (12 * (N_PANELS : ℝ) * (N_PANELS : ℝ))) +
      ((f3Osc certA 4095 x1 * (F34_SCALE : ℝ)) * hermiteCubicD2 x0 x1 y0R y1R d0R d1R x1 -
       (f3Osc certA 4095 x0 * (F34_SCALE : ℝ)) * hermiteCubicD2 x0 x1 y0R y1R d0R d1R x0 -
       ((f4Osc certA 4095 x1 - f4Osc certA 4095 x0) * (F34_SCALE : ℝ)) * hermiteCubicD3 x0 x1 y0R y1R d0R d1R) / (F34_SCALE : ℝ) := by
    have hF34 : (F34_SCALE : ℝ) ≠ 0 := by unfold F34_SCALE; norm_num
    rw [hdx, hN]; field_simp [hF34]; ring
  rw [hsimp_rhs]
  have hpt : ∀ (a : Int), (⟨a, a⟩ : FpInterval).contains ((a : ℝ) / S_REAL) := fun a => ⟨le_rfl, le_rfl⟩
  have ht1r := FpInterval.mul_contains piIvl_mem (hpt (y0 + y1))
  have ht1 : (⟨intDivFloor (piIvl.mul ⟨y0 + y1, y0 + y1⟩).lo (2 * N_PANELS),
      intDivCeil (piIvl.mul ⟨y0 + y1, y0 + y1⟩).hi (2 * N_PANELS)⟩ : FpInterval).contains (π * (y0R + y1R) / (2 * (N_PANELS : ℝ))) := by
    have h := ivl_divNat_mem (d := 2 * N_PANELS) (by unfold N_PANELS; positivity) ht1r
    convert h using 1; dsimp only [y0R, y1R]; push_cast; ring
  have ht2r := FpInterval.mul_contains pi2Ivl_mem (hpt (d0 - d1))
  have ht2 : (⟨intDivFloor (pi2Ivl.mul ⟨d0 - d1, d0 - d1⟩).lo (12 * N_PANELS * N_PANELS),
      intDivCeil (pi2Ivl.mul ⟨d0 - d1, d0 - d1⟩).hi (12 * N_PANELS * N_PANELS)⟩ : FpInterval).contains
      (π ^ 2 * (d0R - d1R) / (12 * (N_PANELS : ℝ) * (N_PANELS : ℝ))) := by
    have h := ivl_divNat_mem (d := 12 * N_PANELS * N_PANELS) (by unfold N_PANELS; positivity) ht2r
    convert h using 1; dsimp only [d0R, d1R]; push_cast; ring
  have ha0Part := FpInterval.mul_contains a0_mem_ivl (FpInterval.add_contains ht1 ht2)
  have hpi_ne : π ≠ 0 := Real.pi_pos.ne'
  have hH2_0_eq : hermiteCubicD2 x0 x1 y0R y1R d0R d1R x0 =
      (2 * (N_PANELS : ℝ) / π ^ 2) * (3 * (N_PANELS : ℝ) * (y1R - y0R) - π * (2 * d0R + d1R)) := by
    unfold hermiteCubicD2; dsimp only; rw [hdx]
    have hu0 : (x0 - (x0 + x1) / 2) / (π / 24576) = -(1 / 2 : ℝ) := by
      rw [show x0 - (x0 + x1) / 2 = -(x1 - x0) / 2 by ring, hdx]; field_simp [hpi_ne]
    rw [hu0, hN]; field_simp [hpi_ne]; ring
  have hH2_1_eq : hermiteCubicD2 x0 x1 y0R y1R d0R d1R x1 =
      (2 * (N_PANELS : ℝ) / π ^ 2) * (3 * (N_PANELS : ℝ) * (y0R - y1R) + π * (d0R + 2 * d1R)) := by
    unfold hermiteCubicD2; dsimp only; rw [hdx]
    have hu1 : (x1 - (x0 + x1) / 2) / (π / 24576) = (1 / 2 : ℝ) := by
      rw [show x1 - (x0 + x1) / 2 = (x1 - x0) / 2 by ring, hdx]; field_simp [hpi_ne]
    rw [hu1, hN]; field_simp [hpi_ne]; ring
  have hH3_eq : hermiteCubicD3 x0 x1 y0R y1R d0R d1R =
      (6 * (N_PANELS : ℝ) ^ 2 / π ^ 3) * (2 * (N_PANELS : ℝ) * (y0R - y1R) + π * (d0R + d1R)) := by
    unfold hermiteCubicD3; dsimp only; rw [hdx, hN]; field_simp [hpi_ne]
  have hH2_0 := FpInterval.mul_contains facH2Ivl_mem (FpInterval.sub_contains (hpt (3 * Int.ofNat N_PANELS * (y1 - y0)))
      (FpInterval.mul_contains piIvl_mem (hpt (2 * d0 + d1))))
  have hH2_0' : (facH2Ivl.mul (FpInterval.sub ⟨3 * Int.ofNat N_PANELS * (y1 - y0), 3 * Int.ofNat N_PANELS * (y1 - y0)⟩
      (piIvl.mul ⟨2 * d0 + d1, 2 * d0 + d1⟩))).contains (hermiteCubicD2 x0 x1 y0R y1R d0R d1R x0) := by
    rw [hH2_0_eq]; convert hH2_0 using 1; dsimp only [y0R, y1R, d0R, d1R]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have hH2_1 := FpInterval.mul_contains facH2Ivl_mem (FpInterval.add_contains (hpt (3 * Int.ofNat N_PANELS * (y0 - y1)))
      (FpInterval.mul_contains piIvl_mem (hpt (d0 + 2 * d1))))
  have hH2_1' : (facH2Ivl.mul (FpInterval.add ⟨3 * Int.ofNat N_PANELS * (y0 - y1), 3 * Int.ofNat N_PANELS * (y0 - y1)⟩
      (piIvl.mul ⟨d0 + 2 * d1, d0 + 2 * d1⟩))).contains (hermiteCubicD2 x0 x1 y0R y1R d0R d1R x1) := by
    rw [hH2_1_eq]; convert hH2_1 using 1; dsimp only [y0R, y1R, d0R, d1R]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have hH3 := FpInterval.mul_contains facH3Ivl_mem (FpInterval.add_contains (hpt (2 * Int.ofNat N_PANELS * (y0 - y1)))
      (FpInterval.mul_contains piIvl_mem (hpt (d0 + d1))))
  have hH3' : (facH3Ivl.mul (FpInterval.add ⟨2 * Int.ofNat N_PANELS * (y0 - y1), 2 * Int.ofNat N_PANELS * (y0 - y1)⟩
      (piIvl.mul ⟨d0 + d1, d0 + d1⟩))).contains (hermiteCubicD3 x0 x1 y0R y1R d0R d1R) := by
    rw [hH3_eq]; convert hH3 using 1; dsimp only [y0R, y1R, d0R, d1R]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have hf3_0m : (⟨f3Node j - F3_ERR_SC, f3Node j + F3_ERR_SC⟩ : FpInterval).contains (f3Osc certA 4095 x0 * (F34_SCALE : ℝ)) := by
    rw [abs_le] at hf3_0; unfold FpInterval.contains; push_cast; rw [sub_div, add_div]; constructor <;> linarith
  have hf3_1m : (⟨f3Node (j + 1) - F3_ERR_SC, f3Node (j + 1) + F3_ERR_SC⟩ : FpInterval).contains (f3Osc certA 4095 x1 * (F34_SCALE : ℝ)) := by
    rw [abs_le] at hf3_1; unfold FpInterval.contains; push_cast; rw [sub_div, add_div]; constructor <;> linarith
  have hf4_dm : (⟨f4Node (j + 1) - f4Node j - 2 * F4_ERR_SC, f4Node (j + 1) - f4Node j + 2 * F4_ERR_SC⟩ : FpInterval).contains
      ((f4Osc certA 4095 x1 - f4Osc certA 4095 x0) * (F34_SCALE : ℝ)) := by
    rw [abs_le] at hf4_0 hf4_1; unfold FpInterval.contains; push_cast
    rw [sub_div, sub_div, add_div, sub_div, mul_div_assoc]
    constructor <;> linarith
  have hsc := FpInterval.sub_contains (FpInterval.sub_contains (FpInterval.mul_contains hf3_1m hH2_1') (FpInterval.mul_contains hf3_0m hH2_0')) (FpInterval.mul_contains hf4_dm hH3')
  have hsc_div := ivl_divNat_mem (d := F34_SCALE) (by unfold F34_SCALE; positivity) hsc
  unfold ibpPanelLo; simp only [evalStrictIvl_eq]
  rw [Int.cast_add, add_div]
  exact add_le_add ha0Part.1 hsc_div.1

end ZhangZagierC82a
