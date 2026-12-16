module

public import ZhangZagierLB.PolyDerivSound
public import ZhangZagierLB.AuxPolyPotential
import ZhangZagierLB.PlaneMinPrinciple

@[expose] public section

namespace ZhangZagierC82a

open Real Complex Polynomial


noncomputable def certQ1 : Polynomial ℤ := Polynomial.X

noncomputable def certQ2 : Polynomial ℤ := Polynomial.X - 1

noncomputable def certQ3 : Polynomial ℤ :=
  1 - 3 * Polynomial.X + 4 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4

noncomputable def certQ4 : Polynomial ℤ :=
  1 - 6 * Polynomial.X + 17 * Polynomial.X ^ 2 - 27 * Polynomial.X ^ 3 +
  26 * Polynomial.X ^ 4 - 16 * Polynomial.X ^ 5 + 8 * Polynomial.X ^ 6 -
  3 * Polynomial.X ^ 7 + Polynomial.X ^ 8

noncomputable def certPolys : List (ℝ × Polynomial ℤ) :=
  [ ((polyWNum1 : ℝ) / (certDenom : ℝ), certQ1),
    ((polyWNum2 : ℝ) / (certDenom : ℝ), certQ2),
    ((polyWNum3 : ℝ) / (certDenom : ℝ), certQ3),
    ((polyWNum4 : ℝ) / (certDenom : ℝ), certQ4) ]

theorem certQ1_deg_lead : certQ1.natDegree = 1 ∧ certQ1.leadingCoeff = 1 := by
  unfold certQ1; exact ⟨Polynomial.natDegree_X, Polynomial.leadingCoeff_X⟩

theorem certQ2_deg_lead : certQ2.natDegree = 1 ∧ certQ2.leadingCoeff = 1 := by
  unfold certQ2
  have h1 : (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (-1) := by simp [sub_eq_add_neg]
  rw [h1]
  exact ⟨Polynomial.natDegree_X_add_C (-1), Polynomial.Monic.leadingCoeff (Polynomial.monic_X_add_C (-1))⟩

private theorem deg_lead_of_add_monic {p : Polynomial ℤ} {d : Nat} (hd : p.natDegree < d) :
    (p + Polynomial.X ^ d).natDegree = d ∧ (p + Polynomial.X ^ d).leadingCoeff = 1 := by
  have hdeg : (p + Polynomial.X ^ d).natDegree = d := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa [Polynomial.natDegree_X_pow] using hd),
        Polynomial.natDegree_X_pow]
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt hd, zero_add, Polynomial.coeff_X_pow_self]

theorem certQ3_deg_lead : certQ3.natDegree = 4 ∧ certQ3.leadingCoeff = 1 := by
  unfold certQ3
  refine deg_lead_of_add_monic ?_
  have h0 : (1 : Polynomial ℤ).natDegree ≤ 3 := by simp
  have h1 : (3 * Polynomial.X : Polynomial ℤ).natDegree ≤ 3 :=
    le_trans Polynomial.natDegree_mul_le (by simp)
  have h2 : (4 * Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 3 :=
    le_trans Polynomial.natDegree_mul_le (by simp)
  have h3 : (2 * Polynomial.X ^ 3 : Polynomial ℤ).natDegree ≤ 3 :=
    le_trans Polynomial.natDegree_mul_le (by simp)
  have ha := le_trans (Polynomial.natDegree_sub_le _ _) (max_le h0 h1)
  have hb := le_trans (Polynomial.natDegree_add_le _ _) (max_le ha h2)
  have hc := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hb h3)
  omega

theorem certQ4_deg_lead : certQ4.natDegree = 8 ∧ certQ4.leadingCoeff = 1 := by
  unfold certQ4
  refine deg_lead_of_add_monic ?_
  have h0 : (1 : Polynomial ℤ).natDegree ≤ 7 := by simp
  have h1 : (6 * Polynomial.X : Polynomial ℤ).natDegree ≤ 7 := le_trans Polynomial.natDegree_mul_le (by simp)
  have h2 : (17 * Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 7 := le_trans Polynomial.natDegree_mul_le (by simp)
  have h3 : (27 * Polynomial.X ^ 3 : Polynomial ℤ).natDegree ≤ 7 := le_trans Polynomial.natDegree_mul_le (by simp)
  have h4 : (26 * Polynomial.X ^ 4 : Polynomial ℤ).natDegree ≤ 7 := le_trans Polynomial.natDegree_mul_le (by simp)
  have h5 : (16 * Polynomial.X ^ 5 : Polynomial ℤ).natDegree ≤ 7 := le_trans Polynomial.natDegree_mul_le (by simp)
  have h6 : (8 * Polynomial.X ^ 6 : Polynomial ℤ).natDegree ≤ 7 := le_trans Polynomial.natDegree_mul_le (by simp)
  have h7 : (3 * Polynomial.X ^ 7 : Polynomial ℤ).natDegree ≤ 7 := le_trans Polynomial.natDegree_mul_le (by simp)
  have s1 := le_trans (Polynomial.natDegree_sub_le _ _) (max_le h0 h1)
  have s2 := le_trans (Polynomial.natDegree_add_le _ _) (max_le s1 h2)
  have s3 := le_trans (Polynomial.natDegree_sub_le _ _) (max_le s2 h3)
  have s4 := le_trans (Polynomial.natDegree_add_le _ _) (max_le s3 h4)
  have s5 := le_trans (Polynomial.natDegree_sub_le _ _) (max_le s4 h5)
  have s6 := le_trans (Polynomial.natDegree_add_le _ _) (max_le s5 h6)
  have s7 := le_trans (Polynomial.natDegree_sub_le _ _) (max_le s6 h7)
  omega

theorem certPolys_valid :
    ∀ p ∈ certPolys, 0 < p.1 ∧ 0 < p.2.leadingCoeff ∧ 0 < p.2.natDegree := by
  intro p hp
  simp only [certPolys, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨by unfold polyWNum1 certDenom; norm_num, by rw [certQ1_deg_lead.2]; omega, by rw [certQ1_deg_lead.1]; omega⟩
  · exact ⟨by unfold polyWNum2 certDenom; norm_num, by rw [certQ2_deg_lead.2]; omega, by rw [certQ2_deg_lead.1]; omega⟩
  · exact ⟨by unfold polyWNum3 certDenom; norm_num, by rw [certQ3_deg_lead.2]; omega, by rw [certQ3_deg_lead.1]; omega⟩
  · exact ⟨by unfold polyWNum4 certDenom; norm_num, by rw [certQ4_deg_lead.2]; omega, by rw [certQ4_deg_lead.1]; omega⟩

theorem certPolys_budget :
    certA 0 + (certPolys.map fun p => p.1 * (p.2.natDegree : ℝ)).sum < 1 := by
  have ha0 : certA 0 = (certA0Num : ℝ) / (certDenom : ℝ) := by unfold certA certANum; simp
  rw [ha0]
  simp only [certPolys, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    certQ1_deg_lead.1, certQ2_deg_lead.1, certQ3_deg_lead.1, certQ4_deg_lead.1]
  unfold certA0Num polyWNum1 polyWNum2 polyWNum3 polyWNum4 certDenom
  norm_num

private theorem exp_circleMap_pow (t : ℝ) (k : Nat) :
    (circleMap (0 : ℂ) 1 t) ^ k = Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem eval_symPoly_Q1 (t : ℝ) :
    ((symPoly certQ1).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t) =
      polyEvalDeriv [0, 1, (-1)] 0 t := by
  rw [symPoly_eval_eq]
  unfold certQ1 polyEvalDeriv
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, ← exp_circleMap_pow]
  simp; ring

theorem eval_symPoly_Q2 (t : ℝ) :
    ((symPoly certQ2).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t) =
      polyEvalDeriv [(-1), 1, (-1)] 0 t := by
  rw [symPoly_eval_eq]
  unfold certQ2 polyEvalDeriv
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, ← exp_circleMap_pow]
  simp; ring

theorem eval_symPoly_Q3 (t : ℝ) :
    ((symPoly certQ3).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t) =
      polyEvalDeriv [1, (-3), 7, (-10), 11, (-10), 8, (-4), 1] 0 t := by
  rw [symPoly_eval_eq]
  unfold certQ3 polyEvalDeriv
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, ← exp_circleMap_pow]
  simp; ring

theorem eval_symPoly_Q4 (t : ℝ) :
    ((symPoly certQ4).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t) =
      polyEvalDeriv [1, (-6), 23, (-61), 124, (-201), 271, (-315), 328, (-311), 269, (-209), 141, (-77), 31, (-8), 1] 0 t := by
  rw [symPoly_eval_eq]
  unfold certQ4 polyEvalDeriv
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, ← exp_circleMap_pow]
  simp; ring

structure PolySpecSound (ps : PolySpec) (w : ℝ) (Q : Polynomial ℤ) : Prop where
  hwLo_pos : 0 < ps.wLo
  hwHi_eq : ps.wHi = ps.wLo + 1
  hw_lo : (ps.wLo : ℝ) / S_REAL ≤ w
  hw_hi : w ≤ (ps.wHi : ℝ) / S_REAL
  hlen : ps.coeffs.length ≤ 18
  heval : ∀ t : ℝ, ((symPoly Q).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t) = polyEvalDeriv ps.coeffs 0 t
  hm0 : ∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) ≤ 3000
  hm1 : ∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ≤ 25000
  hm2 : ∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2 ≤ (ps.m3 : ℝ)
  hm3 : ∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 3 ≤ (ps.m3 : ℝ)
  hm4 : ∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 4 ≤ (ps.m4 : ℝ)
  hev0 : (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ)) * 2003 ≤ (ps.ev0 : ℝ)
  hev1 : (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2) * 2003 ≤ (ps.ev1 : ℝ)
  hev2 : (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 3) * 2003 ≤ (ps.ev2 : ℝ)
  hev3 : (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 4) * 2003 ≤ (ps.ev3 : ℝ)
  hev0_cap : ps.ev0 ≤ 50000000
  hm3_cap : ps.m3 ≤ 2000000
  hev1_cap : ps.ev1 ≤ 500000000
  hev2_cap : ps.ev2 ≤ 5000000000

theorem polySpecSound_1 :
    PolySpecSound ⟨w52Lo1, w52Hi1, [0, 1, (-1)], rM3_1, rM4_1, 7512, 12516, 22524, 42540⟩
      ((polyWNum1 : ℝ) / (certDenom : ℝ)) certQ1 := by
  refine ⟨by decide, by decide,
    by unfold w52Lo1 polyWNum1 certDenom; rw [S_REAL_eq]; norm_num,
    by unfold w52Hi1 polyWNum1 certDenom; rw [S_REAL_eq]; norm_num,
    by simp, eval_symPoly_Q1,
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by unfold rM3_1; norm_num [Finset.sum_range_succ],
    by unfold rM3_1; norm_num [Finset.sum_range_succ],
    by unfold rM4_1; norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by decide, by decide, by decide, by decide⟩

theorem polySpecSound_2 :
    PolySpecSound ⟨w52Lo2, w52Hi2, [(-1), 1, (-1)], rM3_2, rM4_2, 7512, 12516, 22524, 42540⟩
      ((polyWNum2 : ℝ) / (certDenom : ℝ)) certQ2 := by
  refine ⟨by decide, by decide,
    by unfold w52Lo2 polyWNum2 certDenom; rw [S_REAL_eq]; norm_num,
    by unfold w52Hi2 polyWNum2 certDenom; rw [S_REAL_eq]; norm_num,
    by simp, eval_symPoly_Q2,
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by unfold rM3_2; norm_num [Finset.sum_range_succ],
    by unfold rM3_2; norm_num [Finset.sum_range_succ],
    by unfold rM4_2; norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by decide, by decide, by decide, by decide⟩

theorem polySpecSound_3 :
    PolySpecSound ⟨w52Lo3, w52Hi3, [1, (-3), 7, (-10), 11, (-10), 8, (-4), 1], rM3_3, rM4_3,
      562968, 2739708, 14749308, 85215636⟩
      ((polyWNum3 : ℝ) / (certDenom : ℝ)) certQ3 := by
  refine ⟨by decide, by decide,
    by unfold w52Lo3 polyWNum3 certDenom; rw [S_REAL_eq]; norm_num,
    by unfold w52Hi3 polyWNum3 certDenom; rw [S_REAL_eq]; norm_num,
    by simp, eval_symPoly_Q3,
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by unfold rM3_3; norm_num [Finset.sum_range_succ],
    by unfold rM3_3; norm_num [Finset.sum_range_succ],
    by unfold rM4_3; norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by decide, by decide, by decide, by decide⟩

theorem polySpecSound_4 :
    PolySpecSound ⟨w52Lo4, w52Hi4,
      [1, (-6), 23, (-61), 124, (-201), 271, (-315), 328, (-311), 269, (-209), 141, (-77), 31, (-8), 1],
      rM3_4, rM4_4, 48143518, 432015370, 4184069614, 43005747130⟩
      ((polyWNum4 : ℝ) / (certDenom : ℝ)) certQ4 := by
  refine ⟨by decide, by decide,
    by unfold w52Lo4 polyWNum4 certDenom; rw [S_REAL_eq]; norm_num,
    by unfold w52Hi4 polyWNum4 certDenom; rw [S_REAL_eq]; norm_num,
    by simp, eval_symPoly_Q4,
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by unfold rM3_4; norm_num [Finset.sum_range_succ],
    by unfold rM3_4; norm_num [Finset.sum_range_succ],
    by unfold rM4_4; norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by norm_num [Finset.sum_range_succ],
    by decide, by decide, by decide, by decide⟩

def hBoundsAt : Nat → Int × Int
  | 0 => (hLo52, hHi52)
  | lvl + 1 => let p := hBoundsAt lvl; (intDivFloor p.1 2, intDivCeil p.2 2)

theorem depth_rad4_slack (lvl : Nat) (hlvl : lvl < 4) :
    let p := hBoundsAt lvl
    let hLo := p.1; let hHi := p.2
    let hMid := intDivFloor (hLo + hHi) 2
    let radHi := intDivCeil hHi 2
    let rad2Hi := fpMulHi radHi radHi
    let rad4Hi := fpMulHi rad2Hi rad2Hi
    let h2Mid := fpMulLo hMid hMid
    let h3Mid := fpMulLo h2Mid hMid
    let h : ℝ := π / (12288 * (2 : ℝ) ^ lvl)
    let slack (ps : PolySpec) : Prop :=
      (ps.m4 : ℝ) * (h / 2) ^ 4 / 24 +
        ((∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2) + (ps.ev2 : ℝ) / S_REAL) *
          |h ^ 2 - (h2Mid : ℝ) / S_REAL| / 8 +
        ((ps.m3 : ℝ) + (ps.ev3 : ℝ) / S_REAL) *
          |h ^ 3 - (h3Mid : ℝ) / S_REAL| / 48 ≤
        (ps.m4 : ℝ) * ((rad4Hi : ℝ) / S_REAL) / 24
    slack ⟨w52Lo1, w52Hi1, [0, 1, (-1)], rM3_1, rM4_1, 7512, 12516, 22524, 42540⟩ ∧
    slack ⟨w52Lo2, w52Hi2, [(-1), 1, (-1)], rM3_2, rM4_2, 7512, 12516, 22524, 42540⟩ ∧
    slack ⟨w52Lo3, w52Hi3, [1, (-3), 7, (-10), 11, (-10), 8, (-4), 1], rM3_3, rM4_3, 562968, 2739708, 14749308, 85215636⟩ ∧
    slack ⟨w52Lo4, w52Hi4, [1, (-6), 23, (-61), 124, (-201), 271, (-315), 328, (-311), 269, (-209), 141, (-77), 31, (-8), 1],
      rM3_4, rM4_4, 48143518, 432015370, 4184069614, 43005747130⟩ := by
  have hpiLo : (piLo52 : ℝ) / S_REAL ≤ π := pi_mem_52.1.le
  have hpiHi : π ≤ (piHi52 : ℝ) / S_REAL := pi_mem_52.2.le
  unfold piLo52 at hpiLo; unfold piHi52 at hpiHi
  rw [S_REAL_eq] at hpiLo hpiHi
  have hslack_gen : ∀ (h h2m h3m r4 : ℝ) (M2 M3 M4 e2 e3 : ℝ),
      0 ≤ h → h2m ≤ h ^ 2 → h3m ≤ h ^ 3 → 0 ≤ M2 + e2 → 0 ≤ M3 + e3 →
      ∀ (hLoR hHiR : ℝ), hLoR ≤ h → h ≤ hHiR → 0 ≤ hLoR →
      M4 * (hHiR / 2) ^ 4 / 24 + (M2 + e2) * (hHiR ^ 2 - h2m) / 8 + (M3 + e3) * (hHiR ^ 3 - h3m) / 48 ≤ M4 * r4 / 24 →
      0 ≤ M4 →
      M4 * (h / 2) ^ 4 / 24 + (M2 + e2) * |h ^ 2 - h2m| / 8 + (M3 + e3) * |h ^ 3 - h3m| / 48 ≤ M4 * r4 / 24 := by
    intro h h2m h3m r4 M2 M3 M4 e2 e3 hh hh2 hh3 hM2 hM3 hLoR hHiR hlo hhi hLoR_nn hbd hM4
    rw [abs_of_nonneg (sub_nonneg.mpr hh2), abs_of_nonneg (sub_nonneg.mpr hh3)]
    have hp2 : h ^ 2 ≤ hHiR ^ 2 := pow_le_pow_left₀ hh hhi 2
    have hp3 : h ^ 3 ≤ hHiR ^ 3 := pow_le_pow_left₀ hh hhi 3
    have hp4 : (h / 2) ^ 4 ≤ (hHiR / 2) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have t1 : M4 * (h / 2) ^ 4 / 24 ≤ M4 * (hHiR / 2) ^ 4 / 24 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp4 hM4) (by norm_num)
    have t2 : (M2 + e2) * (h ^ 2 - h2m) / 8 ≤ (M2 + e2) * (hHiR ^ 2 - h2m) / 8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM2) (by norm_num)
    have t3 : (M3 + e3) * (h ^ 3 - h3m) / 48 ≤ (M3 + e3) * (hHiR ^ 3 - h3m) / 48 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM3) (by norm_num)
    linarith
  have hm2_1 : ∑ k ∈ Finset.range ([0, 1, (-1)] : List Int).length, ((([0, 1, (-1)] : List Int).getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2 = 5 := by
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      List.getD_cons_zero, List.getD_cons_succ]; norm_num
  have hm2_2 : ∑ k ∈ Finset.range ([(-1), 1, (-1)] : List Int).length, ((([(-1), 1, (-1)] : List Int).getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2 = 5 := by
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      List.getD_cons_zero, List.getD_cons_succ]; norm_num
  have hm2_3 : ∑ k ∈ Finset.range ([1, (-3), 7, (-10), 11, (-10), 8, (-4), 1] : List Int).length,
      ((([1, (-3), 7, (-10), 11, (-10), 8, (-4), 1] : List Int).getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2 = 1095 := by
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      List.getD_cons_zero, List.getD_cons_succ]; norm_num
  have hm2_4 : ∑ k ∈ Finset.range ([1, (-6), 23, (-61), 124, (-201), 271, (-315), 328, (-311), 269, (-209), 141, (-77), 31, (-8), 1] : List Int).length,
      ((([1, (-6), 23, (-61), 124, (-201), 271, (-315), 328, (-311), 269, (-209), 141, (-77), 31, (-8), 1] : List Int).getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2 = 172668 := by
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      List.getD_cons_zero, List.getD_cons_succ]; norm_num
  have hS_pos : (0 : ℝ) < S_REAL := S_REAL_pos
  interval_cases lvl
  · have h2m : fpMulLo (intDivFloor ((hBoundsAt 0).1 + (hBoundsAt 0).2) 2) (intDivFloor ((hBoundsAt 0).1 + (hBoundsAt 0).2) 2) = 294372417 := by rfl
    have h3m : fpMulLo 294372417 (intDivFloor ((hBoundsAt 0).1 + (hBoundsAt 0).2) 2) = 75260 := by rfl
    have hr4 : fpMulHi (fpMulHi (intDivCeil (hBoundsAt 0).2 2) (intDivCeil (hBoundsAt 0).2 2))
        (fpMulHi (intDivCeil (hBoundsAt 0).2 2) (intDivCeil (hBoundsAt 0).2 2)) = 2 := by rfl
    dsimp only; rw [h2m, h3m, hr4, hm2_1, hm2_2, hm2_3, hm2_4]
    have hh_lo : (14148475504056880 : ℝ) / 4503599627370496 / 12288 ≤ π / (12288 * (2 : ℝ) ^ 0) := by norm_num; linarith
    have hh_hi : π / (12288 * (2 : ℝ) ^ 0) ≤ (14148475504056881 : ℝ) / 4503599627370496 / 12288 := by norm_num; linarith
    have hh_nn : 0 ≤ π / (12288 * (2 : ℝ) ^ 0) := by positivity
    have h2le : (294372417 : ℝ) / S_REAL ≤ (π / (12288 * (2 : ℝ) ^ 0)) ^ 2 := by
      have : ((14148475504056880 : ℝ) / 4503599627370496 / 12288) ^ 2 ≤ (π / (12288 * (2 : ℝ) ^ 0)) ^ 2 := pow_le_pow_left₀ (by norm_num) hh_lo 2
      rw [S_REAL_eq]; norm_num at this ⊢; linarith
    have h3le : (75260 : ℝ) / S_REAL ≤ (π / (12288 * (2 : ℝ) ^ 0)) ^ 3 := by
      have : ((14148475504056880 : ℝ) / 4503599627370496 / 12288) ^ 3 ≤ (π / (12288 * (2 : ℝ) ^ 0)) ^ 3 := pow_le_pow_left₀ (by norm_num) hh_lo 3
      rw [S_REAL_eq]; norm_num at this ⊢; linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (refine hslack_gen _ _ _ _ _ _ _ _ _ hh_nn h2le h3le (by positivity) (by positivity)
        _ _ hh_lo hh_hi (by norm_num) ?_ (by positivity);
       simp only [rM3_1, rM4_1, rM3_2, rM4_2, rM3_3, rM4_3, rM3_4, rM4_4, S_REAL_eq]; norm_num)
  · have h2m : fpMulLo (intDivFloor ((hBoundsAt 1).1 + (hBoundsAt 1).2) 2) (intDivFloor ((hBoundsAt 1).1 + (hBoundsAt 1).2) 2) = 73593104 := by rfl
    have h3m : fpMulLo 73593104 (intDivFloor ((hBoundsAt 1).1 + (hBoundsAt 1).2) 2) = 9407 := by rfl
    have hr4 : fpMulHi (fpMulHi (intDivCeil (hBoundsAt 1).2 2) (intDivCeil (hBoundsAt 1).2 2))
        (fpMulHi (intDivCeil (hBoundsAt 1).2 2) (intDivCeil (hBoundsAt 1).2 2)) = 1 := by rfl
    dsimp only; rw [h2m, h3m, hr4, hm2_1, hm2_2, hm2_3, hm2_4]
    have hh_lo : (14148475504056880 : ℝ) / 4503599627370496 / 24576 ≤ π / (12288 * (2 : ℝ) ^ 1) := by norm_num; linarith
    have hh_hi : π / (12288 * (2 : ℝ) ^ 1) ≤ (14148475504056881 : ℝ) / 4503599627370496 / 24576 := by norm_num; linarith
    have hh_nn : 0 ≤ π / (12288 * (2 : ℝ) ^ 1) := by positivity
    have h2le : (73593104 : ℝ) / S_REAL ≤ (π / (12288 * (2 : ℝ) ^ 1)) ^ 2 := by
      have : ((14148475504056880 : ℝ) / 4503599627370496 / 24576) ^ 2 ≤ (π / (12288 * (2 : ℝ) ^ 1)) ^ 2 := pow_le_pow_left₀ (by norm_num) hh_lo 2
      rw [S_REAL_eq]; norm_num at this ⊢; linarith
    have h3le : (9407 : ℝ) / S_REAL ≤ (π / (12288 * (2 : ℝ) ^ 1)) ^ 3 := by
      have : ((14148475504056880 : ℝ) / 4503599627370496 / 24576) ^ 3 ≤ (π / (12288 * (2 : ℝ) ^ 1)) ^ 3 := pow_le_pow_left₀ (by norm_num) hh_lo 3
      rw [S_REAL_eq]; norm_num at this ⊢; linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (refine hslack_gen _ _ _ _ _ _ _ _ _ hh_nn h2le h3le (by positivity) (by positivity)
        _ _ hh_lo hh_hi (by norm_num) ?_ (by positivity);
       simp only [rM3_1, rM4_1, rM3_2, rM4_2, rM3_3, rM4_3, rM3_4, rM4_4, S_REAL_eq]; norm_num)
  · have h2m : fpMulLo (intDivFloor ((hBoundsAt 2).1 + (hBoundsAt 2).2) 2) (intDivFloor ((hBoundsAt 2).1 + (hBoundsAt 2).2) 2) = 18398276 := by rfl
    have h3m : fpMulLo 18398276 (intDivFloor ((hBoundsAt 2).1 + (hBoundsAt 2).2) 2) = 1175 := by rfl
    have hr4 : fpMulHi (fpMulHi (intDivCeil (hBoundsAt 2).2 2) (intDivCeil (hBoundsAt 2).2 2))
        (fpMulHi (intDivCeil (hBoundsAt 2).2 2) (intDivCeil (hBoundsAt 2).2 2)) = 1 := by rfl
    dsimp only; rw [h2m, h3m, hr4, hm2_1, hm2_2, hm2_3, hm2_4]
    have hh_lo : (14148475504056880 : ℝ) / 4503599627370496 / 49152 ≤ π / (12288 * (2 : ℝ) ^ 2) := by norm_num; linarith
    have hh_hi : π / (12288 * (2 : ℝ) ^ 2) ≤ (14148475504056881 : ℝ) / 4503599627370496 / 49152 := by norm_num; linarith
    have hh_nn : 0 ≤ π / (12288 * (2 : ℝ) ^ 2) := by positivity
    have h2le : (18398276 : ℝ) / S_REAL ≤ (π / (12288 * (2 : ℝ) ^ 2)) ^ 2 := by
      have : ((14148475504056880 : ℝ) / 4503599627370496 / 49152) ^ 2 ≤ (π / (12288 * (2 : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hh_lo 2
      rw [S_REAL_eq]; norm_num at this ⊢; linarith
    have h3le : (1175 : ℝ) / S_REAL ≤ (π / (12288 * (2 : ℝ) ^ 2)) ^ 3 := by
      have : ((14148475504056880 : ℝ) / 4503599627370496 / 49152) ^ 3 ≤ (π / (12288 * (2 : ℝ) ^ 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) hh_lo 3
      rw [S_REAL_eq]; norm_num at this ⊢; linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (refine hslack_gen _ _ _ _ _ _ _ _ _ hh_nn h2le h3le (by positivity) (by positivity)
        _ _ hh_lo hh_hi (by norm_num) ?_ (by positivity);
       simp only [rM3_1, rM4_1, rM3_2, rM4_2, rM3_3, rM4_3, rM3_4, rM4_4, S_REAL_eq]; norm_num)
  · have h2m : fpMulLo (intDivFloor ((hBoundsAt 3).1 + (hBoundsAt 3).2) 2) (intDivFloor ((hBoundsAt 3).1 + (hBoundsAt 3).2) 2) = 4599569 := by rfl
    have h3m : fpMulLo 4599569 (intDivFloor ((hBoundsAt 3).1 + (hBoundsAt 3).2) 2) = 146 := by rfl
    have hr4 : fpMulHi (fpMulHi (intDivCeil (hBoundsAt 3).2 2) (intDivCeil (hBoundsAt 3).2 2))
        (fpMulHi (intDivCeil (hBoundsAt 3).2 2) (intDivCeil (hBoundsAt 3).2 2)) = 1 := by rfl
    dsimp only; rw [h2m, h3m, hr4, hm2_1, hm2_2, hm2_3, hm2_4]
    have hh_lo : (14148475504056880 : ℝ) / 4503599627370496 / 98304 ≤ π / (12288 * (2 : ℝ) ^ 3) := by norm_num; linarith
    have hh_hi : π / (12288 * (2 : ℝ) ^ 3) ≤ (14148475504056881 : ℝ) / 4503599627370496 / 98304 := by norm_num; linarith
    have hh_nn : 0 ≤ π / (12288 * (2 : ℝ) ^ 3) := by positivity
    have h2le : (4599569 : ℝ) / S_REAL ≤ (π / (12288 * (2 : ℝ) ^ 3)) ^ 2 := by
      have : ((14148475504056880 : ℝ) / 4503599627370496 / 98304) ^ 2 ≤ (π / (12288 * (2 : ℝ) ^ 3)) ^ 2 := pow_le_pow_left₀ (by norm_num) hh_lo 2
      rw [S_REAL_eq]; norm_num at this ⊢; linarith
    have h3le : (146 : ℝ) / S_REAL ≤ (π / (12288 * (2 : ℝ) ^ 3)) ^ 3 := by
      have : ((14148475504056880 : ℝ) / 4503599627370496 / 98304) ^ 3 ≤ (π / (12288 * (2 : ℝ) ^ 3)) ^ 3 := pow_le_pow_left₀ (by norm_num) hh_lo 3
      rw [S_REAL_eq]; norm_num at this ⊢; linarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (refine hslack_gen _ _ _ _ _ _ _ _ _ hh_nn h2le h3le (by positivity) (by positivity)
        _ _ hh_lo hh_hi (by norm_num) ?_ (by positivity);
       simp only [rM3_1, rM4_1, rM3_2, rM4_2, rM3_3, rM4_3, rM3_4, rM4_4, S_REAL_eq]; norm_num)

end ZhangZagierC82a
