module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ZhangZagierLB.CircleFourthDeriv


@[expose] public section

namespace ZhangZagierC82a

open Real MeasureTheory

noncomputable def antideriv1 (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  a 0 * t + 2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ)) * Real.sin ((k : ℝ) * t)

noncomputable def antideriv2 (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  a 0 * t ^ 2 / 2 - 2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 2) * Real.cos ((k : ℝ) * t)

noncomputable def antideriv3 (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  a 0 * t ^ 3 / 6 - 2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 3) * Real.sin ((k : ℝ) * t)

noncomputable def antideriv4 (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  a 0 * t ^ 4 / 24 + 2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 4) * Real.cos ((k : ℝ) * t)

private theorem hasDerivAt_mul_nat (k : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (k : ℝ) * u) (k : ℝ) t := by
  simpa using (hasDerivAt_id' t).const_mul (k : ℝ)

theorem hasDerivAt_antideriv1 (a : ℕ → ℝ) (K : ℕ) (t : ℝ) :
    HasDerivAt (antideriv1 a K) (cosineDensity a K t) t := by
  unfold antideriv1 cosineDensity
  have h0 : HasDerivAt (fun x : ℝ => a 0 * x) (a 0) t := by simpa using (hasDerivAt_id' t).const_mul (a 0)
  have hs : HasDerivAt (fun x => 2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ)) * Real.sin ((k : ℝ) * x))
      (2 * ∑ k ∈ Finset.Icc 1 K, a k * Real.cos ((k : ℝ) * t)) t := by
    refine (HasDerivAt.fun_sum fun k hk => ?_).const_mul 2
    have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    convert (hasDerivAt_mul_nat k t).sin.const_mul (a k / (k : ℝ)) using 1; field_simp [hkNe]
  exact h0.add hs

theorem hasDerivAt_antideriv2 (a : ℕ → ℝ) (K : ℕ) (t : ℝ) :
    HasDerivAt (antideriv2 a K) (antideriv1 a K t) t := by
  unfold antideriv2 antideriv1
  have h0 : HasDerivAt (fun x : ℝ => a 0 * x ^ 2 / 2) (a 0 * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul (a 0)).div_const 2 using 1; ring
  have hs : HasDerivAt (fun x => 2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 2) * Real.cos ((k : ℝ) * x))
      (-(2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ)) * Real.sin ((k : ℝ) * t))) t := by
    have hsum : HasDerivAt (fun x => ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 2) * Real.cos ((k : ℝ) * x))
        (∑ k ∈ Finset.Icc 1 K, -((a k / (k : ℝ)) * Real.sin ((k : ℝ) * t))) t := by
      refine HasDerivAt.fun_sum fun k hk => ?_
      have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      convert (hasDerivAt_mul_nat k t).cos.const_mul (a k / (k : ℝ) ^ 2) using 1; field_simp [hkNe]
    convert hsum.const_mul 2 using 1; rw [Finset.sum_neg_distrib]; ring
  convert h0.sub hs using 1; ring

theorem hasDerivAt_antideriv3 (a : ℕ → ℝ) (K : ℕ) (t : ℝ) :
    HasDerivAt (antideriv3 a K) (antideriv2 a K t) t := by
  unfold antideriv3 antideriv2
  have h0 : HasDerivAt (fun x : ℝ => a 0 * x ^ 3 / 6) (a 0 * t ^ 2 / 2) t := by
    convert ((hasDerivAt_pow 3 t).const_mul (a 0)).div_const 6 using 1; ring
  have hs : HasDerivAt (fun x => 2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 3) * Real.sin ((k : ℝ) * x))
      (2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 2) * Real.cos ((k : ℝ) * t)) t := by
    refine (HasDerivAt.fun_sum fun k hk => ?_).const_mul 2
    have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    convert (hasDerivAt_mul_nat k t).sin.const_mul (a k / (k : ℝ) ^ 3) using 1; field_simp [hkNe]
  exact h0.sub hs

theorem hasDerivAt_antideriv4 (a : ℕ → ℝ) (K : ℕ) (t : ℝ) :
    HasDerivAt (antideriv4 a K) (antideriv3 a K t) t := by
  unfold antideriv4 antideriv3
  have h0 : HasDerivAt (fun x : ℝ => a 0 * x ^ 4 / 24) (a 0 * t ^ 3 / 6) t := by
    convert ((hasDerivAt_pow 4 t).const_mul (a 0)).div_const 24 using 1; ring
  have hs : HasDerivAt (fun x => 2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 4) * Real.cos ((k : ℝ) * x))
      (-(2 * ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 3) * Real.sin ((k : ℝ) * t))) t := by
    have hsum : HasDerivAt (fun x => ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ) ^ 4) * Real.cos ((k : ℝ) * x))
        (∑ k ∈ Finset.Icc 1 K, -((a k / (k : ℝ) ^ 3) * Real.sin ((k : ℝ) * t))) t := by
      refine HasDerivAt.fun_sum fun k hk => ?_
      have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      convert (hasDerivAt_mul_nat k t).cos.const_mul (a k / (k : ℝ) ^ 4) using 1; field_simp [hkNe]
    convert hsum.const_mul 2 using 1; rw [Finset.sum_neg_distrib]; ring
  convert h0.add hs using 1

theorem integral_cosineDensity_mul_hermiteCubic (a : ℕ → ℝ) (K : ℕ) {x0 x1 : ℝ} (h01 : x0 < x1)
    (y0 y1 d0 d1 : ℝ) :
    ∫ t in x0..x1, cosineDensity a K t * hermiteCubic x0 x1 y0 y1 d0 d1 t =
      (antideriv1 a K x1 * y1 - antideriv1 a K x0 * y0) -
      (antideriv2 a K x1 * d1 - antideriv2 a K x0 * d0) +
      (antideriv3 a K x1 * hermiteCubicD2 x0 x1 y0 y1 d0 d1 x1 -
       antideriv3 a K x0 * hermiteCubicD2 x0 x1 y0 y1 d0 d1 x0) -
      (antideriv4 a K x1 - antideriv4 a K x0) * hermiteCubicD3 x0 x1 y0 y1 d0 d1 := by
  let P : ℝ → ℝ := fun t =>
    antideriv1 a K t * hermiteCubic x0 x1 y0 y1 d0 d1 t -
    antideriv2 a K t * hermiteCubicD1 x0 x1 y0 y1 d0 d1 t +
    antideriv3 a K t * hermiteCubicD2 x0 x1 y0 y1 d0 d1 t -
    antideriv4 a K t * hermiteCubicD3 x0 x1 y0 y1 d0 d1
  have hP : ∀ t, HasDerivAt P (cosineDensity a K t * hermiteCubic x0 x1 y0 y1 d0 d1 t) t := fun t => by
    have h1 := (hasDerivAt_antideriv1 a K t).mul (hasDerivAt_hermiteCubic h01 y0 y1 d0 d1 t)
    have h2 := (hasDerivAt_antideriv2 a K t).mul (hasDerivAt_hermiteCubicD1 h01 y0 y1 d0 d1 t)
    have h3 := (hasDerivAt_antideriv3 a K t).mul (hasDerivAt_hermiteCubicD2 h01 y0 y1 d0 d1 t)
    have h4 := (hasDerivAt_antideriv4 a K t).mul (hasDerivAt_const t (hermiteCubicD3 x0 x1 y0 y1 d0 d1))
    convert ((h1.sub h2).add h3).sub h4 using 1; ring
  have hcH : Continuous (hermiteCubic x0 x1 y0 y1 d0 d1) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_hermiteCubic h01 y0 y1 d0 d1 t).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hP t)
    (((continuous_cosineDensity a K).mul hcH).intervalIntegrable x0 x1)]
  dsimp only [P]
  rw [hermiteCubic_left h01, hermiteCubic_right h01, hermiteCubicD1_left h01, hermiteCubicD1_right h01]
  ring

theorem integral_sq_cosineDensity (a : ℕ → ℝ) (K : ℕ) :
    ∫ t in (0 : ℝ)..π, (cosineDensity a K t) ^ 2 =
      π * (a 0 ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 K, a k ^ 2) := by
  have hcosPi : ∀ m : ℕ, 1 ≤ m → ∫ t in (0 : ℝ)..π, Real.cos ((m : ℝ) * t) = 0 := fun m hm => by
    have hmNe : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : ∀ t, HasDerivAt (fun x => Real.sin ((m : ℝ) * x) / (m : ℝ)) (Real.cos ((m : ℝ) * t)) t :=
      fun t => by convert (hasDerivAt_mul_nat m t).sin.div_const (m : ℝ) using 1; field_simp [hmNe]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp [Real.sin_nat_mul_pi]
  have hcosProd : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ∫ t in (0 : ℝ)..π, Real.cos ((m : ℝ) * t) * Real.cos ((n : ℝ) * t) = if m = n then π / 2 else 0 := by
    intro m n hm hn
    simp_rw [show ∀ t, Real.cos ((m : ℝ) * t) * Real.cos ((n : ℝ) * t) =
      (Real.cos (((m + n : ℕ) : ℝ) * t) + Real.cos (((m : ℝ) - (n : ℝ)) * t)) / 2 from fun t => by
      push_cast; rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring, intervalIntegral.integral_div]
    have hi1 : IntervalIntegrable (fun t => Real.cos (((m + n : ℕ) : ℝ) * t)) volume 0 π :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => Real.cos (((m : ℝ) - (n : ℝ)) * t)) volume 0 π :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, hcosPi (m + n) (by omega), zero_add]
    split_ifs with hmn
    · subst hmn; simp
    · have hdiffNe : (m : ℝ) - (n : ℝ) ≠ 0 := fun h0 => hmn (by exact_mod_cast sub_eq_zero.mp h0)
      have hd : ∀ t, HasDerivAt (fun x => Real.sin (((m : ℝ) - (n : ℝ)) * x) / ((m : ℝ) - (n : ℝ)))
          (Real.cos (((m : ℝ) - (n : ℝ)) * t)) t := fun t => by
        have hmx : HasDerivAt (fun u : ℝ => ((m : ℝ) - (n : ℝ)) * u) ((m : ℝ) - (n : ℝ)) t := by
          simpa using (hasDerivAt_id' t).const_mul ((m : ℝ) - (n : ℝ))
        convert hmx.sin.div_const ((m : ℝ) - (n : ℝ)) using 1; field_simp [hdiffNe]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi2]
      have hsinPi : Real.sin (((m : ℝ) - (n : ℝ)) * π) = 0 := by
        rw [show ((m : ℝ) - (n : ℝ)) * π = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * π by push_cast; ring]
        exact Real.sin_int_mul_pi _
      simp [hsinPi]
  have hexp : ∀ t : ℝ, (cosineDensity a K t) ^ 2 =
      a 0 ^ 2 + 4 * a 0 * ∑ k ∈ Finset.Icc 1 K, a k * Real.cos ((k : ℝ) * t) +
      4 * ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 K,
        (a k * a j) * (Real.cos ((k : ℝ) * t) * Real.cos ((j : ℝ) * t)) := fun t => by
    unfold cosineDensity
    have hsq : (∑ k ∈ Finset.Icc 1 K, a k * Real.cos ((k : ℝ) * t)) ^ 2 =
        ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 K,
          (a k * a j) * (Real.cos ((k : ℝ) * t) * Real.cos ((j : ℝ) * t)) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    linear_combination 4 * hsq
  simp_rw [hexp]
  have hiB : IntervalIntegrable (fun t => 4 * a 0 * ∑ k ∈ Finset.Icc 1 K, a k * Real.cos ((k : ℝ) * t)) volume 0 π :=
    (by fun_prop : Continuous _).intervalIntegrable 0 π
  have hiC : IntervalIntegrable (fun t => 4 * ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 K,
      (a k * a j) * (Real.cos ((k : ℝ) * t) * Real.cos ((j : ℝ) * t))) volume 0 π :=
    (by fun_prop : Continuous _).intervalIntegrable 0 π
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hiB) hiC,
    intervalIntegral.integral_add intervalIntegrable_const hiB,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hmid0 : ∫ t in (0 : ℝ)..π, ∑ k ∈ Finset.Icc 1 K, a k * Real.cos ((k : ℝ) * t) = 0 := by
    rw [intervalIntegral_finset_sum _ _ _ _ fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
    exact Finset.sum_eq_zero fun k hk => by
      rw [intervalIntegral.integral_const_mul, hcosPi k (Finset.mem_Icc.mp hk).1, mul_zero]
  have hquad : ∫ t in (0 : ℝ)..π, ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 K,
      (a k * a j) * (Real.cos ((k : ℝ) * t) * Real.cos ((j : ℝ) * t)) =
      (π / 2) * ∑ k ∈ Finset.Icc 1 K, a k ^ 2 := by
    rw [intervalIntegral_finset_sum _ _ _ _ fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [intervalIntegral_finset_sum _ _ _ _ fun j _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
    have hinner : ∑ j ∈ Finset.Icc 1 K, ∫ t in (0 : ℝ)..π,
        (a k * a j) * (Real.cos ((k : ℝ) * t) * Real.cos ((j : ℝ) * t)) =
        ∑ j ∈ Finset.Icc 1 K, if k = j then (a k * a j) * (π / 2) else 0 :=
      Finset.sum_congr rfl fun j hj => by
        rw [intervalIntegral.integral_const_mul, hcosProd k j (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hj).1]
        split_ifs <;> ring
    rw [hinner, Finset.sum_ite_eq]; simp only [hk, ↓reduceIte]; ring
  rw [hmid0, hquad]; ring

theorem abs_integral_cosineDensity_mul_err_le (a : ℕ → ℝ) (K : ℕ) {e : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (heInt : IntervalIntegrable (fun t => cosineDensity a K t * e t) volume 0 π)
    (heBd : ∀ t ∈ Set.Icc (0 : ℝ) π, |e t| ≤ ε) :
    |∫ t in (0 : ℝ)..π, cosineDensity a K t * e t| ≤
      π * Real.sqrt (a 0 ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 K, a k ^ 2) * ε := by
  set N2 : ℝ := a 0 ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 K, a k ^ 2
  have hN2Nn : 0 ≤ N2 := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hD2Int : IntervalIntegrable (fun t => (cosineDensity a K t) ^ 2) volume 0 π :=
    ((continuous_cosineDensity a K).pow 2).intervalIntegrable 0 π
  have hlam : ∀ lam : ℝ, 0 < lam →
      |∫ t in (0 : ℝ)..π, cosineDensity a K t * e t| ≤ (π * N2 / lam + π * lam * ε ^ 2) / 2 := by
    intro lam hlamPos
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) π,
        |cosineDensity a K t * e t| ≤ ((cosineDensity a K t) ^ 2 / lam + lam * ε ^ 2) / 2 := fun t ht => by
      have h1 : |cosineDensity a K t| * ε ≤ ((cosineDensity a K t) ^ 2 / lam + lam * ε ^ 2) / 2 := by
        have hsqPos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlamPos
        have hexp : (|cosineDensity a K t| / Real.sqrt lam - Real.sqrt lam * ε) ^ 2 =
            (cosineDensity a K t) ^ 2 / lam - 2 * |cosineDensity a K t| * ε + lam * ε ^ 2 := by
          rw [sub_sq, div_pow, mul_pow, sq_abs, Real.sq_sqrt hlamPos.le]; field_simp [hsqPos.ne']
        linarith [sq_nonneg (|cosineDensity a K t| / Real.sqrt lam - Real.sqrt lam * ε)]
      calc |cosineDensity a K t * e t| = |cosineDensity a K t| * |e t| := abs_mul _ _
        _ ≤ |cosineDensity a K t| * ε := mul_le_mul_of_nonneg_left (heBd t ht) (abs_nonneg _)
        _ ≤ ((cosineDensity a K t) ^ 2 / lam + lam * ε ^ 2) / 2 := h1
    have hmajInt : IntervalIntegrable (fun t => ((cosineDensity a K t) ^ 2 / lam + lam * ε ^ 2) / 2) volume 0 π :=
      ((hD2Int.div_const lam).add intervalIntegrable_const).div_const 2
    have habsLe : |∫ t in (0 : ℝ)..π, cosineDensity a K t * e t| ≤
        ∫ t in (0 : ℝ)..π, ((cosineDensity a K t) ^ 2 / lam + lam * ε ^ 2) / 2 := by
      rw [abs_le]
      constructor
      · have hle := intervalIntegral.integral_mono_on Real.pi_pos.le
          (show IntervalIntegrable (fun t => -(((cosineDensity a K t) ^ 2 / lam + lam * ε ^ 2) / 2)) volume 0 π from hmajInt.neg)
          heInt fun t ht => by linarith [(abs_le.mp (hpt t ht)).1]
        rw [intervalIntegral.integral_neg] at hle; linarith
      · exact intervalIntegral.integral_mono_on Real.pi_pos.le heInt hmajInt fun t ht => (abs_le.mp (hpt t ht)).2
    have hmajVal : ∫ t in (0 : ℝ)..π, ((cosineDensity a K t) ^ 2 / lam + lam * ε ^ 2) / 2 =
        (π * N2 / lam + π * lam * ε ^ 2) / 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hD2Int.div_const lam) intervalIntegrable_const,
        intervalIntegral.integral_div, integral_sq_cosineDensity, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    linarith
  by_cases hε0 : ε = 0
  · subst hε0
    have hint0 : ∫ t in (0 : ℝ)..π, cosineDensity a K t * e t = 0 := by
      have hc : ∫ t in (0 : ℝ)..π, cosineDensity a K t * e t = ∫ _ in (0 : ℝ)..π, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le Real.pi_pos.le] at ht
          simp [abs_nonpos_iff.mp (heBd t ht)]
      rw [hc]; simp
    rw [hint0]; simp
  by_cases hN0 : N2 = 0
  · rw [hN0, Real.sqrt_zero, mul_zero, zero_mul]
    by_contra hpos; push Not at hpos
    have hεPos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
    have h := hlam (|∫ t in (0 : ℝ)..π, cosineDensity a K t * e t| / (π * ε ^ 2)) (by positivity)
    rw [hN0, mul_zero, zero_div, zero_add] at h
    have hsimp : π * (|∫ t in (0 : ℝ)..π, cosineDensity a K t * e t| / (π * ε ^ 2)) * ε ^ 2 / 2 =
        |∫ t in (0 : ℝ)..π, cosineDensity a K t * e t| / 2 := by field_simp [Real.pi_ne_zero, hεPos.ne']
    linarith
  · have hεPos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
    have hN2Pos : 0 < N2 := lt_of_le_of_ne hN2Nn (Ne.symm hN0)
    have h := hlam (Real.sqrt N2 / ε) (div_pos (Real.sqrt_pos.mpr hN2Pos) hεPos)
    have hsimp : (π * N2 / (Real.sqrt N2 / ε) + π * (Real.sqrt N2 / ε) * ε ^ 2) / 2 =
        π * Real.sqrt N2 * ε := by
      have hsq : Real.sqrt N2 * Real.sqrt N2 = N2 := Real.mul_self_sqrt hN2Nn
      field_simp [(Real.sqrt_pos.mpr hN2Pos).ne', hεPos.ne']; nlinarith
    linarith

end ZhangZagierC82a
