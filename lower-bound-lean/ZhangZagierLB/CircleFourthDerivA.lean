module

public import ZhangZagierLB.HermiteCubic


@[expose] public section

namespace ZhangZagierC82a

open Real Complex

noncomputable def p1Cos (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, (a k / (k : ℝ)) * Real.cos ((k : ℝ) * t)

noncomputable def p1CosD1 (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, -(a k) * Real.sin ((k : ℝ) * t)

theorem trigPoly_circleMap_re_eq_p1Cos (a : ℕ → ℝ) (K : ℕ) (t : ℝ) :
    (trigPoly a K (circleMap 0 1 t)).re = p1Cos a K t := by
  unfold trigPoly p1Cos; rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; congr 1
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
  rw [show (k : ℂ) * ((t : ℂ) * Complex.I) = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re,
    Complex.sin_ofReal_im, neg_zero, add_zero]

theorem p1Cos_hermite_err (a : ℕ → ℝ) (K : ℕ) {x0 x1 : ℝ} (h01 : x0 < x1)
    {t : ℝ} (ht1 : x0 ≤ t) (ht2 : t ≤ x1) :
    |p1Cos a K t - hermiteCubic x0 x1 (p1Cos a K x0) (p1Cos a K x1)
        (p1CosD1 a K x0) (p1CosD1 a K x1) t| ≤
      (∑ k ∈ Finset.Icc 1 K, |a k| * (k : ℝ) ^ 3) * (x1 - x0) ^ 4 / 384 := by
  let f2 : ℝ → ℝ := fun x => ∑ k ∈ Finset.Icc 1 K, -(a k) * (k : ℝ) * Real.cos ((k : ℝ) * x)
  let f3 : ℝ → ℝ := fun x => ∑ k ∈ Finset.Icc 1 K, (a k) * (k : ℝ) ^ 2 * Real.sin ((k : ℝ) * x)
  let f4 : ℝ → ℝ := fun x => ∑ k ∈ Finset.Icc 1 K, (a k) * (k : ℝ) ^ 3 * Real.cos ((k : ℝ) * x)
  have hlin : ∀ (k : ℕ) (x : ℝ), HasDerivAt (fun u : ℝ => (k : ℝ) * u) (k : ℝ) x := fun k x => by
    simpa using (hasDerivAt_id' x).const_mul (k : ℝ)
  refine hermite_remainder h01 (Finset.sum_nonneg fun _ _ => by positivity)
    (f1 := p1CosD1 a K) (f2 := f2) (f3 := f3) (f4 := f4) ?_ ?_ ?_ ?_ ?_ ht1 ht2
  · intro x _; unfold p1Cos p1CosD1
    refine HasDerivAt.fun_sum fun k hk => ?_
    have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    convert (hlin k x).cos.const_mul (a k / (k : ℝ)) using 1; field_simp [hkNe]
  · intro x _; unfold p1CosD1
    exact HasDerivAt.fun_sum fun k _ => by convert (hlin k x).sin.const_mul (-(a k)) using 1; ring
  · intro x _
    exact HasDerivAt.fun_sum fun k _ => by convert (hlin k x).cos.const_mul (-(a k) * (k : ℝ)) using 1; ring
  · intro x _
    exact HasDerivAt.fun_sum fun k _ => by convert (hlin k x).sin.const_mul ((a k) * (k : ℝ) ^ 2) using 1; ring
  · intro x _
    calc |f4 x| ≤ ∑ k ∈ Finset.Icc 1 K, |(a k) * (k : ℝ) ^ 3 * Real.cos ((k : ℝ) * x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K, |a k| * (k : ℝ) ^ 3 :=
          Finset.sum_le_sum fun k _ => by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ 3)]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)


theorem norm_one_sub_circleMap_eq {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ π) :
    ‖(1 : ℂ) - circleMap 0 1 t‖ = 2 * Real.sin (t / 2) := by
  have hsinNn : 0 ≤ Real.sin (t / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq : ‖(1 : ℂ) - circleMap 0 1 t‖ ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re,
      Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.mul_I_re,
      Complex.mul_I_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, neg_zero, add_zero, zero_add]
    have hcosHalf : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (t / 2); rw [show 2 * (t / 2) = t by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
    nlinarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg ((1 : ℂ) - circleMap 0 1 t)]

theorem norm_one_sub_circleMap_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ π / 3) :
    ‖(1 : ℂ) - circleMap 0 1 t‖ ≤ 1 := by
  rw [norm_one_sub_circleMap_eq ht0 (by linarith [Real.pi_pos])]
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (x := t / 2) (y := π / 6)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.sin_pi_div_six] at hm; linarith

theorem one_le_norm_one_sub_circleMap {t : ℝ} (ht3 : π / 3 ≤ t) (htpi : t ≤ π) :
    1 ≤ ‖(1 : ℂ) - circleMap 0 1 t‖ := by
  rw [norm_one_sub_circleMap_eq (by linarith [Real.pi_pos]) htpi]
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := t / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.sin_pi_div_six] at hm; linarith

noncomputable def p2In (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  (trigPoly a K (1 - circleMap 0 1 t)).re

noncomputable def p2InD1 (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 K, (a k : ℂ) * (-Complex.I * circleMap 0 1 t) * (1 - circleMap 0 1 t) ^ (k - 1)).re

noncomputable def p2Out (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  (trigPoly a K ((1 - circleMap 0 1 t)⁻¹)).re

noncomputable def p2OutD1 (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 K, (a k : ℂ) * (Complex.I * circleMap 0 1 t) * ((1 - circleMap 0 1 t)⁻¹) ^ (k + 1)).re

theorem unitCirclePot_one_sub_in (a : ℕ → ℝ) (K : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ π / 3) :
    unitCirclePot a K (1 - circleMap 0 1 t) = -p2In a K t := by
  unfold unitCirclePot p2In circleReflect Real.posLog
  have hle := norm_one_sub_circleMap_le_one ht0 ht3
  simp only [hle, ↓reduceIte]
  rw [max_eq_left (Real.log_nonpos (norm_nonneg _) hle)]; ring

theorem unitCirclePot_one_sub_out (a : ℕ → ℝ) (K : ℕ) {t : ℝ} (ht3 : π / 3 ≤ t) (htpi : t ≤ π) :
    unitCirclePot a K (1 - circleMap 0 1 t) = a 0 * Real.log (2 * Real.sin (t / 2)) - p2Out a K t := by
  unfold unitCirclePot p2Out Real.posLog
  have hge := one_le_norm_one_sub_circleMap ht3 htpi
  rw [max_eq_right (Real.log_nonneg hge), norm_one_sub_circleMap_eq (by linarith [Real.pi_pos]) htpi]
  congr 1; unfold trigPoly; rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, zero_mul, sub_zero, sub_zero]
  congr 1
  rcases eq_or_lt_of_le hge with heq | hlt
  · unfold circleReflect; simp only [heq.symm.le, ↓reduceIte]
    have hconj : (1 - circleMap 0 1 t)⁻¹ = starRingEnd ℂ (1 - circleMap 0 1 t) := by
      have hmul : (1 - circleMap 0 1 t) * starRingEnd ℂ (1 - circleMap 0 1 t) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← heq]; norm_num
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    rw [hconj, ← map_pow (starRingEnd ℂ), Complex.conj_re]
  · exact re_pow_circleReflect_eq_inv hlt k

theorem hasDerivAt_circleMap_unit (t : ℝ) :
    HasDerivAt (fun x : ℝ => circleMap (0 : ℂ) 1 x) (Complex.I * circleMap 0 1 t) t := by
  convert hasDerivAt_circleMap (0 : ℂ) 1 t using 1; ring

theorem hasDerivAt_re_comp {g : ℝ → ℂ} {c : ℂ} {x : ℝ} (h : HasDerivAt g c x) :
    HasDerivAt (fun y => (g y).re) c.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

theorem norm_monomial_le {Z W : ℂ} (hZ : ‖Z‖ = 1) (hW : ‖W‖ ≤ 1)
    (c : ℝ) (hc : 0 ≤ c) (p q : ℕ) : ‖(c : ℂ) * Z ^ p * W ^ q‖ ≤ c := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, norm_pow, hZ, one_pow, mul_one,
    norm_pow]
  exact mul_le_of_le_one_right hc (pow_le_one₀ (norm_nonneg _) hW)

theorem p2In_hermite_err (a : ℕ → ℝ) (K : ℕ) {x0 x1 : ℝ}
    (hx0 : 0 ≤ x0) (h01 : x0 < x1) (hx1 : x1 ≤ π / 3)
    {t : ℝ} (ht1 : x0 ≤ t) (ht2 : t ≤ x1) :
    |p2In a K t - hermiteCubic x0 x1 (p2In a K x0) (p2In a K x1)
        (p2InD1 a K x0) (p2InD1 a K x1) t| ≤
      (∑ k ∈ Finset.Icc 1 K, |a k| * (k : ℝ) ^ 3) * (x1 - x0) ^ 4 / 384 := by
  let Z : ℝ → ℂ := fun x => circleMap 0 1 x
  let U : ℝ → ℂ := fun x => 1 - circleMap 0 1 x
  have hU : ∀ x, HasDerivAt U (-Complex.I * Z x) x := fun x => by
    convert (hasDerivAt_const x (1 : ℂ)).sub (hasDerivAt_circleMap_unit x) using 1; ring
  have hZU : ∀ (p q : ℕ) (x : ℝ), HasDerivAt (fun y => Z y ^ p * U y ^ q)
      (Complex.I * (p : ℂ) * Z x ^ p * U x ^ q -
        (if q = 0 then 0 else Complex.I * (q : ℂ) * Z x ^ (p + 1) * U x ^ (q - 1))) x := by
    intro p q x
    have hp : HasDerivAt (fun y => Z y ^ p) (Complex.I * (p : ℂ) * Z x ^ p) x := by
      convert (hasDerivAt_circleMap_unit x).pow p using 1
      cases p with | zero => simp | succ p' => simp only [Nat.add_sub_cancel, pow_succ]; ring
    convert hp.mul ((hU x).pow q) using 1
    cases q with | zero => simp | succ q' => simp [pow_succ]; ring
  let G1 : ℕ → ℝ → ℂ := fun k x => -Complex.I * Z x * U x ^ (k - 1)
  let G2 : ℕ → ℝ → ℂ := fun k x => Z x * U x ^ (k - 1) - ((k - 1 : ℕ) : ℂ) * Z x ^ 2 * U x ^ (k - 2)
  let G3 : ℕ → ℝ → ℂ := fun k x =>
    Complex.I * Z x * U x ^ (k - 1) - 3 * Complex.I * ((k - 1 : ℕ) : ℂ) * Z x ^ 2 * U x ^ (k - 2) +
    Complex.I * ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * Z x ^ 3 * U x ^ (k - 3)
  let G4 : ℕ → ℝ → ℂ := fun k x =>
    -(Z x * U x ^ (k - 1)) + 7 * ((k - 1 : ℕ) : ℂ) * Z x ^ 2 * U x ^ (k - 2) -
    6 * ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * Z x ^ 3 * U x ^ (k - 3) +
    ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * ((k - 3 : ℕ) : ℂ) * Z x ^ 4 * U x ^ (k - 4)
  have hG1 : ∀ (k : ℕ), 1 ≤ k → ∀ x, HasDerivAt (fun y => ((k : ℝ) : ℂ)⁻¹ * U y ^ k) (G1 k x) x := fun k hk x => by
    have hkNe : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    convert ((hU x).pow k).const_mul ((k : ℝ) : ℂ)⁻¹ using 1; dsimp [G1]; field_simp [hkNe]
  have hG2 : ∀ k ≥ 1, ∀ x, HasDerivAt (G1 k) (G2 k x) x := fun k hk x => by
    have h := (hZU 1 (k - 1) x).const_mul (-Complex.I)
    rw [show (fun y => -Complex.I * (Z y ^ 1 * U y ^ (k - 1))) = G1 k by ext y; dsimp [G1]; ring] at h
    convert h using 1; dsimp [G2]
    by_cases h1 : k - 1 = 0
    · simp [h1]; ring_nf; rw [Complex.I_sq]; ring
    · simp [h1, show k - 1 - 1 = k - 2 by omega]; ring_nf; rw [Complex.I_sq]; ring
  have hG3 : ∀ k ≥ 1, ∀ x, HasDerivAt (G2 k) (G3 k x) x := fun k hk x => by
    rw [show G2 k = fun y => Z y ^ 1 * U y ^ (k - 1) - ((k - 1 : ℕ) : ℂ) * (Z y ^ 2 * U y ^ (k - 2)) by
      ext y; dsimp [G2]; ring]
    convert (hZU 1 (k - 1) x).sub ((hZU 2 (k - 2) x).const_mul ((k - 1 : ℕ) : ℂ)) using 1
    by_cases hk1 : k = 1
    · subst hk1; simp [G3]
    by_cases hk2 : k = 2
    · subst hk2; simp [G3]; ring
    · simp [G3, show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega,
        show k - 1 - 1 = k - 2 by omega, show k - 2 - 1 = k - 3 by omega]; ring
  have hG4 : ∀ k ≥ 1, ∀ x, HasDerivAt (G3 k) (G4 k x) x := fun k hk x => by
    rw [show G3 k = fun y => Complex.I * (Z y ^ 1 * U y ^ (k - 1)) -
        3 * Complex.I * ((k - 1 : ℕ) : ℂ) * (Z y ^ 2 * U y ^ (k - 2)) +
        Complex.I * ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * (Z y ^ 3 * U y ^ (k - 3)) by
      ext y; dsimp [G3]; ring]
    convert (((hZU 1 (k - 1) x).const_mul Complex.I).sub
      ((hZU 2 (k - 2) x).const_mul (3 * Complex.I * ((k - 1 : ℕ) : ℂ)))).add
      ((hZU 3 (k - 3) x).const_mul (Complex.I * ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ))) using 1
    dsimp [G4]
    by_cases hk1 : k = 1
    · subst hk1; simp; ring_nf; rw [Complex.I_sq]; ring
    by_cases hk2 : k = 2
    · subst hk2; simp; ring_nf; rw [Complex.I_sq]; ring
    by_cases hk3 : k = 3
    · subst hk3; simp; ring_nf; rw [Complex.I_sq]; ring
    · simp [show k - 1 ≠ 0 by omega, show k - 2 ≠ 0 by omega, show k - 3 ≠ 0 by omega,
        show k - 1 - 1 = k - 2 by omega, show k - 2 - 1 = k - 3 by omega,
        show k - 3 - 1 = k - 4 by omega]
      ring_nf; rw [Complex.I_sq]; ring
  have hG4Norm : ∀ k ≥ 1, ∀ x ∈ Set.Ioo x0 x1, ‖G4 k x‖ ≤ (k : ℝ) ^ 3 := by
    intro k hk x hx
    have hZn : ‖Z x‖ = 1 := by simp [Z, circleMap]
    have hUn : ‖U x‖ ≤ 1 := norm_one_sub_circleMap_le_one (le_trans hx0 hx.1.le) (le_trans hx.2.le hx1)
    have hn1 : ‖-(Z x * U x ^ (k - 1))‖ ≤ 1 := by
      rw [norm_neg, norm_mul, hZn, one_mul, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hUn
    have hn2 : ‖7 * ((k - 1 : ℕ) : ℂ) * Z x ^ 2 * U x ^ (k - 2)‖ ≤ 7 * ((k - 1 : ℕ) : ℝ) := by
      rw [show (7 : ℂ) * ((k - 1 : ℕ) : ℂ) = ((7 * ((k - 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring]
      exact norm_monomial_le hZn hUn _ (by positivity) 2 (k - 2)
    have hn3 : ‖6 * ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * Z x ^ 3 * U x ^ (k - 3)‖ ≤
        6 * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) := by
      rw [show (6 : ℂ) * ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) =
        ((6 * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring]
      exact norm_monomial_le hZn hUn _ (by positivity) 3 (k - 3)
    have hn4 : ‖((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * ((k - 3 : ℕ) : ℂ) * Z x ^ 4 * U x ^ (k - 4)‖ ≤
        ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) * ((k - 3 : ℕ) : ℝ) := by
      rw [show ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * ((k - 3 : ℕ) : ℂ) =
        ((((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) * ((k - 3 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring]
      exact norm_monomial_le hZn hUn _ (by positivity) 4 (k - 4)
    have htri : ‖G4 k x‖ ≤ 1 + 7 * ((k - 1 : ℕ) : ℝ) +
        6 * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) +
        ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) * ((k - 3 : ℕ) : ℝ) := by
      dsimp [G4]
      have ha := norm_add_le (-(Z x * U x ^ (k - 1)) + 7 * ((k - 1 : ℕ) : ℂ) * Z x ^ 2 * U x ^ (k - 2) -
        6 * ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * Z x ^ 3 * U x ^ (k - 3))
        (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * ((k - 3 : ℕ) : ℂ) * Z x ^ 4 * U x ^ (k - 4))
      have hb := norm_sub_le (-(Z x * U x ^ (k - 1)) + 7 * ((k - 1 : ℕ) : ℂ) * Z x ^ 2 * U x ^ (k - 2))
        (6 * ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * Z x ^ 3 * U x ^ (k - 3))
      have hc := norm_add_le (-(Z x * U x ^ (k - 1))) (7 * ((k - 1 : ℕ) : ℂ) * Z x ^ 2 * U x ^ (k - 2))
      linarith
    have hstirling : 1 + 7 * ((k - 1 : ℕ) : ℝ) + 6 * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) +
        ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) * ((k - 3 : ℕ) : ℝ) = (k : ℝ) ^ 3 := by
      by_cases hk1 : k = 1; · subst hk1; norm_num
      by_cases hk2 : k = 2; · subst hk2; norm_num
      by_cases hk3 : k = 3; · subst hk3; norm_num
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    linarith
  let F2 : ℝ → ℝ := fun x => (∑ k ∈ Finset.Icc 1 K, (a k : ℂ) * G2 k x).re
  let F3 : ℝ → ℝ := fun x => (∑ k ∈ Finset.Icc 1 K, (a k : ℂ) * G3 k x).re
  let F4 : ℝ → ℝ := fun x => (∑ k ∈ Finset.Icc 1 K, (a k : ℂ) * G4 k x).re
  refine hermite_remainder h01 (Finset.sum_nonneg fun _ _ => by positivity)
    (f1 := p2InD1 a K) (f2 := F2) (f3 := F3) (f4 := F4) ?_ ?_ ?_ ?_ ?_ ht1 ht2
  · intro x _
    have hsum : HasDerivAt (fun y => trigPoly a K (1 - circleMap 0 1 y))
        (∑ k ∈ Finset.Icc 1 K, (a k : ℂ) * G1 k x) x := by
      unfold trigPoly
      refine HasDerivAt.fun_sum fun k hk => ?_
      have hterm := (hG1 k (Finset.mem_Icc.mp hk).1 x).const_mul (a k : ℂ)
      have hfeq : (fun y => ((a k / (k : ℝ) : ℝ) : ℂ) * (1 - circleMap 0 1 y) ^ k) =
          (fun y => (a k : ℂ) * (((k : ℝ) : ℂ)⁻¹ * U y ^ k)) := by
        ext y; dsimp only [U]; push_cast; rw [div_eq_mul_inv]; ring
      rw [hfeq]; exact hterm
    unfold p2In; convert hasDerivAt_re_comp hsum using 1; unfold p2InD1
    congr 1; exact Finset.sum_congr rfl fun k _ => by dsimp [G1, Z, U]; ring
  · intro x _
    refine hasDerivAt_re_comp (HasDerivAt.fun_sum fun k hk => ?_)
    convert (hG2 k (Finset.mem_Icc.mp hk).1 x).const_mul (a k : ℂ) using 1
    ext y; dsimp [G1, Z, U]; ring
  · intro x _
    exact hasDerivAt_re_comp (HasDerivAt.fun_sum fun k hk => (hG3 k (Finset.mem_Icc.mp hk).1 x).const_mul (a k : ℂ))
  · intro x _
    exact hasDerivAt_re_comp (HasDerivAt.fun_sum fun k hk => (hG4 k (Finset.mem_Icc.mp hk).1 x).const_mul (a k : ℂ))
  · intro x hx
    calc |F4 x| ≤ ∑ k ∈ Finset.Icc 1 K, ‖(a k : ℂ) * G4 k x‖ :=
          le_trans (Complex.abs_re_le_norm _) (norm_sum_le _ _)
      _ ≤ ∑ k ∈ Finset.Icc 1 K, |a k| * (k : ℝ) ^ 3 :=
          Finset.sum_le_sum fun k hk => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hG4Norm k (Finset.mem_Icc.mp hk).1 x hx) (abs_nonneg _)

end ZhangZagierC82a
