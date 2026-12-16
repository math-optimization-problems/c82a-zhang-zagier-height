module

public import ZhangZagierLB.CircleFourthDerivA
import ZhangZagierLB.EstrinCoreSoundB


@[expose] public section

namespace ZhangZagierC82a

open Real Complex

theorem p2Out_hermite_err (a : ℕ → ℝ) (K : ℕ) {x0 x1 : ℝ}
    (hx0 : π / 3 ≤ x0) (h01 : x0 < x1) (hx1 : x1 ≤ π)
    {t : ℝ} (ht1 : x0 ≤ t) (ht2 : t ≤ x1) :
    |p2Out a K t - hermiteCubic x0 x1 (p2Out a K x0) (p2Out a K x1)
        (p2OutD1 a K x0) (p2OutD1 a K x1) t| ≤
      (∑ k ∈ Finset.Icc 1 K, |a k| * ((k : ℝ) ^ 3 + 12 * (k : ℝ) ^ 2 + 37 * (k : ℝ) + 26)) *
        (x1 - x0) ^ 4 / 384 := by
  let Z : ℝ → ℂ := fun x => circleMap 0 1 x
  let Q : ℝ → ℂ := fun x => (1 - circleMap 0 1 x)⁻¹
  have h1mNe : ∀ x ∈ Set.Icc x0 x1, (1 : ℂ) - Z x ≠ 0 := fun x hx =>
    norm_pos_iff.mp (by linarith [one_le_norm_one_sub_circleMap (le_trans hx0 hx.1) (le_trans hx.2 hx1)])
  have hQ : ∀ x ∈ Set.Icc x0 x1, HasDerivAt Q (Complex.I * Z x * Q x ^ 2) x := fun x hx => by
    have h1 : HasDerivAt (fun y : ℝ => (1 : ℂ) - Z y) (-Complex.I * Z x) x := by
      convert (hasDerivAt_const x (1 : ℂ)).sub (hasDerivAt_circleMap_unit x) using 1; ring
    convert h1.inv (h1mNe x hx) using 1; dsimp [Q, Z] at *; field_simp [h1mNe x hx]
  have hZQ : ∀ (p q : ℕ), ∀ x ∈ Set.Icc x0 x1, HasDerivAt (fun y => Z y ^ p * Q y ^ q)
      (Complex.I * (p : ℂ) * Z x ^ p * Q x ^ q + Complex.I * (q : ℂ) * Z x ^ (p + 1) * Q x ^ (q + 1)) x := by
    intro p q x hx
    have hp : HasDerivAt (fun y => Z y ^ p) (Complex.I * (p : ℂ) * Z x ^ p) x := by
      convert (hasDerivAt_circleMap_unit x).pow p using 1
      cases p with | zero => simp | succ p' => simp only [Nat.add_sub_cancel, pow_succ]; ring
    have hq : HasDerivAt (fun y => Q y ^ q) (Complex.I * (q : ℂ) * Z x * Q x ^ (q + 1)) x := by
      convert (hQ x hx).pow q using 1
      cases q with | zero => simp | succ q' => simp only [Nat.add_sub_cancel, pow_succ]; ring
    convert hp.mul hq using 1; rw [pow_succ]; ring
  let H1 : ℕ → ℝ → ℂ := fun k x => Complex.I * Z x * Q x ^ (k + 1)
  let H2 : ℕ → ℝ → ℂ := fun k x => -(Z x * Q x ^ (k + 1)) - ((k + 1 : ℕ) : ℂ) * Z x ^ 2 * Q x ^ (k + 2)
  let H3 : ℕ → ℝ → ℂ := fun k x =>
    -(Complex.I * Z x * Q x ^ (k + 1)) - 3 * Complex.I * ((k + 1 : ℕ) : ℂ) * Z x ^ 2 * Q x ^ (k + 2) -
    Complex.I * ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * Z x ^ 3 * Q x ^ (k + 3)
  let H4 : ℕ → ℝ → ℂ := fun k x =>
    Z x * Q x ^ (k + 1) + 7 * ((k + 1 : ℕ) : ℂ) * Z x ^ 2 * Q x ^ (k + 2) +
    6 * ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * Z x ^ 3 * Q x ^ (k + 3) +
    ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * ((k + 3 : ℕ) : ℂ) * Z x ^ 4 * Q x ^ (k + 4)
  have hH1 : ∀ (k : ℕ), 1 ≤ k → ∀ x ∈ Set.Icc x0 x1, HasDerivAt (fun y => ((k : ℝ) : ℂ)⁻¹ * Q y ^ k) (H1 k x) x :=
    fun k hk x hx => by
      have hkNe : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      convert ((hQ x hx).pow k).const_mul ((k : ℝ) : ℂ)⁻¹ using 1; dsimp [H1]
      cases k with
      | zero => omega
      | succ k' => simp only [Nat.add_sub_cancel, pow_succ]; push_cast; field_simp [hkNe]
  have hH2 : ∀ k ≥ 1, ∀ x ∈ Set.Icc x0 x1, HasDerivAt (H1 k) (H2 k x) x := fun k _ x hx => by
    rw [show H1 k = fun y => Complex.I * (Z y ^ 1 * Q y ^ (k + 1)) by ext y; dsimp [H1]; ring]
    convert (hZQ 1 (k + 1) x hx).const_mul Complex.I using 1; dsimp [H2]; ring_nf; rw [Complex.I_sq]; ring
  have hH3 : ∀ k ≥ 1, ∀ x ∈ Set.Icc x0 x1, HasDerivAt (H2 k) (H3 k x) x := fun k _ x hx => by
    rw [show H2 k = fun y => -(Z y ^ 1 * Q y ^ (k + 1)) - ((k + 1 : ℕ) : ℂ) * (Z y ^ 2 * Q y ^ (k + 2)) by
      ext y; dsimp [H2]; ring]
    convert (hZQ 1 (k + 1) x hx).neg.sub ((hZQ 2 (k + 2) x hx).const_mul ((k + 1 : ℕ) : ℂ)) using 1
    dsimp [H3]; ring
  have hH4 : ∀ k ≥ 1, ∀ x ∈ Set.Icc x0 x1, HasDerivAt (H3 k) (H4 k x) x := fun k _ x hx => by
    rw [show H3 k = fun y => -Complex.I * (Z y ^ 1 * Q y ^ (k + 1)) -
        3 * Complex.I * ((k + 1 : ℕ) : ℂ) * (Z y ^ 2 * Q y ^ (k + 2)) -
        Complex.I * ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * (Z y ^ 3 * Q y ^ (k + 3)) by
      ext y; dsimp [H3]; ring]
    convert (((hZQ 1 (k + 1) x hx).const_mul (-Complex.I)).sub
      ((hZQ 2 (k + 2) x hx).const_mul (3 * Complex.I * ((k + 1 : ℕ) : ℂ)))).sub
      ((hZQ 3 (k + 3) x hx).const_mul (Complex.I * ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ))) using 1
    dsimp [H4]; ring_nf; rw [Complex.I_sq]; ring
  have hH4Norm : ∀ k ≥ 1, ∀ x ∈ Set.Ioo x0 x1,
      ‖H4 k x‖ ≤ (k : ℝ) ^ 3 + 12 * (k : ℝ) ^ 2 + 37 * (k : ℝ) + 26 := by
    intro k _ x hx
    have hZn : ‖Z x‖ = 1 := by simp [Z, circleMap]
    have hQn : ‖Q x‖ ≤ 1 := by
      dsimp [Q]; rw [norm_inv]
      exact inv_le_one_of_one_le₀ (one_le_norm_one_sub_circleMap (le_trans hx0 hx.1.le) (le_trans hx.2.le hx1))
    have hn1 : ‖Z x * Q x ^ (k + 1)‖ ≤ 1 := by
      rw [norm_mul, hZn, one_mul, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hQn
    have hn2 : ‖7 * ((k + 1 : ℕ) : ℂ) * Z x ^ 2 * Q x ^ (k + 2)‖ ≤ 7 * ((k : ℝ) + 1) := by
      rw [show (7 : ℂ) * ((k + 1 : ℕ) : ℂ) = ((7 * ((k : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring]
      exact norm_monomial_le hZn hQn _ (by positivity) 2 (k + 2)
    have hn3 : ‖6 * ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * Z x ^ 3 * Q x ^ (k + 3)‖ ≤
        6 * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
      rw [show (6 : ℂ) * ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) =
        ((6 * ((k : ℝ) + 1) * ((k : ℝ) + 2) : ℝ) : ℂ) by push_cast; ring]
      exact norm_monomial_le hZn hQn _ (by positivity) 3 (k + 3)
    have hn4 : ‖((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * ((k + 3 : ℕ) : ℂ) * Z x ^ 4 * Q x ^ (k + 4)‖ ≤
        ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
      rw [show ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * ((k + 3 : ℕ) : ℂ) =
        ((((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) : ℝ) : ℂ) by push_cast; ring]
      exact norm_monomial_le hZn hQn _ (by positivity) 4 (k + 4)
    have ha := norm_add_le (Z x * Q x ^ (k + 1) + 7 * ((k + 1 : ℕ) : ℂ) * Z x ^ 2 * Q x ^ (k + 2) +
      6 * ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * Z x ^ 3 * Q x ^ (k + 3))
      (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * ((k + 3 : ℕ) : ℂ) * Z x ^ 4 * Q x ^ (k + 4))
    have hb := norm_add_le (Z x * Q x ^ (k + 1) + 7 * ((k + 1 : ℕ) : ℂ) * Z x ^ 2 * Q x ^ (k + 2))
      (6 * ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * Z x ^ 3 * Q x ^ (k + 3))
    have hc := norm_add_le (Z x * Q x ^ (k + 1)) (7 * ((k + 1 : ℕ) : ℂ) * Z x ^ 2 * Q x ^ (k + 2))
    dsimp [H4]; linarith
  let F2 : ℝ → ℝ := fun x => (∑ k ∈ Finset.Icc 1 K, (a k : ℂ) * H2 k x).re
  let F3 : ℝ → ℝ := fun x => (∑ k ∈ Finset.Icc 1 K, (a k : ℂ) * H3 k x).re
  let F4 : ℝ → ℝ := fun x => (∑ k ∈ Finset.Icc 1 K, (a k : ℂ) * H4 k x).re
  refine hermite_remainder h01 (Finset.sum_nonneg fun _ _ => by positivity)
    (f1 := p2OutD1 a K) (f2 := F2) (f3 := F3) (f4 := F4) ?_ ?_ ?_ ?_ ?_ ht1 ht2
  · intro x hx
    have hsum : HasDerivAt (fun y => trigPoly a K ((1 - circleMap 0 1 y)⁻¹))
        (∑ k ∈ Finset.Icc 1 K, (a k : ℂ) * H1 k x) x := by
      unfold trigPoly
      refine HasDerivAt.fun_sum fun k hk => ?_
      have hterm := (hH1 k (Finset.mem_Icc.mp hk).1 x hx).const_mul (a k : ℂ)
      have hfeq : (fun y => ((a k / (k : ℝ) : ℝ) : ℂ) * (1 - circleMap 0 1 y)⁻¹ ^ k) =
          (fun y => (a k : ℂ) * (((k : ℝ) : ℂ)⁻¹ * Q y ^ k)) := by
        ext y; dsimp only [Q]; push_cast; rw [div_eq_mul_inv]; ring
      rw [hfeq]; exact hterm
    unfold p2Out; convert hasDerivAt_re_comp hsum using 1; unfold p2OutD1
    congr 1; exact Finset.sum_congr rfl fun k _ => by dsimp [H1, Z, Q]; ring
  · intro x hx
    refine hasDerivAt_re_comp (HasDerivAt.fun_sum fun k hk => ?_)
    convert (hH2 k (Finset.mem_Icc.mp hk).1 x hx).const_mul (a k : ℂ) using 1
    ext y; dsimp [H1, Z, Q]; ring
  · intro x hx
    exact hasDerivAt_re_comp (HasDerivAt.fun_sum fun k hk => (hH3 k (Finset.mem_Icc.mp hk).1 x hx).const_mul (a k : ℂ))
  · intro x hx
    exact hasDerivAt_re_comp (HasDerivAt.fun_sum fun k hk => (hH4 k (Finset.mem_Icc.mp hk).1 x hx).const_mul (a k : ℂ))
  · intro x hx
    calc |F4 x| ≤ ∑ k ∈ Finset.Icc 1 K, ‖(a k : ℂ) * H4 k x‖ :=
          le_trans (Complex.abs_re_le_norm _) (norm_sum_le _ _)
      _ ≤ ∑ k ∈ Finset.Icc 1 K, |a k| * ((k : ℝ) ^ 3 + 12 * (k : ℝ) ^ 2 + 37 * (k : ℝ) + 26) :=
          Finset.sum_le_sum fun k hk => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hH4Norm k (Finset.mem_Icc.mp hk).1 x hx) (abs_nonneg _)

theorem logTwoSinHalf_hermite_err {x0 x1 : ℝ}
    (hx0 : π / 3 ≤ x0) (h01 : x0 < x1) (hx1 : x1 ≤ π)
    {t : ℝ} (ht1 : x0 ≤ t) (ht2 : t ≤ x1) :
    |Real.log (2 * Real.sin (t / 2)) -
      hermiteCubic x0 x1 (Real.log (2 * Real.sin (x0 / 2))) (Real.log (2 * Real.sin (x1 / 2)))
        (Real.cos (x0 / 2) / (2 * Real.sin (x0 / 2)))
        (Real.cos (x1 / 2) / (2 * Real.sin (x1 / 2))) t| ≤
      5 * (x1 - x0) ^ 4 / 384 := by
  have hsinGe : ∀ x ∈ Set.Icc x0 x1, (1 / 2 : ℝ) ≤ Real.sin (x / 2) := fun x hx => by
    have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := x / 2)
      (by linarith [Real.pi_pos]) (by linarith [hx.2]) (by linarith [hx.1])
    rwa [Real.sin_pi_div_six] at hm
  have hsinNe : ∀ x ∈ Set.Icc x0 x1, Real.sin (x / 2) ≠ 0 := fun x hx =>
    (by linarith [hsinGe x hx] : 0 < Real.sin (x / 2)).ne'
  let g1 : ℝ → ℝ := fun x => Real.cos (x / 2) / (2 * Real.sin (x / 2))
  let g2 : ℝ → ℝ := fun x => -(1 / (4 * Real.sin (x / 2) ^ 2))
  let g3 : ℝ → ℝ := fun x => Real.cos (x / 2) / (4 * Real.sin (x / 2) ^ 3)
  let g4 : ℝ → ℝ := fun x => -(1 + 2 * Real.cos (x / 2) ^ 2) / (8 * Real.sin (x / 2) ^ 4)
  have hhalf : ∀ x, HasDerivAt (fun u : ℝ => u / 2) (1 / 2) x := fun x => by
    convert (hasDerivAt_id' x).div_const 2 using 1
  refine hermite_remainder h01 (by norm_num : (0 : ℝ) ≤ 5) (f := fun x => Real.log (2 * Real.sin (x / 2)))
    (f1 := g1) (f2 := g2) (f3 := g3) (f4 := g4) ?_ ?_ ?_ ?_ ?_ ht1 ht2
  · intro x hx
    convert ((hhalf x).sin.const_mul 2).log (mul_ne_zero (by norm_num) (hsinNe x hx)) using 1
    dsimp [g1]; field_simp [hsinNe x hx]
  · intro x hx
    convert (hhalf x).cos.div ((hhalf x).sin.const_mul 2) (mul_ne_zero (by norm_num) (hsinNe x hx)) using 1
    dsimp [g2]; field_simp [hsinNe x hx]; nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
  · intro x hx
    rw [show g2 = fun y => -((4 * Real.sin (y / 2) ^ 2)⁻¹) by ext y; dsimp [g2]; ring]
    convert (((hhalf x).sin.pow 2).const_mul 4).inv
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hsinNe x hx))) |>.neg using 1
    dsimp [g3]; field_simp [hsinNe x hx]
  · intro x hx
    convert (hhalf x).cos.div (((hhalf x).sin.pow 3).const_mul 4)
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 (hsinNe x hx))) using 1
    dsimp [g4]; field_simp [hsinNe x hx]
    linear_combination 8 * Real.sin_sq_add_cos_sq (x / 2)
  · intro x hx
    have hs4 : (1 / 16 : ℝ) ≤ Real.sin (x / 2) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) (hsinGe x ⟨hx.1.le, hx.2.le⟩) 4; linarith
    have hc2 : Real.cos (x / 2) ^ 2 ≤ 3 / 4 := by
      have := hsinGe x ⟨hx.1.le, hx.2.le⟩; nlinarith [Real.sin_sq_add_cos_sq (x / 2)]
    dsimp [g4]
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 1 + 2 * Real.cos (x / 2) ^ 2),
      abs_of_pos (by positivity : 0 < 8 * Real.sin (x / 2) ^ 4),
      div_le_iff₀ (by positivity : 0 < 8 * Real.sin (x / 2) ^ 4)]
    nlinarith

end ZhangZagierC82a
