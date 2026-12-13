module

public import C82aUB.QuadAlgSound


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex MeasureTheory Filter Polynomial


theorem log_one_add_ge_half_quad {x c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hx : |x| ≤ c) :
    x - c ^ 2 / (2 * (1 - c)) ≤ Real.log (1 + x) := by
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  let g : ℝ → ℝ := fun u => Real.log (1 + u) - u + u ^ 2 / (2 * (1 - c))
  have hg_deriv : ∀ u ∈ Set.Icc (-c) c,
      HasDerivAt g (u * (u + c) / ((1 - c) * (1 + u))) u := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [hu.1, hc1]
    have hlog : HasDerivAt (fun t => Real.log (1 + t)) ((1 + u)⁻¹) u := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id u).const_add 1
      simpa using h1.log h1u.ne'
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 - c))) (u / (1 - c)) u := by
      have h1 := (hasDerivAt_pow 2 u).div_const (2 * (1 - c))
      convert h1 using 1
      field_simp [h1mc.ne']; ring
    have htot : HasDerivAt g ((1 + u)⁻¹ - 1 + u / (1 - c)) u :=
      (hlog.sub (hasDerivAt_id u)).add hsq
    convert htot using 1
    field_simp [h1mc.ne', h1u.ne']; ring
  have hg_cont_pos : ContinuousOn g (Set.Icc 0 c) := fun u hu =>
    (hg_deriv u ⟨by linarith [hu.1, hc0], hu.2⟩).continuousAt.continuousWithinAt
  have hg_cont_neg : ContinuousOn g (Set.Icc (-c) 0) := fun u hu =>
    (hg_deriv u ⟨hu.1, by linarith [hu.2, hc0]⟩).continuousAt.continuousWithinAt
  have hg_nonneg : 0 ≤ g x := by
    have h0 : g 0 = 0 := by simp [g]
    rcases le_total 0 x with hx0 | hx0
    · have hmono : MonotoneOn g (Set.Icc 0 c) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 c) hg_cont_pos
        · intro u hu
          rw [interior_Icc] at hu
          exact (hg_deriv u ⟨by linarith [hu.1, hc0], le_of_lt hu.2⟩).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          have hu' : u ∈ Set.Icc (-c) c := ⟨by linarith [hu.1, hc0], le_of_lt hu.2⟩
          rw [(hg_deriv u hu').deriv]
          have h1u : 0 < 1 + u := by linarith [hu'.1, hc1]
          exact div_nonneg (mul_nonneg (le_of_lt hu.1) (by linarith [hu.1, hc0]))
            (mul_nonneg h1mc.le h1u.le)
      have := hmono ⟨le_rfl, hc0⟩ ⟨hx0, (abs_le.mp hx).2⟩ hx0
      linarith
    · have hanti : AntitoneOn g (Set.Icc (-c) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (-c) 0) hg_cont_neg
        · intro u hu
          rw [interior_Icc] at hu
          exact (hg_deriv u ⟨le_of_lt hu.1, by linarith [hu.2, hc0]⟩).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          have hu' : u ∈ Set.Icc (-c) c := ⟨le_of_lt hu.1, by linarith [hu.2, hc0]⟩
          rw [(hg_deriv u hu').deriv]
          have h1u : 0 < 1 + u := by linarith [hu'.1, hc1]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hu.2) (by linarith [hu.1]))
            (mul_nonneg h1mc.le h1u.le)
      have := hanti ⟨(abs_le.mp hx).1, hx0⟩ ⟨by linarith, le_rfl⟩ hx0
      linarith
  have hx2 : x ^ 2 ≤ c ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have hdiv : x ^ 2 / (2 * (1 - c)) ≤ c ^ 2 / (2 * (1 - c)) :=
    div_le_div_of_nonneg_right hx2 (by positivity)
  dsimp only [g] at hg_nonneg
  linarith

theorem log_one_sub_ge_neg_two_mul {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    -(2 * δ) ≤ Real.log (1 - δ) := by
  have hpos : 0 < 1 - δ := by linarith
  have hinv_pos : 0 < (1 - δ)⁻¹ := inv_pos.mpr hpos
  have h1 := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at h1
  have h2 : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
    have heq : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by field_simp [hpos.ne']; ring
    rw [heq, div_le_iff₀ hpos]; nlinarith
  linarith

theorem log_add_tol_le {y h M : ℝ} (hy : 0 < y) (hyh : y ≤ h + (10 : ℝ) ^ (-38 : ℤ))
    (hh : h ≤ Real.exp M) :
    (-60 ≤ M → Real.log y ≤ M + (100000 : ℝ) / S_REAL) ∧
    (M ≤ -60 → Real.log y ≤ -59) := by
  constructor
  · intro hM
    have hepos : 0 < Real.exp M := Real.exp_pos M
    have hyle : y ≤ Real.exp M * (1 + Real.exp (-M) * (10 : ℝ) ^ (-38 : ℤ)) := by
      have hid : Real.exp M * (1 + Real.exp (-M) * (10 : ℝ) ^ (-38 : ℤ)) = Real.exp M + (10 : ℝ) ^ (-38 : ℤ) := by
        rw [mul_add, mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    have hlog := Real.log_le_log hy hyle
    rw [Real.log_mul hepos.ne' (by positivity), Real.log_exp] at hlog
    have h1p := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-M) * (10 : ℝ) ^ (-38 : ℤ))
    have hexp_le : Real.exp (-M) ≤ (10 : ℝ) ^ 27 :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) exp_60_lt_10_pow_27.le
    have hprod : Real.exp (-M) * (10 : ℝ) ^ (-38 : ℤ) ≤ (100000 : ℝ) / S_REAL := by
      have h1 : Real.exp (-M) * (10 : ℝ) ^ (-38 : ℤ) ≤ (10 : ℝ) ^ 27 * (10 : ℝ) ^ (-38 : ℤ) :=
        mul_le_mul_of_nonneg_right hexp_le (by positivity)
      have h2 : (10 : ℝ) ^ 27 * (10 : ℝ) ^ (-38 : ℤ) ≤ (100000 : ℝ) / S_REAL := by
        rw [S_REAL_eq]; norm_num
      linarith
    have h1p' : Real.log (1 + Real.exp (-M) * (10 : ℝ) ^ (-38 : ℤ)) ≤ Real.exp (-M) * (10 : ℝ) ^ (-38 : ℤ) := by
      linarith [h1p]
    exact le_trans hlog (add_le_add le_rfl (le_trans h1p' hprod))
  · intro hM
    have h1 : Real.exp M ≤ Real.exp (-60) := Real.exp_le_exp.mpr hM
    have h2 : Real.exp (-60) + (10 : ℝ) ^ (-38 : ℤ) ≤ Real.exp (-59) := by
      have htol : (10 : ℝ) ^ (-38 : ℤ) ≤ Real.exp (-60) := by
        have ha : (10 : ℝ) ^ (-38 : ℤ) < (10 : ℝ) ^ (-27 : ℤ) := by norm_num
        have hb : (10 : ℝ) ^ (-27 : ℤ) < Real.exp (-60) := by
          rw [Real.exp_neg, show (10 : ℝ) ^ (-27 : ℤ) = ((10 : ℝ) ^ (27 : Nat))⁻¹ by norm_num]
          exact inv_strictAnti₀ (Real.exp_pos 60) exp_60_lt_10_pow_27
        linarith
      have h2e : 2 * Real.exp (-60) ≤ Real.exp (-59) := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hid : Real.exp (-59) = Real.exp 1 * Real.exp (-60) := by
          rw [← Real.exp_add]; congr 1; norm_num
        rw [hid]; exact mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le
      linarith
    have hlog := Real.log_le_log hy (by linarith : y ≤ Real.exp (-59))
    rwa [Real.log_exp] at hlog

theorem tol320_div_F_le : (TOL_320 : ℝ) / F_REAL ≤ (10 : ℝ) ^ (-38 : ℤ) := by
  unfold TOL_320
  have hdiv := Nat.div_mul_le_self F_NAT 100000000000000000000000000000000000000
  have hR : ((F_NAT / 100000000000000000000000000000000000000 : Nat) : ℝ) * (10 : ℝ) ^ (38 : Nat) ≤ F_REAL := by
    have h10 : ((100000000000000000000000000000000000000 : Nat) : ℝ) = (10 : ℝ) ^ (38 : Nat) := by norm_num
    unfold F_REAL; rw [← h10]; exact_mod_cast hdiv
  rw [show (10 : ℝ) ^ (-38 : ℤ) = ((10 : ℝ) ^ (38 : Nat))⁻¹ by norm_num,
    div_le_iff₀ F_REAL_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hR

theorem complex_taylor2_bound {f f' f'' : ℝ → ℂ} {M2 : ℝ} (_hM2 : 0 ≤ M2)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hf''_cont : Continuous f'') (hbd : ∀ t, ‖f'' t‖ ≤ M2) (tm s : ℝ) :
    ‖f (tm + s) - f tm - (s : ℂ) * f' tm‖ ≤ M2 * s ^ 2 / 2 := by
  have hf'_cont : Continuous f' := continuous_iff_continuousAt.mpr (fun t => (hf' t).continuousAt)
  have hdiff1 : ∀ u : ℝ, ‖f' (tm + u) - f' tm‖ ≤ M2 * |u| := by
    intro u
    have hftc : ∫ v in (0 : ℝ)..u, f'' (tm + v) = f' (tm + u) - f' tm := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => f' (tm + v))
        (f' := fun v => f'' (tm + v)) (a := 0) (b := u)
        (fun v _ => (hf' (tm + v)).comp_const_add tm v)
        ((hf''_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 u)
      simpa using h1
    rw [← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
      (f := fun v => f'' (tm + v)) (C := M2) (fun v _ => hbd (tm + v))
    simpa [sub_zero] using hle
  have hftc2 : ∫ u in (0 : ℝ)..s, (f' (tm + u) - f' tm) = f (tm + s) - f tm - (s : ℂ) * f' tm := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => f (tm + u) - (u : ℂ) * f' tm)
      (f' := fun u => f' (tm + u) - f' tm) (a := 0) (b := s)
      (fun u _ => by
        have ha : HasDerivAt (fun v : ℝ => f (tm + v)) (f' (tm + u)) u :=
          (hf (tm + u)).comp_const_add tm u
        have hb : HasDerivAt (fun v : ℝ => (v : ℂ) * f' tm) (f' tm) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (f' tm)
        exact ha.sub hb)
      (((hf'_cont.comp (continuous_const.add continuous_id)).sub continuous_const).intervalIntegrable 0 s)
    simp only [add_zero, Complex.ofReal_zero, zero_mul, sub_zero] at h1
    rw [h1]; ring
  rw [← hftc2]
  rcases le_total 0 s with hs | hs
  · have hle := intervalIntegral.norm_integral_le_of_norm_le hs
      (ae_of_all _ (fun u hu => by
        have hu0 : 0 ≤ u := le_of_lt hu.1
        simpa [abs_of_nonneg hu0] using hdiff1 u))
      ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 s)
    have hint : ∫ u in (0 : ℝ)..s, M2 * u = M2 * s ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    dsimp only [Pi.mul_apply, id_eq] at hle
    linarith
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hle := intervalIntegral.norm_integral_le_of_norm_le hs
      (ae_of_all _ (fun u hu => by
        have hu0 : u ≤ 0 := hu.2
        have h1 := hdiff1 u
        rw [abs_of_nonpos hu0] at h1
        simpa [mul_neg] using h1))
      ((continuous_const.mul continuous_id.neg).intervalIntegrable (μ := volume) s 0)
    have hint : ∫ u in s..(0 : ℝ), M2 * (-u) = M2 * s ^ 2 / 2 := by
      have : (fun u : ℝ => M2 * (-u)) = (fun u : ℝ => (-M2) * u) := by ext u; ring
      rw [this, intervalIntegral.integral_const_mul, integral_id]
      ring
    dsimp only [Pi.mul_apply, Pi.neg_apply, id_eq] at hle
    linarith

theorem hasDerivAt_circleMap_pow (k : Nat) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (circleMap 0 1 x) ^ k) ((k : ℂ) * Complex.I * (circleMap 0 1 t) ^ k) t := by
  have hc : HasDerivAt (circleMap 0 1) (Complex.I * circleMap 0 1 t) t := by
    simpa [circleMap, mul_comm] using hasDerivAt_circleMap 0 1 t
  cases k with
  | zero => simp [hasDerivAt_const]
  | succ n =>
    have hp := hc.pow (n + 1)
    convert hp using 1
    rw [pow_succ]; push_cast; ring

theorem quad_trig_derivs (u v : ℝ) :
    let z : ℝ → ℂ := fun t => circleMap 0 1 t
    let f : ℝ → ℂ := fun t => (z t - (z t) ^ 2) ^ 2 + (u : ℂ) * (z t - (z t) ^ 2) + (v : ℂ)
    let f' : ℝ → ℂ := fun t => Complex.I * ((u : ℂ) * z t + (2 * (1 - u) : ℂ) * (z t) ^ 2 - 6 * (z t) ^ 3 + 4 * (z t) ^ 4)
    let f'' : ℝ → ℂ := fun t => -((u : ℂ) * z t + (4 * (1 - u) : ℂ) * (z t) ^ 2 - 18 * (z t) ^ 3 + 16 * (z t) ^ 4)
    (∀ t, f t = (v : ℂ) + (u : ℂ) * z t + ((1 - u : ℝ) : ℂ) * (z t) ^ 2 - 2 * (z t) ^ 3 + (z t) ^ 4) ∧
    (∀ t, HasDerivAt f (f' t) t) ∧
    (∀ t, HasDerivAt f' (f'' t) t) ∧
    Continuous f'' ∧
    (∀ t, ‖f'' t‖ ≤ |u| + 4 * |1 - u| + 34) := by
  intro z f f' f''
  have hfeq : ∀ t, f t = (v : ℂ) + (u : ℂ) * z t + ((1 - u : ℝ) : ℂ) * (z t) ^ 2 - 2 * (z t) ^ 3 + (z t) ^ 4 := by
    intro t; dsimp only [f]; push_cast; ring
  have hd1 : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have hfn : f = fun x => (v : ℂ) + (u : ℂ) * (z x) ^ 1 + ((1 - u : ℝ) : ℂ) * (z x) ^ 2 -
        2 * (z x) ^ 3 + (z x) ^ 4 := by
      ext x; rw [hfeq x, pow_one]
    rw [hfn]
    have h1 := ((hasDerivAt_const t (v : ℂ)).add ((hasDerivAt_circleMap_pow 1 t).const_mul (u : ℂ))).add
      ((hasDerivAt_circleMap_pow 2 t).const_mul ((1 - u : ℝ) : ℂ))
    have h2 := (h1.sub ((hasDerivAt_circleMap_pow 3 t).const_mul (2 : ℂ))).add (hasDerivAt_circleMap_pow 4 t)
    convert h2 using 1
    dsimp only [f', z]; push_cast; ring
  have hd2 : ∀ t, HasDerivAt f' (f'' t) t := by
    intro t
    have hfn : f' = fun x => Complex.I * ((u : ℂ) * (z x) ^ 1 + (2 * (1 - u) : ℂ) * (z x) ^ 2 -
        6 * (z x) ^ 3 + 4 * (z x) ^ 4) := by
      ext x; dsimp only [f']; rw [pow_one]
    rw [hfn]
    have h1 := (((hasDerivAt_circleMap_pow 1 t).const_mul (u : ℂ)).add
      ((hasDerivAt_circleMap_pow 2 t).const_mul (2 * (1 - u) : ℂ))).sub
      ((hasDerivAt_circleMap_pow 3 t).const_mul (6 : ℂ))
    have h2 := (h1.add ((hasDerivAt_circleMap_pow 4 t).const_mul (4 : ℂ))).const_mul Complex.I
    convert h2 using 1
    dsimp only [f'', z]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination -((u : ℂ) * circleMap 0 1 t + 4 * (1 - (u : ℂ)) * (circleMap 0 1 t) ^ 2 -
      18 * (circleMap 0 1 t) ^ 3 + 16 * (circleMap 0 1 t) ^ 4) * hI2
  have hcont : Continuous f'' := by
    dsimp only [f'', z]
    have hz : Continuous (circleMap (0 : ℂ) 1) := continuous_circleMap 0 1
    fun_prop
  have hbd : ∀ t, ‖f'' t‖ ≤ |u| + 4 * |1 - u| + 34 := by
    intro t
    dsimp only [f'', z]
    have hz1 : ‖circleMap (0 : ℂ) 1 t‖ = 1 := by simp [circleMap]
    rw [norm_neg]
    have htri : ‖(u : ℂ) * circleMap 0 1 t + (4 * (1 - u) : ℂ) * (circleMap 0 1 t) ^ 2 -
        18 * (circleMap 0 1 t) ^ 3 + 16 * (circleMap 0 1 t) ^ 4‖ ≤
        ‖(u : ℂ) * circleMap 0 1 t‖ + ‖(4 * (1 - u) : ℂ) * (circleMap 0 1 t) ^ 2‖ +
        ‖(18 : ℂ) * (circleMap 0 1 t) ^ 3‖ + ‖(16 : ℂ) * (circleMap 0 1 t) ^ 4‖ :=
      le_trans (norm_add_le _ _)
        (add_le_add (le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    have h1 : ‖(u : ℂ) * circleMap 0 1 t‖ = |u| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz1, mul_one]
    have h2 : ‖(4 * (1 - u) : ℂ) * (circleMap 0 1 t) ^ 2‖ = 4 * |1 - u| := by
      have heq : (4 * (1 - u) : ℂ) = ((4 * (1 - u) : ℝ) : ℂ) := by push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, show |(4 : ℝ)| = 4 by norm_num,
        norm_pow, hz1, one_pow, mul_one]
    have h3 : ‖(18 : ℂ) * (circleMap 0 1 t) ^ 3‖ = 18 := by
      rw [norm_mul, norm_pow, hz1, one_pow, mul_one]; norm_num
    have h4 : ‖(16 : ℂ) * (circleMap 0 1 t) ^ 4‖ = 16 := by
      rw [norm_mul, norm_pow, hz1, one_pow, mul_one]; norm_num
    linarith
  exact ⟨hfeq, hd1, hd2, hcont, hbd⟩

theorem lin_trig_derivs (a : ℝ) :
    let z : ℝ → ℂ := fun t => circleMap 0 1 t
    let f : ℝ → ℂ := fun t => (z t - (z t) ^ 2) + (a : ℂ)
    let f' : ℝ → ℂ := fun t => Complex.I * (z t - 2 * (z t) ^ 2)
    let f'' : ℝ → ℂ := fun t => -(z t - 4 * (z t) ^ 2)
    (∀ t, HasDerivAt f (f' t) t) ∧
    (∀ t, HasDerivAt f' (f'' t) t) ∧
    Continuous f'' ∧
    (∀ t, ‖f'' t‖ ≤ 5) := by
  intro z f f' f''
  have hd1 : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have hfn : f = fun x => (z x) ^ 1 - (z x) ^ 2 + (a : ℂ) := by ext x; dsimp only [f]; rw [pow_one]
    rw [hfn]
    have h1 := ((hasDerivAt_circleMap_pow 1 t).sub (hasDerivAt_circleMap_pow 2 t)).add (hasDerivAt_const t (a : ℂ))
    convert h1 using 1; dsimp only [f', z]; push_cast; ring
  have hd2 : ∀ t, HasDerivAt f' (f'' t) t := by
    intro t
    have hfn : f' = fun x => Complex.I * ((z x) ^ 1 - 2 * (z x) ^ 2) := by ext x; dsimp only [f']; rw [pow_one]
    rw [hfn]
    have h1 := ((hasDerivAt_circleMap_pow 1 t).sub ((hasDerivAt_circleMap_pow 2 t).const_mul (2 : ℂ))).const_mul Complex.I
    convert h1 using 1; dsimp only [f'', z]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination -(circleMap 0 1 t - 4 * (circleMap 0 1 t) ^ 2) * hI2
  have hcont : Continuous f'' := by
    dsimp only [f'', z]
    have hz : Continuous (circleMap (0 : ℂ) 1) := continuous_circleMap 0 1
    fun_prop
  have hbd : ∀ t, ‖f'' t‖ ≤ 5 := by
    intro t; dsimp only [f'', z]
    have hz1 : ‖circleMap (0 : ℂ) 1 t‖ = 1 := by simp [circleMap]
    rw [norm_neg]
    have htri := norm_sub_le (circleMap (0 : ℂ) 1 t) (4 * (circleMap (0 : ℂ) 1 t) ^ 2)
    have h2 : ‖(4 : ℂ) * (circleMap 0 1 t) ^ 2‖ = 4 := by
      rw [norm_mul, norm_pow, hz1, one_pow, mul_one]; norm_num
    linarith
  exact ⟨hd1, hd2, hcont, hbd⟩


private noncomputable def cosHornerReal (x2 : ℝ) : Nat → Nat → ℝ → ℝ
  | 0, _, acc => acc
  | fuel + 1, m, acc =>
      cosHornerReal x2 fuel (m - 2) (1 - x2 * acc / ((m * (m - 1) : Nat) : ℝ))

private theorem cosHornerReal_20_eq (x : ℝ) :
    cosHornerReal (x ^ 2) 10 20 1 =
      ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  norm_num [cosHornerReal, Finset.sum_range_succ, Nat.factorial]; ring

private theorem cosHornerReal_21_eq (x : ℝ) :
    x * cosHornerReal (x ^ 2) 10 21 1 =
      ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  norm_num [cosHornerReal, Finset.sum_range_succ, Nat.factorial]; ring

private theorem sum_range_two_mul (f : ℕ → ℝ) :
    ∀ n : ℕ, ∑ m ∈ Finset.range (2 * n), f m = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1))
  | 0 => by simp
  | n + 1 => by
      have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_two_mul f n, add_assoc]

private theorem abs_cos_sin_sub_taylor {x : ℝ} (hx : |x| ≤ 8 / 5) :
    |Real.cos x - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)| ≤ 1 / S_REAL ∧
    |Real.sin x - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)| ≤ 1 / S_REAL := by
  have hnorm : ‖(x : ℂ) * Complex.I‖ ≤ 8 / 5 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hx
  have hexp := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := 22)
    (show ‖(x : ℂ) * Complex.I‖ / ((Nat.succ 22 : ℕ) : ℝ) ≤ 1 / 2 by
      have : ((Nat.succ 22 : ℕ) : ℝ) = 23 := by norm_num
      rw [this]; linarith)
  have hpow_le : ‖(x : ℂ) * Complex.I‖ ^ 22 ≤ (8 / 5 : ℝ) ^ 22 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 22
  have hnum : (8 / 5 : ℝ) ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 ≤ 1 / S_REAL := by
    rw [S_REAL_eq]; norm_num [Nat.factorial]
  have hnorm_le : ‖Complex.exp ((x : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 22, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ ≤ 1 / S_REAL := by
    have h1 : ‖(x : ℂ) * Complex.I‖ ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 ≤
        (8 / 5 : ℝ) ^ 22 / ((22 : ℕ).factorial : ℝ) * 2 := by
      have := div_le_div_of_nonneg_right hpow_le (by positivity : (0 : ℝ) ≤ ((22 : ℕ).factorial : ℝ))
      linarith
    linarith
  have hsum_re : (∑ m ∈ Finset.range 22, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    rw [Complex.re_sum]
    have hsplit := sum_range_two_mul (fun m => (((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re) 11
    rw [show (22 : ℕ) = 2 * 11 by rfl, hsplit]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hev : (((x : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)).re =
        (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
      rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
      have hcast : ((x : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k) / ((2 * k).factorial : ℂ) =
          ((((-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_re]
    have hodd : (((x : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).re = 0 := by
      rw [mul_pow, pow_succ Complex.I (2 * k), pow_mul Complex.I 2 k, Complex.I_sq]
      have hcast : ((x : ℂ) ^ (2 * k + 1) * ((-1 : ℂ) ^ k * Complex.I)) / ((2 * k + 1).factorial : ℂ) =
          ((((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hcast, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [hev, hodd, add_zero]
  have hre : (Complex.exp ((x : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 22, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      Real.cos x - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    rw [Complex.sub_re, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, hsum_re]
  have hsum_im : (∑ m ∈ Finset.range 22, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im =
      ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    rw [Complex.im_sum]
    have hsplit := sum_range_two_mul (fun m => (((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im) 11
    rw [show (22 : ℕ) = 2 * 11 by rfl, hsplit]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hev : (((x : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)).im = 0 := by
      rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
      have hcast : ((x : ℂ) ^ (2 * k) * (-1 : ℂ) ^ k) / ((2 * k).factorial : ℂ) =
          ((((-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.ofReal_im]
    have hodd : (((x : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).im =
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
      rw [mul_pow, pow_succ Complex.I (2 * k), pow_mul Complex.I 2 k, Complex.I_sq]
      have hcast : ((x : ℂ) ^ (2 * k + 1) * ((-1 : ℂ) ^ k * Complex.I)) / ((2 * k + 1).factorial : ℂ) =
          ((((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hcast, Complex.mul_I_im, Complex.ofReal_re]
    rw [hev, hodd, zero_add]
  have him : (Complex.exp ((x : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 22, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im =
      Real.sin x - ∑ k ∈ Finset.range 11, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    rw [Complex.sub_im, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, hsum_im]
  exact ⟨by rw [← hre]; exact le_trans (Complex.abs_re_le_norm _) hnorm_le,
         by rw [← him]; exact le_trans (Complex.abs_im_le_norm _) hnorm_le⟩

private theorem cosHorner52_step_err {x2 : ℝ} {t2 acc : Int} {accR : ℝ} {d : Nat}
    (hx2_0 : 0 ≤ x2) (hx2_le : x2 ≤ 3) (ht2 : |(t2 : ℝ) / S_REAL - x2| ≤ 1 / S_REAL)
    (hd : 0 < d) (hacc0 : 0 ≤ accR) (hacc1 : accR ≤ 1) (herr : |(acc : ℝ) / S_REAL - accR| ≤ 4 / S_REAL) :
    |((S_INT - divFloorInt (mulF t2 acc) d : Int) : ℝ) / S_REAL - (1 - x2 * accR / (d : ℝ))| ≤
      (1 + 15 / (d : ℝ)) / S_REAL := by
  have hS := S_REAL_pos
  have hSbig : (1000 : ℝ) ≤ S_REAL := by rw [S_REAL_eq]; norm_num
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hacc_abs : |(acc : ℝ) / S_REAL| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_sub ((acc : ℝ) / S_REAL) accR
    have h2 : |accR| ≤ 1 := by rwa [abs_of_nonneg hacc0]
    have h4S : 4 / S_REAL ≤ 4 / 1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hSbig
    linarith
  have hmul : |(mulF t2 acc : ℝ) / S_REAL - x2 * accR| ≤ 15 / S_REAL := by
    have hm := mulF_err t2 acc
    have hdecomp : (mulF t2 acc : ℝ) / S_REAL - x2 * accR =
        ((mulF t2 acc : ℝ) / S_REAL - ((t2 : ℝ) / S_REAL) * ((acc : ℝ) / S_REAL)) +
        (((t2 : ℝ) / S_REAL - x2) * ((acc : ℝ) / S_REAL)) +
        (x2 * ((acc : ℝ) / S_REAL - accR)) := by ring
    rw [hdecomp]
    have h2 : |((t2 : ℝ) / S_REAL - x2) * ((acc : ℝ) / S_REAL)| ≤ (1 / S_REAL) * 2 := by
      rw [abs_mul]; exact mul_le_mul ht2 hacc_abs (abs_nonneg _) (by positivity)
    have h3 : |x2 * ((acc : ℝ) / S_REAL - accR)| ≤ 3 * (4 / S_REAL) := by
      rw [abs_mul, abs_of_nonneg hx2_0]; exact mul_le_mul hx2_le herr (abs_nonneg _) (by norm_num)
    exact le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl)
      (by linarith [show 1 / S_REAL + (1 / S_REAL) * 2 + 3 * (4 / S_REAL) = 15 / S_REAL by ring]))
  have hdiv : |(divFloorInt (mulF t2 acc) d : ℝ) / S_REAL - (mulF t2 acc : ℝ) / S_REAL / (d : ℝ)| ≤ 1 / S_REAL := by
    have hfl := divFloorInt_spec (mulF t2 acc) hd
    have h1 : (divFloorInt (mulF t2 acc) d : ℝ) * (d : ℝ) ≤ (mulF t2 acc : ℝ) := by exact_mod_cast hfl.1
    have h2 : (mulF t2 acc : ℝ) < ((divFloorInt (mulF t2 acc) d : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hfl.2
    rw [abs_le]; constructor
    · have : (mulF t2 acc : ℝ) / S_REAL / (d : ℝ) ≤ ((divFloorInt (mulF t2 acc) d : ℝ) + 1) / S_REAL := by
        rw [div_div, div_le_div_iff₀ (mul_pos hS hdR) hS]; nlinarith
      rw [add_div] at this; linarith
    · have : (divFloorInt (mulF t2 acc) d : ℝ) / S_REAL ≤ (mulF t2 acc : ℝ) / S_REAL / (d : ℝ) := by
        rw [div_div, div_le_div_iff₀ hS (mul_pos hS hdR)]; nlinarith
      linarith [div_pos one_pos hS]
  have htot : |(divFloorInt (mulF t2 acc) d : ℝ) / S_REAL - x2 * accR / (d : ℝ)| ≤ (1 + 15 / (d : ℝ)) / S_REAL := by
    have hid : (divFloorInt (mulF t2 acc) d : ℝ) / S_REAL - x2 * accR / (d : ℝ) =
        ((divFloorInt (mulF t2 acc) d : ℝ) / S_REAL - (mulF t2 acc : ℝ) / S_REAL / (d : ℝ)) +
        (((mulF t2 acc : ℝ) / S_REAL - x2 * accR) / (d : ℝ)) := by ring
    rw [hid]
    have htri := abs_add_le ((divFloorInt (mulF t2 acc) d : ℝ) / S_REAL - (mulF t2 acc : ℝ) / S_REAL / (d : ℝ))
      (((mulF t2 acc : ℝ) / S_REAL - x2 * accR) / (d : ℝ))
    rw [abs_div, abs_of_pos hdR] at htri
    have h2 : |(mulF t2 acc : ℝ) / S_REAL - x2 * accR| / (d : ℝ) ≤ (15 / S_REAL) / (d : ℝ) :=
      div_le_div_of_nonneg_right hmul hdR.le
    have heq : (1 + 15 / (d : ℝ)) / S_REAL = 1 / S_REAL + (15 / S_REAL) / (d : ℝ) := by ring
    linarith
  have hsub : ((S_INT - divFloorInt (mulF t2 acc) d : Int) : ℝ) / S_REAL - (1 - x2 * accR / (d : ℝ)) =
      -((divFloorInt (mulF t2 acc) d : ℝ) / S_REAL - x2 * accR / (d : ℝ)) := by
    push_cast [S_INT_cast]; rw [sub_div, div_self hS.ne']; ring
  rw [hsub, abs_neg]; exact htot

private theorem cosHorner52_inv {x2 : ℝ} {t2 : Int} (hx2_0 : 0 ≤ x2) (hx2_le : x2 ≤ 3)
    (ht2 : |(t2 : ℝ) / S_REAL - x2| ≤ 1 / S_REAL) :
    ∀ (fuel m : Nat) (acc : Int) (accR : ℝ),
      2 * fuel ≤ m → 1 ≤ m - 2 * fuel →
      0 ≤ accR → accR ≤ 1 → |(acc : ℝ) / S_REAL - accR| ≤ 4 / S_REAL →
      0 ≤ cosHornerReal x2 fuel m accR ∧ cosHornerReal x2 fuel m accR ≤ 1 ∧
      |(cosHorner52 fuel m t2 acc : ℝ) / S_REAL - cosHornerReal x2 fuel m accR| ≤ 4 / S_REAL := by
  intro fuel; induction fuel with
  | zero => intro m acc accR _ _ h0 h1 he; exact ⟨h0, h1, he⟩
  | succ f ih =>
    intro m acc accR hfm hm1 h0 h1 he
    have hm3 : 3 ≤ m := by omega
    have hd6 : 6 ≤ m * (m - 1) := by
      have hm2 : 2 ≤ m - 1 := by omega
      exact le_trans (by decide : 6 ≤ 3 * 2) (Nat.mul_le_mul hm3 hm2)
    have hd_pos : 0 < m * (m - 1) := by omega
    have hstep := cosHorner52_step_err hx2_0 hx2_le ht2 hd_pos h0 h1 he
    have hd6R : (6 : ℝ) ≤ ((m * (m - 1) : Nat) : ℝ) := by exact_mod_cast hd6
    have hfrac_le : x2 * accR / ((m * (m - 1) : Nat) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : x2 * accR ≤ 3 := by nlinarith
      linarith
    have hfrac_nn : 0 ≤ x2 * accR / ((m * (m - 1) : Nat) : ℝ) := div_nonneg (mul_nonneg hx2_0 h0) (by positivity)
    have herr4 : (1 + 15 / ((m * (m - 1) : Nat) : ℝ)) / S_REAL ≤ 4 / S_REAL := by
      apply div_le_div_of_nonneg_right _ S_REAL_pos.le
      have : 15 / ((m * (m - 1) : Nat) : ℝ) ≤ 15 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd6R
      linarith
    exact ih (m - 2) _ _ (by omega) (by omega) (by linarith) (by linarith) (le_trans hstep herr4)

theorem sinCosMidFast52_sound {k d : Nat} (hk : k < 2 ^ d) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let (c, s) := sinCosMidFast52 k d
    |(c : ℝ) / S_REAL - Real.cos tm| ≤ 32 / S_REAL ∧
    |(s : ℝ) / S_REAL - Real.sin tm| ≤ 32 / S_REAL := by
  intro tm
  unfold sinCosMidFast52
  dsimp only
  set num := 2 * k + 1
  set halfDen := 2 ^ d
  have hhd : halfDen = 2 ^ d := rfl
  have h2hd_pos : 0 < 2 * halfDen := by rw [hhd]; positivity
  have h2dR : ((2 * halfDen : Nat) : ℝ) = (2 : ℝ) ^ (d + 1) := by rw [hhd, pow_succ']; push_cast; ring
  have hS := S_REAL_pos
  have hpi := pi_mem_52
  have hpi_diff : (piHi52 : ℝ) / S_REAL - (piLo52 : ℝ) / S_REAL = 1 / S_REAL := by
    unfold piHi52 piLo52; ring
  have hpi_lt : π < 16 / 5 := by
    have : (piHi52 : ℝ) / S_REAL < 16 / 5 := by rw [S_REAL_eq]; unfold piHi52; norm_num
    linarith [hpi.2]
  set isLeft := decide (num ≤ halfDen)
  set n := if num ≤ halfDen then num else 2 * halfDen - num
  have hn_le : n ≤ halfDen := by
    dsimp only [n]
    split_ifs with h
    · exact h
    · have : num ≤ 2 * halfDen := by rw [hhd]; omega
      omega
  set θ : ℝ := (n : ℝ) * π / (2 : ℝ) ^ (d + 1)
  have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ_le : θ ≤ 8 / 5 := by
    have hnR : (n : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (show n ≤ 2 ^ d from hn_le)
    dsimp only [θ]; rw [pow_succ', div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ d by positivity]
  set t0 : Int := divFloorInt (Int.ofNat n * piLo52) (2 * halfDen)
  set x : ℝ := (t0 : ℝ) / S_REAL
  have hx_nn : 0 ≤ x := by
    have hfl := divFloorInt_spec (Int.ofNat n * piLo52) h2hd_pos
    have hnn : 0 ≤ Int.ofNat n * piLo52 := mul_nonneg (Int.natCast_nonneg n) (by unfold piLo52; norm_num)
    have h2hdZ : (0 : Int) < ((2 * halfDen : Nat) : Int) := by exact_mod_cast h2hd_pos
    have ht0_nn : 0 ≤ t0 := by nlinarith
    exact div_nonneg (by exact_mod_cast ht0_nn) hS.le
  have hx_err : |θ - x| ≤ 2 / S_REAL := by
    have hfl := divFloorInt_spec (Int.ofNat n * piLo52) h2hd_pos
    have h1 : (t0 : ℝ) * (2 : ℝ) ^ (d + 1) ≤ (n : ℝ) * (piLo52 : ℝ) := by
      rw [← h2dR]; exact_mod_cast hfl.1
    have h2 : (n : ℝ) * (piLo52 : ℝ) < ((t0 : ℝ) + 1) * (2 : ℝ) ^ (d + 1) := by
      rw [← h2dR]; exact_mod_cast hfl.2
    have h2dp : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
    have hx_le_θ : x ≤ θ := by
      dsimp only [x, θ]
      have hlo : (n : ℝ) * ((piLo52 : ℝ) / S_REAL) ≤ (n : ℝ) * π := mul_le_mul_of_nonneg_left hpi.1.le (Nat.cast_nonneg n)
      have ha : (t0 : ℝ) / S_REAL ≤ (n : ℝ) * ((piLo52 : ℝ) / S_REAL) / (2 : ℝ) ^ (d + 1) := by
        rw [le_div_iff₀ h2dp, show (t0 : ℝ) / S_REAL * (2 : ℝ) ^ (d + 1) = ((t0 : ℝ) * (2 : ℝ) ^ (d + 1)) / S_REAL by ring,
          show (n : ℝ) * ((piLo52 : ℝ) / S_REAL) = ((n : ℝ) * (piLo52 : ℝ)) / S_REAL by ring]
        exact div_le_div_of_nonneg_right h1 hS.le
      exact le_trans ha (div_le_div_of_nonneg_right hlo h2dp.le)
    have hθ_le_x2 : θ ≤ x + 2 / S_REAL := by
      have hn_ratio : (n : ℝ) / (2 : ℝ) ^ (d + 1) ≤ 1 := by
        rw [div_le_one h2dp, pow_succ']
        have hnR : (n : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (show n ≤ 2 ^ d from hn_le)
        linarith [show (0 : ℝ) < (2 : ℝ) ^ d by positivity]
      have hhi : (n : ℝ) * π / (2 : ℝ) ^ (d + 1) ≤ (n : ℝ) * ((piLo52 : ℝ) / S_REAL) / (2 : ℝ) ^ (d + 1) + 1 / S_REAL := by
        have hpi_le : π ≤ (piLo52 : ℝ) / S_REAL + 1 / S_REAL := by linarith [hpi.2, hpi_diff]
        have hm := mul_le_mul_of_nonneg_left hpi_le (div_nonneg (Nat.cast_nonneg n) h2dp.le)
        have h1 : (n : ℝ) / (2 : ℝ) ^ (d + 1) * (1 / S_REAL) ≤ 1 / S_REAL := by
          simpa using mul_le_mul_of_nonneg_right hn_ratio (by positivity : 0 ≤ 1 / S_REAL)
        linarith [show (n : ℝ) / (2 : ℝ) ^ (d + 1) * ((piLo52 : ℝ) / S_REAL + 1 / S_REAL) =
          (n : ℝ) * ((piLo52 : ℝ) / S_REAL) / (2 : ℝ) ^ (d + 1) + (n : ℝ) / (2 : ℝ) ^ (d + 1) * (1 / S_REAL) by ring,
          show (n : ℝ) / (2 : ℝ) ^ (d + 1) * π = (n : ℝ) * π / (2 : ℝ) ^ (d + 1) by ring]
      have hb : (n : ℝ) * ((piLo52 : ℝ) / S_REAL) / (2 : ℝ) ^ (d + 1) ≤ x + 1 / S_REAL := by
        dsimp only [x]; rw [← add_div, div_le_iff₀ h2dp,
          show ((t0 : ℝ) + 1) / S_REAL * (2 : ℝ) ^ (d + 1) = (((t0 : ℝ) + 1) * (2 : ℝ) ^ (d + 1)) / S_REAL by ring,
          show (n : ℝ) * ((piLo52 : ℝ) / S_REAL) = ((n : ℝ) * (piLo52 : ℝ)) / S_REAL by ring]
        exact div_le_div_of_nonneg_right h2.le hS.le
      dsimp only [θ]; linarith [show 1 / S_REAL + 1 / S_REAL = 2 / S_REAL by ring]
    rw [abs_of_nonneg (sub_nonneg.mpr hx_le_θ)]; linarith
  have hx_le : x ≤ 8 / 5 := by
    have hfl := divFloorInt_spec (Int.ofNat n * piLo52) h2hd_pos
    have : x ≤ θ := by
      have h1 : (t0 : ℝ) * (2 : ℝ) ^ (d + 1) ≤ (n : ℝ) * (piLo52 : ℝ) := by rw [← h2dR]; exact_mod_cast hfl.1
      have hlo : (n : ℝ) * ((piLo52 : ℝ) / S_REAL) ≤ (n : ℝ) * π := mul_le_mul_of_nonneg_left hpi.1.le (Nat.cast_nonneg n)
      have h2dp : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
      dsimp only [x, θ]
      have ha : (t0 : ℝ) / S_REAL ≤ (n : ℝ) * ((piLo52 : ℝ) / S_REAL) / (2 : ℝ) ^ (d + 1) := by
        rw [le_div_iff₀ h2dp, show (t0 : ℝ) / S_REAL * (2 : ℝ) ^ (d + 1) = ((t0 : ℝ) * (2 : ℝ) ^ (d + 1)) / S_REAL by ring,
          show (n : ℝ) * ((piLo52 : ℝ) / S_REAL) = ((n : ℝ) * (piLo52 : ℝ)) / S_REAL by ring]
        exact div_le_div_of_nonneg_right h1 hS.le
      exact le_trans ha (div_le_div_of_nonneg_right hlo h2dp.le)
    linarith
  have hx2_le : x ^ 2 ≤ 3 := by nlinarith
  set t2 : Int := mulF t0 t0
  have ht2_err : |(t2 : ℝ) / S_REAL - x ^ 2| ≤ 1 / S_REAL := by
    simpa [t2, x, sq] using mulF_err t0 t0
  have h1S : ((S_INT : Int) : ℝ) / S_REAL = 1 := by rw [S_INT_cast, div_self hS.ne']
  have hcos9 := cosHorner52_inv (sq_nonneg x) hx2_le ht2_err 9 20 S_INT 1 (by omega) (by omega) zero_le_one le_rfl
    (by rw [h1S, sub_self, abs_zero]; positivity)
  have hcos10_err : |(cosHorner52 10 20 t2 S_INT : ℝ) / S_REAL - cosHornerReal (x ^ 2) 10 20 1| ≤ 9 / S_REAL := by
    have hsp1 : ∀ (f m : Nat) (acc : Int),
        cosHorner52 (f + 1) m t2 acc = cosHorner52 1 (m - 2 * f) t2 (cosHorner52 f m t2 acc) := by
      intro f; induction f with
      | zero => intro m acc; rfl
      | succ k ih => intro m acc; simp only [cosHorner52]; rw [show m - 2 * (k + 1) = m - 2 - 2 * k by omega]; exact ih (m - 2) _
    have hsp2 : ∀ (f m : Nat) (accR : ℝ),
        cosHornerReal (x ^ 2) (f + 1) m accR = cosHornerReal (x ^ 2) 1 (m - 2 * f) (cosHornerReal (x ^ 2) f m accR) := by
      intro f; induction f with
      | zero => intro m accR; rfl
      | succ k ih => intro m accR; simp only [cosHornerReal]; rw [show m - 2 * (k + 1) = m - 2 - 2 * k by omega]; exact ih (m - 2) _
    rw [hsp1 9 20 S_INT, hsp2 9 20 1]
    have hm2 : 20 - 2 * 9 = 2 := by omega
    rw [hm2]
    have hst := cosHorner52_step_err (sq_nonneg x) hx2_le ht2_err (by norm_num : 0 < 2 * (2 - 1)) hcos9.1 hcos9.2.1 hcos9.2.2
    have h9 : (1 + 15 / ((2 * (2 - 1) : Nat) : ℝ)) / S_REAL ≤ 9 / S_REAL := by
      apply div_le_div_of_nonneg_right _ hS.le; norm_num
    simpa [cosHorner52, cosHornerReal] using le_trans hst h9
  have hsin10 := cosHorner52_inv (sq_nonneg x) hx2_le ht2_err 10 21 S_INT 1 (by omega) (by omega) zero_le_one le_rfl
    (by rw [h1S, sub_self, abs_zero]; positivity)
  have hsin_err : |(mulF t0 (cosHorner52 10 21 t2 S_INT) : ℝ) / S_REAL - x * cosHornerReal (x ^ 2) 10 21 1| ≤ 8 / S_REAL := by
    have hm := mulF_err t0 (cosHorner52 10 21 t2 S_INT)
    have hdecomp : (mulF t0 (cosHorner52 10 21 t2 S_INT) : ℝ) / S_REAL - x * cosHornerReal (x ^ 2) 10 21 1 =
        ((mulF t0 (cosHorner52 10 21 t2 S_INT) : ℝ) / S_REAL - x * ((cosHorner52 10 21 t2 S_INT : ℝ) / S_REAL)) +
        x * ((cosHorner52 10 21 t2 S_INT : ℝ) / S_REAL - cosHornerReal (x ^ 2) 10 21 1) := by ring
    rw [hdecomp]
    have htri := abs_add_le ((mulF t0 (cosHorner52 10 21 t2 S_INT) : ℝ) / S_REAL - x * ((cosHorner52 10 21 t2 S_INT : ℝ) / S_REAL))
      (x * ((cosHorner52 10 21 t2 S_INT : ℝ) / S_REAL - cosHornerReal (x ^ 2) 10 21 1))
    rw [abs_mul, abs_of_nonneg hx_nn] at htri
    have h2 : x * |(cosHorner52 10 21 t2 S_INT : ℝ) / S_REAL - cosHornerReal (x ^ 2) 10 21 1| ≤ (8 / 5) * (4 / S_REAL) :=
      mul_le_mul hx_le hsin10.2.2 (abs_nonneg _) (by norm_num)
    have h4S : 4 / S_REAL = 4 * (1 / S_REAL) := by ring
    have h8S : 8 / S_REAL = 8 * (1 / S_REAL) := by ring
    linarith [div_pos one_pos hS]
  rcases abs_cos_sin_sub_taylor (by rwa [abs_of_nonneg hx_nn]) with ⟨htay_c, htay_s⟩
  rw [← cosHornerReal_20_eq] at htay_c
  rw [← cosHornerReal_21_eq] at htay_s
  have hcos_lip : |Real.cos θ - Real.cos x| ≤ 2 / S_REAL := le_trans (Real.abs_cos_sub_cos_le θ x) hx_err
  have hsin_lip : |Real.sin θ - Real.sin x| ≤ 2 / S_REAL := le_trans (Real.abs_sin_sub_sin_le θ x) hx_err
  have hc_θ : |(cosHorner52 10 20 t2 S_INT : ℝ) / S_REAL - Real.cos θ| ≤ 32 / S_REAL := by
    have h1 := abs_sub_le ((cosHorner52 10 20 t2 S_INT : ℝ) / S_REAL) (cosHornerReal (x ^ 2) 10 20 1) (Real.cos x)
    have h2 := abs_sub_le ((cosHorner52 10 20 t2 S_INT : ℝ) / S_REAL) (Real.cos x) (Real.cos θ)
    rw [abs_sub_comm (Real.cos x) (cosHornerReal (x ^ 2) 10 20 1)] at htay_c
    rw [abs_sub_comm (Real.cos θ) (Real.cos x)] at hcos_lip
    have h9S : 9 / S_REAL = 9 * (1 / S_REAL) := by ring
    have h2S : 2 / S_REAL = 2 * (1 / S_REAL) := by ring
    have h32S : 32 / S_REAL = 32 * (1 / S_REAL) := by ring
    linarith [div_pos one_pos hS]
  have hs_θ : |(mulF t0 (cosHorner52 10 21 t2 S_INT) : ℝ) / S_REAL - Real.sin θ| ≤ 32 / S_REAL := by
    have h1 := abs_sub_le ((mulF t0 (cosHorner52 10 21 t2 S_INT) : ℝ) / S_REAL) (x * cosHornerReal (x ^ 2) 10 21 1) (Real.sin x)
    have h2 := abs_sub_le ((mulF t0 (cosHorner52 10 21 t2 S_INT) : ℝ) / S_REAL) (Real.sin x) (Real.sin θ)
    rw [abs_sub_comm (Real.sin x) (x * cosHornerReal (x ^ 2) 10 21 1)] at htay_s
    rw [abs_sub_comm (Real.sin θ) (Real.sin x)] at hsin_lip
    have h8S : 8 / S_REAL = 8 * (1 / S_REAL) := by ring
    have h2S : 2 / S_REAL = 2 * (1 / S_REAL) := by ring
    have h32S : 32 / S_REAL = 32 * (1 / S_REAL) := by ring
    linarith [div_pos one_pos hS]
  by_cases hle : num ≤ halfDen
  · have hθ_eq : θ = tm := by
      have hn_eq : n = num := by dsimp only [n]; simp only [hle, ↓reduceIte]
      dsimp only [θ, tm]; rw [hn_eq]; dsimp only [num]; push_cast; rfl
    simp only [hle, ↓reduceIte]
    rw [← hθ_eq]; exact ⟨hc_θ, hs_θ⟩
  · have hθ_eq : θ = π - tm := by
      have hle2 : num ≤ 2 * halfDen := by rw [hhd]; omega
      have hn_eq : (n : ℝ) = (2 : ℝ) ^ (d + 1) - (2 * k + 1 : ℝ) := by
        have hn_sub : n = 2 * halfDen - num := by dsimp only [n]; simp only [hle, ↓reduceIte]
        rw [hn_sub, Nat.cast_sub hle2, hhd]; dsimp only [num]; push_cast; rw [pow_succ']
      dsimp only [θ, tm]; rw [hn_eq]; field_simp [show (2 : ℝ) ^ (d + 1) ≠ 0 by positivity]
    simp only [hle, ↓reduceIte]
    rw [hθ_eq, Real.cos_pi_sub] at hc_θ
    rw [hθ_eq, Real.sin_pi_sub] at hs_θ
    refine ⟨?_, hs_θ⟩
    have hneg : ((-cosHorner52 10 20 t2 S_INT : Int) : ℝ) / S_REAL - Real.cos tm =
        -((cosHorner52 10 20 t2 S_INT : ℝ) / S_REAL - (-Real.cos tm)) := by push_cast; ring
    rw [hneg, abs_neg]; exact hc_θ

theorem buildZPowers52_sound {k d : Nat} (hk : k < 2 ^ d) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let z : ℂ := circleMap 0 1 tm
    let zp := buildZPowers52 k d
    ‖toC (zp.z1x, zp.z1y) - z‖ ≤ (zp.e1 : ℝ) / S_REAL ∧
    ‖toC (zp.z2x, zp.z2y) - z ^ 2‖ ≤ (zp.e2 : ℝ) / S_REAL ∧
    ‖toC (zp.z3x, zp.z3y) - z ^ 3‖ ≤ (zp.e3 : ℝ) / S_REAL ∧
    ‖toC (zp.z4x, zp.z4y) - z ^ 4‖ ≤ (zp.e4 : ℝ) / S_REAL := by
  intro tm z zp
  rcases sinCosMidFast52_sound hk with ⟨hc, hs⟩
  have hSpos := S_REAL_pos
  have hz_eq : z = ((Real.cos tm : ℝ) : ℂ) + ((Real.sin tm : ℝ) : ℂ) * Complex.I := by
    simp [z, circleMap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hz1 : ‖z‖ = 1 := by simp [z, circleMap]
  have he1 : ‖toC (zp.z1x, zp.z1y) - z‖ ≤ (zp.e1 : ℝ) / S_REAL := by
    have hz1x : zp.z1x = (sinCosMidFast52 k d).1 := by simp [zp, buildZPowers52]
    have hz1y : zp.z1y = (sinCosMidFast52 k d).2 := by simp [zp, buildZPowers52]
    have hre : (toC (zp.z1x, zp.z1y) - z).re = ((sinCosMidFast52 k d).1 : ℝ) / S_REAL - Real.cos tm := by
      rw [hz_eq, hz1x, Complex.sub_re, toC_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    have him : (toC (zp.z1x, zp.z1y) - z).im = ((sinCosMidFast52 k d).2 : ℝ) / S_REAL - Real.sin tm := by
      rw [hz_eq, hz1y, Complex.sub_im, toC_im]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero]
    have hnorm := Complex.norm_le_abs_re_add_abs_im (toC (zp.z1x, zp.z1y) - z)
    rw [hre, him] at hnorm
    have hc' : |((sinCosMidFast52 k d).1 : ℝ) / S_REAL - Real.cos tm| ≤ 32 / S_REAL := hc
    have hs' : |((sinCosMidFast52 k d).2 : ℝ) / S_REAL - Real.sin tm| ≤ 32 / S_REAL := hs
    have hdef : (zp.e1 : ℝ) = 64 := by simp [zp, buildZPowers52]
    rw [hdef]; linarith [show 32 / S_REAL + 32 / S_REAL = 64 / S_REAL by ring]
  have hS_big : (1000000000000 : ℝ) ≤ S_REAL := by rw [S_REAL_eq]; norm_num
  have hmul_err : ∀ (ax ay bx by_ : Int) (u v : ℂ) (ea eb : Nat),
      ‖u‖ = 1 → ‖v‖ = 1 →
      ‖toC (ax, ay) - u‖ ≤ (ea : ℝ) / S_REAL →
      ‖toC (bx, by_) - v‖ ≤ (eb : ℝ) / S_REAL →
      (ea : ℝ) * (eb : ℝ) ≤ 2 * S_REAL →
      ‖toC (cMulS ax ay bx by_) - u * v‖ ≤ ((ea + eb + 4 : Nat) : ℝ) / S_REAL := by
    intro ax ay bx by_ u v ea eb hu hv ha hb hab
    have hcm := norm_toC_cMulS_sub ax ay bx by_
    have hsplit : toC (cMulS ax ay bx by_) - u * v =
        (toC (cMulS ax ay bx by_) - toC (ax, ay) * toC (bx, by_)) +
        (toC (ax, ay) - u) * (toC (bx, by_) - v) +
        (toC (ax, ay) - u) * v + u * (toC (bx, by_) - v) := by ring
    rw [hsplit]
    have hnorm4 : ∀ a b c d : ℂ, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
      fun a b c d => le_trans (norm_add_le _ _)
        (add_le_add (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    have ht2 : ‖(toC (ax, ay) - u) * (toC (bx, by_) - v)‖ ≤ 2 / S_REAL := by
      rw [norm_mul]
      have h1 := mul_le_mul ha hb (norm_nonneg _) (by positivity)
      have h2 : ((ea : ℝ) / S_REAL) * ((eb : ℝ) / S_REAL) ≤ 2 / S_REAL := by
        rw [div_mul_div_comm, ← sq, div_le_div_iff₀ (sq_pos_of_pos hSpos) hSpos]; nlinarith
      linarith
    have ht3 : ‖(toC (ax, ay) - u) * v‖ ≤ (ea : ℝ) / S_REAL := by rw [norm_mul, hv, mul_one]; exact ha
    have ht4 : ‖u * (toC (bx, by_) - v)‖ ≤ (eb : ℝ) / S_REAL := by rw [norm_mul, hu, one_mul]; exact hb
    have h4S : 2 / S_REAL + 2 / S_REAL = 4 / S_REAL := by ring
    exact le_trans (hnorm4 _ _ _ _) (by push_cast; rw [add_div, add_div]; linarith)
  have he1v : zp.e1 = 64 := rfl
  have he2v : zp.e2 = 132 := rfl
  have he3v : zp.e3 = 200 := rfl
  have he4v : zp.e4 = 268 := rfl
  have he2 : ‖toC (zp.z2x, zp.z2y) - z ^ 2‖ ≤ (zp.e2 : ℝ) / S_REAL := by
    have h1 := hmul_err zp.z1x zp.z1y zp.z1x zp.z1y z z zp.e1 zp.e1 hz1 hz1 he1 he1 (by rw [he1v]; push_cast; linarith)
    have hdef : zp.e2 = zp.e1 + zp.e1 + 4 := by rw [he1v, he2v]
    have hz2 : (zp.z2x, zp.z2y) = cMulS zp.z1x zp.z1y zp.z1x zp.z1y := rfl
    rw [sq, hz2, hdef]; exact h1
  have hz2_norm : ‖z ^ 2‖ = 1 := by rw [norm_pow, hz1, one_pow]
  have he3 : ‖toC (zp.z3x, zp.z3y) - z ^ 3‖ ≤ (zp.e3 : ℝ) / S_REAL := by
    have h1 := hmul_err zp.z2x zp.z2y zp.z1x zp.z1y (z ^ 2) z zp.e2 zp.e1 hz2_norm hz1 he2 he1
      (by rw [he1v, he2v]; push_cast; linarith)
    have hdef : zp.e3 = zp.e2 + zp.e1 + 4 := by rw [he1v, he2v, he3v]
    have hz3 : (zp.z3x, zp.z3y) = cMulS zp.z2x zp.z2y zp.z1x zp.z1y := rfl
    rw [show z ^ 3 = z ^ 2 * z by ring, hz3, hdef]; exact h1
  have he4 : ‖toC (zp.z4x, zp.z4y) - z ^ 4‖ ≤ (zp.e4 : ℝ) / S_REAL := by
    have h1 := hmul_err zp.z2x zp.z2y zp.z2x zp.z2y (z ^ 2) (z ^ 2) zp.e2 zp.e2 hz2_norm hz2_norm he2 he2
      (by rw [he2v]; push_cast; linarith)
    have hdef : zp.e4 = zp.e2 + zp.e2 + 4 := by rw [he2v, he4v]
    have hz4 : (zp.z4x, zp.z4y) = cMulS zp.z2x zp.z2y zp.z2x zp.z2y := rfl
    rw [show z ^ 4 = z ^ 2 * z ^ 2 by ring, hz4, hdef]; exact h1
  exact ⟨he1, he2, he3, he4⟩


private theorem two_pow_pos (n : Nat) : (0 : ℝ) < (2 : ℝ) ^ n :=
  pow_pos (by norm_num : (0 : ℝ) < 2) n

theorem shift268_err (x : Int) :
    |(x : ℝ) / F_REAL - (floorDiv2Pow x 268 : ℝ) / S_REAL| ≤ 1 / S_REAL := by
  have hsp := floorDiv2Pow_spec x 268
  have hF : F_REAL = S_REAL * (2 : ℝ) ^ (268 : Nat) := by
    rw [F_REAL_eq_pow, S_REAL_eq_pow, ← pow_add]; congr 1
  have h1 : (floorDiv2Pow x 268 : ℝ) * (2 : ℝ) ^ (268 : Nat) ≤ (x : ℝ) := by
    have h := Int.cast_le (R := ℝ).mpr hsp.1
    rwa [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
  have h2 : (x : ℝ) < ((floorDiv2Pow x 268 : ℝ) + 1) * (2 : ℝ) ^ (268 : Nat) := by
    have h := Int.cast_lt (R := ℝ).mpr hsp.2
    rwa [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_pow, Int.cast_ofNat] at h
  have hSpos := S_REAL_pos
  have h2p : (0 : ℝ) < (2 : ℝ) ^ (268 : Nat) := two_pow_pos 268
  generalize (2 : ℝ) ^ (268 : Nat) = P268 at hF h1 h2 h2p
  rw [hF, abs_le]
  constructor
  · have : (floorDiv2Pow x 268 : ℝ) / S_REAL ≤ (x : ℝ) / (S_REAL * P268) := by
      rw [div_le_div_iff₀ hSpos (mul_pos hSpos h2p)]; nlinarith
    linarith [div_pos one_pos hSpos]
  · have : (x : ℝ) / (S_REAL * P268) ≤ ((floorDiv2Pow x 268 : ℝ) + 1) / S_REAL := by
      rw [div_le_div_iff₀ (mul_pos hSpos h2p) hSpos]; nlinarith
    rw [add_div] at this; linarith

theorem alphaToUV52_err {ar ai u52 v52 : Int} (h : alphaToUV52 ar ai = some (u52, v52)) :
    let α := toC320 (ar, ai)
    let r := α - α ^ 2
    |-2 * r.re - (u52 : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL) ∧
    |(r.re ^ 2 + r.im ^ 2) - (v52 : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL) := by
  unfold alphaToUV52 at h
  cases huv : alphaToUV320 ar ai with
  | none => simp [huv] at h
  | some uv320 =>
    rcases uv320 with ⟨u320, v320⟩
    simp only [huv, Option.map_some, Option.some.injEq, uv320To52, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have h0 := alphaToUV320_err huv (w := (0 : ℂ)) (by norm_num)
    have h1 := alphaToUV320_err huv (w := (1 : ℂ)) (by norm_num)
    have hm1 := alphaToUV320_err huv (w := (-1 : ℂ)) (by norm_num)
    rw [denQuadExact_eq_quad] at h0 h1 hm1
    set α := toC320 (ar, ai)
    set r := α - α ^ 2
    have hFge : (19 : ℝ) / F_REAL ≤ 1 / (4 * S_REAL) := by
      have hF : F_REAL = S_REAL * (2 : ℝ) ^ (268 : Nat) := by
        rw [F_REAL_eq_pow, S_REAL_eq_pow, ← pow_add]; congr 1
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (268 : Nat) := two_pow_pos 268
      have h76 : (76 : ℝ) ≤ (2 : ℝ) ^ (7 : Nat) := by norm_num
      have hpow : (2 : ℝ) ^ (7 : Nat) ≤ (2 : ℝ) ^ (268 : Nat) := pow_le_pow_right₀ (by norm_num) (by decide)
      generalize (2 : ℝ) ^ (268 : Nat) = P268 at hF h2p hpow
      rw [hF, div_le_div_iff₀ (mul_pos S_REAL_pos h2p) (mul_pos (by norm_num : (0 : ℝ) < 4) S_REAL_pos)]
      nlinarith [S_REAL_pos]
    have hv320 : |(r.re ^ 2 + r.im ^ 2) - (v320 : ℝ) / F_REAL| ≤ 19 / F_REAL := by
      have heq : (((r.re ^ 2 + r.im ^ 2 : ℝ) : ℂ) - ((v320 : ℝ) / F_REAL : ℂ)) =
          ((((r.re ^ 2 + r.im ^ 2) - (v320 : ℝ) / F_REAL : ℝ) : ℂ)) := by push_cast; ring
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at h0
      rw [heq, Complex.norm_real, Real.norm_eq_abs] at h0
      exact h0
    have hu320 : |-2 * r.re - (u320 : ℝ) / F_REAL| ≤ 19 / F_REAL := by
      set du : ℝ := -2 * r.re - (u320 : ℝ) / F_REAL
      set dv : ℝ := (r.re ^ 2 + r.im ^ 2) - (v320 : ℝ) / F_REAL
      have h1' : |du + dv| ≤ 19 / F_REAL := by
        have heq : (1 ^ 2 + ((-2 * r.re : ℝ) : ℂ) * 1 + ((r.re ^ 2 + r.im ^ 2 : ℝ) : ℂ)) -
            (1 ^ 2 + ((u320 : ℝ) / F_REAL : ℂ) * 1 + ((v320 : ℝ) / F_REAL : ℂ)) = ((du + dv : ℝ) : ℂ) := by
          dsimp only [du, dv]; push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs] at h1; exact h1
      have hm1' : |-du + dv| ≤ 19 / F_REAL := by
        have heq : ((-1 : ℂ) ^ 2 + ((-2 * r.re : ℝ) : ℂ) * (-1) + ((r.re ^ 2 + r.im ^ 2 : ℝ) : ℂ)) -
            ((-1 : ℂ) ^ 2 + ((u320 : ℝ) / F_REAL : ℂ) * (-1) + ((v320 : ℝ) / F_REAL : ℂ)) = ((-du + dv : ℝ) : ℂ) := by
          dsimp only [du, dv]; push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs] at hm1; exact hm1
      have hsub : |2 * du| ≤ |du + dv| + |-du + dv| := by
        have : 2 * du = (du + dv) - (-du + dv) := by ring
        rw [this]; exact abs_sub _ _
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hsub
      linarith
    have hsu := shift268_err u320
    have hsv := shift268_err v320
    have h54 : 1 / (4 * S_REAL) + 1 / S_REAL = 5 / (4 * S_REAL) := by ring
    constructor
    · have := abs_add_le (-2 * r.re - (u320 : ℝ) / F_REAL) ((u320 : ℝ) / F_REAL - (floorDiv2Pow u320 268 : ℝ) / S_REAL)
      have heq : (-2 * r.re - (u320 : ℝ) / F_REAL) + ((u320 : ℝ) / F_REAL - (floorDiv2Pow u320 268 : ℝ) / S_REAL) =
          -2 * r.re - (floorDiv2Pow u320 268 : ℝ) / S_REAL := by ring
      rw [heq] at this; linarith
    · have := abs_add_le ((r.re ^ 2 + r.im ^ 2) - (v320 : ℝ) / F_REAL) ((v320 : ℝ) / F_REAL - (floorDiv2Pow v320 268 : ℝ) / S_REAL)
      have heq : ((r.re ^ 2 + r.im ^ 2) - (v320 : ℝ) / F_REAL) + ((v320 : ℝ) / F_REAL - (floorDiv2Pow v320 268 : ℝ) / S_REAL) =
          (r.re ^ 2 + r.im ^ 2) - (floorDiv2Pow v320 268 : ℝ) / S_REAL := by ring
      rw [heq] at this; linarith

theorem quad_approx_err {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    {u v : Int} {uR vR : ℝ}
    (hu : |uR - (u : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL))
    (hv : |vR - (v : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let zp := buildZPowers52 k d
    let omU := S_INT - u
    let f0x := v + mulF u zp.z1x + mulF omU zp.z2x - 2 * zp.z3x + zp.z4x
    let f0y := mulF u zp.z1y + mulF omU zp.z2y - 2 * zp.z3y + zp.z4y
    let g1x := mulF u zp.z1x + 2 * mulF omU zp.z2x - 6 * zp.z3x + 4 * zp.z4x
    let g1y := mulF u zp.z1y + 2 * mulF omU zp.z2y - 6 * zp.z3y + 4 * zp.z4y
    let f1x := -g1y
    let f1y := g1x
    let uMag : Nat := (u.natAbs + S_NAT - 1) / S_NAT + 1
    let omMag : Nat := (omU.natAbs + S_NAT - 1) / S_NAT + 1
    let ef0 : Nat := 8 + uMag * zp.e1 + omMag * zp.e2 + 2 * zp.e3 + zp.e4
    let ef1 : Nat := 16 + uMag * zp.e1 + 2 * omMag * zp.e2 + 6 * zp.e3 + 4 * zp.e4
    let m2S : Nat := u.natAbs + 4 * omU.natAbs + 34 * S_NAT + 16
    let r2S : Nat := ceilDivNat (rHi * rHi) S_NAT
    let tail0 : Nat := ceilDivNat (m2S * r2S) (2 * S_NAT)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖(w ^ 2 + (uR : ℂ) * w + (vR : ℂ)) - (toC (f0x, f0y) + (s : ℂ) * toC (f1x, f1y))‖ ≤
        ((ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL ∧
      ‖(w ^ 2 + (uR : ℂ) * w + (vR : ℂ)) - toC (f0x, f0y)‖ ≤
        ((ef0 + ceilDivNat ((f1x.natAbs + f1y.natAbs + ef1) * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL := by
  intro tm zp omU f0x f0y g1x g1y f1x f1y uMag omMag ef0 ef1 m2S r2S tail0 s hs
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by unfold S_NAT; norm_num
  rcases buildZPowers52_sound hk with ⟨he1, he2, he3, he4⟩
  rcases quad_trig_derivs uR vR with ⟨hfeq, hd1, hd2, hcont, hbd⟩
  set z : ℂ := circleMap 0 1 tm
  have hz1 : ‖z‖ = 1 := by simp [z, circleMap]
  have huMag : |(u : ℝ) / S_REAL| ≤ (uMag : ℝ) := by
    rw [abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, div_le_iff₀ hSpos]
    have hnat : u.natAbs ≤ uMag * S_NAT := by
      dsimp only [uMag]
      have hc := ceilDivNat_le_real u.natAbs S_NAT hSnat_pos
      unfold ceilDivNat at hc
      have : (u.natAbs : ℝ) ≤ ((u.natAbs + S_NAT - 1) / S_NAT : Nat) * (S_NAT : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos.mpr hSnat_pos)).mp hc
      have h1 : u.natAbs ≤ ((u.natAbs + S_NAT - 1) / S_NAT) * S_NAT := by exact_mod_cast this
      nlinarith
    unfold S_REAL; exact_mod_cast hnat
  have homMag : |(omU : ℝ) / S_REAL| ≤ (omMag : ℝ) := by
    rw [abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, div_le_iff₀ hSpos]
    have hnat : omU.natAbs ≤ omMag * S_NAT := by
      dsimp only [omMag]
      have hc := ceilDivNat_le_real omU.natAbs S_NAT hSnat_pos
      unfold ceilDivNat at hc
      have : (omU.natAbs : ℝ) ≤ ((omU.natAbs + S_NAT - 1) / S_NAT : Nat) * (S_NAT : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos.mpr hSnat_pos)).mp hc
      have h1 : omU.natAbs ≤ ((omU.natAbs + S_NAT - 1) / S_NAT) * S_NAT := by exact_mod_cast this
      nlinarith
    unfold S_REAL; exact_mod_cast hnat
  have homU_eq : (omU : ℝ) / S_REAL = 1 - (u : ℝ) / S_REAL := by
    dsimp only [omU]; push_cast [S_INT_cast]; field_simp [hSpos.ne']
  have hmulC : ∀ (c x y : Int), ‖toC (mulF c x, mulF c y) - (((c : ℝ) / S_REAL : ℝ) : ℂ) * toC (x, y)‖ ≤ 2 / S_REAL := by
    intro c x y
    have h1 := mulF_err c x
    have h2 := mulF_err c y
    have hnorm := Complex.norm_le_abs_re_add_abs_im (toC (mulF c x, mulF c y) - (((c : ℝ) / S_REAL : ℝ) : ℂ) * toC (x, y))
    have hre : (toC (mulF c x, mulF c y) - (((c : ℝ) / S_REAL : ℝ) : ℂ) * toC (x, y)).re =
        (mulF c x : ℝ) / S_REAL - ((c : ℝ) / S_REAL) * ((x : ℝ) / S_REAL) := by simp [toC]
    have him : (toC (mulF c x, mulF c y) - (((c : ℝ) / S_REAL : ℝ) : ℂ) * toC (x, y)).im =
        (mulF c y : ℝ) / S_REAL - ((c : ℝ) / S_REAL) * ((y : ℝ) / S_REAL) := by simp [toC]
    rw [hre, him] at hnorm; linarith [show 1 / S_REAL + 1 / S_REAL = 2 / S_REAL by ring]
  set z1 := toC (zp.z1x, zp.z1y)
  set z2 := toC (zp.z2x, zp.z2y)
  set z3 := toC (zp.z3x, zp.z3y)
  set z4 := toC (zp.z4x, zp.z4y)
  set uC : ℂ := Complex.ofReal ((u : ℝ) / S_REAL)
  set omC : ℂ := Complex.ofReal ((omU : ℝ) / S_REAL)
  set f0_ex : ℂ := (vR : ℂ) + (uR : ℂ) * z + ((1 - uR : ℝ) : ℂ) * z ^ 2 - 2 * z ^ 3 + z ^ 4
  have hf0_err : ‖f0_ex - toC (f0x, f0y)‖ ≤ (ef0 : ℝ) / S_REAL := by
    have hf0_decomp : toC (f0x, f0y) =
        (((v : ℝ) / S_REAL : ℝ) : ℂ) + toC (mulF u zp.z1x, mulF u zp.z1y) +
        toC (mulF omU zp.z2x, mulF omU zp.z2y) - 2 * z3 + z4 := by
      apply Complex.ext <;> simp [f0x, f0y, z3, z4, toC] <;> ring
    rw [hf0_decomp]
    have hsplit : f0_ex - ((((v : ℝ) / S_REAL : ℝ) : ℂ) + toC (mulF u zp.z1x, mulF u zp.z1y) +
        toC (mulF omU zp.z2x, mulF omU zp.z2y) - 2 * z3 + z4) =
        (((vR - (v : ℝ) / S_REAL : ℝ) : ℂ) + ((uR - (u : ℝ) / S_REAL : ℝ) : ℂ) * (z - z ^ 2)) +
        (uC * z1 - toC (mulF u zp.z1x, mulF u zp.z1y)) +
        (omC * z2 - toC (mulF omU zp.z2x, mulF omU zp.z2y)) +
        uC * (z - z1) + omC * (z ^ 2 - z2) + (-2) * (z ^ 3 - z3) + (z ^ 4 - z4) := by
      dsimp only [f0_ex, uC, omC]; rw [homU_eq]; push_cast; ring
    rw [hsplit]
    have ht0 : ‖(((vR - (v : ℝ) / S_REAL : ℝ) : ℂ) + ((uR - (u : ℝ) / S_REAL : ℝ) : ℂ) * (z - z ^ 2))‖ ≤ 4 / S_REAL := by
      have hw2 : ‖z - z ^ 2‖ ≤ 2 := le_trans (norm_sub_le _ _) (by rw [norm_pow, hz1]; norm_num)
      have h1 : ‖(((vR - (v : ℝ) / S_REAL : ℝ) : ℂ) + ((uR - (u : ℝ) / S_REAL : ℝ) : ℂ) * (z - z ^ 2))‖ ≤
          |vR - (v : ℝ) / S_REAL| + |uR - (u : ℝ) / S_REAL| * ‖z - z ^ 2‖ := by
        calc
          _ ≤ ‖((vR - (v : ℝ) / S_REAL : ℝ) : ℂ)‖ + ‖((uR - (u : ℝ) / S_REAL : ℝ) : ℂ)‖ * ‖z - z ^ 2‖ := by
              rw [← norm_mul]
              exact norm_add_le ((vR - (v : ℝ) / S_REAL : ℝ) : ℂ) (((uR - (u : ℝ) / S_REAL : ℝ) : ℂ) * (z - z ^ 2))
          _ = _ := by rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hm := mul_le_mul hu hw2 (norm_nonneg _) (by positivity)
      have h4S : 5 / (4 * S_REAL) + 5 / (4 * S_REAL) * 2 ≤ 4 / S_REAL := by
        have hpos := div_pos one_pos hSpos
        have hA : 5 / (4 * S_REAL) = (5 / 4) * (1 / S_REAL) := by ring
        have hB : 4 / S_REAL = 4 * (1 / S_REAL) := by ring
        linarith
      linarith
    have hm1 : ‖uC * z1 - toC (mulF u zp.z1x, mulF u zp.z1y)‖ ≤ 2 / S_REAL := by
      rw [norm_sub_rev]; exact hmulC u zp.z1x zp.z1y
    have hm2 : ‖omC * z2 - toC (mulF omU zp.z2x, mulF omU zp.z2y)‖ ≤ 2 / S_REAL := by
      rw [norm_sub_rev]; exact hmulC omU zp.z2x zp.z2y
    have hz1_t : ‖uC * (z - z1)‖ ≤ (uMag : ℝ) * ((zp.e1 : ℝ) / S_REAL) := by
      rw [norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul huMag he1 (norm_nonneg _) (Nat.cast_nonneg _)
    have hz2_t : ‖omC * (z ^ 2 - z2)‖ ≤ (omMag : ℝ) * ((zp.e2 : ℝ) / S_REAL) := by
      rw [norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul homMag he2 (norm_nonneg _) (Nat.cast_nonneg _)
    have hz3_t : ‖(-2 : ℂ) * (z ^ 3 - z3)‖ ≤ 2 * ((zp.e3 : ℝ) / S_REAL) := by
      rw [norm_mul, norm_sub_rev, show ‖(-2 : ℂ)‖ = 2 by norm_num]; linarith
    have hz4_t : ‖z ^ 4 - z4‖ ≤ (zp.e4 : ℝ) / S_REAL := by rw [norm_sub_rev]; exact he4
    have hnorm7 : ∀ a b c d e f g : ℂ, ‖a + b + c + d + e + f + g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ :=
      fun a b c d e f g => le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
        (add_le_add (le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
        (add_le_add (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    have hef0_eq : (ef0 : ℝ) / S_REAL = 8 / S_REAL + (uMag : ℝ) * ((zp.e1 : ℝ) / S_REAL) +
        (omMag : ℝ) * ((zp.e2 : ℝ) / S_REAL) + 2 * ((zp.e3 : ℝ) / S_REAL) + (zp.e4 : ℝ) / S_REAL := by
      dsimp only [ef0]; push_cast; ring
    have h8S : 4 / S_REAL + 2 / S_REAL + 2 / S_REAL = 8 / S_REAL := by ring
    exact le_trans (hnorm7 _ _ _ _ _ _ _) (by linarith)
  set f1_ex : ℂ := Complex.I * ((uR : ℂ) * z + (2 * (1 - uR) : ℂ) * z ^ 2 - 6 * z ^ 3 + 4 * z ^ 4)
  have hf1_err : ‖f1_ex - toC (f1x, f1y)‖ ≤ (ef1 : ℝ) / S_REAL := by
    have hf1_eq : toC (f1x, f1y) = Complex.I * toC (g1x, g1y) := by
      apply Complex.ext <;> simp [f1x, f1y, toC]; ring
    rw [hf1_eq, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
    have hg1_decomp : toC (g1x, g1y) =
        toC (mulF u zp.z1x, mulF u zp.z1y) + 2 * toC (mulF omU zp.z2x, mulF omU zp.z2y) -
        6 * z3 + 4 * z4 := by
      apply Complex.ext <;> simp [g1x, g1y, z3, z4, toC] <;> ring
    rw [hg1_decomp]
    have hsplit : ((uR : ℂ) * z + (2 * (1 - uR) : ℂ) * z ^ 2 - 6 * z ^ 3 + 4 * z ^ 4) -
        (toC (mulF u zp.z1x, mulF u zp.z1y) + 2 * toC (mulF omU zp.z2x, mulF omU zp.z2y) - 6 * z3 + 4 * z4) =
        ((uR - (u : ℝ) / S_REAL : ℝ) : ℂ) * (z - 2 * z ^ 2) +
        (uC * z1 - toC (mulF u zp.z1x, mulF u zp.z1y)) +
        2 * (omC * z2 - toC (mulF omU zp.z2x, mulF omU zp.z2y)) +
        uC * (z - z1) + (2 * omC) * (z ^ 2 - z2) + (-6) * (z ^ 3 - z3) + 4 * (z ^ 4 - z4) := by
      dsimp only [uC, omC]; rw [homU_eq]; push_cast; ring
    rw [hsplit]
    have ht0 : ‖((uR - (u : ℝ) / S_REAL : ℝ) : ℂ) * (z - 2 * z ^ 2)‖ ≤ 10 / S_REAL := by
      have hw3 : ‖z - 2 * z ^ 2‖ ≤ 3 := by
        have := norm_sub_le z (2 * z ^ 2)
        have h2 : ‖(2 : ℂ) * z ^ 2‖ = 2 := by rw [norm_mul, norm_pow, hz1, one_pow, mul_one]; norm_num
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hm := mul_le_mul hu hw3 (norm_nonneg _) (by positivity)
      have h10S : 5 / (4 * S_REAL) * 3 ≤ 10 / S_REAL := by
        have hpos := div_pos one_pos hSpos
        have hA : 5 / (4 * S_REAL) = (5 / 4) * (1 / S_REAL) := by ring
        have hB : 10 / S_REAL = 10 * (1 / S_REAL) := by ring
        linarith
      linarith
    have hm1 : ‖uC * z1 - toC (mulF u zp.z1x, mulF u zp.z1y)‖ ≤ 2 / S_REAL := by
      rw [norm_sub_rev]; exact hmulC u zp.z1x zp.z1y
    have hm2 : ‖(2 : ℂ) * (omC * z2 - toC (mulF omU zp.z2x, mulF omU zp.z2y))‖ ≤ 4 / S_REAL := by
      rw [norm_mul, norm_sub_rev, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have h := hmulC omU zp.z2x zp.z2y
      change ‖toC (mulF omU zp.z2x, mulF omU zp.z2y) - omC * z2‖ ≤ 2 / S_REAL at h
      linarith [show 2 * (2 / S_REAL) = 4 / S_REAL by ring]
    have hz1_t : ‖uC * (z - z1)‖ ≤ (uMag : ℝ) * ((zp.e1 : ℝ) / S_REAL) := by
      rw [norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul huMag he1 (norm_nonneg _) (Nat.cast_nonneg _)
    have hz2_t : ‖(2 * omC) * (z ^ 2 - z2)‖ ≤ 2 * (omMag : ℝ) * ((zp.e2 : ℝ) / S_REAL) := by
      rw [norm_mul, norm_mul, norm_sub_rev, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul homMag he2 (norm_nonneg _) (Nat.cast_nonneg _)
      linarith
    have hz3_t : ‖(-6 : ℂ) * (z ^ 3 - z3)‖ ≤ 6 * ((zp.e3 : ℝ) / S_REAL) := by
      rw [norm_mul, norm_sub_rev, show ‖(-6 : ℂ)‖ = 6 by norm_num]; linarith
    have hz4_t : ‖(4 : ℂ) * (z ^ 4 - z4)‖ ≤ 4 * ((zp.e4 : ℝ) / S_REAL) := by
      rw [norm_mul, norm_sub_rev, show ‖(4 : ℂ)‖ = 4 by norm_num]; linarith
    have hnorm7 : ∀ a b c d e f g : ℂ, ‖a + b + c + d + e + f + g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ :=
      fun a b c d e f g => le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
        (add_le_add (le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
        (add_le_add (le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    have hef1_eq : (ef1 : ℝ) / S_REAL = 16 / S_REAL + (uMag : ℝ) * ((zp.e1 : ℝ) / S_REAL) +
        2 * (omMag : ℝ) * ((zp.e2 : ℝ) / S_REAL) + 6 * ((zp.e3 : ℝ) / S_REAL) + 4 * ((zp.e4 : ℝ) / S_REAL) := by
      dsimp only [ef1]; push_cast; ring
    have h16S : 10 / S_REAL + 2 / S_REAL + 4 / S_REAL = 16 / S_REAL := by ring
    exact le_trans (hnorm7 _ _ _ _ _ _ _) (by linarith)
  have hM2_le : |uR| + 4 * |1 - uR| + 34 ≤ (m2S : ℝ) / S_REAL := by
    have hu_abs : |uR| ≤ (u.natAbs : ℝ) / S_REAL + 5 / (4 * S_REAL) := by
      have h1 := abs_sub_abs_le_abs_sub uR ((u : ℝ) / S_REAL)
      have h2 : |(u : ℝ) / S_REAL| = (u.natAbs : ℝ) / S_REAL := by
        rw [abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    have hom_abs : |1 - uR| ≤ (omU.natAbs : ℝ) / S_REAL + 5 / (4 * S_REAL) := by
      have hdiff : |(1 - uR) - (omU : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL) := by
        rw [homU_eq]; simpa [sub_sub_sub_cancel_left, abs_sub_comm] using hu
      have h1 := abs_sub_abs_le_abs_sub (1 - uR) ((omU : ℝ) / S_REAL)
      have h2 : |(omU : ℝ) / S_REAL| = (omU.natAbs : ℝ) / S_REAL := by
        rw [abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    have hm2_eq : (m2S : ℝ) / S_REAL = (u.natAbs : ℝ) / S_REAL + 4 * ((omU.natAbs : ℝ) / S_REAL) + 34 + 16 / S_REAL := by
      dsimp only [m2S]; unfold S_REAL; push_cast; field_simp [hSpos.ne']
    have h16 : 5 / (4 * S_REAL) + 4 * (5 / (4 * S_REAL)) ≤ 16 / S_REAL := by
      have hpos := div_pos one_pos hSpos
      have hA : 5 / (4 * S_REAL) = (5 / 4) * (1 / S_REAL) := by ring
      have hB : 16 / S_REAL = 16 * (1 / S_REAL) := by ring
      linarith
    linarith
  have htail_le : (|uR| + 4 * |1 - uR| + 34) * s ^ 2 / 2 ≤ (tail0 : ℝ) / S_REAL := by
    have hs2 : s ^ 2 ≤ ((rHi : ℝ) / S_REAL) ^ 2 := by
      have : |s| ≤ (rHi : ℝ) / S_REAL := le_trans hs hr
      nlinarith [sq_abs s, abs_nonneg s]
    have hr2 : ((rHi : ℝ) / S_REAL) ^ 2 ≤ (r2S : ℝ) / S_REAL := by
      have hc := ceilDivNat_le_real (rHi * rHi) S_NAT hSnat_pos
      have heq : ((rHi * rHi : Nat) : ℝ) / (S_NAT : ℝ) = ((rHi : ℝ) ^ 2) / S_REAL := by
        unfold S_REAL; push_cast; ring
      rw [heq] at hc
      calc
        ((rHi : ℝ) / S_REAL) ^ 2 = ((rHi : ℝ) ^ 2 / S_REAL) / S_REAL := by ring
        _ ≤ (r2S : ℝ) / S_REAL := div_le_div_of_nonneg_right hc hSpos.le
    have h1 : (|uR| + 4 * |1 - uR| + 34) * s ^ 2 / 2 ≤ ((m2S : ℝ) / S_REAL) * ((r2S : ℝ) / S_REAL) / 2 := by
      have hm := mul_le_mul hM2_le (le_trans hs2 hr2) (sq_nonneg s) (by positivity)
      linarith
    have h2 : ((m2S : ℝ) / S_REAL) * ((r2S : ℝ) / S_REAL) / 2 ≤ (tail0 : ℝ) / S_REAL := by
      have hc := ceilDivNat_le_real (m2S * r2S) (2 * S_NAT) (by positivity)
      have heq : ((m2S * r2S : Nat) : ℝ) / ((2 * S_NAT : Nat) : ℝ) =
          (m2S : ℝ) * (r2S : ℝ) / (2 * S_REAL) := by unfold S_REAL; push_cast; ring
      rw [heq] at hc
      calc
        ((m2S : ℝ) / S_REAL) * ((r2S : ℝ) / S_REAL) / 2 = ((m2S : ℝ) * (r2S : ℝ) / (2 * S_REAL)) / S_REAL := by ring
        _ ≤ (tail0 : ℝ) / S_REAL := div_le_div_of_nonneg_right hc hSpos.le
    linarith
  have htay := complex_taylor2_bound (by positivity : 0 ≤ |uR| + 4 * |1 - uR| + 34) hd1 hd2 hcont hbd tm s
  set w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
  have hftm : (z - z ^ 2) ^ 2 + (uR : ℂ) * (z - z ^ 2) + (vR : ℂ) = f0_ex := hfeq tm
  rw [hftm] at htay
  have hs_le_rHi : |s| ≤ (rHi : ℝ) / S_REAL := le_trans hs hr
  constructor
  · have hsplit : (w ^ 2 + (uR : ℂ) * w + (vR : ℂ)) - (toC (f0x, f0y) + (s : ℂ) * toC (f1x, f1y)) =
        ((w ^ 2 + (uR : ℂ) * w + (vR : ℂ)) - f0_ex - (s : ℂ) * f1_ex) +
        (f0_ex - toC (f0x, f0y)) + (s : ℂ) * (f1_ex - toC (f1x, f1y)) := by ring
    rw [hsplit]
    have hsf1 : ‖(s : ℂ) * (f1_ex - toC (f1x, f1y))‖ ≤ (ceilDivNat (ef1 * rHi) S_NAT : ℝ) / S_REAL := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hm := mul_le_mul hs_le_rHi hf1_err (norm_nonneg _) (by positivity)
      have hc := ceilDivNat_le_real (ef1 * rHi) S_NAT hSnat_pos
      have heq : ((ef1 * rHi : Nat) : ℝ) / (S_NAT : ℝ) = (ef1 : ℝ) * (rHi : ℝ) / S_REAL := by
        unfold S_REAL; push_cast; ring
      rw [heq] at hc
      calc
        |s| * ‖f1_ex - toC (f1x, f1y)‖ ≤ ((rHi : ℝ) / S_REAL) * ((ef1 : ℝ) / S_REAL) := hm
        _ = ((ef1 : ℝ) * (rHi : ℝ) / S_REAL) / S_REAL := by ring
        _ ≤ (ceilDivNat (ef1 * rHi) S_NAT : ℝ) / S_REAL := div_le_div_of_nonneg_right hc hSpos.le
    exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl)
      (by push_cast; rw [add_div, add_div]; linarith))
  · have hsplit : (w ^ 2 + (uR : ℂ) * w + (vR : ℂ)) - toC (f0x, f0y) =
        ((w ^ 2 + (uR : ℂ) * w + (vR : ℂ)) - f0_ex - (s : ℂ) * f1_ex) +
        (f0_ex - toC (f0x, f0y)) + (s : ℂ) * f1_ex := by ring
    rw [hsplit]
    have hf1_hat_norm : ‖toC (f1x, f1y)‖ ≤ ((f1x.natAbs + f1y.natAbs : Nat) : ℝ) / S_REAL := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (toC (f1x, f1y))
      simp only [toC_re, toC_im, abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h1
      push_cast; rw [add_div]; exact h1
    have hf1_ex_norm : ‖f1_ex‖ ≤ ((f1x.natAbs + f1y.natAbs + ef1 : Nat) : ℝ) / S_REAL := by
      have h1 := norm_add_le (f1_ex - toC (f1x, f1y)) (toC (f1x, f1y))
      rw [sub_add_cancel] at h1
      push_cast at hf1_hat_norm ⊢; rw [add_div] at hf1_hat_norm; rw [add_div, add_div]; linarith
    have hsf1 : ‖(s : ℂ) * f1_ex‖ ≤ (ceilDivNat ((f1x.natAbs + f1y.natAbs + ef1) * rHi) S_NAT : ℝ) / S_REAL := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hm := mul_le_mul hs_le_rHi hf1_ex_norm (norm_nonneg _) (by positivity)
      have hc := ceilDivNat_le_real ((f1x.natAbs + f1y.natAbs + ef1) * rHi) S_NAT hSnat_pos
      have heq : (((f1x.natAbs + f1y.natAbs + ef1) * rHi : Nat) : ℝ) / (S_NAT : ℝ) =
          ((f1x.natAbs + f1y.natAbs + ef1 : Nat) : ℝ) * (rHi : ℝ) / S_REAL := by
        unfold S_REAL; push_cast; ring
      rw [heq] at hc
      calc
        |s| * ‖f1_ex‖ ≤ ((rHi : ℝ) / S_REAL) * (((f1x.natAbs + f1y.natAbs + ef1 : Nat) : ℝ) / S_REAL) := hm
        _ = (((f1x.natAbs + f1y.natAbs + ef1 : Nat) : ℝ) * (rHi : ℝ) / S_REAL) / S_REAL := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hc hSpos.le
    exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl)
      (by push_cast; rw [add_div, add_div]; linarith))

theorem lin_approx_err {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    {a : Int} {aR : ℝ} (ha : |aR - (a : ℝ) / S_REAL| ≤ 1 / S_REAL) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let zp := buildZPowers52 k d
    let f0x := a + zp.z1x - zp.z2x
    let f0y := zp.z1y - zp.z2y
    let f1x := -(zp.z1y - 2 * zp.z2y)
    let f1y := zp.z1x - 2 * zp.z2x
    let ef0 : Nat := 4 + zp.e1 + zp.e2
    let ef1 : Nat := 4 + zp.e1 + 2 * zp.e2
    let r2S : Nat := ceilDivNat (rHi * rHi) S_NAT
    let tail0 : Nat := ceilDivNat (5 * S_NAT * r2S) (2 * S_NAT)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖(w + (aR : ℂ)) - (toC (f0x, f0y) + (s : ℂ) * toC (f1x, f1y))‖ ≤
        ((ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL ∧
      ‖(w + (aR : ℂ)) - toC (f0x, f0y)‖ ≤
        ((ef0 + ceilDivNat ((f1x.natAbs + f1y.natAbs + ef1) * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL := by
  intro tm zp f0x f0y f1x f1y ef0 ef1 r2S tail0 s hs
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by unfold S_NAT; norm_num
  rcases buildZPowers52_sound hk with ⟨he1, he2, _, _⟩
  rcases lin_trig_derivs aR with ⟨hd1, hd2, hcont, hbd⟩
  set z : ℂ := circleMap 0 1 tm
  set z1 := toC (zp.z1x, zp.z1y)
  set z2 := toC (zp.z2x, zp.z2y)
  set f0_ex : ℂ := (z - z ^ 2) + (aR : ℂ)
  set f1_ex : ℂ := Complex.I * (z - 2 * z ^ 2)
  have hf0_err : ‖f0_ex - toC (f0x, f0y)‖ ≤ (ef0 : ℝ) / S_REAL := by
    have hdecomp : toC (f0x, f0y) = (((a : ℝ) / S_REAL : ℝ) : ℂ) + z1 - z2 := by
      apply Complex.ext <;> simp [f0x, f0y, z1, z2, toC] <;> ring
    rw [hdecomp]
    have hsplit : f0_ex - ((((a : ℝ) / S_REAL : ℝ) : ℂ) + z1 - z2) =
        ((aR - (a : ℝ) / S_REAL : ℝ) : ℂ) + (z - z1) - (z ^ 2 - z2) := by dsimp only [f0_ex]; push_cast; ring
    rw [hsplit]
    have ha' : ‖((aR - (a : ℝ) / S_REAL : ℝ) : ℂ)‖ ≤ 1 / S_REAL := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
    have h1 : ‖z - z1‖ ≤ (zp.e1 : ℝ) / S_REAL := by rw [norm_sub_rev]; exact he1
    have h2 : ‖z ^ 2 - z2‖ ≤ (zp.e2 : ℝ) / S_REAL := by rw [norm_sub_rev]; exact he2
    have hef0_eq : (ef0 : ℝ) / S_REAL = 4 / S_REAL + (zp.e1 : ℝ) / S_REAL + (zp.e2 : ℝ) / S_REAL := by
      dsimp only [ef0]; push_cast; ring
    exact le_trans (norm_sub_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl)
      (by
        rw [hef0_eq]
        have h4S : 4 / S_REAL = 4 * (1 / S_REAL) := by ring
        linarith [div_pos one_pos hSpos]))
  have hf1_err : ‖f1_ex - toC (f1x, f1y)‖ ≤ (ef1 : ℝ) / S_REAL := by
    have hdecomp : toC (f1x, f1y) = Complex.I * (z1 - 2 * z2) := by
      apply Complex.ext <;> simp [f1x, f1y, z1, z2, toC] <;> ring
    rw [hdecomp]
    dsimp only [f1_ex]
    rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
    have hsplit : (z - 2 * z ^ 2) - (z1 - 2 * z2) = (z - z1) - 2 * (z ^ 2 - z2) := by ring
    rw [hsplit]
    have htri := norm_sub_le (z - z1) (2 * (z ^ 2 - z2))
    have h1 : ‖z - z1‖ ≤ (zp.e1 : ℝ) / S_REAL := by rw [norm_sub_rev]; exact he1
    have h2 : ‖(2 : ℂ) * (z ^ 2 - z2)‖ ≤ 2 * ((zp.e2 : ℝ) / S_REAL) := by
      rw [norm_mul, norm_sub_rev, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
    dsimp only [ef1]; push_cast; rw [add_div, add_div, mul_div_assoc]
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) hSpos]
  have htail_le : (5 : ℝ) * s ^ 2 / 2 ≤ (tail0 : ℝ) / S_REAL := by
    have hs2 : s ^ 2 ≤ ((rHi : ℝ) / S_REAL) ^ 2 := by
      have : |s| ≤ (rHi : ℝ) / S_REAL := le_trans hs hr
      nlinarith [sq_abs s, abs_nonneg s]
    have hr2 : ((rHi : ℝ) / S_REAL) ^ 2 ≤ (r2S : ℝ) / S_REAL := by
      have hc := ceilDivNat_le_real (rHi * rHi) S_NAT hSnat_pos
      have heq : ((rHi * rHi : Nat) : ℝ) / (S_NAT : ℝ) = (rHi : ℝ) ^ 2 / S_REAL := by unfold S_REAL; push_cast; ring
      rw [heq] at hc
      calc
        ((rHi : ℝ) / S_REAL) ^ 2 = ((rHi : ℝ) ^ 2 / S_REAL) / S_REAL := by ring
        _ ≤ (r2S : ℝ) / S_REAL := div_le_div_of_nonneg_right hc hSpos.le
    have hc := ceilDivNat_le_real (5 * S_NAT * r2S) (2 * S_NAT) (by positivity)
    have heq : ((5 * S_NAT * r2S : Nat) : ℝ) / ((2 * S_NAT : Nat) : ℝ) = 5 * (r2S : ℝ) / 2 := by
      unfold S_REAL at *; push_cast; field_simp [show (S_NAT : ℝ) ≠ 0 by exact_mod_cast hSnat_pos.ne']
    rw [heq] at hc
    have h1 : 5 * s ^ 2 / 2 ≤ (5 * (r2S : ℝ) / 2) / S_REAL := by
      have := mul_le_mul_of_nonneg_left (le_trans hs2 hr2) (by norm_num : (0 : ℝ) ≤ 5)
      linarith [show 5 * ((r2S : ℝ) / S_REAL) / 2 = (5 * (r2S : ℝ) / 2) / S_REAL by ring]
    exact le_trans h1 (div_le_div_of_nonneg_right hc hSpos.le)
  have htay := complex_taylor2_bound (by norm_num : (0 : ℝ) ≤ 5) hd1 hd2 hcont hbd tm s
  set w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
  have hs_le_rHi : |s| ≤ (rHi : ℝ) / S_REAL := le_trans hs hr
  constructor
  · have hsplit : (w + (aR : ℂ)) - (toC (f0x, f0y) + (s : ℂ) * toC (f1x, f1y)) =
        ((w + (aR : ℂ)) - f0_ex - (s : ℂ) * f1_ex) + (f0_ex - toC (f0x, f0y)) + (s : ℂ) * (f1_ex - toC (f1x, f1y)) := by ring
    rw [hsplit]
    have hsf1 : ‖(s : ℂ) * (f1_ex - toC (f1x, f1y))‖ ≤ (ceilDivNat (ef1 * rHi) S_NAT : ℝ) / S_REAL := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hm := mul_le_mul hs_le_rHi hf1_err (norm_nonneg _) (by positivity)
      have hc := ceilDivNat_le_real (ef1 * rHi) S_NAT hSnat_pos
      have heq : ((ef1 * rHi : Nat) : ℝ) / (S_NAT : ℝ) = (ef1 : ℝ) * (rHi : ℝ) / S_REAL := by unfold S_REAL; push_cast; ring
      rw [heq] at hc
      calc
        |s| * ‖f1_ex - toC (f1x, f1y)‖ ≤ ((rHi : ℝ) / S_REAL) * ((ef1 : ℝ) / S_REAL) := hm
        _ = ((ef1 : ℝ) * (rHi : ℝ) / S_REAL) / S_REAL := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hc hSpos.le
    exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl)
      (by push_cast; rw [add_div, add_div]; linarith))
  · have hsplit : (w + (aR : ℂ)) - toC (f0x, f0y) =
        ((w + (aR : ℂ)) - f0_ex - (s : ℂ) * f1_ex) + (f0_ex - toC (f0x, f0y)) + (s : ℂ) * f1_ex := by ring
    rw [hsplit]
    have hf1_hat_norm : ‖toC (f1x, f1y)‖ ≤ ((f1x.natAbs + f1y.natAbs : Nat) : ℝ) / S_REAL := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (toC (f1x, f1y))
      simp only [toC_re, toC_im, abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h1
      push_cast; rw [add_div]; exact h1
    have hf1_ex_norm : ‖f1_ex‖ ≤ ((f1x.natAbs + f1y.natAbs + ef1 : Nat) : ℝ) / S_REAL := by
      have h1 := norm_add_le (f1_ex - toC (f1x, f1y)) (toC (f1x, f1y))
      rw [sub_add_cancel] at h1
      push_cast at hf1_hat_norm ⊢; rw [add_div] at hf1_hat_norm; rw [add_div, add_div]; linarith
    have hsf1 : ‖(s : ℂ) * f1_ex‖ ≤ (ceilDivNat ((f1x.natAbs + f1y.natAbs + ef1) * rHi) S_NAT : ℝ) / S_REAL := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hm := mul_le_mul hs_le_rHi hf1_ex_norm (norm_nonneg _) (by positivity)
      have hc := ceilDivNat_le_real ((f1x.natAbs + f1y.natAbs + ef1) * rHi) S_NAT hSnat_pos
      have heq : (((f1x.natAbs + f1y.natAbs + ef1) * rHi : Nat) : ℝ) / (S_NAT : ℝ) =
          ((f1x.natAbs + f1y.natAbs + ef1 : Nat) : ℝ) * (rHi : ℝ) / S_REAL := by unfold S_REAL; push_cast; ring
      rw [heq] at hc
      calc
        |s| * ‖f1_ex‖ ≤ ((rHi : ℝ) / S_REAL) * (((f1x.natAbs + f1y.natAbs + ef1 : Nat) : ℝ) / S_REAL) := hm
        _ = (((f1x.natAbs + f1y.natAbs + ef1 : Nat) : ℝ) * (rHi : ℝ) / S_REAL) / S_REAL := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hc hSpos.le
    exact le_trans (norm_add_le _ _) (le_trans (add_le_add (norm_add_le _ _) le_rfl)
      (by push_cast; rw [add_div, add_div]; linarith))

private theorem toC_norm_sq_eq (x y : Int) :
    ‖toC (x, y)‖ ^ 2 = ((x.natAbs * x.natAbs + y.natAbs * y.natAbs : Nat) : ℝ) / S_REAL ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, toC_re, toC_im]
  have hx : ((x.natAbs : ℝ)) ^ 2 = (x : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  have hy : ((y.natAbs : ℝ)) ^ 2 = (y : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  push_cast; rw [← sq (x.natAbs : ℝ), ← sq (y.natAbs : ℝ), hx, hy]; ring

private theorem max_natAbs_div_S_le_norm_toC (x y : Int) :
    ((max x.natAbs y.natAbs : Nat) : ℝ) / S_REAL ≤ ‖toC (x, y)‖ := by
  have h1 : (x.natAbs : ℝ) / S_REAL ≤ ‖toC (x, y)‖ := by
    have := Complex.abs_re_le_norm (toC (x, y))
    rw [toC_re, abs_div, abs_of_pos S_REAL_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
    exact this
  have h2 : (y.natAbs : ℝ) / S_REAL ≤ ‖toC (x, y)‖ := by
    have := Complex.abs_im_le_norm (toC (x, y))
    rw [toC_im, abs_div, abs_of_pos S_REAL_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
    exact this
  rcases le_total x.natAbs y.natAbs with hxy | hxy
  · rwa [max_eq_right hxy]
  · rwa [max_eq_left hxy]

private theorem norm_toC_le_sum_natAbs_div_S (x y : Int) :
    ‖toC (x, y)‖ ≤ ((x.natAbs + y.natAbs : Nat) : ℝ) / S_REAL := by
  have h := Complex.norm_le_abs_re_add_abs_im (toC (x, y))
  rw [toC_re, toC_im, abs_div, abs_div, abs_of_pos S_REAL_pos, ← Int.cast_abs, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.cast_natCast, Int.cast_natCast] at h
  push_cast; rw [add_div]; exact h

private theorem re_div_toC_eq (f0x f0y f1x f1y : Int) (hnsq : 0 < f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs) :
    (toC (f1x, f1y) / toC (f0x, f0y)).re =
      ((f0x * f1x + f0y * f1y : Int) : ℝ) / ((f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs : Nat) : ℝ) := by
  have hnsq_ne : ((f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs : Nat) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hnsq.ne'
  rw [Complex.div_re, Complex.normSq_apply, toC_re, toC_im, toC_re, toC_im]
  have hx : ((f0x.natAbs : ℝ)) ^ 2 = (f0x : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  have hy : ((f0y.natAbs : ℝ)) ^ 2 = (f0y : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  have hden : (f0x : ℝ) / S_REAL * ((f0x : ℝ) / S_REAL) + (f0y : ℝ) / S_REAL * ((f0y : ℝ) / S_REAL) =
      ((f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs : Nat) : ℝ) / S_REAL ^ 2 := by
    push_cast; rw [← sq (f0x.natAbs : ℝ), ← sq (f0y.natAbs : ℝ), hx, hy]; ring
  rw [hden]
  have hS := S_REAL_pos.ne'
  push_cast at hnsq_ne ⊢
  field_simp [hS, hnsq_ne]

private theorem ite_none_eq_some {P : Prop} [Decidable P] {α : Type*} {b : Option α} {x : α}
    (h : (if P then none else b) = some x) : ¬P ∧ b = some x := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

private theorem ite_eq_some_cases {P : Prop} [Decidable P] {α : Type*} {a b : Option α} {x : α}
    (h : (if P then a else b) = some x) : (P ∧ a = some x) ∨ (¬P ∧ b = some x) := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact Or.inl ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; exact Or.inr ⟨hp, h⟩

private theorem linear_log_lower_step_core {fval : ℂ} {f0x f0y f1x f1y : Int}
    {ef0 ef1 tail0 rHi : Nat} {s r : ℝ} (_hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hs : |s| ≤ r)
    (herr1 : ‖fval - (toC (f0x, f0y) + (s : ℂ) * toC (f1x, f1y))‖ ≤
      ((ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL)
    (herr0 : ‖fval - toC (f0x, f0y)‖ ≤
      ((ef0 + ceilDivNat ((f1x.natAbs + f1y.natAbs + ef1) * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL)
    (a0Linf nsq0 f1L1 errNum eHat q1HatMax q1r dlm : Nat)
    (dot rq10 : Int) (rq1r cS c2S quadPen linSlack deltaLo a0Min f1r : Nat)
    (ha0Linf : a0Linf = max f0x.natAbs f0y.natAbs)
    (hnsq0 : nsq0 = f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs)
    (hf1L1 : f1L1 = f1x.natAbs + f1y.natAbs)
    (herrNum : errNum = ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0)
    (heHat : eHat = ceilDivNat (errNum * S_NAT) a0Linf)
    (hq1HatMax : q1HatMax = ceilDivNat (f1L1 * S_NAT) a0Linf)
    (hq1r : q1r = ceilDivNat (q1HatMax * rHi) S_NAT)
    (hdlm : dlm = ceilDivNat (2 * (S_NAT + q1r) * eHat) S_NAT)
    (hdot : dot = f0x * f1x + f0y * f1y)
    (hrq10 : rq10 = divFloorInt (dot * S_INT) nsq0)
    (hrq1r : rq1r = ceilDivNat ((rq10.natAbs + 1) * rHi) S_NAT)
    (hcS : cS = 2 * rq1r + dlm)
    (hc2S : c2S = ceilDivNat (cS * cS) S_NAT)
    (hquadPen : quadPen = ceilDivNat (c2S * S_NAT) (4 * (S_NAT - cS)))
    (hlinSlack : linSlack = ceilDivNat rHi S_NAT + 1)
    (hdeltaLo : deltaLo = ceilDivNat dlm 2 + quadPen + linSlack)
    (ha0Min : a0Min = a0Linf - ef0)
    (hf1r : f1r = ceilDivNat ((f1L1 + ef1) * rHi) S_NAT)
    {nsq dLo ptS : Nat} {rq1 : Int}
    (hstep :
      (if a0Linf ≤ ef0 + 64 then none
       else if cS < (85 * S_NAT) / 100 then some (nsq0, deltaLo, rq10, deltaLo + rq1r)
       else if a0Min ≤ f1r + tail0 then none
       else some ((a0Min - f1r - tail0) * (a0Min - f1r - tail0), 0, 0, 0)) = some (nsq, dLo, rq1, ptS)) :
    fval ≠ 0 ∧ 0 < nsq ∧
    Real.log ((nsq : ℝ) / S_REAL ^ 2) / 2 - (dLo : ℝ) / S_REAL + ((rq1 : ℝ) / S_REAL) * s ≤ Real.log ‖fval‖ ∧
    Real.log ((nsq : ℝ) / S_REAL ^ 2) / 2 - (ptS : ℝ) / S_REAL ≤ Real.log ‖fval‖ := by
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by unfold S_NAT; norm_num
  rcases ite_none_eq_some hstep with ⟨ha0, hstep1⟩
  rcases ite_eq_some_cases hstep1 with ⟨hcs, hstep2⟩ | ⟨hcs, hstep2⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hstep2
    rcases hstep2 with ⟨rfl, rfl, rfl, rfl⟩
    have ha0_pos : 0 < a0Linf := Nat.lt_of_le_of_lt (Nat.zero_le (ef0 + 64)) (Nat.lt_of_not_le ha0)
    have hnsq_pos : 0 < nsq0 := by
      rw [hnsq0]
      rcases le_total f0x.natAbs f0y.natAbs with h | h
      · have : 0 < f0y.natAbs := by rw [ha0Linf, max_eq_right h] at ha0_pos; exact ha0_pos
        exact Nat.add_pos_right _ (Nat.mul_pos this this)
      · have : 0 < f0x.natAbs := by rw [ha0Linf, max_eq_left h] at ha0_pos; exact ha0_pos
        exact Nat.add_pos_left (Nat.mul_pos this this) _
    set f0 := toC (f0x, f0y)
    set f1 := toC (f1x, f1y)
    have hf0_ge : (a0Linf : ℝ) / S_REAL ≤ ‖f0‖ := by rw [ha0Linf]; exact max_natAbs_div_S_le_norm_toC f0x f0y
    have hf0_pos : 0 < ‖f0‖ := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr ha0_pos) hSpos) hf0_ge
    have hf0_ne : f0 ≠ 0 := norm_pos_iff.mp hf0_pos
    set q1 := f1 / f0
    set e := (fval - (f0 + (s : ℂ) * f1)) / f0
    have hratio : fval / f0 = 1 + (s : ℂ) * q1 + e := by
      dsimp only [q1, e]; field_simp [hf0_ne]; ring
    have he_le : ‖e‖ ≤ (eHat : ℝ) / S_REAL := by
      dsimp only [e]; rw [norm_div]
      have herr1' : ‖fval - (f0 + (s : ℂ) * f1)‖ ≤ (errNum : ℝ) / S_REAL := by rw [herrNum]; exact herr1
      have h1 : ‖fval - (f0 + (s : ℂ) * f1)‖ / ‖f0‖ ≤ ((errNum : ℝ) / S_REAL) / ((a0Linf : ℝ) / S_REAL) :=
        div_le_div₀ (by positivity) herr1' (div_pos (Nat.cast_pos.mpr ha0_pos) hSpos) hf0_ge
      rw [div_div_div_cancel_right₀ hSpos.ne'] at h1
      have hc := ceilDivNat_le_real (errNum * S_NAT) a0Linf ha0_pos
      have heq : ((errNum * S_NAT : Nat) : ℝ) / (a0Linf : ℝ) = (errNum : ℝ) / (a0Linf : ℝ) * S_REAL := by
        unfold S_REAL; push_cast; ring
      rw [heq] at hc
      have : (errNum : ℝ) / (a0Linf : ℝ) ≤ (eHat : ℝ) / S_REAL := by
        rw [heHat, le_div_iff₀ hSpos]; exact hc
      linarith
    have hq1_le : ‖q1‖ ≤ (q1HatMax : ℝ) / S_REAL := by
      dsimp only [q1]; rw [norm_div]
      have hf1_le : ‖f1‖ ≤ (f1L1 : ℝ) / S_REAL := by rw [hf1L1]; exact norm_toC_le_sum_natAbs_div_S f1x f1y
      have h1 : ‖f1‖ / ‖f0‖ ≤ ((f1L1 : ℝ) / S_REAL) / ((a0Linf : ℝ) / S_REAL) :=
        div_le_div₀ (by positivity) hf1_le (div_pos (Nat.cast_pos.mpr ha0_pos) hSpos) hf0_ge
      rw [div_div_div_cancel_right₀ hSpos.ne'] at h1
      have hc := ceilDivNat_le_real (f1L1 * S_NAT) a0Linf ha0_pos
      have heq : ((f1L1 * S_NAT : Nat) : ℝ) / (a0Linf : ℝ) = (f1L1 : ℝ) / (a0Linf : ℝ) * S_REAL := by
        unfold S_REAL; push_cast; ring
      rw [heq] at hc
      have : (f1L1 : ℝ) / (a0Linf : ℝ) ≤ (q1HatMax : ℝ) / S_REAL := by
        rw [hq1HatMax, le_div_iff₀ hSpos]; exact hc
      linarith
    have hsq1_le : |s| * ‖q1‖ ≤ (q1r : ℝ) / S_REAL := by
      have hm := mul_le_mul (le_trans hs hr) hq1_le (norm_nonneg _) (by positivity)
      have hc := ceilDivNat_le_real (q1HatMax * rHi) S_NAT hSnat_pos
      have heq : ((q1HatMax * rHi : Nat) : ℝ) / (S_NAT : ℝ) = (q1HatMax : ℝ) * (rHi : ℝ) / S_REAL := by
        unfold S_REAL; push_cast; ring
      rw [heq] at hc
      rw [hq1r]
      calc
        |s| * ‖q1‖ ≤ ((rHi : ℝ) / S_REAL) * ((q1HatMax : ℝ) / S_REAL) := hm
        _ = ((q1HatMax : ℝ) * (rHi : ℝ) / S_REAL) / S_REAL := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hc hSpos.le
    have hdlm_ge : 2 * (1 + |s| * ‖q1‖) * ‖e‖ ≤ (dlm : ℝ) / S_REAL := by
      have h1 : 1 + |s| * ‖q1‖ ≤ ((S_NAT + q1r : Nat) : ℝ) / S_REAL := by
        have hSn : (S_NAT : ℝ) = S_REAL := rfl
        rw [Nat.cast_add, add_div, hSn, div_self hSpos.ne']; linarith
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) he_le (norm_nonneg _) (by positivity)
      have hc := ceilDivNat_le_real (2 * (S_NAT + q1r) * eHat) S_NAT hSnat_pos
      have heq : ((2 * (S_NAT + q1r) * eHat : Nat) : ℝ) / (S_NAT : ℝ) =
          2 * ((S_NAT + q1r : Nat) : ℝ) * (eHat : ℝ) / S_REAL := by unfold S_REAL; push_cast; ring
      rw [heq] at hc
      rw [hdlm]
      calc
        2 * (1 + |s| * ‖q1‖) * ‖e‖ ≤ (2 * (((S_NAT + q1r : Nat) : ℝ) / S_REAL)) * ((eHat : ℝ) / S_REAL) := hm
        _ = (2 * ((S_NAT + q1r : Nat) : ℝ) * (eHat : ℝ) / S_REAL) / S_REAL := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hc hSpos.le
    have hq1_re : q1.re = (dot : ℝ) / (nsq0 : ℝ) := by
      rw [hdot, hnsq0]; exact re_div_toC_eq f0x f0y f1x f1y (by rwa [← hnsq0])
    have hrq1_diff : |q1.re - (rq10 : ℝ) / S_REAL| ≤ 1 / S_REAL := by
      have hsp := divFloorInt_spec (dot * S_INT) hnsq_pos
      rw [← hrq10] at hsp
      have h1 : (rq10 : ℝ) * (nsq0 : ℝ) ≤ (dot : ℝ) * S_REAL := by
        have : (rq10 : ℝ) * (nsq0 : ℝ) ≤ ((dot * S_INT : Int) : ℝ) := by exact_mod_cast hsp.1
        rwa [Int.cast_mul, S_INT_cast] at this
      have h2 : (dot : ℝ) * S_REAL < ((rq10 : ℝ) + 1) * (nsq0 : ℝ) := by
        have : ((dot * S_INT : Int) : ℝ) < ((rq10 : ℝ) + 1) * (nsq0 : ℝ) := by exact_mod_cast hsp.2
        rwa [Int.cast_mul, S_INT_cast] at this
      have hnsqR : (0 : ℝ) < (nsq0 : ℝ) := Nat.cast_pos.mpr hnsq_pos
      rw [hq1_re, abs_le]
      constructor
      · have : (rq10 : ℝ) / S_REAL ≤ (dot : ℝ) / (nsq0 : ℝ) := by rw [div_le_div_iff₀ hSpos hnsqR]; linarith
        linarith [div_pos one_pos hSpos]
      · have : (dot : ℝ) / (nsq0 : ℝ) ≤ ((rq10 : ℝ) + 1) / S_REAL := by rw [div_le_div_iff₀ hnsqR hSpos]; linarith
        rw [add_div] at this; linarith
    have hrq1_abs : |q1.re| ≤ ((rq10.natAbs + 1 : Nat) : ℝ) / S_REAL := by
      have h1 := abs_sub_abs_le_abs_sub q1.re ((rq10 : ℝ) / S_REAL)
      have h2 : |(rq10 : ℝ) / S_REAL| = (rq10.natAbs : ℝ) / S_REAL := by
        rw [abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      push_cast; rw [add_div]; linarith
    have hsq1_re_le : |s * q1.re| ≤ (rq1r : ℝ) / S_REAL := by
      rw [abs_mul]
      have hm := mul_le_mul (le_trans hs hr) hrq1_abs (abs_nonneg _) (by positivity)
      have hc := ceilDivNat_le_real ((rq10.natAbs + 1) * rHi) S_NAT hSnat_pos
      have heq : (((rq10.natAbs + 1) * rHi : Nat) : ℝ) / (S_NAT : ℝ) =
          ((rq10.natAbs + 1 : Nat) : ℝ) * (rHi : ℝ) / S_REAL := by unfold S_REAL; push_cast; ring
      rw [heq] at hc
      rw [hrq1r]
      calc
        |s| * |q1.re| ≤ ((rHi : ℝ) / S_REAL) * (((rq10.natAbs + 1 : Nat) : ℝ) / S_REAL) := hm
        _ = (((rq10.natAbs + 1 : Nat) : ℝ) * (rHi : ℝ) / S_REAL) / S_REAL := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hc hSpos.le
    set u : ℝ := 2 * (s * q1.re) - (dlm : ℝ) / S_REAL
    have hnormsq_ge : 1 + u ≤ ‖fval / f0‖ ^ 2 := by
      rw [hratio, Complex.sq_norm, Complex.normSq_apply]
      set a := 1 + (s : ℂ) * q1
      have ha_sq : a.re * a.re + a.im * a.im ≥ 1 + 2 * (s * q1.re) := by
        have hre : a.re = 1 + s * q1.re := by simp [a]
        have him : a.im = s * q1.im := by simp [a]
        rw [hre, him]; nlinarith [sq_nonneg (s * q1.re), sq_nonneg (s * q1.im)]
      have ha_norm : ‖a‖ ≤ 1 + |s| * ‖q1‖ := by
        calc
          ‖(1 : ℂ) + (s : ℂ) * q1‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * q1‖ := norm_add_le _ _
          _ = 1 + |s| * ‖q1‖ := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcross : |2 * (a.re * e.re + a.im * e.im)| ≤ 2 * (1 + |s| * ‖q1‖) * ‖e‖ := by
        have hcs : |a.re * e.re + a.im * e.im| ≤ ‖a‖ * ‖e‖ := by
          have h1 : (a.re * e.re + a.im * e.im) ^ 2 ≤ (a.re ^ 2 + a.im ^ 2) * (e.re ^ 2 + e.im ^ 2) := by
            nlinarith [sq_nonneg (a.re * e.im - a.im * e.re)]
          have h2 : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have h3 : e.re ^ 2 + e.im ^ 2 = ‖e‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [h2, h3, ← mul_pow] at h1
          exact abs_le_of_sq_le_sq h1 (mul_nonneg (norm_nonneg a) (norm_nonneg e))
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        have hm := mul_le_mul_of_nonneg_right ha_norm (norm_nonneg e)
        linarith
      have hre_add : (a + e).re = a.re + e.re := rfl
      have him_add : (a + e).im = a.im + e.im := rfl
      change 1 + u ≤ (a + e).re * (a + e).re + (a + e).im * (a + e).im
      rw [hre_add, him_add]
      have hcr_neg : -(2 * (1 + |s| * ‖q1‖) * ‖e‖) ≤ 2 * (a.re * e.re + a.im * e.im) := (abs_le.mp hcross).1
      have hesq1 : 0 ≤ e.re * e.re := mul_self_nonneg e.re
      have hesq2 : 0 ≤ e.im * e.im := mul_self_nonneg e.im
      have hexp : (a.re + e.re) * (a.re + e.re) + (a.im + e.im) * (a.im + e.im) =
          (a.re * a.re + a.im * a.im) + 2 * (a.re * e.re + a.im * e.im) + (e.re * e.re + e.im * e.im) := by ring
      linarith only [hexp, ha_sq, hcr_neg, hdlm_ge, hesq1, hesq2]
    have hc85 : cS < S_NAT := Nat.lt_trans hcs (by unfold S_NAT; norm_num)
    have hc_lt1 : (cS : ℝ) / S_REAL < 1 := by
      rw [div_lt_one hSpos]; unfold S_REAL; exact_mod_cast hc85
    have hu_abs : |u| ≤ (cS : ℝ) / S_REAL := by
      dsimp only [u]; rw [hcS]
      have h1 := abs_sub (2 * (s * q1.re)) ((dlm : ℝ) / S_REAL)
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hSpos.le)] at h1
      push_cast; rw [add_div, mul_div_assoc]; linarith only [h1, hsq1_re_le]
    have h1pu_pos : 0 < 1 + u := by linarith only [(abs_le.mp hu_abs).1, hc_lt1]
    have hratio_pos : 0 < ‖fval / f0‖ ^ 2 := lt_of_lt_of_le h1pu_pos hnormsq_ge
    have hfval_ne : fval ≠ 0 := by
      intro h0; rw [h0, zero_div, norm_zero, zero_pow (by norm_num)] at hratio_pos; exact lt_irrefl 0 hratio_pos
    have hlog_ge := log_one_add_ge_half_quad (div_nonneg (Nat.cast_nonneg _) hSpos.le) hc_lt1 hu_abs
    have hlog_ratio : u - ((cS : ℝ) / S_REAL) ^ 2 / (2 * (1 - (cS : ℝ) / S_REAL)) ≤ Real.log (‖fval / f0‖ ^ 2) :=
      le_trans hlog_ge (Real.log_le_log h1pu_pos hnormsq_ge)
    have hlog_split : Real.log ‖fval‖ = Real.log ((nsq0 : ℝ) / S_REAL ^ 2) / 2 + Real.log (‖fval / f0‖ ^ 2) / 2 := by
      rw [hnsq0, Real.log_pow, norm_div, Real.log_div (norm_pos_iff.mpr hfval_ne).ne' hf0_pos.ne',
        ← toC_norm_sq_eq f0x f0y, Real.log_pow]; push_cast; ring
    have hdlm2 : ((dlm : ℝ) / S_REAL) / 2 ≤ (ceilDivNat dlm 2 : ℝ) / S_REAL := by
      have hc := ceilDivNat_le_real dlm 2 (by norm_num)
      rw [div_right_comm]; exact div_le_div_of_nonneg_right hc hSpos.le
    have hqpen : ((cS : ℝ) / S_REAL) ^ 2 / (4 * (1 - (cS : ℝ) / S_REAL)) ≤ (quadPen : ℝ) / S_REAL := by
      have hc2 := ceilDivNat_le_real (cS * cS) S_NAT hSnat_pos
      have hc2' : ((cS : ℝ) / S_REAL) ^ 2 ≤ (c2S : ℝ) / S_REAL := by
        have heq : ((cS * cS : Nat) : ℝ) / (S_NAT : ℝ) = (cS : ℝ) ^ 2 / S_REAL := by unfold S_REAL; push_cast; ring
        rw [heq] at hc2
        rw [hc2S]
        calc ((cS : ℝ) / S_REAL) ^ 2 = ((cS : ℝ) ^ 2 / S_REAL) / S_REAL := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hc2 hSpos.le
      have hden_eq : 4 * (1 - (cS : ℝ) / S_REAL) = ((4 * (S_NAT - cS) : Nat) : ℝ) / S_REAL := by
        rw [Nat.cast_mul, Nat.cast_sub hc85.le]; unfold S_REAL; push_cast; field_simp [hSpos.ne']
      have hden_pos : 0 < 4 * (S_NAT - cS) := Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hc85)
      have hcp := ceilDivNat_le_real (c2S * S_NAT) (4 * (S_NAT - cS)) hden_pos
      rw [hquadPen]
      calc
        ((cS : ℝ) / S_REAL) ^ 2 / (4 * (1 - (cS : ℝ) / S_REAL))
          ≤ ((c2S : ℝ) / S_REAL) / (((4 * (S_NAT - cS) : Nat) : ℝ) / S_REAL) := by
            rw [hden_eq]; exact div_le_div_of_nonneg_right hc2' (div_nonneg (Nat.cast_nonneg _) hSpos.le)
        _ = ((c2S : ℝ) * S_REAL / ((4 * (S_NAT - cS) : Nat) : ℝ)) / S_REAL := by
            rw [div_div_div_cancel_right₀ hSpos.ne']; field_simp [hSpos.ne']
        _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ hSpos.le
            simpa [S_REAL] using hcp
    have hlin : |s * q1.re - ((rq10 : ℝ) / S_REAL) * s| ≤ (linSlack : ℝ) / S_REAL := by
      have hid : s * q1.re - ((rq10 : ℝ) / S_REAL) * s = s * (q1.re - (rq10 : ℝ) / S_REAL) := by ring
      rw [hid, abs_mul]
      have hm := mul_le_mul (le_trans hs hr) hrq1_diff (abs_nonneg _) (by positivity)
      have hc := ceilDivNat_le_real rHi S_NAT hSnat_pos
      rw [hlinSlack]
      calc
        |s| * |q1.re - (rq10 : ℝ) / S_REAL| ≤ ((rHi : ℝ) / S_REAL) * (1 / S_REAL) := hm
        _ = ((rHi : ℝ) / S_REAL) / S_REAL := by ring
        _ ≤ ((ceilDivNat rHi S_NAT : ℝ)) / S_REAL := div_le_div_of_nonneg_right (by simpa [S_REAL] using hc) hSpos.le
        _ ≤ ((ceilDivNat rHi S_NAT + 1 : Nat) : ℝ) / S_REAL := by push_cast; rw [add_div]; linarith [div_pos one_pos hSpos]
    have hmain : Real.log ((nsq0 : ℝ) / S_REAL ^ 2) / 2 - (deltaLo : ℝ) / S_REAL + ((rq10 : ℝ) / S_REAL) * s ≤ Real.log ‖fval‖ := by
      rw [hlog_split, hdeltaLo]
      have h1 := (abs_le.mp hlin).1
      have h1mc_ne : 1 - (cS : ℝ) / S_REAL ≠ 0 := (sub_pos.mpr hc_lt1).ne'
      have hq2 : ((cS : ℝ) / S_REAL) ^ 2 / (2 * (1 - (cS : ℝ) / S_REAL)) / 2 =
          ((cS : ℝ) / S_REAL) ^ 2 / (4 * (1 - (cS : ℝ) / S_REAL)) := by
        field_simp [h1mc_ne]; ring
      rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
      dsimp only [u] at hlog_ratio
      linarith only [hlog_ratio, hdlm2, hqpen, hq2, h1]
    have hrq1s : -((rq1r : ℝ) / S_REAL) ≤ ((rq10 : ℝ) / S_REAL) * s := by
      have h1 : |((rq10 : ℝ) / S_REAL) * s| ≤ (rq1r : ℝ) / S_REAL := by
        rw [abs_mul, abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have ha : (rq10.natAbs : ℝ) / S_REAL ≤ ((rq10.natAbs + 1 : Nat) : ℝ) / S_REAL := by
          apply div_le_div_of_nonneg_right _ hSpos.le; exact_mod_cast Nat.le_succ _
        have hm := mul_le_mul ha (le_trans hs hr) (abs_nonneg s) (div_nonneg (Nat.cast_nonneg _) hSpos.le)
        have hc := ceilDivNat_le_real ((rq10.natAbs + 1) * rHi) S_NAT hSnat_pos
        have heq : (((rq10.natAbs + 1) * rHi : Nat) : ℝ) / (S_NAT : ℝ) =
            ((rq10.natAbs + 1 : Nat) : ℝ) * (rHi : ℝ) / S_REAL := by unfold S_REAL; push_cast; ring
        rw [heq] at hc
        rw [hrq1r]
        calc
          _ ≤ (((rq10.natAbs + 1 : Nat) : ℝ) / S_REAL) * ((rHi : ℝ) / S_REAL) := hm
          _ = (((rq10.natAbs + 1 : Nat) : ℝ) * (rHi : ℝ) / S_REAL) / S_REAL := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hc hSpos.le
      exact (abs_le.mp h1).1
    refine ⟨hfval_ne, hnsq_pos, hmain, ?_⟩
    rw [Nat.cast_add, add_div]; linarith only [hmain, hrq1s]
  · rcases ite_none_eq_some hstep2 with ⟨hpt, hstep3⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hstep3
    rcases hstep3 with ⟨rfl, rfl, rfl, rfl⟩
    let ptMin := a0Min - f1r - tail0
    have hgt_pt : f1r + tail0 < a0Min := Nat.lt_of_not_le hpt
    have hle_ef0 : ef0 ≤ a0Linf := by
      have : 0 < a0Linf - ef0 := by rw [← ha0Min]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hgt_pt
      exact Nat.le_of_lt (Nat.lt_of_sub_pos this)
    have hle_f1r : f1r ≤ a0Min := Nat.le_trans (Nat.le_add_right f1r tail0) (Nat.le_of_lt hgt_pt)
    have hle_tail : tail0 ≤ a0Min - f1r := (Nat.le_sub_iff_add_le hle_f1r).mpr (by rw [Nat.add_comm]; exact Nat.le_of_lt hgt_pt)
    have hpt_pos : 0 < ptMin := by dsimp only [ptMin]; rw [Nat.sub_sub]; exact Nat.sub_pos_of_lt hgt_pt
    have hnorm_ge : (ptMin : ℝ) / S_REAL ≤ ‖fval‖ := by
      have hf0_ge : (a0Linf : ℝ) / S_REAL ≤ ‖toC (f0x, f0y)‖ := by rw [ha0Linf]; exact max_natAbs_div_S_le_norm_toC f0x f0y
      have htri := norm_add_le fval (toC (f0x, f0y) - fval)
      rw [add_sub_cancel, norm_sub_rev] at htri
      have hcast : (ptMin : ℝ) = (a0Linf : ℝ) - (ef0 : ℝ) - (f1r : ℝ) - (tail0 : ℝ) := by
        dsimp only [ptMin]; rw [Nat.cast_sub hle_tail, Nat.cast_sub hle_f1r, ha0Min, Nat.cast_sub hle_ef0]
      rw [hcast]
      have herr0' : ‖fval - toC (f0x, f0y)‖ ≤ ((ef0 : ℝ) + (f1r : ℝ) + (tail0 : ℝ)) / S_REAL := by
        rw [hf1r, hf1L1]; simpa using herr0
      rw [sub_div, sub_div, sub_div]; rw [add_div, add_div] at herr0'
      linarith
    have hfval_pos : 0 < ‖fval‖ := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hpt_pos) hSpos) hnorm_ge
    have hlog_ge : Real.log (((ptMin * ptMin : Nat) : ℝ) / S_REAL ^ 2) / 2 ≤ Real.log ‖fval‖ := by
      have heq : (((ptMin * ptMin : Nat) : ℝ) / S_REAL ^ 2) = ((ptMin : ℝ) / S_REAL) ^ 2 := by push_cast; ring
      rw [heq, Real.log_pow]; push_cast; rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact Real.log_le_log (div_pos (Nat.cast_pos.mpr hpt_pos) hSpos) hnorm_ge
    refine ⟨norm_pos_iff.mp hfval_pos, Nat.mul_pos hpt_pos hpt_pos, ?_, ?_⟩ <;> simpa using hlog_ge

private theorem linear_log_lower_step {fval : ℂ} {f0x f0y f1x f1y : Int}
    {ef0 ef1 tail0 rHi : Nat} {s r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hs : |s| ≤ r)
    (herr1 : ‖fval - (toC (f0x, f0y) + (s : ℂ) * toC (f1x, f1y))‖ ≤
      ((ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL)
    (herr0 : ‖fval - toC (f0x, f0y)‖ ≤
      ((ef0 + ceilDivNat ((f1x.natAbs + f1y.natAbs + ef1) * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL)
    {nsq dLo ptS : Nat} {rq1 : Int}
    (hstep :
      let a0Linf : Nat := max f0x.natAbs f0y.natAbs
      (if a0Linf ≤ ef0 + 64 then none
       else
         let nsq0 : Nat := f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs
         let f1L1 : Nat := f1x.natAbs + f1y.natAbs
         let errNum : Nat := ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0
         let eHat : Nat := ceilDivNat (errNum * S_NAT) a0Linf
         let q1HatMax : Nat := ceilDivNat (f1L1 * S_NAT) a0Linf
         let q1r : Nat := ceilDivNat (q1HatMax * rHi) S_NAT
         let dlm : Nat := ceilDivNat (2 * (S_NAT + q1r) * eHat) S_NAT
         let dot : Int := f0x * f1x + f0y * f1y
         let rq10 : Int := divFloorInt (dot * S_INT) nsq0
         let rq1r : Nat := ceilDivNat ((rq10.natAbs + 1) * rHi) S_NAT
         let cS : Nat := 2 * rq1r + dlm
         if cS < (85 * S_NAT) / 100 then
           let c2S : Nat := ceilDivNat (cS * cS) S_NAT
           let quadPen : Nat := ceilDivNat (c2S * S_NAT) (4 * (S_NAT - cS))
           let linSlack : Nat := ceilDivNat rHi S_NAT + 1
           let deltaLo : Nat := ceilDivNat dlm 2 + quadPen + linSlack
           some (nsq0, deltaLo, rq10, deltaLo + rq1r)
         else
           let a0Min := a0Linf - ef0
           let f1r := ceilDivNat ((f1L1 + ef1) * rHi) S_NAT
           if a0Min ≤ f1r + tail0 then none
           else
             let ptMin := a0Min - f1r - tail0
             some (ptMin * ptMin, 0, 0, 0)) = some (nsq, dLo, rq1, ptS)) :
    fval ≠ 0 ∧ 0 < nsq ∧
    Real.log ((nsq : ℝ) / S_REAL ^ 2) / 2 - (dLo : ℝ) / S_REAL + ((rq1 : ℝ) / S_REAL) * s ≤ Real.log ‖fval‖ ∧
    Real.log ((nsq : ℝ) / S_REAL ^ 2) / 2 - (ptS : ℝ) / S_REAL ≤ Real.log ‖fval‖ := by
  let a0Linf : Nat := max f0x.natAbs f0y.natAbs
  let nsq0 : Nat := f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs
  let f1L1 : Nat := f1x.natAbs + f1y.natAbs
  let errNum : Nat := ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0
  let eHat : Nat := ceilDivNat (errNum * S_NAT) a0Linf
  let q1HatMax : Nat := ceilDivNat (f1L1 * S_NAT) a0Linf
  let q1r : Nat := ceilDivNat (q1HatMax * rHi) S_NAT
  let dlm : Nat := ceilDivNat (2 * (S_NAT + q1r) * eHat) S_NAT
  let dot : Int := f0x * f1x + f0y * f1y
  let rq10 : Int := divFloorInt (dot * S_INT) nsq0
  let rq1r : Nat := ceilDivNat ((rq10.natAbs + 1) * rHi) S_NAT
  let cS : Nat := 2 * rq1r + dlm
  let c2S : Nat := ceilDivNat (cS * cS) S_NAT
  let quadPen : Nat := ceilDivNat (c2S * S_NAT) (4 * (S_NAT - cS))
  let linSlack : Nat := ceilDivNat rHi S_NAT + 1
  let deltaLo : Nat := ceilDivNat dlm 2 + quadPen + linSlack
  let a0Min : Nat := a0Linf - ef0
  let f1r : Nat := ceilDivNat ((f1L1 + ef1) * rHi) S_NAT
  exact linear_log_lower_step_core hr0 hr hs herr1 herr0
    a0Linf nsq0 f1L1 errNum eHat q1HatMax q1r dlm dot rq10 rq1r cS c2S quadPen linSlack deltaLo a0Min f1r
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hstep

private theorem linear_log_upper_step_core {fval : ℂ} {f0x f0y f1x f1y : Int}
    {ef0 ef1 tail0 rHi : Nat} {s r : ℝ} (_hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hs : |s| ≤ r)
    (herr1 : ‖fval - (toC (f0x, f0y) + (s : ℂ) * toC (f1x, f1y))‖ ≤
      ((ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL)
    (herr0 : ‖fval - toC (f0x, f0y)‖ ≤
      ((ef0 + ceilDivNat ((f1x.natAbs + f1y.natAbs + ef1) * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL)
    (a0Linf f1L1 nsq errNum eHat q1HatMax q1r sumQE dhi : Nat)
    (dot rq1 : Int) (linSlack ptMax : Nat)
    (ha0Linf : a0Linf = max f0x.natAbs f0y.natAbs)
    (hf1L1 : f1L1 = f1x.natAbs + f1y.natAbs)
    (hnsq : nsq = f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs)
    (herrNum : errNum = ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0)
    (heHat : eHat = ceilDivNat (errNum * S_NAT) a0Linf)
    (hq1HatMax : q1HatMax = ceilDivNat (f1L1 * S_NAT) a0Linf)
    (hq1r : q1r = ceilDivNat (q1HatMax * rHi) S_NAT)
    (hsumQE : sumQE = q1r + eHat)
    (hdhi : dhi = ceilDivNat (sumQE * sumQE) S_NAT + 2 * eHat)
    (hdot : dot = f0x * f1x + f0y * f1y)
    (hrq1 : rq1 = divFloorInt (dot * S_INT) nsq)
    (hlinSlack : linSlack = ceilDivNat rHi S_NAT + 1)
    (hptMax : ptMax = f0x.natAbs + f0y.natAbs + ef0 + ceilDivNat ((f1L1 + ef1) * rHi) S_NAT + tail0 + 1) :
    let res : Nat × Nat × Int :=
      if a0Linf > 64 then
        if dhi < (80 * S_NAT) / 100 then (nsq, ceilDivNat dhi 2 + linSlack, rq1)
        else (ptMax * ptMax, 0, 0)
      else (ptMax * ptMax, 0, 0)
    0 < res.1 ∧
    ‖fval‖ ≤ Real.sqrt ((res.1 : ℝ) / S_REAL ^ 2) *
      Real.exp ((res.2.1 : ℝ) / S_REAL + ((res.2.2 : ℝ) / S_REAL) * s) := by
  intro res
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by unfold S_NAT; norm_num
  have hfallback :
      0 < ptMax * ptMax ∧
      ‖fval‖ ≤ Real.sqrt (((ptMax * ptMax : Nat) : ℝ) / S_REAL ^ 2) *
        Real.exp (((0 : Nat) : ℝ) / S_REAL + (((0 : Int) : ℝ) / S_REAL) * s) := by
    have hpt_pos : 0 < ptMax := by rw [hptMax]; exact Nat.succ_pos _
    refine ⟨Nat.mul_pos hpt_pos hpt_pos, ?_⟩
    have hsqrt : Real.sqrt (((ptMax * ptMax : Nat) : ℝ) / S_REAL ^ 2) = (ptMax : ℝ) / S_REAL := by
      have heq : (((ptMax * ptMax : Nat) : ℝ) / S_REAL ^ 2) = ((ptMax : ℝ) / S_REAL) ^ 2 := by push_cast; ring
      rw [heq, Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) hSpos.le)]
    rw [hsqrt]; simp only [Nat.cast_zero, Int.cast_zero, zero_div, zero_mul, add_zero, Real.exp_zero, mul_one]
    have htri := norm_add_le (fval - toC (f0x, f0y)) (toC (f0x, f0y))
    rw [sub_add_cancel] at htri
    have hf0_le := norm_toC_le_sum_natAbs_div_S f0x f0y
    have hpt_eq : (ptMax : ℝ) / S_REAL =
        ((f0x.natAbs + f0y.natAbs : Nat) : ℝ) / S_REAL +
        ((ef0 + ceilDivNat ((f1x.natAbs + f1y.natAbs + ef1) * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL + 1 / S_REAL := by
      rw [hptMax, hf1L1]; push_cast; ring
    linarith only [htri, hf0_le, herr0, hpt_eq, div_pos one_pos hSpos]
  dsimp only [res]
  by_cases ha0 : a0Linf > 64
  · by_cases hdhi_lt : dhi < (80 * S_NAT) / 100
    · simp only [ha0, hdhi_lt, ↓reduceIte]
      have ha0_pos : 0 < a0Linf := Nat.lt_trans (by decide : 0 < 64) ha0
      have hnsq_pos : 0 < nsq := by
        rw [hnsq]
        rcases le_total f0x.natAbs f0y.natAbs with h | h
        · have : 0 < f0y.natAbs := by rw [ha0Linf, max_eq_right h] at ha0_pos; exact ha0_pos
          exact Nat.add_pos_right _ (Nat.mul_pos this this)
        · have : 0 < f0x.natAbs := by rw [ha0Linf, max_eq_left h] at ha0_pos; exact ha0_pos
          exact Nat.add_pos_left (Nat.mul_pos this this) _
      refine ⟨hnsq_pos, ?_⟩
      by_cases hf0_val : fval = 0
      · rw [hf0_val, norm_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
      have hfval_pos : 0 < ‖fval‖ := norm_pos_iff.mpr hf0_val
      set f0 := toC (f0x, f0y)
      set f1 := toC (f1x, f1y)
      have hf0_ge : (a0Linf : ℝ) / S_REAL ≤ ‖f0‖ := by rw [ha0Linf]; exact max_natAbs_div_S_le_norm_toC f0x f0y
      have hf0_pos : 0 < ‖f0‖ := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr ha0_pos) hSpos) hf0_ge
      have hf0_ne : f0 ≠ 0 := norm_pos_iff.mp hf0_pos
      set q1 := f1 / f0
      set e := (fval - (f0 + (s : ℂ) * f1)) / f0
      have hratio : fval / f0 = 1 + (s : ℂ) * q1 + e := by
        dsimp only [q1, e]; field_simp [hf0_ne]; ring
      have he_le : ‖e‖ ≤ (eHat : ℝ) / S_REAL := by
        dsimp only [e]; rw [norm_div]
        have herr1' : ‖fval - (f0 + (s : ℂ) * f1)‖ ≤ (errNum : ℝ) / S_REAL := by rw [herrNum]; exact herr1
        have h1 : ‖fval - (f0 + (s : ℂ) * f1)‖ / ‖f0‖ ≤ ((errNum : ℝ) / S_REAL) / ((a0Linf : ℝ) / S_REAL) :=
          div_le_div₀ (by positivity) herr1' (div_pos (Nat.cast_pos.mpr ha0_pos) hSpos) hf0_ge
        rw [div_div_div_cancel_right₀ hSpos.ne'] at h1
        have hc := ceilDivNat_le_real (errNum * S_NAT) a0Linf ha0_pos
        have heq : ((errNum * S_NAT : Nat) : ℝ) / (a0Linf : ℝ) = (errNum : ℝ) / (a0Linf : ℝ) * S_REAL := by
          unfold S_REAL; push_cast; ring
        rw [heq] at hc
        have : (errNum : ℝ) / (a0Linf : ℝ) ≤ (eHat : ℝ) / S_REAL := by rw [heHat, le_div_iff₀ hSpos]; exact hc
        linarith only [h1, this]
      have hq1_le : ‖q1‖ ≤ (q1HatMax : ℝ) / S_REAL := by
        dsimp only [q1]; rw [norm_div]
        have hf1_le : ‖f1‖ ≤ (f1L1 : ℝ) / S_REAL := by rw [hf1L1]; exact norm_toC_le_sum_natAbs_div_S f1x f1y
        have h1 : ‖f1‖ / ‖f0‖ ≤ ((f1L1 : ℝ) / S_REAL) / ((a0Linf : ℝ) / S_REAL) :=
          div_le_div₀ (by positivity) hf1_le (div_pos (Nat.cast_pos.mpr ha0_pos) hSpos) hf0_ge
        rw [div_div_div_cancel_right₀ hSpos.ne'] at h1
        have hc := ceilDivNat_le_real (f1L1 * S_NAT) a0Linf ha0_pos
        have heq : ((f1L1 * S_NAT : Nat) : ℝ) / (a0Linf : ℝ) = (f1L1 : ℝ) / (a0Linf : ℝ) * S_REAL := by
          unfold S_REAL; push_cast; ring
        rw [heq] at hc
        have : (f1L1 : ℝ) / (a0Linf : ℝ) ≤ (q1HatMax : ℝ) / S_REAL := by rw [hq1HatMax, le_div_iff₀ hSpos]; exact hc
        linarith only [h1, this]
      have hsq1_le : |s| * ‖q1‖ ≤ (q1r : ℝ) / S_REAL := by
        have hm := mul_le_mul (le_trans hs hr) hq1_le (norm_nonneg _) (div_nonneg (Nat.cast_nonneg _) hSpos.le)
        have hc := ceilDivNat_le_real (q1HatMax * rHi) S_NAT hSnat_pos
        have heq : ((q1HatMax * rHi : Nat) : ℝ) / (S_NAT : ℝ) = (q1HatMax : ℝ) * (rHi : ℝ) / S_REAL := by
          unfold S_REAL; push_cast; ring
        rw [heq] at hc
        rw [hq1r]
        calc |s| * ‖q1‖ ≤ ((rHi : ℝ) / S_REAL) * ((q1HatMax : ℝ) / S_REAL) := hm
          _ = ((q1HatMax : ℝ) * (rHi : ℝ) / S_REAL) / S_REAL := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hc hSpos.le
      have hnormsq_le : ‖fval / f0‖ ^ 2 ≤ 1 + 2 * (s * q1.re) + (dhi : ℝ) / S_REAL := by
        rw [hratio, Complex.sq_norm, Complex.normSq_apply]
        set δ : ℂ := (s : ℂ) * q1 + e
        have hre : (1 + (s : ℂ) * q1 + e).re = 1 + δ.re := by simp [δ, add_assoc]
        have him : (1 + (s : ℂ) * q1 + e).im = δ.im := by simp [δ, add_assoc]
        rw [hre, him]
        have hδ_re : δ.re ≤ s * q1.re + (eHat : ℝ) / S_REAL := by
          have h1 : δ.re = s * q1.re + e.re := by simp [δ]
          have h2 : e.re ≤ ‖e‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm e)
          linarith only [h1, h2, he_le]
        have hδ_norm : ‖δ‖ ≤ (sumQE : ℝ) / S_REAL := by
          have htri : ‖(s : ℂ) * q1 + e‖ ≤ |s| * ‖q1‖ + ‖e‖ := by
            simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using norm_add_le ((s : ℂ) * q1) e
          rw [hsumQE]; push_cast; rw [add_div]; linarith only [htri, hsq1_le, he_le]
        have hδ_sq : δ.re * δ.re + δ.im * δ.im ≤ (ceilDivNat (sumQE * sumQE) S_NAT : ℝ) / S_REAL := by
          have h1 : δ.re * δ.re + δ.im * δ.im = ‖δ‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]
          rw [h1]
          have h2 : ‖δ‖ ^ 2 ≤ ((sumQE : ℝ) / S_REAL) ^ 2 := by nlinarith only [hδ_norm, norm_nonneg δ]
          have hc := ceilDivNat_le_real (sumQE * sumQE) S_NAT hSnat_pos
          have heq : ((sumQE * sumQE : Nat) : ℝ) / (S_NAT : ℝ) = (sumQE : ℝ) ^ 2 / S_REAL := by
            unfold S_REAL; push_cast; ring
          rw [heq] at hc
          calc ‖δ‖ ^ 2 ≤ ((sumQE : ℝ) / S_REAL) ^ 2 := h2
            _ = ((sumQE : ℝ) ^ 2 / S_REAL) / S_REAL := by ring
            _ ≤ _ := div_le_div_of_nonneg_right hc hSpos.le
        have hexp : (1 + δ.re) * (1 + δ.re) + δ.im * δ.im = 1 + 2 * δ.re + (δ.re * δ.re + δ.im * δ.im) := by ring
        rw [hdhi]; push_cast; rw [add_div, mul_div_assoc]; linarith only [hexp, hδ_re, hδ_sq]
      have hlog_ratio : Real.log (‖fval / f0‖ ^ 2) ≤ 2 * (s * q1.re) + (dhi : ℝ) / S_REAL := by
        have hpos : 0 < ‖fval / f0‖ ^ 2 := sq_pos_of_pos (div_pos hfval_pos hf0_pos |> fun h => by rwa [norm_div])
        have h1 := Real.log_le_sub_one_of_pos hpos
        linarith only [h1, hnormsq_le]
      have hq1_re : q1.re = (dot : ℝ) / (nsq : ℝ) := by
        rw [hdot, hnsq]; exact re_div_toC_eq f0x f0y f1x f1y (by rwa [← hnsq])
      have hrq1_diff : |q1.re - (rq1 : ℝ) / S_REAL| ≤ 1 / S_REAL := by
        have hsp := divFloorInt_spec (dot * S_INT) hnsq_pos
        rw [← hrq1] at hsp
        have h1 : (rq1 : ℝ) * (nsq : ℝ) ≤ (dot : ℝ) * S_REAL := by
          have : (rq1 : ℝ) * (nsq : ℝ) ≤ ((dot * S_INT : Int) : ℝ) := by exact_mod_cast hsp.1
          rwa [Int.cast_mul, S_INT_cast] at this
        have h2 : (dot : ℝ) * S_REAL < ((rq1 : ℝ) + 1) * (nsq : ℝ) := by
          have : ((dot * S_INT : Int) : ℝ) < ((rq1 : ℝ) + 1) * (nsq : ℝ) := by exact_mod_cast hsp.2
          rwa [Int.cast_mul, S_INT_cast] at this
        have hnsqR : (0 : ℝ) < (nsq : ℝ) := Nat.cast_pos.mpr hnsq_pos
        rw [hq1_re, abs_le]; constructor
        · have : (rq1 : ℝ) / S_REAL ≤ (dot : ℝ) / (nsq : ℝ) := by rw [div_le_div_iff₀ hSpos hnsqR]; linarith only [h1]
          linarith only [this, div_pos one_pos hSpos]
        · have : (dot : ℝ) / (nsq : ℝ) ≤ ((rq1 : ℝ) + 1) / S_REAL := by rw [div_le_div_iff₀ hnsqR hSpos]; linarith only [h2]
          rw [add_div] at this; linarith only [this]
      have hlin : |s * q1.re - ((rq1 : ℝ) / S_REAL) * s| ≤ (linSlack : ℝ) / S_REAL := by
        have hid : s * q1.re - ((rq1 : ℝ) / S_REAL) * s = s * (q1.re - (rq1 : ℝ) / S_REAL) := by ring
        rw [hid, abs_mul]
        have hm := mul_le_mul (le_trans hs hr) hrq1_diff (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) hSpos.le)
        have hc := ceilDivNat_le_real rHi S_NAT hSnat_pos
        rw [hlinSlack]
        calc
          |s| * |q1.re - (rq1 : ℝ) / S_REAL| ≤ ((rHi : ℝ) / S_REAL) * (1 / S_REAL) := hm
          _ = ((rHi : ℝ) / S_REAL) / S_REAL := by ring
          _ ≤ (ceilDivNat rHi S_NAT : ℝ) / S_REAL := div_le_div_of_nonneg_right (by simpa [S_REAL] using hc) hSpos.le
          _ ≤ ((ceilDivNat rHi S_NAT + 1 : Nat) : ℝ) / S_REAL := by push_cast; rw [add_div]; linarith only [div_pos one_pos hSpos]
      have hdhi2 : ((dhi : ℝ) / S_REAL) / 2 ≤ (ceilDivNat dhi 2 : ℝ) / S_REAL := by
        have hc := ceilDivNat_le_real dhi 2 (by norm_num)
        rw [div_right_comm]; exact div_le_div_of_nonneg_right hc hSpos.le
      have hlog_le : Real.log ‖fval / f0‖ ≤
          ((ceilDivNat dhi 2 + linSlack : Nat) : ℝ) / S_REAL + ((rq1 : ℝ) / S_REAL) * s := by
        have h2 : Real.log (‖fval / f0‖ ^ 2) = 2 * Real.log ‖fval / f0‖ := by rw [Real.log_pow]; push_cast; ring
        have h1 := (abs_le.mp hlin).2
        rw [Nat.cast_add, add_div]; linarith only [hlog_ratio, h2, h1, hdhi2]
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (div_pos hfval_pos hf0_pos |> fun h => by rwa [norm_div])] at hexp
      have hf0_sqrt : ‖f0‖ = Real.sqrt ((nsq : ℝ) / S_REAL ^ 2) := by
        rw [hnsq, ← toC_norm_sq_eq f0x f0y, Real.sqrt_sq (norm_nonneg f0)]
      rw [norm_div, div_le_iff₀ hf0_pos] at hexp
      rw [← hf0_sqrt]; linarith only [hexp]
    · simp only [ha0, hdhi_lt, ↓reduceIte]; exact hfallback
  · simp only [ha0, ↓reduceIte]; exact hfallback

private theorem linear_log_upper_step {fval : ℂ} {f0x f0y f1x f1y : Int}
    {ef0 ef1 tail0 rHi : Nat} {s r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hs : |s| ≤ r)
    (herr1 : ‖fval - (toC (f0x, f0y) + (s : ℂ) * toC (f1x, f1y))‖ ≤
      ((ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL)
    (herr0 : ‖fval - toC (f0x, f0y)‖ ≤
      ((ef0 + ceilDivNat ((f1x.natAbs + f1y.natAbs + ef1) * rHi) S_NAT + tail0 : Nat) : ℝ) / S_REAL) :
    let a0Linf : Nat := max f0x.natAbs f0y.natAbs
    let f1L1 : Nat := f1x.natAbs + f1y.natAbs
    let nsq : Nat := f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs
    let res : Nat × Nat × Int :=
      if a0Linf > 64 then
        let errNum : Nat := ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0
        let eHat : Nat := ceilDivNat (errNum * S_NAT) a0Linf
        let q1HatMax : Nat := ceilDivNat (f1L1 * S_NAT) a0Linf
        let q1r : Nat := ceilDivNat (q1HatMax * rHi) S_NAT
        let sumQE : Nat := q1r + eHat
        let dhi : Nat := ceilDivNat (sumQE * sumQE) S_NAT + 2 * eHat
        if dhi < (80 * S_NAT) / 100 then
          let dot : Int := f0x * f1x + f0y * f1y
          let rq1 : Int := divFloorInt (dot * S_INT) nsq
          let linSlack : Nat := ceilDivNat rHi S_NAT + 1
          (nsq, ceilDivNat dhi 2 + linSlack, rq1)
        else
          let ptMax : Nat := f0x.natAbs + f0y.natAbs + ef0 + ceilDivNat ((f1L1 + ef1) * rHi) S_NAT + tail0 + 1
          (ptMax * ptMax, 0, 0)
      else
        let ptMax : Nat := f0x.natAbs + f0y.natAbs + ef0 + ceilDivNat ((f1L1 + ef1) * rHi) S_NAT + tail0 + 1
        (ptMax * ptMax, 0, 0)
    0 < res.1 ∧
    ‖fval‖ ≤ Real.sqrt ((res.1 : ℝ) / S_REAL ^ 2) *
      Real.exp ((res.2.1 : ℝ) / S_REAL + ((res.2.2 : ℝ) / S_REAL) * s) := by
  let a0Linf : Nat := max f0x.natAbs f0y.natAbs
  let f1L1 : Nat := f1x.natAbs + f1y.natAbs
  let nsq : Nat := f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs
  let errNum : Nat := ef0 + ceilDivNat (ef1 * rHi) S_NAT + tail0
  let eHat : Nat := ceilDivNat (errNum * S_NAT) a0Linf
  let q1HatMax : Nat := ceilDivNat (f1L1 * S_NAT) a0Linf
  let q1r : Nat := ceilDivNat (q1HatMax * rHi) S_NAT
  let sumQE : Nat := q1r + eHat
  let dhi : Nat := ceilDivNat (sumQE * sumQE) S_NAT + 2 * eHat
  let dot : Int := f0x * f1x + f0y * f1y
  let rq1 : Int := divFloorInt (dot * S_INT) nsq
  let linSlack : Nat := ceilDivNat rHi S_NAT + 1
  let ptMax : Nat := f0x.natAbs + f0y.natAbs + ef0 + ceilDivNat ((f1L1 + ef1) * rHi) S_NAT + tail0 + 1
  exact linear_log_upper_step_core hr0 hr hs herr1 herr0
    a0Linf f1L1 nsq errNum eHat q1HatMax q1r sumQE dhi dot rq1 linSlack ptMax
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem quadDenStep52_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    {ar ai u v : Int} (halign : alphaToUV52 ar ai = some (u, v))
    {nsq dLo ptS : Nat} {rq1 : Int}
    (hstep : quadDenStep52 (buildZPowers52 k d) rHi u v = some (nsq, dLo, rq1, ptS)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < nsq ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      denQuadExact (ar, ai) w ≠ 0 ∧
      Real.log ((nsq : ℝ) / S_REAL ^ 2) / 2 - (dLo : ℝ) / S_REAL + ((rq1 : ℝ) / S_REAL) * s ≤
        Real.log ‖denQuadExact (ar, ai) w‖ ∧
      Real.log ((nsq : ℝ) / S_REAL ^ 2) / 2 - (ptS : ℝ) / S_REAL ≤
        Real.log ‖denQuadExact (ar, ai) w‖ := by
  intro tm
  rcases alphaToUV52_err halign with ⟨hu, hv⟩
  set α := toC320 (ar, ai)
  set r0 := α - α ^ 2
  have hqa := quad_approx_err hk hr0 hr hu hv
  have hstep' : ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      denQuadExact (ar, ai) w ≠ 0 ∧ 0 < nsq ∧
      Real.log ((nsq : ℝ) / S_REAL ^ 2) / 2 - (dLo : ℝ) / S_REAL + ((rq1 : ℝ) / S_REAL) * s ≤
        Real.log ‖denQuadExact (ar, ai) w‖ ∧
      Real.log ((nsq : ℝ) / S_REAL ^ 2) / 2 - (ptS : ℝ) / S_REAL ≤
        Real.log ‖denQuadExact (ar, ai) w‖ := by
    intro s hs
    rcases hqa s hs with ⟨herr1, herr0⟩
    have heq := denQuadExact_eq_quad (ar, ai) (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)
    rw [← heq] at herr1 herr0
    exact linear_log_lower_step hr0 hr hs herr1 herr0 hstep
  have h0 := hstep' 0 (by simpa using hr0)
  exact ⟨h0.2.1, fun s hs => let h := hstep' s hs; ⟨h.1, h.2.2.1, h.2.2.2⟩⟩

theorem quadNumStep52_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    {u320 v320 u52 v52 : Int} (halign : uv320To52 u320 v320 = (u52, v52)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let res := quadNumStep52 (buildZPowers52 k d) rHi u52 v52
    0 < res.1 ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖numQuad320 (u320, v320) w‖ ≤ Real.sqrt ((res.1 : ℝ) / S_REAL ^ 2) *
        Real.exp ((res.2.1 : ℝ) / S_REAL + ((res.2.2 : ℝ) / S_REAL) * s) := by
  intro tm res
  simp only [uv320To52, Prod.mk.injEq] at halign
  rcases halign with ⟨rfl, rfl⟩
  have hu : |(u320 : ℝ) / F_REAL - (floorDiv2Pow u320 268 : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL) :=
    le_trans (shift268_err u320) (by rw [div_le_div_iff₀ S_REAL_pos (mul_pos (by norm_num) S_REAL_pos)]; linarith [S_REAL_pos])
  have hv : |(v320 : ℝ) / F_REAL - (floorDiv2Pow v320 268 : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL) :=
    le_trans (shift268_err v320) (by rw [div_le_div_iff₀ S_REAL_pos (mul_pos (by norm_num) S_REAL_pos)]; linarith [S_REAL_pos])
  have hqa := quad_approx_err hk hr0 hr hu hv
  have hst : ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      0 < res.1 ∧ ‖numQuad320 (u320, v320) w‖ ≤ Real.sqrt ((res.1 : ℝ) / S_REAL ^ 2) *
        Real.exp ((res.2.1 : ℝ) / S_REAL + ((res.2.2 : ℝ) / S_REAL) * s) := by
    intro s hs
    rcases hqa s hs with ⟨herr1, herr0⟩
    have hnq : numQuad320 (u320, v320) (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2) =
        (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2) ^ 2 +
        (((u320 : ℝ) / F_REAL : ℝ) : ℂ) * (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2) +
        (((v320 : ℝ) / F_REAL : ℝ) : ℂ) := by
      unfold numQuad320; simp only [Complex.ofReal_div]
    rw [← hnq] at herr1 herr0
    exact linear_log_upper_step hr0 hr hs herr1 herr0
  exact ⟨(hst 0 (by simpa using hr0)).1, fun s hs => (hst s hs).2⟩

theorem linNumStep52_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    {a320 a52 : Int} (halign : floorDiv2Pow a320 268 = a52) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let res := linNumStep52 (buildZPowers52 k d) rHi a52
    0 < res.1 ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖numLin320 a320 w‖ ≤ Real.sqrt ((res.1 : ℝ) / S_REAL ^ 2) *
        Real.exp ((res.2.1 : ℝ) / S_REAL + ((res.2.2 : ℝ) / S_REAL) * s) := by
  intro tm res
  subst halign
  have ha := shift268_err a320
  have hla := lin_approx_err hk hr0 hr ha
  have hst : ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      0 < res.1 ∧ ‖numLin320 a320 w‖ ≤ Real.sqrt ((res.1 : ℝ) / S_REAL ^ 2) *
        Real.exp ((res.2.1 : ℝ) / S_REAL + ((res.2.2 : ℝ) / S_REAL) * s) := by
    intro s hs
    rcases hla s hs with ⟨herr1, herr0⟩
    have hnl : numLin320 a320 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2) =
        (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2) +
        (((a320 : ℝ) / F_REAL : ℝ) : ℂ) := by
      unfold numLin320; simp only [Complex.ofReal_div]
    rw [← hnl] at herr1 herr0
    exact linear_log_upper_step hr0 hr hs herr1 herr0
  exact ⟨(hst 0 (by simpa using hr0)).1, fun s hs => (hst s hs).2⟩


theorem checkDenAlign52_length {as qs : List (Int × Int)} (h : checkDenAlign52 as qs = true) :
    as.length = qs.length := by
  induction as generalizing qs with
  | nil => cases qs <;> simp [checkDenAlign52] at h ⊢
  | cons a ar ih =>
    cases qs with
    | nil => simp [checkDenAlign52] at h
    | cons q qr =>
      rcases a with ⟨ar0, ai0⟩; rcases q with ⟨u0, v0⟩
      simp only [checkDenAlign52] at h
      cases huv : alphaToUV52 ar0 ai0 with
      | none => simp [huv] at h
      | some uv =>
        rcases uv with ⟨u', v'⟩
        simp only [huv, Bool.and_eq_true, beq_iff_eq] at h
        simp [ih h.2]

theorem checkDenAlign52_take_drop {as qs : List (Int × Int)} (h : checkDenAlign52 as qs = true) (m : Nat) :
    checkDenAlign52 (as.take m) (qs.take m) = true ∧ checkDenAlign52 (as.drop m) (qs.drop m) = true := by
  induction m generalizing as qs with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    cases as with
    | nil =>
      cases qs with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => simp [checkDenAlign52] at h
    | cons a ar =>
      cases qs with
      | nil => simp [checkDenAlign52] at h
      | cons q qr =>
        rcases a with ⟨ar0, ai0⟩; rcases q with ⟨u0, v0⟩
        simp only [checkDenAlign52] at h
        cases huv : alphaToUV52 ar0 ai0 with
        | none => simp [huv] at h
        | some uv =>
          rcases uv with ⟨u', v'⟩
          simp only [huv, Bool.and_eq_true, beq_iff_eq] at h
          rcases ih h.2 with ⟨ht, hd⟩
          refine ⟨?_, hd⟩
          simp [checkDenAlign52, huv, h.1.1, h.1.2, ht]

theorem checkNumQuadsAlign52_length {as qs : List (Int × Int)} (h : checkNumQuadsAlign52 as qs = true) :
    as.length = qs.length := by
  induction as generalizing qs with
  | nil => cases qs <;> simp [checkNumQuadsAlign52] at h ⊢
  | cons a ar ih =>
    cases qs with
    | nil => simp [checkNumQuadsAlign52] at h
    | cons q qr =>
      rcases a with ⟨u0, v0⟩; rcases q with ⟨u52, v52⟩
      simp only [checkNumQuadsAlign52, Bool.and_eq_true, beq_iff_eq] at h
      simp [ih h.2]

theorem checkNumQuadsAlign52_take_drop {as qs : List (Int × Int)} (h : checkNumQuadsAlign52 as qs = true) (m : Nat) :
    checkNumQuadsAlign52 (as.take m) (qs.take m) = true ∧ checkNumQuadsAlign52 (as.drop m) (qs.drop m) = true := by
  induction m generalizing as qs with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    cases as with
    | nil =>
      cases qs with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => simp [checkNumQuadsAlign52] at h
    | cons a ar =>
      cases qs with
      | nil => simp [checkNumQuadsAlign52] at h
      | cons q qr =>
        rcases a with ⟨u0, v0⟩; rcases q with ⟨u52, v52⟩
        simp only [checkNumQuadsAlign52, Bool.and_eq_true, beq_iff_eq] at h
        rcases ih h.2 with ⟨ht, hd⟩
        exact ⟨by simp [checkNumQuadsAlign52, h.1.1, h.1.2, ht], hd⟩

theorem checkNumLinsAlign52_length {as ls : List Int} (h : checkNumLinsAlign52 as ls = true) :
    as.length = ls.length := by
  induction as generalizing ls with
  | nil => cases ls <;> simp [checkNumLinsAlign52] at h ⊢
  | cons a ar ih =>
    cases ls with
    | nil => simp [checkNumLinsAlign52] at h
    | cons l lr =>
      simp only [checkNumLinsAlign52, Bool.and_eq_true, beq_iff_eq] at h
      simp [ih h.2]

theorem checkNumLinsAlign52_take_drop {as ls : List Int} (h : checkNumLinsAlign52 as ls = true) (m : Nat) :
    checkNumLinsAlign52 (as.take m) (ls.take m) = true ∧ checkNumLinsAlign52 (as.drop m) (ls.drop m) = true := by
  induction m generalizing as ls with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    cases as with
    | nil =>
      cases ls with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => simp [checkNumLinsAlign52] at h
    | cons a ar =>
      cases ls with
      | nil => simp [checkNumLinsAlign52] at h
      | cons l lr =>
        simp only [checkNumLinsAlign52, Bool.and_eq_true, beq_iff_eq] at h
        rcases ih h.2 with ⟨ht, hd⟩
        exact ⟨by simp [checkNumLinsAlign52, h.1, ht], hd⟩

private theorem evalDenQuadsChunk_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    (qs : List (Int × Int)) (alphas : List (Int × Int)) (halign : checkDenAlign52 alphas qs = true)
    {m : Nat} {e : Int} {dSum ptSum : Nat} {b1 : Int}
    (heval : evalDenQuadsChunk (buildZPowers52 k d) rHi qs = some (m, e, dSum, b1, ptSum)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ p ∈ alphas, denQuadExact p w ≠ 0) ∧
      ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(dSum : ℝ) / S_REAL + ((b1 : ℝ) / S_REAL) * s)) ≤
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod ∧
      ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptSum : ℝ) / S_REAL)) ≤
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod := by
  intro tm
  induction qs generalizing alphas m e dSum b1 ptSum with
  | nil =>
    cases alphas with
    | cons _ _ => simp [checkDenAlign52] at halign
    | nil =>
      simp only [evalDenQuadsChunk, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl, rfl, rfl⟩
      intro s _
      have hs1 : (S_NAT : ℝ) / S_REAL = 1 := div_self S_REAL_pos.ne'
      simp [hs1]
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    cases alphas with
    | nil => simp [checkDenAlign52] at halign
    | cons a arest =>
      rcases a with ⟨ar, ai⟩
      simp only [checkDenAlign52] at halign
      cases huv : alphaToUV52 ar ai with
      | none => simp [huv] at halign
      | some uv' =>
        rcases uv' with ⟨u', v'⟩
        simp only [huv, Bool.and_eq_true, beq_iff_eq] at halign
        rcases halign with ⟨⟨rfl, rfl⟩, halign_rest⟩
        simp only [evalDenQuadsChunk] at heval
        cases hst : quadDenStep52 (buildZPowers52 k d) rHi u' v' with
        | none => simp [hst] at heval
        | some q =>
          rcases q with ⟨nsq, dLo, rq1, ptS⟩
          simp only [hst] at heval
          cases hrec_eq : evalDenQuadsChunk (buildZPowers52 k d) rHi rest with
          | none => simp [hrec_eq] at heval
          | some q2 =>
            rcases q2 with ⟨m2, e2, d2, b2, pt2⟩
            simp only [hrec_eq, Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl, rfl, rfl⟩
            have hrec := ih arest halign_rest hrec_eq
            rcases quadDenStep52_sound hk hr0 hr huv hst with ⟨hnsq_pos, hpts⟩
            intro s hs
            rcases hrec s hs with ⟨hneR, hlinR, hptR⟩
            rcases hpts s hs with ⟨hneA, hlinA, hptA⟩
            set w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
            have hnsq_R : (0 : ℝ) < (nsq : ℝ) / S_REAL ^ 2 :=
              div_pos (Nat.cast_pos.mpr hnsq_pos) (sq_pos_of_pos S_REAL_pos)
            have hnorm_pos : 0 < ‖denQuadExact (ar, ai) w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hneA)
            have hnm := normSqLo52_sound nsq
            have hpair := mulNormPairLo52_sound (normSqLo52 nsq).1 (normSqLo52 nsq).2 m2 e2
            have h1A : ((normSqLo52 nsq).1 : ℝ) / S_REAL * (2 : ℝ) ^ (normSqLo52 nsq).2 *
                Real.exp (2 * (-(dLo : ℝ) / S_REAL + ((rq1 : ℝ) / S_REAL) * s)) ≤ ‖denQuadExact (ar, ai) w‖ ^ 2 := by
              have hbase : ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * (-(dLo : ℝ) / S_REAL + ((rq1 : ℝ) / S_REAL) * s)) ≤
                  ‖denQuadExact (ar, ai) w‖ ^ 2 := by
                rw [← Real.exp_log hnsq_R, ← Real.exp_add, ← Real.exp_log hnorm_pos]
                apply Real.exp_le_exp.mpr
                rw [Real.log_pow, neg_div]; push_cast; linarith
              exact le_trans (mul_le_mul_of_nonneg_right hnm (Real.exp_pos _).le) hbase
            have h2A : ((normSqLo52 nsq).1 : ℝ) / S_REAL * (2 : ℝ) ^ (normSqLo52 nsq).2 *
                Real.exp (2 * (-(ptS : ℝ) / S_REAL)) ≤ ‖denQuadExact (ar, ai) w‖ ^ 2 := by
              have hbase : ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) ≤
                  ‖denQuadExact (ar, ai) w‖ ^ 2 := by
                rw [← Real.exp_log hnsq_R, ← Real.exp_add, ← Real.exp_log hnorm_pos]
                apply Real.exp_le_exp.mpr
                rw [Real.log_pow, neg_div]; push_cast; linarith
              exact le_trans (mul_le_mul_of_nonneg_right hnm (Real.exp_pos _).le) hbase
            have hprod_nn : 0 ≤ (arest.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod :=
              List.prod_nonneg (fun y hy => by rcases List.mem_map.mp hy with ⟨p, _, rfl⟩; positivity)
            refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hneA) (hneR p), ?_, ?_⟩
            · simp only [List.map_cons, List.prod_cons]
              have hexp : Real.exp (2 * (-((dLo + d2 : Nat) : ℝ) / S_REAL + (((rq1 + b2 : Int) : ℝ) / S_REAL) * s)) =
                  Real.exp (2 * (-(dLo : ℝ) / S_REAL + ((rq1 : ℝ) / S_REAL) * s)) *
                  Real.exp (2 * (-(d2 : ℝ) / S_REAL + ((b2 : ℝ) / S_REAL) * s)) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              rw [hexp]
              have h1 := mul_le_mul_of_nonneg_right hpair
                (mul_nonneg (Real.exp_pos (2 * (-(dLo : ℝ) / S_REAL + ((rq1 : ℝ) / S_REAL) * s))).le
                  (Real.exp_pos (2 * (-(d2 : ℝ) / S_REAL + ((b2 : ℝ) / S_REAL) * s))).le)
              have h2 := mul_le_mul h1A hlinR
                (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)) (Real.exp_pos _).le)
                (sq_nonneg _)
              linarith [show ((((normSqLo52 nsq).1 : ℝ) / S_REAL) * (2 : ℝ) ^ (normSqLo52 nsq).2 * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2)) *
                  (Real.exp (2 * (-(dLo : ℝ) / S_REAL + ((rq1 : ℝ) / S_REAL) * s)) *
                    Real.exp (2 * (-(d2 : ℝ) / S_REAL + ((b2 : ℝ) / S_REAL) * s))) =
                  ((((normSqLo52 nsq).1 : ℝ) / S_REAL) * (2 : ℝ) ^ (normSqLo52 nsq).2 * Real.exp (2 * (-(dLo : ℝ) / S_REAL + ((rq1 : ℝ) / S_REAL) * s))) *
                  (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2 * Real.exp (2 * (-(d2 : ℝ) / S_REAL + ((b2 : ℝ) / S_REAL) * s))) by ring]
            · simp only [List.map_cons, List.prod_cons]
              have hexp : Real.exp (2 * (-((ptS + pt2 : Nat) : ℝ) / S_REAL)) =
                  Real.exp (2 * (-(ptS : ℝ) / S_REAL)) * Real.exp (2 * (-(pt2 : ℝ) / S_REAL)) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              rw [hexp]
              have h1 := mul_le_mul_of_nonneg_right hpair
                (mul_nonneg (Real.exp_pos (2 * (-(ptS : ℝ) / S_REAL))).le
                  (Real.exp_pos (2 * (-(pt2 : ℝ) / S_REAL))).le)
              have h2 := mul_le_mul h2A hptR
                (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)) (Real.exp_pos _).le)
                (sq_nonneg _)
              linarith [show ((((normSqLo52 nsq).1 : ℝ) / S_REAL) * (2 : ℝ) ^ (normSqLo52 nsq).2 * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2)) *
                  (Real.exp (2 * (-(ptS : ℝ) / S_REAL)) * Real.exp (2 * (-(pt2 : ℝ) / S_REAL))) =
                  ((((normSqLo52 nsq).1 : ℝ) / S_REAL) * (2 : ℝ) ^ (normSqLo52 nsq).2 * Real.exp (2 * (-(ptS : ℝ) / S_REAL))) *
                  (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2 * Real.exp (2 * (-(pt2 : ℝ) / S_REAL))) by ring]

private theorem evalDenQuads_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    (chunks : List (List (Int × Int))) (alphas : List (Int × Int))
    (halign : checkDenAlign52 alphas chunks.flatten = true)
    {m : Nat} {e : Int} {dSum ptSum : Nat} {b1 : Int}
    (heval : evalDenQuads (buildZPowers52 k d) rHi chunks = some (m, e, dSum, b1, ptSum)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ p ∈ alphas, denQuadExact p w ≠ 0) ∧
      ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(dSum : ℝ) / S_REAL + ((b1 : ℝ) / S_REAL) * s)) ≤
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod ∧
      ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptSum : ℝ) / S_REAL)) ≤
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod := by
  intro tm
  induction chunks generalizing alphas m e dSum b1 ptSum with
  | nil =>
    cases alphas with
    | cons _ _ => simp [checkDenAlign52] at halign
    | nil =>
      simp only [evalDenQuads, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl, rfl, rfl⟩
      intro s _
      have hs1 : (S_NAT : ℝ) / S_REAL = 1 := div_self S_REAL_pos.ne'
      simp [hs1]
  | cons c cs ih =>
    simp only [List.flatten_cons] at halign
    set klen := c.length
    have htd := checkDenAlign52_take_drop halign klen
    have htake_eq : (c ++ cs.flatten).take klen = c := by simp [klen]
    have hdrop_eq : (c ++ cs.flatten).drop klen = cs.flatten := by simp [klen]
    rw [htake_eq] at htd; rw [hdrop_eq] at htd
    simp only [evalDenQuads] at heval
    cases hc : evalDenQuadsChunk (buildZPowers52 k d) rHi c with
    | none => simp [hc] at heval
    | some vl =>
      cases hcs : evalDenQuads (buildZPowers52 k d) rHi cs with
      | none => simp [hc, hcs] at heval
      | some vr =>
        rcases vl with ⟨m1, e1, d1, b1l, pt1⟩
        rcases vr with ⟨m2, e2, d2, b1r, pt2⟩
        simp only [hc, hcs, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hL := evalDenQuadsChunk_sound hk hr0 hr c (alphas.take klen) htd.1 hc
        have hR := ih (alphas.drop klen) htd.2 hcs
        intro s hs
        rcases hL s hs with ⟨hneL, hlinL, hptL⟩
        rcases hR s hs with ⟨hneR, hlinR, hptR⟩
        set w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
        have hprod_eq : (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod =
            ((alphas.take klen).map (fun p => ‖denQuadExact p w‖ ^ 2)).prod *
            ((alphas.drop klen).map (fun p => ‖denQuadExact p w‖ ^ 2)).prod := by
          conv_lhs => rw [← List.take_append_drop klen alphas]
          rw [List.map_append, List.prod_append]
        have hpair := mulNormPairLo52_sound m1 e1 m2 e2
        refine ⟨fun p hp => ?_, ?_, ?_⟩
        · rw [← List.take_append_drop klen alphas, List.mem_append] at hp
          exact hp.elim (hneL p) (hneR p)
        · rw [hprod_eq]
          have hexp : Real.exp (2 * (-((d1 + d2 : Nat) : ℝ) / S_REAL + (((b1l + b1r : Int) : ℝ) / S_REAL) * s)) =
              Real.exp (2 * (-(d1 : ℝ) / S_REAL + ((b1l : ℝ) / S_REAL) * s)) *
              Real.exp (2 * (-(d2 : ℝ) / S_REAL + ((b1r : ℝ) / S_REAL) * s)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [hexp]
          have h1 := mul_le_mul_of_nonneg_right hpair
            (mul_nonneg (Real.exp_pos (2 * (-(d1 : ℝ) / S_REAL + ((b1l : ℝ) / S_REAL) * s))).le
              (Real.exp_pos (2 * (-(d2 : ℝ) / S_REAL + ((b1r : ℝ) / S_REAL) * s))).le)
          have h2 := mul_le_mul hlinL hlinR
            (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)) (Real.exp_pos _).le)
            (List.prod_nonneg (fun y hy => by rcases List.mem_map.mp hy with ⟨q, _, rfl⟩; positivity))
          linarith [show (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2)) *
              (Real.exp (2 * (-(d1 : ℝ) / S_REAL + ((b1l : ℝ) / S_REAL) * s)) *
                Real.exp (2 * (-(d2 : ℝ) / S_REAL + ((b1r : ℝ) / S_REAL) * s))) =
              (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * Real.exp (2 * (-(d1 : ℝ) / S_REAL + ((b1l : ℝ) / S_REAL) * s))) *
              (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2 * Real.exp (2 * (-(d2 : ℝ) / S_REAL + ((b1r : ℝ) / S_REAL) * s))) by ring]
        · rw [hprod_eq]
          have hexp : Real.exp (2 * (-((pt1 + pt2 : Nat) : ℝ) / S_REAL)) =
              Real.exp (2 * (-(pt1 : ℝ) / S_REAL)) * Real.exp (2 * (-(pt2 : ℝ) / S_REAL)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [hexp]
          have h1 := mul_le_mul_of_nonneg_right hpair
            (mul_nonneg (Real.exp_pos (2 * (-(pt1 : ℝ) / S_REAL))).le
              (Real.exp_pos (2 * (-(pt2 : ℝ) / S_REAL))).le)
          have h2 := mul_le_mul hptL hptR
            (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)) (Real.exp_pos _).le)
            (List.prod_nonneg (fun y hy => by rcases List.mem_map.mp hy with ⟨q, _, rfl⟩; positivity))
          linarith [show (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2)) *
              (Real.exp (2 * (-(pt1 : ℝ) / S_REAL)) * Real.exp (2 * (-(pt2 : ℝ) / S_REAL))) =
              (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * Real.exp (2 * (-(pt1 : ℝ) / S_REAL))) *
              (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2 * Real.exp (2 * (-(pt2 : ℝ) / S_REAL))) by ring]

theorem evalDenPolyLower52_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    {p : FactorPoly52} {coeffs : List Int} {alphas : List (Int × Int)}
    (hlog0 : p.logLcIvl.lo = 0)
    (halign : checkDenAlign52 alphas p.quads.flatten = true)
    (hfac : ∀ w : ℂ, ‖w‖ ≤ 2 →
      ‖evalListC coeffs w - (alphas.map (fun a => denQuadExact a w)).prod‖ ≤ (TOL_320 : ℝ) / F_REAL)
    {b0 b1 : Int}
    (heval : evalDenPolyLower52 (buildZPowers52 k d) rHi p = some (b0, b1)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ a ∈ alphas, denQuadExact a w ≠ 0) ∧
      -(60 : ℝ) ≤ (alphas.map (fun a => Real.log ‖denQuadExact a w‖)).sum ∧
      evalListC coeffs w ≠ 0 ∧
      (b0 : ℝ) / S_REAL + ((b1 : ℝ) / S_REAL) * s ≤ Real.log ‖evalListC coeffs w‖ := by
  intro tm
  unfold evalDenPolyLower52 at heval
  cases hqt : evalDenQuads (buildZPowers52 k d) rHi p.quads with
  | none => simp [hqt] at heval
  | some q =>
    rcases q with ⟨mant, exp, dSum, b1', ptSum⟩
    simp only [hqt] at heval
    cases hhl : halfLogNormLo52 mant exp with
    | none => simp [hhl] at heval
    | some baseLog =>
      simp only [hhl] at heval
      by_cases hlt : p.logLcIvl.lo + baseLog - Int.ofNat ptSum < -60 * S_INT
      · simp only [hlt, ↓reduceIte] at heval; cases heval
      simp only [hlt, ↓reduceIte] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      rcases halfLogNormLo52_sound hhl with ⟨hm_pos, hbase_le⟩
      have hqt_s := evalDenQuads_sound hk hr0 hr p.quads alphas halign hqt
      intro s hs
      rcases hqt_s s hs with ⟨hne, hlin_m, hpt_m⟩
      set z := circleMap (0 : ℂ) 1 (tm + s)
      set w := z - z ^ 2
      set G : ℂ := (alphas.map (fun a => denQuadExact a w)).prod
      have hG_ne : G ≠ 0 := List.prod_ne_zero (fun h0 => by
        rcases List.mem_map.mp h0 with ⟨a, ha, ha0⟩; exact hne a ha ha0)
      have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr hG_ne
      have hprod_sq : (alphas.map (fun a => ‖denQuadExact a w‖ ^ 2)).prod = ‖G‖ ^ 2 := by
        dsimp only [G]
        clear hlin_m hpt_m hG_ne hG_pos hne hfac halign hqt hqt_s
        induction alphas with
        | nil => simp
        | cons a r ih => simp [mul_pow, ih]
      have hlogG_eq : Real.log ‖G‖ = (alphas.map (fun a => Real.log ‖denQuadExact a w‖)).sum := by
        dsimp only [G]
        clear hlin_m hpt_m hG_ne hG_pos hfac halign hqt hqt_s hprod_sq
        induction alphas with
        | nil => simp
        | cons a r ih =>
          have ha_ne := norm_ne_zero_iff.mpr (hne a (List.mem_cons_self ..))
          have hr_ne := norm_ne_zero_iff.mpr (List.prod_ne_zero (fun h0 => by
            rcases List.mem_map.mp h0 with ⟨q, hq, hq0⟩; exact hne q (List.mem_cons_of_mem _ hq) hq0))
          simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul]
          rw [Real.log_mul ha_ne hr_ne, ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      rw [hprod_sq] at hlin_m hpt_m
      have hm_posR : (0 : ℝ) < ((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp :=
        mul_pos (div_pos (Nat.cast_pos.mpr hm_pos) S_REAL_pos) (by positivity)
      have hlog_pt : (baseLog : ℝ) / S_REAL - (ptSum : ℝ) / S_REAL ≤ Real.log ‖G‖ := by
        have h1 := Real.log_le_log (mul_pos hm_posR (Real.exp_pos _)) hpt_m
        rw [Real.log_mul hm_posR.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, neg_div] at h1
        push_cast at h1; linarith
      have hlog_lin : (baseLog : ℝ) / S_REAL - (dSum : ℝ) / S_REAL + ((b1' : ℝ) / S_REAL) * s ≤ Real.log ‖G‖ := by
        have h1 := Real.log_le_log (mul_pos hm_posR (Real.exp_pos _)) hlin_m
        rw [Real.log_mul hm_posR.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, neg_div] at h1
        push_cast at h1; linarith
      have hm60 : -(60 : ℝ) ≤ (baseLog : ℝ) / S_REAL - (ptSum : ℝ) / S_REAL := by
        have hge : -60 * S_INT ≤ baseLog - Int.ofNat ptSum := by rw [hlog0, zero_add] at hlt; exact not_lt.mp hlt
        have hgeR : (-60 : ℝ) * S_REAL ≤ (baseLog : ℝ) - (ptSum : ℝ) := by
          have : ((-60 * S_INT : Int) : ℝ) ≤ ((baseLog - Int.ofNat ptSum : Int) : ℝ) := by exact_mod_cast hge
          simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, S_INT_cast, Int.cast_sub, Int.ofNat_eq_natCast,
            Int.cast_natCast] at this
          linarith
        rw [← sub_div, le_div_iff₀ S_REAL_pos]; linarith
      have hG_m60 : -(60 : ℝ) ≤ Real.log ‖G‖ := le_trans hm60 hlog_pt
      have hw2 : ‖w‖ ≤ 2 := by
        have hz1 : ‖z‖ = 1 := by simpa [z, circleMap] using Complex.norm_exp_ofReal_mul_I (tm + s)
        exact le_trans (norm_sub_le _ _) (by rw [norm_pow, hz1]; norm_num)
      have herr := le_trans (hfac w hw2) tol320_div_F_le
      have hG_ge : Real.exp (-60) ≤ ‖G‖ := by rw [← Real.exp_log hG_pos]; exact Real.exp_le_exp.mpr hG_m60
      set δ : ℝ := (10 : ℝ) ^ (-38 : ℤ) / ‖G‖
      have hδ0 : 0 ≤ δ := by positivity
      have hδ_le : δ ≤ (10 : ℝ) ^ (-11 : ℤ) := by
        have hinv : ‖G‖⁻¹ ≤ Real.exp 60 := by
          exact (inv_le_iff_one_le_mul₀ hG_pos).mpr (by
            have : Real.exp (-60) * Real.exp 60 = 1 := by rw [← Real.exp_add]; simp
            nlinarith [Real.exp_pos 60])
        have h1 : δ ≤ (10 : ℝ) ^ (-38 : ℤ) * (10 : ℝ) ^ 27 := by
          dsimp only [δ]; rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (le_trans hinv exp_60_lt_10_pow_27.le) (by positivity)
        have h2 : (10 : ℝ) ^ (-38 : ℤ) * (10 : ℝ) ^ 27 = (10 : ℝ) ^ (-11 : ℤ) := by norm_num
        linarith
      have hδ_half : δ ≤ 1 / 2 := le_trans hδ_le (by norm_num)
      have hR_ge : ‖G‖ * (1 - δ) ≤ ‖evalListC coeffs w‖ := by
        have htri := norm_add_le (evalListC coeffs w) (G - evalListC coeffs w)
        rw [add_sub_cancel, norm_sub_rev] at htri
        have hid : ‖G‖ * (1 - δ) = ‖G‖ - (10 : ℝ) ^ (-38 : ℤ) := by dsimp only [δ]; field_simp [hG_pos.ne']
        linarith
      have hR_pos : 0 < ‖evalListC coeffs w‖ := lt_of_lt_of_le (mul_pos hG_pos (by linarith)) hR_ge
      have hlogR_ge : Real.log ‖G‖ - (100000 : ℝ) / S_REAL ≤ Real.log ‖evalListC coeffs w‖ := by
        have h1 := Real.log_le_log (mul_pos hG_pos (by linarith)) hR_ge
        rw [Real.log_mul hG_pos.ne' (by linarith)] at h1
        have h2 := log_one_sub_ge_neg_two_mul hδ0 hδ_half
        have h2δ : 2 * δ ≤ (100000 : ℝ) / S_REAL := by
          have hnum : 2 * (10 : ℝ) ^ (-11 : ℤ) ≤ (100000 : ℝ) / S_REAL := by rw [S_REAL_eq]; norm_num
          exact le_trans (mul_le_mul_of_nonneg_left hδ_le (by norm_num)) hnum
        linarith only [h1, h2, h2δ]
      refine ⟨hne, by linarith [hlogG_eq], norm_pos_iff.mp hR_pos, ?_⟩
      rw [hlog0, zero_add]; simp only [Int.ofNat_eq_natCast]; push_cast; rw [sub_div, sub_div]; linarith

private theorem quadNumNorm52_sound {zp : ZPowers52} {rHi m dSum : Nat} {u v e a1 : Int}
    (h : quadNumNorm52 zp rHi u v = some (m, e, dSum, a1)) :
    ((quadNumStep52 zp rHi u v).1 : ℝ) / S_REAL ^ 2 ≤ ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e ∧
    (quadNumStep52 zp rHi u v).2.1 = dSum ∧ (quadNumStep52 zp rHi u v).2.2 = a1 := by
  unfold quadNumNorm52 at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨normSqHi52_sound _, rfl, rfl⟩

private theorem linNumNorm52_sound {zp : ZPowers52} {rHi m dSum : Nat} {a e a1 : Int}
    (h : linNumNorm52 zp rHi a = some (m, e, dSum, a1)) :
    ((linNumStep52 zp rHi a).1 : ℝ) / S_REAL ^ 2 ≤ ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e ∧
    (linNumStep52 zp rHi a).2.1 = dSum ∧ (linNumStep52 zp rHi a).2.2 = a1 := by
  unfold linNumNorm52 at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨normSqHi52_sound _, rfl, rfl⟩

private theorem evalNumCombine52_sound {m1 m2 : Nat} {e1 e2 baseLog : Int}
    (h : evalNumCombine52 m1 e1 m2 e2 = some baseLog) :
    0 < (mulNormPairHi52 m1 e1 m2 e2).1 ∧
    Real.log ((((mulNormPairHi52 m1 e1 m2 e2).1 : ℝ) / S_REAL) * (2 : ℝ) ^ (mulNormPairHi52 m1 e1 m2 e2).2) / 2 ≤
      (baseLog : ℝ) / S_REAL := by
  unfold evalNumCombine52 at h
  exact halfLogNormHi52_sound h

private theorem finalizeNumPoly52_cases (logLcHi baseLog : Int) (dSum : Nat) (a1tot : Int) (rHi : Nat) (a0 a1 : Int)
    (h : finalizeNumPoly52 logLcHi baseLog dSum a1tot rHi = (a0, a1)) :
    let a0' := logLcHi + baseLog + Int.ofNat dSum
    let a1r := ceilDivNat (a1tot.natAbs * rHi) S_NAT
    (a0' - Int.ofNat a1r ≥ -59 * S_INT ∧ a0 = a0' + 100000 ∧ a1 = a1tot) ∨
    (a0' + Int.ofNat a1r + 100000 ≤ a0 ∧ -59 * S_INT ≤ a0 ∧ a1 = 0) := by
  dsimp only
  rw [finalizeNumPoly52.eq_def] at h
  dsimp only at h
  by_cases hge : logLcHi + baseLog + Int.ofNat dSum - Int.ofNat (ceilDivNat (a1tot.natAbs * rHi) S_NAT) ≥ -59 * S_INT
  · simp only [hge, ↓reduceIte, Prod.mk.injEq] at h
    exact Or.inl ⟨hge, h.1.symm, h.2.symm⟩
  · simp only [hge, ↓reduceIte, Prod.mk.injEq] at h
    by_cases hcmp : logLcHi + baseLog + Int.ofNat dSum + Int.ofNat (ceilDivNat (a1tot.natAbs * rHi) S_NAT) + 100000 ≥ -59 * S_INT
    · simp only [hcmp, ↓reduceIte] at h
      exact Or.inr ⟨le_of_eq h.1, by linarith [h.1, hcmp], h.2.symm⟩
    · simp only [hcmp, ↓reduceIte] at h
      exact Or.inr ⟨by linarith [h.1, not_le.mp hcmp], le_of_eq h.1, h.2.symm⟩

private theorem evalNumQuadsChunk_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    (qs : List (Int × Int)) (q320 : List (Int × Int)) (halign : checkNumQuadsAlign52 q320 qs = true)
    {m : Nat} {e : Int} {dSum : Nat} {a1 : Int}
    (heval : evalNumQuadsChunk (buildZPowers52 k d) rHi qs = some (m, e, dSum, a1)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < m ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖(q320.map (fun q => numQuad320 q w)).prod‖ ^ 2 ≤
        ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
        Real.exp (2 * ((dSum : ℝ) / S_REAL + ((a1 : ℝ) / S_REAL) * s)) := by
  intro tm
  induction qs generalizing q320 m e dSum a1 with
  | nil =>
    cases q320 with
    | cons _ _ => simp [checkNumQuadsAlign52] at halign
    | nil =>
      simp only [evalNumQuadsChunk, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl, rfl⟩
      have hSnat_pos : 0 < S_NAT := by unfold S_NAT; norm_num
      have hs1 : (S_NAT : ℝ) / S_REAL = 1 := div_self S_REAL_pos.ne'
      exact ⟨hSnat_pos, fun s _ => by simp [hs1]⟩
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    cases q320 with
    | nil => simp [checkNumQuadsAlign52] at halign
    | cons q qrest =>
      rcases q with ⟨u320, v320⟩
      simp only [checkNumQuadsAlign52, Bool.and_eq_true, beq_iff_eq] at halign
      rcases halign with ⟨⟨hu_eq, hv_eq⟩, halign_rest⟩
      have huv : uv320To52 u320 v320 = (u, v) := Prod.ext hu_eq hv_eq
      rcases quadNumStep52_sound hk hr0 hr huv with ⟨hnsq_pos, hbd⟩
      simp only [evalNumQuadsChunk] at heval
      rcases Option.bind_eq_some_iff.mp heval with ⟨⟨m1, e1, d1, a1l⟩, hq, heval⟩
      rcases Option.map_eq_some_iff.mp heval with ⟨⟨m2, e2, d2, a1r⟩, hrec_eq, hres⟩
      simp only [Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl, rfl, rfl⟩
      rcases quadNumNorm52_sound hq with ⟨hnm, hd_eq, ha1_eq⟩
      rcases ih qrest halign_rest hrec_eq with ⟨hm2, hR⟩
      have hm1 : 0 < m1 := by
        by_contra h0; push Not at h0
        have h0' : m1 = 0 := Nat.eq_zero_of_le_zero h0
        rw [h0', Nat.cast_zero, zero_div, zero_mul] at hnm
        have : (0 : ℝ) < ((quadNumStep52 (buildZPowers52 k d) rHi u v).1 : ℝ) / S_REAL ^ 2 :=
          div_pos (Nat.cast_pos.mpr hnsq_pos) (sq_pos_of_pos S_REAL_pos)
        linarith
      have hpair := mulNormPairHi52_sound m1 e1 m2 e2
      dsimp only at hpair
      have hmc_pos : 0 < (mulNormPairHi52 m1 e1 m2 e2).1 := by
        by_contra h0; push Not at h0
        have h0' : (mulNormPairHi52 m1 e1 m2 e2).1 = 0 := Nat.eq_zero_of_le_zero h0
        rw [h0', Nat.cast_zero, zero_div, zero_mul] at hpair
        have hlhs : (0 : ℝ) < (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1) * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2) :=
          mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr hm1) S_REAL_pos) (by positivity))
            (mul_pos (div_pos (Nat.cast_pos.mpr hm2) S_REAL_pos) (by positivity))
        linarith
      refine ⟨hmc_pos, fun s hs => ?_⟩
      set w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      have h1 := hbd s hs
      rw [hd_eq, ha1_eq] at h1
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)), ← Real.exp_nat_mul] at hsq
      have hL : ‖numQuad320 (u320, v320) w‖ ^ 2 ≤
          ((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * Real.exp (2 * ((d1 : ℝ) / S_REAL + ((a1l : ℝ) / S_REAL) * s)) := by
        have h2 := mul_le_mul_of_nonneg_right hnm (Real.exp_pos (2 * ((d1 : ℝ) / S_REAL + ((a1l : ℝ) / S_REAL) * s))).le
        simpa [Nat.cast_ofNat] using le_trans hsq h2
      simp only [List.map_cons, List.prod_cons, norm_mul, mul_pow]
      have hmul := mul_le_mul hL (hR s hs) (sq_nonneg _)
        (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)) (Real.exp_pos _).le)
      have hexp : Real.exp (2 * ((d1 : ℝ) / S_REAL + ((a1l : ℝ) / S_REAL) * s)) *
          Real.exp (2 * ((d2 : ℝ) / S_REAL + ((a1r : ℝ) / S_REAL) * s)) =
          Real.exp (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + (((a1l + a1r : Int) : ℝ) / S_REAL) * s)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hstep := mul_le_mul_of_nonneg_right hpair
        (Real.exp_pos (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + (((a1l + a1r : Int) : ℝ) / S_REAL) * s))).le
      linarith [show (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * Real.exp (2 * ((d1 : ℝ) / S_REAL + ((a1l : ℝ) / S_REAL) * s))) *
          (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2 * Real.exp (2 * ((d2 : ℝ) / S_REAL + ((a1r : ℝ) / S_REAL) * s))) =
          (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2)) *
          Real.exp (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + (((a1l + a1r : Int) : ℝ) / S_REAL) * s)) by
          rw [← hexp]; ring]

private theorem evalNumQuads_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    (chunks : List (List (Int × Int))) (q320 : List (Int × Int))
    (halign : checkNumQuadsAlign52 q320 chunks.flatten = true)
    {m : Nat} {e : Int} {dSum : Nat} {a1 : Int}
    (heval : evalNumQuads (buildZPowers52 k d) rHi chunks = some (m, e, dSum, a1)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < m ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖(q320.map (fun q => numQuad320 q w)).prod‖ ^ 2 ≤
        ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
        Real.exp (2 * ((dSum : ℝ) / S_REAL + ((a1 : ℝ) / S_REAL) * s)) := by
  intro tm
  induction chunks generalizing q320 m e dSum a1 with
  | nil =>
    cases q320 with
    | cons _ _ => simp [checkNumQuadsAlign52] at halign
    | nil =>
      simp only [evalNumQuads, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl, rfl⟩
      have hSnat_pos : 0 < S_NAT := by unfold S_NAT; norm_num
      have hs1 : (S_NAT : ℝ) / S_REAL = 1 := div_self S_REAL_pos.ne'
      exact ⟨hSnat_pos, fun s _ => by simp [hs1]⟩
  | cons c cs ih =>
    simp only [List.flatten_cons] at halign
    set klen := c.length
    have htd := checkNumQuadsAlign52_take_drop halign klen
    have htake_eq : (c ++ cs.flatten).take klen = c := by simp [klen]
    have hdrop_eq : (c ++ cs.flatten).drop klen = cs.flatten := by simp [klen]
    rw [htake_eq] at htd; rw [hdrop_eq] at htd
    simp only [evalNumQuads] at heval
    rcases Option.bind_eq_some_iff.mp heval with ⟨⟨m1, e1, d1, a1l⟩, hc, heval⟩
    rcases Option.map_eq_some_iff.mp heval with ⟨⟨m2, e2, d2, a1r⟩, hcs, hres⟩
    simp only [Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl, rfl, rfl⟩
    rcases evalNumQuadsChunk_sound hk hr0 hr c (q320.take klen) htd.1 hc with ⟨hm1, hL⟩
    rcases ih (q320.drop klen) htd.2 hcs with ⟨hm2, hR⟩
    have hpair := mulNormPairHi52_sound m1 e1 m2 e2
    dsimp only at hpair
    have hmc_pos : 0 < (mulNormPairHi52 m1 e1 m2 e2).1 := by
      by_contra h0; push Not at h0
      have h0' : (mulNormPairHi52 m1 e1 m2 e2).1 = 0 := Nat.eq_zero_of_le_zero h0
      rw [h0', Nat.cast_zero, zero_div, zero_mul] at hpair
      have hlhs : (0 : ℝ) < (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1) * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2) :=
        mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr hm1) S_REAL_pos) (by positivity))
          (mul_pos (div_pos (Nat.cast_pos.mpr hm2) S_REAL_pos) (by positivity))
      linarith
    refine ⟨hmc_pos, fun s hs => ?_⟩
    dsimp only
    set w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
    have hprod_eq : ‖(q320.map (fun q => numQuad320 q w)).prod‖ ^ 2 =
        ‖((q320.take klen).map (fun q => numQuad320 q w)).prod‖ ^ 2 *
        ‖((q320.drop klen).map (fun q => numQuad320 q w)).prod‖ ^ 2 := by
      conv_lhs => rw [← List.take_append_drop klen q320]
      rw [List.map_append, List.prod_append, norm_mul, mul_pow]
    rw [hprod_eq]
    have hmul := mul_le_mul (hL s hs) (hR s hs) (sq_nonneg _)
      (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)) (Real.exp_pos _).le)
    have hexp : Real.exp (2 * ((d1 : ℝ) / S_REAL + ((a1l : ℝ) / S_REAL) * s)) *
        Real.exp (2 * ((d2 : ℝ) / S_REAL + ((a1r : ℝ) / S_REAL) * s)) =
        Real.exp (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + (((a1l + a1r : Int) : ℝ) / S_REAL) * s)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hstep := mul_le_mul_of_nonneg_right hpair
      (Real.exp_pos (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + (((a1l + a1r : Int) : ℝ) / S_REAL) * s))).le
    linarith [show (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * Real.exp (2 * ((d1 : ℝ) / S_REAL + ((a1l : ℝ) / S_REAL) * s))) *
        (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2 * Real.exp (2 * ((d2 : ℝ) / S_REAL + ((a1r : ℝ) / S_REAL) * s))) =
        (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2)) *
        Real.exp (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + (((a1l + a1r : Int) : ℝ) / S_REAL) * s)) by
        rw [← hexp]; ring]

private theorem evalNumLins_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    (ls : List Int) (l320 : List Int) (halign : checkNumLinsAlign52 l320 ls = true)
    {m : Nat} {e : Int} {dSum : Nat} {a1 : Int}
    (heval : evalNumLins (buildZPowers52 k d) rHi ls = some (m, e, dSum, a1)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < m ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖(l320.map (fun a => numLin320 a w)).prod‖ ^ 2 ≤
        ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
        Real.exp (2 * ((dSum : ℝ) / S_REAL + ((a1 : ℝ) / S_REAL) * s)) := by
  intro tm
  induction ls generalizing l320 m e dSum a1 with
  | nil =>
    cases l320 with
    | cons _ _ => simp [checkNumLinsAlign52] at halign
    | nil =>
      simp only [evalNumLins, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl, rfl⟩
      have hSnat_pos : 0 < S_NAT := by unfold S_NAT; norm_num
      have hs1 : (S_NAT : ℝ) / S_REAL = 1 := div_self S_REAL_pos.ne'
      exact ⟨hSnat_pos, fun s _ => by simp [hs1]⟩
  | cons a rest ih =>
    cases l320 with
    | nil => simp [checkNumLinsAlign52] at halign
    | cons a320 lrest =>
      simp only [checkNumLinsAlign52, Bool.and_eq_true, beq_iff_eq] at halign
      rcases halign with ⟨ha_eq, halign_rest⟩
      rcases linNumStep52_sound hk hr0 hr ha_eq with ⟨hnsq_pos, hbd⟩
      simp only [evalNumLins] at heval
      rcases Option.bind_eq_some_iff.mp heval with ⟨⟨m1, e1, d1, a1l⟩, hl, heval⟩
      rcases Option.map_eq_some_iff.mp heval with ⟨⟨m2, e2, d2, a1r⟩, hrec_eq, hres⟩
      simp only [Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl, rfl, rfl⟩
      rcases linNumNorm52_sound hl with ⟨hnm, hd_eq, ha1_eq⟩
      rcases ih lrest halign_rest hrec_eq with ⟨hm2, hR⟩
      have hm1 : 0 < m1 := by
        by_contra h0; push Not at h0
        have h0' : m1 = 0 := Nat.eq_zero_of_le_zero h0
        rw [h0', Nat.cast_zero, zero_div, zero_mul] at hnm
        have : (0 : ℝ) < ((linNumStep52 (buildZPowers52 k d) rHi a).1 : ℝ) / S_REAL ^ 2 :=
          div_pos (Nat.cast_pos.mpr hnsq_pos) (sq_pos_of_pos S_REAL_pos)
        linarith
      have hpair := mulNormPairHi52_sound m1 e1 m2 e2
      dsimp only at hpair
      have hmc_pos : 0 < (mulNormPairHi52 m1 e1 m2 e2).1 := by
        by_contra h0; push Not at h0
        have h0' : (mulNormPairHi52 m1 e1 m2 e2).1 = 0 := Nat.eq_zero_of_le_zero h0
        rw [h0', Nat.cast_zero, zero_div, zero_mul] at hpair
        have hlhs : (0 : ℝ) < (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1) * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2) :=
          mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr hm1) S_REAL_pos) (by positivity))
            (mul_pos (div_pos (Nat.cast_pos.mpr hm2) S_REAL_pos) (by positivity))
        linarith
      refine ⟨hmc_pos, fun s hs => ?_⟩
      set w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      have h1 := hbd s hs
      rw [hd_eq, ha1_eq] at h1
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)), ← Real.exp_nat_mul] at hsq
      have hL : ‖numLin320 a320 w‖ ^ 2 ≤
          ((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * Real.exp (2 * ((d1 : ℝ) / S_REAL + ((a1l : ℝ) / S_REAL) * s)) := by
        have h2 := mul_le_mul_of_nonneg_right hnm (Real.exp_pos (2 * ((d1 : ℝ) / S_REAL + ((a1l : ℝ) / S_REAL) * s))).le
        simpa [Nat.cast_ofNat] using le_trans hsq h2
      simp only [List.map_cons, List.prod_cons, norm_mul, mul_pow]
      have hmul := mul_le_mul hL (hR s hs) (sq_nonneg _)
        (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)) (Real.exp_pos _).le)
      have hexp : Real.exp (2 * ((d1 : ℝ) / S_REAL + ((a1l : ℝ) / S_REAL) * s)) *
          Real.exp (2 * ((d2 : ℝ) / S_REAL + ((a1r : ℝ) / S_REAL) * s)) =
          Real.exp (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + (((a1l + a1r : Int) : ℝ) / S_REAL) * s)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hstep := mul_le_mul_of_nonneg_right hpair
        (Real.exp_pos (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + (((a1l + a1r : Int) : ℝ) / S_REAL) * s))).le
      linarith [show (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * Real.exp (2 * ((d1 : ℝ) / S_REAL + ((a1l : ℝ) / S_REAL) * s))) *
          (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2 * Real.exp (2 * ((d2 : ℝ) / S_REAL + ((a1r : ℝ) / S_REAL) * s))) =
          (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2)) *
          Real.exp (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + (((a1l + a1r : Int) : ℝ) / S_REAL) * s)) by
          rw [← hexp]; ring]

private theorem evalNumPolyUpper52_aux {rHi : Nat} {r tm : ℝ}
    (hr : r ≤ (rHi : ℝ) / S_REAL)
    {logLcHi : Int} {coeffs : List Int} {lc : Int} {q320 : List (Int × Int)} {l320 : List Int}
    (hlc_pos : 0 < lc)
    (hlogLc : Real.log (lc : ℝ) ≤ (logLcHi : ℝ) / S_REAL)
    (hfac : ∀ w : ℂ, ‖w‖ ≤ 2 →
      ‖evalListC coeffs w - (lc : ℂ) * (q320.map (fun q => numQuad320 q w)).prod *
        (l320.map (fun a => numLin320 a w)).prod‖ ≤ (TOL_320 : ℝ) / F_REAL)
    {m1 m2 mc d1 d2 : Nat} {e1 e2 ec a1_q a1_l baseLog : Int}
    (hpair : (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1) * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2) ≤
      ((mc : ℝ) / S_REAL) * (2 : ℝ) ^ ec)
    (hmc_pos : 0 < mc)
    (hbase_ge : Real.log (((mc : ℝ) / S_REAL) * (2 : ℝ) ^ ec) / 2 ≤ (baseLog : ℝ) / S_REAL)
    (hQ : ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖(q320.map (fun q => numQuad320 q w)).prod‖ ^ 2 ≤
        ((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * Real.exp (2 * ((d1 : ℝ) / S_REAL + ((a1_q : ℝ) / S_REAL) * s)))
    (hL : ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖(l320.map (fun a => numLin320 a w)).prod‖ ^ 2 ≤
        ((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2 * Real.exp (2 * ((d2 : ℝ) / S_REAL + ((a1_l : ℝ) / S_REAL) * s))) :
    let a0' : Int := logLcHi + baseLog + Int.ofNat (d1 + d2)
    let a1tot : Int := a1_q + a1_l
    let a1r : Nat := ceilDivNat (a1tot.natAbs * rHi) S_NAT
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      evalListC coeffs w ≠ 0 →
      (a0' - Int.ofNat a1r ≥ -59 * S_INT →
        Real.log ‖evalListC coeffs w‖ ≤ ((a0' + 100000 : Int) : ℝ) / S_REAL + ((a1tot : ℝ) / S_REAL) * s) ∧
      (Real.log ‖evalListC coeffs w‖ ≤ ((a0' + Int.ofNat a1r + 100000 : Int) : ℝ) / S_REAL ∨
        Real.log ‖evalListC coeffs w‖ ≤ ((-59 * S_INT : Int) : ℝ) / S_REAL) := by
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by unfold S_NAT; norm_num
  intro a0' a1tot a1r s hs w hne
  set z := circleMap (0 : ℂ) 1 (tm + s)
  set H : ℂ := (lc : ℂ) * (q320.map (fun q => numQuad320 q w)).prod * (l320.map (fun a => numLin320 a w)).prod
  have hH_le : ‖H‖ ≤ Real.exp ((a0' : ℝ) / S_REAL + ((a1tot : ℝ) / S_REAL) * s) := by
    have hmul := mul_le_mul (hQ s hs) (hL s hs) (sq_nonneg _)
      (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hSpos.le) (by positivity)) (Real.exp_pos _).le)
    have hmc_posR : (0 : ℝ) < ((mc : ℝ) / S_REAL) * (2 : ℝ) ^ ec :=
      mul_pos (div_pos (Nat.cast_pos.mpr hmc_pos) hSpos) (by positivity)
    have hprod_sq : ‖(q320.map (fun q => numQuad320 q w)).prod * (l320.map (fun a => numLin320 a w)).prod‖ ^ 2 ≤
        Real.exp (2 * ((baseLog : ℝ) / S_REAL + ((d1 + d2 : Nat) : ℝ) / S_REAL + ((a1tot : ℝ) / S_REAL) * s)) := by
      rw [norm_mul, mul_pow]
      have hexp : Real.exp (2 * ((d1 : ℝ) / S_REAL + ((a1_q : ℝ) / S_REAL) * s)) *
          Real.exp (2 * ((d2 : ℝ) / S_REAL + ((a1_l : ℝ) / S_REAL) * s)) =
          Real.exp (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + ((a1tot : ℝ) / S_REAL) * s)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [a1tot]; push_cast; ring
      have hstep1 := mul_le_mul_of_nonneg_right hpair
        (Real.exp_pos (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + ((a1tot : ℝ) / S_REAL) * s))).le
      have hmc_exp : ((mc : ℝ) / S_REAL) * (2 : ℝ) ^ ec ≤ Real.exp (2 * ((baseLog : ℝ) / S_REAL)) := by
        rw [← Real.exp_log hmc_posR]; exact Real.exp_le_exp.mpr (by linarith)
      have hstep2 := mul_le_mul_of_nonneg_right hmc_exp
        (Real.exp_pos (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + ((a1tot : ℝ) / S_REAL) * s))).le
      rw [← Real.exp_add] at hstep2
      have hcomb : ‖(q320.map (fun q => numQuad320 q w)).prod‖ ^ 2 * ‖(l320.map (fun a => numLin320 a w)).prod‖ ^ 2 ≤
          ((mc : ℝ) / S_REAL) * (2 : ℝ) ^ ec *
          Real.exp (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + ((a1tot : ℝ) / S_REAL) * s)) := by
        linarith [show (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * Real.exp (2 * ((d1 : ℝ) / S_REAL + ((a1_q : ℝ) / S_REAL) * s))) *
            (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2 * Real.exp (2 * ((d2 : ℝ) / S_REAL + ((a1_l : ℝ) / S_REAL) * s))) =
            (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1 * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2)) *
            Real.exp (2 * (((d1 + d2 : Nat) : ℝ) / S_REAL + ((a1tot : ℝ) / S_REAL) * s)) by
            rw [← hexp]; ring]
      have hfin := le_trans hcomb hstep2
      convert hfin using 2; ring
    have hprod_le : ‖(q320.map (fun q => numQuad320 q w)).prod * (l320.map (fun a => numLin320 a w)).prod‖ ≤
        Real.exp ((baseLog : ℝ) / S_REAL + ((d1 + d2 : Nat) : ℝ) / S_REAL + ((a1tot : ℝ) / S_REAL) * s) := by
      have hsq := Real.sqrt_le_sqrt hprod_sq
      rw [Real.sqrt_sq (norm_nonneg _), ← Real.exp_half] at hsq
      simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hsq
    have hlcR_pos : (0 : ℝ) < (lc : ℝ) := by exact_mod_cast hlc_pos
    have hlc_norm : ‖(lc : ℂ)‖ ≤ Real.exp ((logLcHi : ℝ) / S_REAL) := by
      rw [Complex.norm_intCast, abs_of_pos hlcR_pos, ← Real.exp_log hlcR_pos]
      exact Real.exp_le_exp.mpr hlogLc
    have hH_eq : ‖H‖ = ‖(lc : ℂ)‖ * ‖(q320.map (fun q => numQuad320 q w)).prod * (l320.map (fun a => numLin320 a w)).prod‖ := by
      dsimp only [H]; rw [mul_assoc, norm_mul]
    rw [hH_eq]
    have hm := mul_le_mul hlc_norm hprod_le (norm_nonneg _) (Real.exp_pos _).le
    rw [← Real.exp_add] at hm
    convert hm using 2
    dsimp only [a0']
    simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast]
    ring
  have hw2 : ‖w‖ ≤ 2 := by
    have hz1 : ‖z‖ = 1 := by simpa [z, circleMap] using Complex.norm_exp_ofReal_mul_I (tm + s)
    dsimp only [w]
    exact le_trans (norm_sub_le _ _) (by rw [norm_pow, hz1]; norm_num)
  have herr := le_trans (hfac w hw2) tol320_div_F_le
  have hyh : ‖evalListC coeffs w‖ ≤ ‖H‖ + (10 : ℝ) ^ (-38 : ℤ) := by
    have htri := norm_add_le (evalListC coeffs w - H) H
    rw [sub_add_cancel] at htri; linarith
  have hy_pos : 0 < ‖evalListC coeffs w‖ := norm_pos_iff.mpr hne
  have ha1s_abs : |((a1tot : ℝ) / S_REAL) * s| ≤ (a1r : ℝ) / S_REAL := by
    rw [abs_mul, abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hm := mul_le_mul_of_nonneg_left (le_trans hs hr) (div_nonneg (Nat.cast_nonneg a1tot.natAbs) hSpos.le)
    have hc := ceilDivNat_le_real (a1tot.natAbs * rHi) S_NAT hSnat_pos
    have heq : ((a1tot.natAbs * rHi : Nat) : ℝ) / (S_NAT : ℝ) = (a1tot.natAbs : ℝ) * (rHi : ℝ) / S_REAL := by
      unfold S_REAL; push_cast; ring
    rw [heq] at hc
    calc
      (a1tot.natAbs : ℝ) / S_REAL * |s| ≤ (a1tot.natAbs : ℝ) / S_REAL * ((rHi : ℝ) / S_REAL) := hm
      _ = ((a1tot.natAbs : ℝ) * (rHi : ℝ) / S_REAL) / S_REAL := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hc hSpos.le
  constructor
  · intro hge
    have hM_ge : -(60 : ℝ) ≤ (a0' : ℝ) / S_REAL + ((a1tot : ℝ) / S_REAL) * s := by
      have h1 : (-59 : ℝ) * S_REAL ≤ (a0' : ℝ) - (a1r : ℝ) := by
        have : ((-59 * S_INT : Int) : ℝ) ≤ ((a0' - Int.ofNat a1r : Int) : ℝ) := by exact_mod_cast hge
        simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, S_INT_cast, Int.cast_sub, Int.ofNat_eq_natCast,
          Int.cast_natCast] at this
        linarith
      have h2 : -(59 : ℝ) ≤ (a0' : ℝ) / S_REAL - (a1r : ℝ) / S_REAL := by rw [← sub_div, le_div_iff₀ hSpos]; linarith
      linarith [(abs_le.mp ha1s_abs).1]
    have hlog := (log_add_tol_le hy_pos hyh hH_le).1 hM_ge
    rw [Int.cast_add, Int.cast_ofNat, add_div]; linarith
  · set M : ℝ := (a0' : ℝ) / S_REAL + (a1r : ℝ) / S_REAL
    have hH_M : ‖H‖ ≤ Real.exp M := le_trans hH_le (Real.exp_le_exp.mpr (by linarith [(abs_le.mp ha1s_abs).2]))
    have hlog_pair := log_add_tol_le hy_pos hyh hH_M
    rcases le_total (-60 : ℝ) M with hM | hM
    · left
      have h1 := hlog_pair.1 hM
      simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_ofNat]
      rw [add_div, add_div]; linarith
    · right
      have h2 := hlog_pair.2 hM
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, S_INT_cast]
      rw [mul_div_cancel_right₀ _ hSpos.ne']; exact h2

theorem evalNumPolyUpper52_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    {p : FactorPoly52} {coeffs : List Int} {lc : Int} {q320 : List (Int × Int)} {l320 : List Int}
    (hlc_pos : 0 < lc)
    (hlogLc : Real.log (lc : ℝ) ≤ (p.logLcIvl.hi : ℝ) / S_REAL)
    (hq_align : checkNumQuadsAlign52 q320 p.quads.flatten = true)
    (hl_align : checkNumLinsAlign52 l320 p.lins = true)
    (hfac : ∀ w : ℂ, ‖w‖ ≤ 2 →
      ‖evalListC coeffs w - (lc : ℂ) * (q320.map (fun q => numQuad320 q w)).prod *
        (l320.map (fun a => numLin320 a w)).prod‖ ≤ (TOL_320 : ℝ) / F_REAL)
    {a0 a1 : Int}
    (heval : evalNumPolyUpper52 (buildZPowers52 k d) rHi p = some (a0, a1)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      evalListC coeffs w ≠ 0 →
      Real.log ‖evalListC coeffs w‖ ≤ (a0 : ℝ) / S_REAL + ((a1 : ℝ) / S_REAL) * s := by
  intro tm
  unfold evalNumPolyUpper52 at heval
  rcases Option.bind_eq_some_iff.mp heval with ⟨⟨m1, e1, d1, a1_q⟩, hq, heval⟩
  rcases Option.bind_eq_some_iff.mp heval with ⟨⟨m2, e2, d2, a1_l⟩, hl, heval⟩
  rcases Option.map_eq_some_iff.mp heval with ⟨baseLog, hhl, hfin⟩
  rcases evalNumQuads_sound hk hr0 hr p.quads q320 hq_align hq with ⟨_, hQ⟩
  rcases evalNumLins_sound hk hr0 hr p.lins l320 hl_align hl with ⟨_, hL⟩
  rcases evalNumCombine52_sound hhl with ⟨hmc_pos, hbase_ge⟩
  have hcore := evalNumPolyUpper52_aux hr hlc_pos hlogLc hfac
    (mulNormPairHi52_sound m1 e1 m2 e2) hmc_pos hbase_ge hQ hL
  rcases finalizeNumPoly52_cases p.logLcIvl.hi baseLog (d1 + d2) (a1_q + a1_l) rHi a0 a1 hfin with
    ⟨hge, ha0, ha1⟩ | ⟨hle1, hle2, ha1⟩
  · subst ha0; subst ha1
    exact fun s hs hne => (hcore s hs hne).1 hge
  · subst ha1
    intro s hs w hne
    simp only [Int.cast_zero, zero_div, zero_mul, add_zero]
    have hSpos := S_REAL_pos
    rcases (hcore s hs hne).2 with h1 | h2
    · exact le_trans h1 (div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hle1) hSpos.le)
    · exact le_trans h2 (div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hle2) hSpos.le)

theorem avgMaxLinHi52_aux (d0 d1 : Int) (d1rN : Nat) {r : ℝ}
    (hr_pos : 0 < r) (hbr_le_R : |(d1 : ℝ) / S_REAL| * r ≤ (d1rN : ℝ) / S_REAL) :
    (2 * r)⁻¹ * ∫ s in (-r)..r, max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s) ≤
      (avgMaxLinHi52Aux d0 d1rN : ℝ) / S_REAL := by
  unfold avgMaxLinHi52Aux
  set a : ℝ := (d0 : ℝ) / S_REAL
  set b : ℝ := (d1 : ℝ) / S_REAL
  set R : ℝ := (d1rN : ℝ) / S_REAL
  have hSpos := S_REAL_pos
  have hR_nn : 0 ≤ R := by dsimp only [R]; exact div_nonneg (Nat.cast_nonneg _) hSpos.le
  have hlin_int : ∀ (c1 c2 : ℝ), ∫ s in c1..c2, (a + b * s) = a * (c2 - c1) + b * (c2 ^ 2 - c1 ^ 2) / 2 := by
    intro c1 c2
    have h1 : IntervalIntegrable (fun _ : ℝ => a) volume c1 c2 := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ => b * s) volume c1 c2 :=
      (continuous_const.mul continuous_id).intervalIntegrable c1 c2
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  split_ifs with hle0 hge0
  ·
    have haR : a + R ≤ 0 := by
      have : (d0 : ℝ) + (d1rN : ℝ) ≤ 0 := by exact_mod_cast hle0
      dsimp only [a, R]; rw [← add_div]; exact div_nonpos_of_nonpos_of_nonneg this hSpos.le
    have hzero : ∫ s in (-r)..r, max 0 (a + b * s) = 0 := by
      have heq : ∀ s ∈ Set.uIcc (-r) r, max 0 (a + b * s) = 0 := by
        intro s hs
        rw [Set.uIcc_of_le (by linarith)] at hs
        have hbs : b * s ≤ |b| * r := by
          have := le_abs_self (b * s); rw [abs_mul] at this
          have hs_abs : |s| ≤ r := abs_le.mpr hs
          linarith [mul_le_mul_of_nonneg_left hs_abs (abs_nonneg b)]
        exact max_eq_left (by linarith)
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    rw [hzero, mul_zero]; simp
  ·
    have haR : 0 ≤ a - R := by
      have : (0 : ℝ) ≤ (d0 : ℝ) - (d1rN : ℝ) := by exact_mod_cast hge0
      dsimp only [a, R]; rw [← sub_div]; exact div_nonneg this hSpos.le
    have hpos : ∫ s in (-r)..r, max 0 (a + b * s) = ∫ s in (-r)..r, (a + b * s) := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le (by linarith)] at hs
      have hbs : -(|b| * r) ≤ b * s := by
        have := neg_abs_le (b * s); rw [abs_mul] at this
        have hs_abs : |s| ≤ r := abs_le.mpr hs
        linarith [mul_le_mul_of_nonneg_left hs_abs (abs_nonneg b)]
      exact max_eq_right (by linarith)
    rw [hpos, hlin_int (-r) r]
    have hcalc : (2 * r)⁻¹ * (a * (r - -r) + b * (r ^ 2 - (-r) ^ 2) / 2) = a := by
      field_simp [hr_pos.ne']; ring
    rw [hcalc]
  ·
    have hlt1 : 0 < d0 + Int.ofNat d1rN := not_le.mp hle0
    have hlt2 : d0 - Int.ofNat d1rN < 0 := not_le.mp hge0
    have hlt1' : 0 < d0 + (d1rN : Int) := by simpa only [Int.ofNat_eq_natCast] using hlt1
    have hlt2' : d0 - (d1rN : Int) < 0 := by simpa only [Int.ofNat_eq_natCast] using hlt2
    have hd1r_pos : 0 < d1rN := by omega
    have hR_pos : 0 < R := div_pos (Nat.cast_pos.mpr hd1r_pos) hSpos
    have ha_lt_R : a < R := by
      have : (d0 : ℝ) < (d1rN : ℝ) := by exact_mod_cast (show d0 < (d1rN : Int) by omega)
      exact div_lt_div_of_pos_right this hSpos
    have hmR_lt_a : -R < a := by
      have : -((d1rN : ℝ)) < (d0 : ℝ) := by exact_mod_cast (show -((d1rN : Int)) < d0 by omega)
      dsimp only [a, R]; rw [← neg_div]; exact div_lt_div_of_pos_right this hSpos
    have hquad_le : (2 * r)⁻¹ * ∫ s in (-r)..r, max 0 (a + b * s) ≤ (a + R) ^ 2 / (4 * R) := by
      have ha_le_q : a ≤ (a + R) ^ 2 / (4 * R) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (a - R)]
      have h0_le_q : 0 ≤ (a + R) ^ 2 / (4 * R) := by positivity
      by_cases hb0 : b = 0
      · have hint : ∫ s in (-r)..r, max 0 (a + b * s) = (2 * r) * max 0 a := by
          simp only [hb0, zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hint, inv_mul_cancel_left₀ (by positivity : 2 * r ≠ 0)]
        exact max_le h0_le_q ha_le_q
      · set B := |b| * r
        have hB_pos : 0 < B := mul_pos (abs_pos.mpr hb0) hr_pos
        rcases le_or_gt (a + B) 0 with hlow | hlow
        · have hzero : ∫ s in (-r)..r, max 0 (a + b * s) = 0 := by
            have heq : ∀ s ∈ Set.uIcc (-r) r, max 0 (a + b * s) = 0 := by
              intro s hs; rw [Set.uIcc_of_le (by linarith)] at hs
              have : b * s ≤ B := by
                have h1 := le_abs_self (b * s); rw [abs_mul] at h1
                linarith [mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg b)]
              exact max_eq_left (by linarith)
            rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
          rw [hzero, mul_zero]; exact h0_le_q
        · rcases le_or_gt 0 (a - B) with hhigh | hhigh
          · have hpos : ∫ s in (-r)..r, max 0 (a + b * s) = ∫ s in (-r)..r, (a + b * s) := by
              refine intervalIntegral.integral_congr (fun s hs => ?_)
              rw [Set.uIcc_of_le (by linarith)] at hs
              have : -B ≤ b * s := by
                have h1 := neg_abs_le (b * s); rw [abs_mul] at h1
                linarith [mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg b)]
              exact max_eq_right (by linarith)
            rw [hpos, hlin_int (-r) r]
            have hcalc : (2 * r)⁻¹ * (a * (r - -r) + b * (r ^ 2 - (-r) ^ 2) / 2) = a := by
              field_simp [hr_pos.ne']; ring
            rw [hcalc]; exact ha_le_q
          ·
            set s0 : ℝ := -a / b
            have hs0_abs : |s0| < r := by
              dsimp only [s0]; rw [abs_div, abs_neg, div_lt_iff₀ (abs_pos.mpr hb0)]
              rw [abs_lt]; constructor <;> linarith
            have hs0_mem : s0 ∈ Set.Icc (-r) r := ⟨(abs_lt.mp hs0_abs).1.le, (abs_lt.mp hs0_abs).2.le⟩
            have hcont : Continuous (fun s : ℝ => max 0 (a + b * s)) :=
              continuous_const.max (continuous_const.add (continuous_const.mul continuous_id))
            have hsplit := intervalIntegral.integral_add_adjacent_intervals
              (hcont.intervalIntegrable (μ := volume) (-r) s0) (hcont.intervalIntegrable (μ := volume) s0 r)
            have hexact : (2 * r)⁻¹ * ∫ s in (-r)..r, max 0 (a + b * s) = (a + B) ^ 2 / (4 * B) := by
              rw [← hsplit]
              rcases lt_or_gt_of_ne hb0 with hbn | hbp
              · have hB_eq : B = -b * r := by dsimp only [B]; rw [abs_of_neg hbn]
                have hleft : ∫ s in (-r)..s0, max 0 (a + b * s) = ∫ s in (-r)..s0, (a + b * s) := by
                  refine intervalIntegral.integral_congr (fun s hs => ?_)
                  rw [Set.uIcc_of_le hs0_mem.1] at hs
                  have : 0 ≤ a + b * s := by
                    have h1 : b * s0 ≤ b * s := mul_le_mul_of_nonpos_left hs.2 hbn.le
                    have h2 : a + b * s0 = 0 := by dsimp only [s0]; field_simp [hb0]; ring
                    linarith
                  exact max_eq_right this
                have hright : ∫ s in s0..r, max 0 (a + b * s) = 0 := by
                  have heq : ∀ s ∈ Set.uIcc s0 r, max 0 (a + b * s) = 0 := by
                    intro s hs; rw [Set.uIcc_of_le hs0_mem.2] at hs
                    have : a + b * s ≤ 0 := by
                      have h1 : b * s ≤ b * s0 := mul_le_mul_of_nonpos_left hs.1 hbn.le
                      have h2 : a + b * s0 = 0 := by dsimp only [s0]; field_simp [hb0]; ring
                      linarith
                    exact max_eq_left this
                  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
                rw [hleft, hright, add_zero, hlin_int (-r) s0, hB_eq]
                dsimp only [s0]; field_simp [hr_pos.ne', hb0]; ring
              · have hB_eq : B = b * r := by dsimp only [B]; rw [abs_of_pos hbp]
                have hleft : ∫ s in (-r)..s0, max 0 (a + b * s) = 0 := by
                  have heq : ∀ s ∈ Set.uIcc (-r) s0, max 0 (a + b * s) = 0 := by
                    intro s hs; rw [Set.uIcc_of_le hs0_mem.1] at hs
                    have : a + b * s ≤ 0 := by
                      have h1 : b * s ≤ b * s0 := mul_le_mul_of_nonneg_left hs.2 hbp.le
                      have h2 : a + b * s0 = 0 := by dsimp only [s0]; field_simp [hb0]; ring
                      linarith
                    exact max_eq_left this
                  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
                have hright : ∫ s in s0..r, max 0 (a + b * s) = ∫ s in s0..r, (a + b * s) := by
                  refine intervalIntegral.integral_congr (fun s hs => ?_)
                  rw [Set.uIcc_of_le hs0_mem.2] at hs
                  have : 0 ≤ a + b * s := by
                    have h1 : b * s0 ≤ b * s := mul_le_mul_of_nonneg_left hs.1 hbp.le
                    have h2 : a + b * s0 = 0 := by dsimp only [s0]; field_simp [hb0]; ring
                    linarith
                  exact max_eq_right this
                rw [hleft, hright, zero_add, hlin_int s0 r, hB_eq]
                dsimp only [s0]; field_simp [hr_pos.ne', hb0]; ring
            rw [hexact, div_le_div_iff₀ (by positivity) (by positivity)]
            have ha_sq : a ^ 2 < B * R := by
              have h1 : |a| < B := abs_lt.mpr ⟨by linarith, by linarith⟩
              have h2 : a ^ 2 < B ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
              nlinarith
            nlinarith [show (a + R) ^ 2 * (4 * B) - (a + B) ^ 2 * (4 * R) = 4 * (R - B) * (B * R - a ^ 2) by ring]
    set numN : Nat := (d0 + Int.ofNat d1rN).toNat
    have hnum_eq : (numN : ℝ) = (d0 : ℝ) + (d1rN : ℝ) := by
      have : ((numN : Int) : ℝ) = ((d0 + Int.ofNat d1rN : Int) : ℝ) := by
        congr 1; exact Int.toNat_of_nonneg hlt1.le
      push_cast at this; exact this
    have hc := ceilDivNat_le_real (numN * numN) (4 * d1rN) (by omega)
    have hrhs_eq : (a + R) ^ 2 / (4 * R) = (((numN * numN : Nat) : ℝ) / ((4 * d1rN : Nat) : ℝ)) / S_REAL := by
      dsimp only [a, R]
      push_cast; rw [hnum_eq]; field_simp [hSpos.ne', (Nat.cast_pos.mpr hd1r_pos).ne']
    rw [hrhs_eq] at hquad_le
    have hfin := le_trans hquad_le (div_le_div_of_nonneg_right hc hSpos.le)
    simpa [numN] using hfin

theorem avgMaxLinHi52_sound (d0 d1 : Int) (rHi : Nat) {r : ℝ}
    (hr_pos : 0 < r) (hr : r ≤ (rHi : ℝ) / S_REAL) :
    (2 * r)⁻¹ * ∫ s in (-r)..r, max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s) ≤
      (avgMaxLinHi52 d0 d1 rHi : ℝ) / S_REAL := by
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by unfold S_NAT; norm_num
  have hbr_le_R : |(d1 : ℝ) / S_REAL| * r ≤ (ceilDivNat (d1.natAbs * rHi) S_NAT : ℝ) / S_REAL := by
    rw [abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hm := mul_le_mul_of_nonneg_left hr (div_nonneg (Nat.cast_nonneg d1.natAbs) hSpos.le)
    have hc := ceilDivNat_le_real (d1.natAbs * rHi) S_NAT hSnat_pos
    have heq : ((d1.natAbs * rHi : Nat) : ℝ) / (S_NAT : ℝ) = (d1.natAbs : ℝ) * (rHi : ℝ) / S_REAL := by
      unfold S_REAL; push_cast; ring
    rw [heq] at hc
    calc
      (d1.natAbs : ℝ) / S_REAL * r ≤ (d1.natAbs : ℝ) / S_REAL * ((rHi : ℝ) / S_REAL) := hm
      _ = ((d1.natAbs : ℝ) * (rHi : ℝ) / S_REAL) / S_REAL := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hc hSpos.le
  exact avgMaxLinHi52_aux d0 d1 (ceilDivNat (d1.natAbs * rHi) S_NAT) hr_pos hbr_le_R


def DenPolyMatch (p : FactorPoly52) (spec : ℕ × List Int × List (Int × Int)) : Prop :=
  p.weight = spec.1 ∧
  p.logLcIvl.lo = 0 ∧
  checkDenAlign52 spec.2.2 p.quads.flatten = true ∧
  (∀ w : ℂ, ‖w‖ ≤ 2 →
    ‖evalListC spec.2.1 w - (spec.2.2.map (fun a => denQuadExact a w)).prod‖ ≤ (TOL_320 : ℝ) / F_REAL)

def DensMatch (ds : List FactorPoly52) (specs : List (ℕ × List Int × List (Int × Int))) : Prop :=
  List.Forall₂ DenPolyMatch ds specs

def NumPolyMatch (p : FactorPoly52) (spec : ℕ × List Int) : Prop :=
  p.weight = spec.1 ∧
  ∃ (lc : Int) (q320 : List (Int × Int)) (l320 : List Int),
    0 < lc ∧
    Real.log (lc : ℝ) ≤ (p.logLcIvl.hi : ℝ) / S_REAL ∧
    checkNumQuadsAlign52 q320 p.quads.flatten = true ∧
    checkNumLinsAlign52 l320 p.lins = true ∧
    (∀ w : ℂ, ‖w‖ ≤ 2 →
      ‖evalListC spec.2 w - (lc : ℂ) * (q320.map (fun q => numQuad320 q w)).prod *
        (l320.map (fun a => numLin320 a w)).prod‖ ≤ (TOL_320 : ℝ) / F_REAL)

def NumsMatch (ns : List (List FactorPoly52)) (specs : List (ℕ × List Int)) : Prop :=
  List.Forall₂ NumPolyMatch ns.flatten specs

private theorem forall₂_append_split {α β : Type*} {R : α → β → Prop} :
    ∀ {xs ys : List α} {zs : List β}, List.Forall₂ R (xs ++ ys) zs →
      List.Forall₂ R xs (zs.take xs.length) ∧ List.Forall₂ R ys (zs.drop xs.length)
  | [], _, _, h => ⟨List.Forall₂.nil, h⟩
  | _ :: _, _, [], h => by cases h
  | _ :: _, _, _ :: _, List.Forall₂.cons hx hrest =>
      let ⟨ht, hd⟩ := forall₂_append_split hrest
      ⟨List.Forall₂.cons hx ht, hd⟩

private theorem sumDensList_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    {ds : List FactorPoly52} {specs : List (ℕ × List Int × List (Int × Int))} (hm : DensMatch ds specs)
    {b0Sum b1Sum : Int}
    (hsum : sumDensList (buildZPowers52 k d) rHi ds = some (b0Sum, b1Sum)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ x ∈ specs,
        (∀ a ∈ x.2.2, denQuadExact a w ≠ 0) ∧
        -(60 : ℝ) ≤ (x.2.2.map (fun a => Real.log ‖denQuadExact a w‖)).sum) ∧
      (b0Sum : ℝ) / S_REAL + ((b1Sum : ℝ) / S_REAL) * s ≤
        (specs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2.1 w‖)).sum := by
  intro tm
  induction hm generalizing b0Sum b1Sum with
  | nil =>
    simp only [sumDensList, Option.some.injEq, Prod.mk.injEq] at hsum
    rcases hsum with ⟨rfl, rfl⟩
    intro s _; simp
  | @cons p x ds_rest sp_rest hp hrest ih =>
    rcases hp with ⟨hw_eq, hlog0, halign, hfac⟩
    simp only [sumDensList] at hsum
    cases he : evalDenPolyLower52 (buildZPowers52 k d) rHi p with
    | none => simp [he] at hsum
    | some bd =>
      rcases bd with ⟨b0, b1⟩
      simp only [he] at hsum
      cases hsr_eq : sumDensList (buildZPowers52 k d) rHi ds_rest with
      | none => simp [hsr_eq] at hsum
      | some br =>
        rcases br with ⟨b0r, b1r⟩
        simp only [hsr_eq, Option.some.injEq, Prod.mk.injEq] at hsum
        rcases hsum with ⟨rfl, rfl⟩
        have hs := evalDenPolyLower52_sound hk hr0 hr hlog0 halign hfac he
        have hrec := ih hsr_eq
        intro s hsr
        rcases hs s hsr with ⟨hne, hm60, _, hlin⟩
        rcases hrec s hsr with ⟨hR1, hR2⟩
        refine ⟨fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ ⟨hne, hm60⟩) (hR1 y), ?_⟩
        simp only [List.map_cons, List.sum_cons]
        have hmul := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg p.weight)
        rw [hw_eq] at hmul
        simp only [Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, hw_eq]
        linarith [show ((x.1 : ℝ) * (b0 : ℝ) + (b0r : ℝ)) / S_REAL + (((x.1 : ℝ) * (b1 : ℝ) + (b1r : ℝ)) / S_REAL) * s =
            (x.1 : ℝ) * ((b0 : ℝ) / S_REAL + ((b1 : ℝ) / S_REAL) * s) +
            ((b0r : ℝ) / S_REAL + ((b1r : ℝ) / S_REAL) * s) by ring]

private theorem sumNumsChunk_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    {ns : List FactorPoly52} {specs : List (ℕ × List Int)} (hm : List.Forall₂ NumPolyMatch ns specs)
    {a0Sum a1Sum : Int}
    (hsum : sumNumsChunk (buildZPowers52 k d) rHi ns = some (a0Sum, a1Sum)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ x ∈ specs, evalListC x.2 w ≠ 0) →
      (specs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 w‖)).sum ≤
        (a0Sum : ℝ) / S_REAL + ((a1Sum : ℝ) / S_REAL) * s := by
  intro tm
  induction hm generalizing a0Sum a1Sum with
  | nil =>
    simp only [sumNumsChunk, Option.some.injEq, Prod.mk.injEq] at hsum
    rcases hsum with ⟨rfl, rfl⟩
    intro s _ _ _; simp
  | @cons p x ns_rest sp_rest hp hrest ih =>
    rcases hp with ⟨hw_eq, lc, q320, l320, hlc, hlog, hqa, hla, hfac⟩
    simp only [sumNumsChunk] at hsum
    rcases Option.bind_eq_some_iff.mp hsum with ⟨⟨a0, a1⟩, he, hsum⟩
    rcases Option.map_eq_some_iff.mp hsum with ⟨⟨a0r, a1r⟩, hrec_eq, hres⟩
    simp only [Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl⟩
    have hs := evalNumPolyUpper52_sound hk hr0 hr hlc hlog hqa hla hfac he
    have hrec := ih hrec_eq
    intro s hsr w hne
    have hlin := hs s hsr (hne x (List.mem_cons_self ..))
    have hR := hrec s hsr (fun y hy => hne y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons]
    have hmul := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg p.weight)
    rw [hw_eq] at hmul
    simp only [Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, hw_eq]
    linarith [show ((x.1 : ℝ) * (a0 : ℝ) + (a0r : ℝ)) / S_REAL + (((x.1 : ℝ) * (a1 : ℝ) + (a1r : ℝ)) / S_REAL) * s =
        (x.1 : ℝ) * ((a0 : ℝ) / S_REAL + ((a1 : ℝ) / S_REAL) * s) +
        ((a0r : ℝ) / S_REAL + ((a1r : ℝ) / S_REAL) * s) by ring]

private theorem sumNumsList_sound {k d : Nat} (hk : k < 2 ^ d) {rHi : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL)
    {ns : List (List FactorPoly52)} {specs : List (ℕ × List Int)} (hm : NumsMatch ns specs)
    {a0Sum a1Sum : Int}
    (hsum : sumNumsList (buildZPowers52 k d) rHi ns = some (a0Sum, a1Sum)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ x ∈ specs, evalListC x.2 w ≠ 0) →
      (specs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 w‖)).sum ≤
        (a0Sum : ℝ) / S_REAL + ((a1Sum : ℝ) / S_REAL) * s := by
  intro tm
  induction ns generalizing specs a0Sum a1Sum with
  | nil =>
    cases specs with
    | cons _ _ => cases hm
    | nil =>
      simp only [sumNumsList, Option.some.injEq, Prod.mk.injEq] at hsum
      rcases hsum with ⟨rfl, rfl⟩
      intro s _ _ _; simp
  | cons c cs ih =>
    unfold NumsMatch at hm
    rw [List.flatten_cons] at hm
    rcases forall₂_append_split hm with ⟨hmL, hmR⟩
    simp only [sumNumsList] at hsum
    rcases Option.bind_eq_some_iff.mp hsum with ⟨⟨a0l, a1l⟩, hc, hsum⟩
    rcases Option.map_eq_some_iff.mp hsum with ⟨⟨a0r, a1r⟩, hcs, hres⟩
    simp only [Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl⟩
    have hL := sumNumsChunk_sound hk hr0 hr hmL hc
    have hR := ih hmR hcs
    intro s hsr w hne
    have hL' := hL s hsr (fun x hx => hne x (List.mem_of_mem_take hx))
    have hR' := hR s hsr (fun x hx => hne x (List.mem_of_mem_drop hx))
    have hsum_split : (specs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 w‖)).sum =
        ((specs.take c.length).map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 w‖)).sum +
        ((specs.drop c.length).map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 w‖)).sum := by
      conv_lhs => rw [← List.take_append_drop c.length specs]
      rw [List.map_append, List.sum_append]
    rw [hsum_split]
    push_cast; rw [add_div, add_div]; linarith

theorem ae_evalListC_ne_zero {cs : List Int} (hne : listToPolyZ cs ≠ 0) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * π))),
      evalListC cs (circleMap 0 1 t - (circleMap 0 1 t) ^ 2) ≠ 0 := by
  set fT : Polynomial ℤ := (listToPolyZ cs).comp Tpoly
  have hfT_ne : fT ≠ 0 := by
    intro h0
    have hlc := Polynomial.leadingCoeff_comp (p := listToPolyZ cs) (q := Tpoly) (by rw [natDegree_Tpoly]; norm_num)
    change fT.leadingCoeff = (listToPolyZ cs).leadingCoeff * Tpoly.leadingCoeff ^ (listToPolyZ cs).natDegree at hlc
    rw [h0, Polynomial.leadingCoeff_zero, leadingCoeff_Tpoly] at hlc
    have := (mul_eq_zero.mp hlc.symm).resolve_right (pow_ne_zero _ (by norm_num))
    exact Polynomial.leadingCoeff_ne_zero.mpr hne this
  have hfc := map_complex_ne_zero hfT_ne
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hmiss : ∀ s : Multiset ℂ, ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * π))),
      ∀ a ∈ s, circleMap 0 1 θ ≠ a := by
    intro s; induction s using Multiset.induction_on with
    | empty => exact Eventually.of_forall (fun _ _ h => (Multiset.notMem_zero _ h).elim)
    | cons a r ih =>
      have ha := ae_circleMap_ne a; rw [Set.uIoc_of_le h2pi] at ha
      filter_upwards [ha, ih] with θ ha' hr b hb
      rcases Multiset.mem_cons.mp hb with rfl | hbr
      · exact ha'
      · exact hr b hbr
  filter_upwards [hmiss (fT.map (Int.castRingHom ℂ)).roots] with θ hθ h0
  have hev : (fT.map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ) =
      evalListC cs (circleMap 0 1 θ - (circleMap 0 1 θ) ^ 2) := by
    dsimp only [fT, evalListC, Tpoly]
    rw [Polynomial.map_comp, Polynomial.eval_comp]
    simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
  rw [← hev] at h0
  exact hθ _ ((Polynomial.mem_roots hfc).mpr h0) rfl

theorem intervalIntegrable_max_zero_docheG {Q : ℕ} {densPoly numsPoly : List (ℕ × Polynomial ℤ)}
    (hdens_ne : ∀ p ∈ densPoly, p.2 ≠ 0) (hnums_ne : ∀ p ∈ numsPoly, p.2 ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    IntervalIntegrable (fun t => max 0 (docheG Q densPoly numsPoly t)) volume a b := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hint_poly : ∀ f : Polynomial ℤ, f ≠ 0 →
      Integrable (fun t : ℝ => Real.log ‖(f.map (Int.castRingHom ℂ)).eval (circleMap 0 1 t - (circleMap 0 1 t) ^ 2)‖) μ := by
    intro f hf
    set fT := f.comp Tpoly
    have hfT_ne : fT ≠ 0 := by
      intro h0
      have hlc := Polynomial.leadingCoeff_comp (p := f) (q := Tpoly) (by rw [natDegree_Tpoly]; norm_num)
      change fT.leadingCoeff = f.leadingCoeff * Tpoly.leadingCoeff ^ f.natDegree at hlc
      rw [h0, Polynomial.leadingCoeff_zero, leadingCoeff_Tpoly] at hlc
      exact Polynomial.leadingCoeff_ne_zero.mpr hf ((mul_eq_zero.mp hlc.symm).resolve_right (pow_ne_zero _ (by norm_num)))
    set fc := fT.map (Int.castRingHom ℂ)
    have hfc := map_complex_ne_zero hfT_ne
    have hsplit : fc = Polynomial.C fc.leadingCoeff * (fc.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.splits fc).natDegree_eq_card_roots.symm).symm
    have hint_sum : ∀ s : Multiset ℂ, Integrable (fun θ => (s.map (fun r => Real.log ‖circleMap 0 1 θ - r‖)).sum) μ := by
      intro s; induction s using Multiset.induction_on with
      | empty => simp only [Multiset.map_zero, Multiset.sum_zero]; exact integrable_const (0 : ℝ)
      | cons r rt ih =>
        have hir : Integrable (fun θ => Real.log ‖circleMap 0 1 θ - r‖) μ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi).mp
            (by simpa [CircleIntegrable] using circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (r := 1) (a := r))
        convert hir.add ih using 1; ext θ; simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply]
    have hae_f : (fun θ => Real.log ‖fc.eval (circleMap 0 1 θ)‖) =ᵐ[μ]
        (fun θ => Real.log ‖fc.leadingCoeff‖ + (fc.roots.map (fun r => Real.log ‖circleMap 0 1 θ - r‖)).sum) := by
      have hmiss : ∀ s : Multiset ℂ, ∀ᵐ θ ∂μ, ∀ r ∈ s, circleMap 0 1 θ ≠ r := by
        intro s; induction s using Multiset.induction_on with
        | empty => exact Eventually.of_forall (fun _ _ h => (Multiset.notMem_zero _ h).elim)
        | cons r rt ih =>
          have hr := ae_circleMap_ne r; rw [Set.uIoc_of_le h2pi] at hr
          filter_upwards [hr, ih] with θ hr' hrt x hx
          rcases Multiset.mem_cons.mp hx with rfl | hxt
          · exact hr'
          · exact hrt x hxt
      filter_upwards [hmiss fc.roots] with θ hθ
      set z := circleMap (0 : ℂ) 1 θ
      have hev : fc.eval z = fc.leadingCoeff * (fc.roots.map (fun r => z - r)).prod := by
        conv_lhs => rw [hsplit]
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
        congr 1; congr 1; refine Multiset.map_congr rfl (fun r _ => by simp)
      have hprod_ne : (fc.roots.map (fun r => ‖z - r‖)).prod ≠ 0 := by
        intro h0; rw [Multiset.prod_eq_zero_iff] at h0
        rcases Multiset.mem_map.mp h0 with ⟨r, hr, hnr⟩
        exact hθ r hr (sub_eq_zero.mp (norm_eq_zero.mp hnr))
      have hnorm : ‖fc.eval z‖ = ‖fc.leadingCoeff‖ * (fc.roots.map (fun r => ‖z - r‖)).prod := by
        rw [hev, norm_mul]; congr 1
        have hmp : ∀ s : Multiset ℂ, ‖(s.map (fun r => z - r)).prod‖ = (s.map (fun r => ‖z - r‖)).prod := by
          intro s; induction s using Multiset.induction_on with
          | empty => simp
          | cons r rt ih => simp [ih]
        exact hmp fc.roots
      have heach_ne : ∀ x ∈ fc.roots.map (fun r => ‖z - r‖), x ≠ 0 :=
        fun x hx h0 => hprod_ne (Multiset.prod_eq_zero (h0 ▸ hx))
      rw [hnorm, Real.log_mul (norm_ne_zero_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hfc)) hprod_ne,
        Real.log_multiset_prod heach_ne, Multiset.map_map]; rfl
    have heq_fn : (fun t => Real.log ‖(f.map (Int.castRingHom ℂ)).eval (circleMap 0 1 t - (circleMap 0 1 t) ^ 2)‖) =
        (fun t => Real.log ‖fc.eval (circleMap 0 1 t)‖) := by
      ext t; dsimp only [fc, fT, Tpoly]
      rw [Polynomial.map_comp, Polynomial.eval_comp]
      simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    rw [heq_fn]
    exact ((integrable_const _).add (hint_sum fc.roots)).congr hae_f.symm
  have hint_list : ∀ l : List (ℕ × Polynomial ℤ), (∀ p ∈ l, p.2 ≠ 0) →
      Integrable (fun t => (l.map (fun p => (p.1 : ℝ) * Real.log ‖(p.2.map (Int.castRingHom ℂ)).eval (circleMap 0 1 t - (circleMap 0 1 t) ^ 2)‖)).sum) μ := by
    intro l hl; induction l with
    | nil => simp only [List.map_nil, List.sum_nil]; exact integrable_const (0 : ℝ)
    | cons p rest ih =>
      have hp := (hint_poly p.2 (hl p (List.mem_cons_self ..))).const_mul (p.1 : ℝ)
      have hr := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      convert hp.add hr using 1; ext t; simp only [List.map_cons, List.sum_cons, Pi.add_apply]
  have hg_int : Integrable (fun t => max 0 (docheG Q densPoly numsPoly t)) μ := by
    have hnum := hint_list numsPoly hnums_ne
    have hden := (hint_list densPoly hdens_ne).const_mul (Q : ℝ)
    have hdiff := (hnum.sub hden).div_const ((Q : ℝ) * (totalDenDeg densPoly : ℝ))
    exact (integrable_const (0 : ℝ)).sup hdiff
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact IntegrableOn.mono_set hg_int (Set.Ioc_subset_Ioc ha (by linarith [Real.pi_pos]))

theorem checkLeaf52_sound {Q D k d : Nat} (hk : k < 2 ^ d)
    {dens : List FactorPoly52} {nums : List (List FactorPoly52)}
    {denSpecs : List (ℕ × List Int × List (Int × Int))} {numSpecs : List (ℕ × List Int)}
    (hdm : DensMatch dens denSpecs) (hnm : NumsMatch nums numSpecs)
    (hD_eq : D = totalDenDeg (denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs, listToPolyZ x.2 ≠ 0)
    {ub : Int} (hchk : checkLeaf52 Q D dens nums k d = some ub) :
    let a : ℝ := (k : ℝ) * π / (2 : ℝ) ^ d
    let b : ℝ := ((k + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ d
    let densPoly := denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))
    let numsPoly := numSpecs.map (fun x => (x.1, listToPolyZ x.2))
    (∀ x ∈ denSpecs, ∀ t ∈ Set.Icc a b,
      (∀ p ∈ x.2.2, denQuadExact p (circleMap 0 1 t - (circleMap 0 1 t) ^ 2) ≠ 0) ∧
      -(60 : ℝ) ≤ (x.2.2.map (fun p => Real.log ‖denQuadExact p (circleMap 0 1 t - (circleMap 0 1 t) ^ 2)‖)).sum) ∧
    (b - a)⁻¹ * ∫ t in a..b, max 0 (docheG Q densPoly numsPoly t) ≤ (ub : ℝ) / S_REAL := by
  intro a b densPoly numsPoly
  unfold checkLeaf52 at hchk
  dsimp only at hchk
  by_cases hQD0 : (Q == 0 || D == 0) = true
  · simp [hQD0] at hchk
  simp only [hQD0, Bool.false_eq_true, ↓reduceIte] at hchk
  have hQ_pos : 0 < Q := by simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hQD0; omega
  have hD_pos : 0 < D := by simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hQD0; omega
  let zp := buildZPowers52 k d
  let rHi : Nat := ceilDivNat piHi52.toNat (2 ^ (d + 1))
  cases hsd : sumDensList zp rHi dens with
  | none => dsimp only [zp, rHi] at hsd; simp only [hsd] at hchk; cases hchk
  | some bd =>
    cases hsn : sumNumsList zp rHi nums with
    | none => dsimp only [zp, rHi] at hsd hsn; simp only [hsd, hsn] at hchk; cases hchk
    | some ad =>
      rcases bd with ⟨b0Sum, b1Sum⟩; rcases ad with ⟨a0Sum, a1Sum⟩
      dsimp only [zp, rHi] at hsd hsn
      simp only [hsd, hsn, Option.some.injEq] at hchk
      subst hchk
      set tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
      set r : ℝ := π / (2 : ℝ) ^ (d + 1)
      have hr_pos : 0 < r := by dsimp only [r]; positivity
      have ha_eq : a = tm - r := by dsimp only [a, tm, r]; rw [pow_succ']; ring
      have hb_eq : b = tm + r := by dsimp only [b, tm, r]; push_cast; rw [pow_succ']; ring
      have hba : b - a = 2 * r := by linarith
      have hr_le : r ≤ (rHi : ℝ) / S_REAL := by
        have hpi := pi_mem_52
        have hpi_nn : 0 ≤ piHi52 := by unfold piHi52; norm_num
        have hpi_toNat : (piHi52.toNat : ℝ) = (piHi52 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hpi_nn
        have h2d : ((2 ^ (d + 1) : Nat) : ℝ) = (2 : ℝ) ^ (d + 1) := by push_cast; rfl
        have hc := ceilDivNat_le_real piHi52.toNat (2 ^ (d + 1)) (by positivity)
        rw [hpi_toNat, h2d] at hc
        dsimp only [r, rHi]
        calc
          π / (2 : ℝ) ^ (d + 1) ≤ ((piHi52 : ℝ) / S_REAL) / (2 : ℝ) ^ (d + 1) := div_le_div_of_nonneg_right hpi.2.le (by positivity)
          _ = ((piHi52 : ℝ) / (2 : ℝ) ^ (d + 1)) / S_REAL := by ring
          _ ≤ (ceilDivNat piHi52.toNat (2 ^ (d + 1)) : ℝ) / S_REAL := div_le_div_of_nonneg_right hc S_REAL_pos.le
      have hD_s := sumDensList_sound hk hr_pos.le hr_le hdm hsd
      have hN_s := sumNumsList_sound hk hr_pos.le hr_le hnm hsn
      have hpt_den : ∀ x ∈ denSpecs, ∀ t ∈ Set.Icc a b,
          (∀ p ∈ x.2.2, denQuadExact p (circleMap 0 1 t - (circleMap 0 1 t) ^ 2) ≠ 0) ∧
          -(60 : ℝ) ≤ (x.2.2.map (fun p => Real.log ‖denQuadExact p (circleMap 0 1 t - (circleMap 0 1 t) ^ 2)‖)).sum := by
        intro x hx t ht
        have hs_abs : |t - tm| ≤ r := abs_le.mpr ⟨by linarith [ht.1, ha_eq], by linarith [ht.2, hb_eq]⟩
        have hteq : tm + (t - tm) = t := by ring
        have h := (hD_s (t - tm) hs_abs).1 x hx
        rwa [hteq] at h
      refine ⟨hpt_den, ?_⟩
      set qd := Q * D
      have hqd_pos : 0 < qd := Nat.mul_pos hQ_pos hD_pos
      have hqdR : ((Q : ℝ) * (totalDenDeg densPoly : ℝ)) = (qd : ℝ) := by
        dsimp only [qd, densPoly]; rw [← hD_eq]; push_cast; rfl
      let num0 : Int := a0Sum - Int.ofNat Q * b0Sum
      let num1 : Int := a1Sum - Int.ofNat Q * b1Sum
      let d0 : Int := divCeilInt num0 qd + Int.ofNat (ceilDivNat rHi S_NAT + 1)
      let d1 : Int := divFloorInt num1 qd
      have hSpos := S_REAL_pos
      have hSnat_pos : 0 < S_NAT := by unfold S_NAT; norm_num
      have hpt_g : ∀ s : ℝ, |s| ≤ r →
          (∀ x ∈ numSpecs, evalListC x.2 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2) ≠ 0) →
          docheG Q densPoly numsPoly (tm + s) ≤ (d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s := by
        intro s hs hne
        have hDs := (hD_s s hs).2
        have hNs := hN_s s hs hne
        have hsum_num : (numsPoly.map (fun p => (p.1 : ℝ) * Real.log ‖(p.2.map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum =
            (numSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum := by
          dsimp only [numsPoly, evalListC]; rw [List.map_map]; rfl
        have hsum_den : (densPoly.map (fun p => (p.1 : ℝ) * Real.log ‖(p.2.map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum =
            (denSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2.1 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum := by
          dsimp only [densPoly, evalListC]; rw [List.map_map]; rfl
        unfold docheG; dsimp only; rw [hsum_num, hsum_den, hqdR]
        have hnum_le : (numSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum -
            (Q : ℝ) * (denSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2.1 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum ≤
            (num0 : ℝ) / S_REAL + ((num1 : ℝ) / S_REAL) * s := by
          have hQm := mul_le_mul_of_nonneg_left hDs (Nat.cast_nonneg Q)
          dsimp only [num0, num1]
          simp only [Int.cast_sub, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
          linarith [show ((a0Sum : ℝ) - (Q : ℝ) * (b0Sum : ℝ)) / S_REAL + (((a1Sum : ℝ) - (Q : ℝ) * (b1Sum : ℝ)) / S_REAL) * s =
              ((a0Sum : ℝ) / S_REAL + ((a1Sum : ℝ) / S_REAL) * s) - (Q : ℝ) * ((b0Sum : ℝ) / S_REAL + ((b1Sum : ℝ) / S_REAL) * s) by ring]
        have hqdR_pos : (0 : ℝ) < (qd : ℝ) := Nat.cast_pos.mpr hqd_pos
        have hdiv_le : ((num0 : ℝ) / S_REAL + ((num1 : ℝ) / S_REAL) * s) / (qd : ℝ) ≤
            (d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s := by
          have hc0 := real_le_divCeilInt num0 hqd_pos
          have hf1 := divFloorInt_spec num1 hqd_pos
          have h1 : (d1 : ℝ) ≤ (num1 : ℝ) / (qd : ℝ) := by
            rw [le_div_iff₀ hqdR_pos]; exact_mod_cast hf1.1
          have h2 : (num1 : ℝ) / (qd : ℝ) < (d1 : ℝ) + 1 := by
            rw [div_lt_iff₀ hqdR_pos]; exact_mod_cast hf1.2
          have hs_diff : |((num1 : ℝ) / (qd : ℝ) - (d1 : ℝ)) * s| ≤ ((ceilDivNat rHi S_NAT + 1 : Nat) : ℝ) := by
            rw [abs_mul, abs_of_nonneg (by linarith)]
            have hlt1 : (num1 : ℝ) / (qd : ℝ) - (d1 : ℝ) ≤ 1 := by linarith
            have hm := mul_le_mul hlt1 (le_trans hs hr_le) (abs_nonneg s) zero_le_one
            have hc := ceilDivNat_le_real rHi S_NAT hSnat_pos
            push_cast; linarith [show (rHi : ℝ) / S_REAL ≤ (ceilDivNat rHi S_NAT : ℝ) by simpa [S_REAL] using hc]
          have hsplit_eq : ((num0 : ℝ) / S_REAL + ((num1 : ℝ) / S_REAL) * s) / (qd : ℝ) =
              ((num0 : ℝ) / (qd : ℝ)) / S_REAL + (((num1 : ℝ) / (qd : ℝ)) / S_REAL) * s := by ring
          rw [hsplit_eq]
          have hdiff_s : (((num1 : ℝ) / (qd : ℝ)) / S_REAL) * s - ((d1 : ℝ) / S_REAL) * s ≤
              ((ceilDivNat rHi S_NAT + 1 : Nat) : ℝ) / S_REAL := by
            have hid : (((num1 : ℝ) / (qd : ℝ)) / S_REAL) * s - ((d1 : ℝ) / S_REAL) * s =
                (((num1 : ℝ) / (qd : ℝ) - (d1 : ℝ)) * s) / S_REAL := by ring
            rw [hid]; exact div_le_div_of_nonneg_right (abs_le.mp hs_diff).2 hSpos.le
          have hc0' : ((num0 : ℝ) / (qd : ℝ)) / S_REAL ≤ (divCeilInt num0 qd : ℝ) / S_REAL :=
            div_le_div_of_nonneg_right hc0 hSpos.le
          dsimp only [d0]; simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast]; rw [add_div]; linarith
        exact le_trans (div_le_div_of_nonneg_right hnum_le hqdR_pos.le) hdiv_le
      have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
      have hb_le_pi : b ≤ π := by
        dsimp only [b]; rw [div_le_iff₀ (by positivity)]
        have hk1 : ((k + 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (show k + 1 ≤ 2 ^ d by omega)
        nlinarith [Real.pi_pos]
      have hint_g := intervalIntegrable_max_zero_docheG (Q := Q) (densPoly := densPoly) (numsPoly := numsPoly)
        (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hden_ne x hx)
        (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hnum_ne x hx)
        ha_nn (by linarith) hb_le_pi
      have hint_lin : IntervalIntegrable (fun t => max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * (t - tm))) volume a b :=
        (continuous_const.max (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable a b
      have hae_miss : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
          ∀ x ∈ numSpecs, evalListC x.2 (circleMap 0 1 t - (circleMap 0 1 t) ^ 2) ≠ 0 := by
        have hsub : Set.Ioc a b ⊆ Set.Ioc (0 : ℝ) (2 * π) := Set.Ioc_subset_Ioc ha_nn (by linarith [Real.pi_pos])
        have hmono : volume.restrict (Set.Ioc a b) ≤ volume.restrict (Set.Ioc (0 : ℝ) (2 * π)) :=
          Measure.restrict_mono hsub le_rfl
        have hall : ∀ l : List (ℕ × List Int), (∀ x ∈ l, listToPolyZ x.2 ≠ 0) →
            ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * π))),
              ∀ x ∈ l, evalListC x.2 (circleMap 0 1 t - (circleMap 0 1 t) ^ 2) ≠ 0 := by
          intro l hl; induction l with
          | nil => exact Eventually.of_forall (fun _ _ h => ((List.mem_nil_iff _).mp h).elim)
          | cons x rest ih =>
            filter_upwards [ae_evalListC_ne_zero (hl x (List.mem_cons_self ..)),
              ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))] with t hx hr y hy
            rcases List.mem_cons.mp hy with rfl | hyr
            · exact hx
            · exact hr y hyr
        exact (Measure.absolutelyContinuous_of_le hmono).ae_le (hall numSpecs hnum_ne)
      have hae_le : (fun t => max 0 (docheG Q densPoly numsPoly t)) ≤ᵐ[volume.restrict (Set.Ioc a b)]
          (fun t => max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * (t - tm))) := by
        filter_upwards [hae_miss, ae_restrict_mem measurableSet_Ioc] with t hmiss ht
        have hs_abs : |t - tm| ≤ r := abs_le.mpr ⟨by linarith [ht.1, ha_eq], by linarith [ht.2, hb_eq]⟩
        have hteq : tm + (t - tm) = t := by ring
        have h1 := hpt_g (t - tm) hs_abs (by rwa [hteq])
        rw [hteq] at h1
        exact max_le_max_left 0 h1
      have hmono_int : (∫ t in a..b, max 0 (docheG Q densPoly numsPoly t)) ≤
          ∫ t in a..b, max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * (t - tm)) := by
        rw [intervalIntegral.integral_of_le (by linarith : a ≤ b),
          intervalIntegral.integral_of_le (by linarith : a ≤ b)]
        exact MeasureTheory.integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_g)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_lin) hae_le
      have hshift_int : ∫ t in a..b, max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * (t - tm)) =
          ∫ s in (-r)..r, max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s) := by
        have h1 := intervalIntegral.integral_comp_sub_right (f := fun s => max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s))
          (a := a) (b := b) tm
        have ha' : a - tm = -r := by linarith [ha_eq]
        have hb' : b - tm = r := by linarith [hb_eq]
        rwa [ha', hb'] at h1
      rw [hshift_int] at hmono_int
      rw [hba]
      exact le_trans (mul_le_mul_of_nonneg_left hmono_int (by positivity))
        (avgMaxLinHi52_sound d0 d1 rHi hr_pos hr_le)

def DyadicBoundOk (Q : Nat)
    (denSpecs : List (ℕ × List Int × List (Int × Int))) (numSpecs : List (ℕ × List Int))
    (k d : Nat) (ub : Int) : Prop :=
  let a : ℝ := (k : ℝ) * π / (2 : ℝ) ^ d
  let b : ℝ := ((k + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ d
  let densPoly := denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))
  let numsPoly := numSpecs.map (fun x => (x.1, listToPolyZ x.2))
  k < 2 ^ d ∧
  (∀ x ∈ denSpecs, ∀ τ ∈ Set.Icc a b,
    (∀ p ∈ x.2.2, denQuadExact p (circleMap 0 1 τ - (circleMap 0 1 τ) ^ 2) ≠ 0) ∧
    -(60 : ℝ) ≤ (x.2.2.map (fun p => Real.log ‖denQuadExact p (circleMap 0 1 τ - (circleMap 0 1 τ) ^ 2)‖)).sum) ∧
  (b - a)⁻¹ * ∫ τ in a..b, max 0 (docheG Q densPoly numsPoly τ) ≤ (ub : ℝ) / S_REAL

private theorem checkPanelListAux_sound {Q D dMax : Nat}
    {dens : List FactorPoly52} {nums : List (List FactorPoly52)}
    {denSpecs : List (ℕ × List Int × List (Int × Int))} {numSpecs : List (ℕ × List Int)}
    (hdm : DensMatch dens denSpecs) (hnm : NumsMatch nums numSpecs)
    (hD_eq : D = totalDenDeg (denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs, listToPolyZ x.2 ≠ 0)
    (ps : List (Nat × Nat)) (pos : Nat) (acc : Int) {finPos : Nat} {finAcc : Int}
    (hfin_le : finPos ≤ 2 ^ dMax)
    (hchk : checkPanelListAux Q D dens nums dMax ps pos acc = some (finPos, finAcc)) :
    let a : ℝ := (pos : ℝ) * π / (2 : ℝ) ^ dMax
    let b : ℝ := (finPos : ℝ) * π / (2 : ℝ) ^ dMax
    let densPoly := denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))
    let numsPoly := numSpecs.map (fun x => (x.1, listToPolyZ x.2))
    pos ≤ finPos ∧
    (pos < finPos → ∀ x ∈ denSpecs, ∀ τ ∈ Set.Icc a b,
      (∀ p ∈ x.2.2, denQuadExact p (circleMap 0 1 τ - (circleMap 0 1 τ) ^ 2) ≠ 0) ∧
      -(60 : ℝ) ≤ (x.2.2.map (fun p => Real.log ‖denQuadExact p (circleMap 0 1 τ - (circleMap 0 1 τ) ^ 2)‖)).sum) ∧
    ∫ τ in a..b, max 0 (docheG Q densPoly numsPoly τ) ≤
      (π / (2 : ℝ) ^ dMax) * (((finAcc - acc : Int) : ℝ) / S_REAL) := by
  induction ps generalizing pos acc with
  | nil =>
    simp only [checkPanelListAux, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    refine ⟨le_rfl, fun hlt => (lt_irrefl _ hlt).elim, ?_⟩
    simp
  | cons jd rest ih =>
    rcases jd with ⟨j, dep⟩
    simp only [checkPanelListAux] at hchk
    by_cases hdep : dep > dMax
    · simp [hdep] at hchk
    simp only [hdep, ↓reduceIte] at hchk
    have hdep_le : dep ≤ dMax := not_lt.mp hdep
    set w : Nat := 2 ^ (dMax - dep)
    have hw_pos : 0 < w := by dsimp only [w]; positivity
    by_cases hpos_ne : (pos != j * w) = true
    · simp [hpos_ne] at hchk
    simp only [hpos_ne, Bool.false_eq_true, ↓reduceIte] at hchk
    have hpos_eq : pos = j * w := by
      simp only [bne_iff_ne, ne_eq, not_not] at hpos_ne; exact hpos_ne
    cases hleaf : checkLeaf52 Q D dens nums j dep with
    | none => simp [hleaf] at hchk
    | some u =>
      simp only [hleaf] at hchk
      rcases ih (pos + w) (acc + Int.ofNat w * u) hchk with ⟨hpos'_le, hptR, hintR⟩
      have hpow_split : 2 ^ dMax = 2 ^ dep * w := by
        dsimp only [w]; rw [← pow_add, Nat.add_sub_cancel' hdep_le]
      have hj_lt : j < 2 ^ dep := by
        have h1 : (j + 1) * w ≤ 2 ^ dep * w := by
          have : (j + 1) * w = pos + w := by rw [hpos_eq]; ring
          omega
        exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right h1 hw_pos)
      rcases checkLeaf52_sound hj_lt hdm hnm hD_eq hden_ne hnum_ne hleaf with ⟨hptL, hintL⟩
      set a : ℝ := (pos : ℝ) * π / (2 : ℝ) ^ dMax
      set m : ℝ := ((pos + w : Nat) : ℝ) * π / (2 : ℝ) ^ dMax
      set b : ℝ := (finPos : ℝ) * π / (2 : ℝ) ^ dMax
      set densPoly := denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))
      set numsPoly := numSpecs.map (fun x => (x.1, listToPolyZ x.2))
      have h2dMax_eq : (2 : ℝ) ^ dMax = (2 : ℝ) ^ dep * (w : ℝ) := by
        have : ((2 ^ dMax : Nat) : ℝ) = ((2 ^ dep * w : Nat) : ℝ) := by exact_mod_cast hpow_split
        push_cast at this; exact this
      have hwR_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
      have ha_eq : (j : ℝ) * π / (2 : ℝ) ^ dep = a := by
        dsimp only [a]; rw [hpos_eq, Nat.cast_mul, h2dMax_eq]
        field_simp [hwR_pos.ne', (show (2 : ℝ) ^ dep ≠ 0 by positivity)]
      have hm_eq : ((j + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ dep = m := by
        dsimp only [m]; rw [hpos_eq, h2dMax_eq]; push_cast
        field_simp [hwR_pos.ne', (show (2 : ℝ) ^ dep ≠ 0 by positivity)]
      rw [ha_eq, hm_eq] at hptL hintL
      refine ⟨by omega, fun _ x hx τ hτ => ?_, ?_⟩
      · rcases eq_or_lt_of_le hpos'_le with heq | hlt
        · have hmb : m = b := by dsimp only [m, b]; rw [heq]
          rw [← hmb] at hτ
          exact hptL x hx τ hτ
        · rcases le_total τ m with hle | hge
          · exact hptL x hx τ ⟨hτ.1, hle⟩
          · exact hptR hlt x hx τ ⟨hge, hτ.2⟩
      · have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
        have hm_ge : a ≤ m := by
          dsimp only [a, m]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : (pos : ℝ) ≤ ((pos + w : Nat) : ℝ) := by exact_mod_cast (show pos ≤ pos + w by omega)
          nlinarith [Real.pi_pos]
        have hb_ge : m ≤ b := by
          dsimp only [m, b]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : ((pos + w : Nat) : ℝ) ≤ (finPos : ℝ) := by exact_mod_cast hpos'_le
          nlinarith [Real.pi_pos]
        have hb_pi : b ≤ π := by
          dsimp only [b]; rw [div_le_iff₀ (by positivity)]
          have : (finPos : ℝ) ≤ (2 : ℝ) ^ dMax := by exact_mod_cast hfin_le
          nlinarith [Real.pi_pos]
        have hiL := intervalIntegrable_max_zero_docheG (Q := Q) (densPoly := densPoly) (numsPoly := numsPoly)
          (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hden_ne x hx)
          (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hnum_ne x hx)
          ha_nn hm_ge (le_trans hb_ge hb_pi)
        have hiR := intervalIntegrable_max_zero_docheG (Q := Q) (densPoly := densPoly) (numsPoly := numsPoly)
          (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hden_ne x hx)
          (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hnum_ne x hx)
          (le_trans ha_nn hm_ge) hb_ge hb_pi
        have hadd := intervalIntegral.integral_add_adjacent_intervals hiL hiR
        have hma : m - a = (w : ℝ) * (π / (2 : ℝ) ^ dMax) := by
          dsimp only [a, m]; push_cast; ring
        have hma_pos : 0 < m - a := by rw [hma]; positivity
        have hIL : ∫ τ in a..m, max 0 (docheG Q densPoly numsPoly τ) ≤
            (π / (2 : ℝ) ^ dMax) * (((Int.ofNat w * u : Int) : ℝ) / S_REAL) := by
          have h1 := mul_le_mul_of_nonneg_left hintL hma_pos.le
          rw [mul_inv_cancel_left₀ hma_pos.ne', hma] at h1
          simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
          linarith [show (w : ℝ) * (π / (2 : ℝ) ^ dMax) * ((u : ℝ) / S_REAL) =
              (π / (2 : ℝ) ^ dMax) * ((w : ℝ) * (u : ℝ) / S_REAL) by ring]
        rw [← hadd]
        have hsum_eq : (π / (2 : ℝ) ^ dMax) * (((Int.ofNat w * u : Int) : ℝ) / S_REAL) +
            (π / (2 : ℝ) ^ dMax) * (((finAcc - (acc + Int.ofNat w * u) : Int) : ℝ) / S_REAL) =
            (π / (2 : ℝ) ^ dMax) * (((finAcc - acc : Int) : ℝ) / S_REAL) := by
          push_cast; ring
        linarith

theorem checkPanelList52_sound {Q D : Nat}
    {dens : List FactorPoly52} {nums : List (List FactorPoly52)}
    {denSpecs : List (ℕ × List Int × List (Int × Int))} {numSpecs : List (ℕ × List Int)}
    (hdm : DensMatch dens denSpecs) (hnm : NumsMatch nums numSpecs)
    (hD_eq : D = totalDenDeg (denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs, listToPolyZ x.2 ≠ 0)
    {ps : List (Nat × Nat)} {k d dMax : Nat} {ub : Int}
    (hchk : checkPanelList52 Q D dens nums ps k d dMax = some ub) :
    DyadicBoundOk Q denSpecs numSpecs k d ub := by
  unfold checkPanelList52 at hchk
  by_cases hbad : (d > dMax || k ≥ 2 ^ d) = true
  · simp [hbad] at hchk
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hchk
  have hd_le : d ≤ dMax := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
  have hk : k < 2 ^ d := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
  set shift := dMax - d
  set startPos := k * 2 ^ shift
  set endPos := (k + 1) * 2 ^ shift
  cases haux : checkPanelListAux Q D dens nums dMax ps startPos 0 with
  | none => simp [haux] at hchk
  | some res =>
    rcases res with ⟨finPos, finAcc⟩
    simp only [haux] at hchk
    by_cases hne : (finPos != endPos) = true
    · simp [hne] at hchk
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk
    have hfin_eq : finPos = endPos := by simp only [bne_iff_ne, ne_eq, not_not] at hne; exact hne
    subst hfin_eq; subst hchk
    have hpow_split : 2 ^ dMax = 2 ^ d * 2 ^ shift := by
      dsimp only [shift]; rw [← pow_add, Nat.add_sub_cancel' hd_le]
    have hend_le : endPos ≤ 2 ^ dMax := by
      dsimp only [endPos]; rw [hpow_split]; exact Nat.mul_le_mul_right _ (by omega)
    have hstart_lt : startPos < endPos := by
      dsimp only [startPos, endPos]
      have : 0 < 2 ^ shift := by positivity
      nlinarith
    rcases checkPanelListAux_sound hdm hnm hD_eq hden_ne hnum_ne ps startPos 0 hend_le haux with ⟨_, hpt, hint⟩
    have h2dMax_eq : (2 : ℝ) ^ dMax = (2 : ℝ) ^ d * (2 : ℝ) ^ shift := by
      have : ((2 ^ dMax : Nat) : ℝ) = ((2 ^ d * 2 ^ shift : Nat) : ℝ) := by exact_mod_cast hpow_split
      push_cast at this; exact this
    have ha_eq : (startPos : ℝ) * π / (2 : ℝ) ^ dMax = (k : ℝ) * π / (2 : ℝ) ^ d := by
      dsimp only [startPos]; rw [h2dMax_eq]; push_cast
      field_simp [(show (2 : ℝ) ^ d ≠ 0 by positivity), (show (2 : ℝ) ^ shift ≠ 0 by positivity)]
    have hb_eq : (endPos : ℝ) * π / (2 : ℝ) ^ dMax = ((k + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ d := by
      dsimp only [endPos]; rw [h2dMax_eq]; push_cast
      field_simp [(show (2 : ℝ) ^ d ≠ 0 by positivity), (show (2 : ℝ) ^ shift ≠ 0 by positivity)]
    rw [ha_eq, hb_eq] at hpt hint
    refine ⟨hk, hpt hstart_lt, ?_⟩
    set a : ℝ := (k : ℝ) * π / (2 : ℝ) ^ d
    set b : ℝ := ((k + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ d
    have hba : b - a = π / (2 : ℝ) ^ d := by dsimp only [a, b]; push_cast; ring
    have hba_pos : 0 < b - a := by rw [hba]; positivity
    have havg : (b - a)⁻¹ * ∫ τ in a..b, max 0 (docheG Q (denSpecs.map (fun x => (x.1, listToPolyZ x.2.1)))
        (numSpecs.map (fun x => (x.1, listToPolyZ x.2))) τ) ≤
        ((finAcc : ℝ) / (2 : ℝ) ^ shift) / S_REAL := by
      have h1 := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hba_pos.le)
      have h2 : (b - a)⁻¹ * ((π / (2 : ℝ) ^ dMax) * (((finAcc - 0 : Int) : ℝ) / S_REAL)) =
          ((finAcc : ℝ) / (2 : ℝ) ^ shift) / S_REAL := by
        rw [hba, h2dMax_eq, sub_zero]
        field_simp [Real.pi_pos.ne', (show (2 : ℝ) ^ d ≠ 0 by positivity),
          (show (2 : ℝ) ^ shift ≠ 0 by positivity), S_REAL_pos.ne']
      linarith
    have hcl := real_le_ceilDiv2Pow finAcc shift
    exact le_trans havg (div_le_div_of_nonneg_right hcl S_REAL_pos.le)

theorem dyadic_merge_ok {Q : Nat}
    {denSpecs : List (ℕ × List Int × List (Int × Int))} {numSpecs : List (ℕ × List Int)}
    (hden_ne : ∀ x ∈ denSpecs, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs, listToPolyZ x.2 ≠ 0)
    {k d : Nat} {ul ur u : Int}
    (hl : DyadicBoundOk Q denSpecs numSpecs (2 * k) (d + 1) ul)
    (hr : DyadicBoundOk Q denSpecs numSpecs (2 * k + 1) (d + 1) ur)
    (hu : ceilDiv2Pow (ul + ur) 1 = u) :
    DyadicBoundOk Q denSpecs numSpecs k d u := by
  rcases hl with ⟨hkL, hptL, hintL⟩
  rcases hr with ⟨_, hptR, hintR⟩
  have hk : k < 2 ^ d := by rw [pow_succ'] at hkL; omega
  subst hu
  set a : ℝ := (k : ℝ) * π / (2 : ℝ) ^ d
  set b : ℝ := ((k + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ d
  set m : ℝ := ((2 * k + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ (d + 1)
  have ha_eq : ((2 * k : Nat) : ℝ) * π / (2 : ℝ) ^ (d + 1) = a := by
    dsimp only [a]; rw [pow_succ']; push_cast; ring
  have hb_eq : ((2 * k + 1 + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ (d + 1) = b := by
    dsimp only [b]; rw [pow_succ']; push_cast; ring
  rw [ha_eq] at hptL hintL
  rw [hb_eq] at hptR hintR
  set densPoly := denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))
  set numsPoly := numSpecs.map (fun x => (x.1, listToPolyZ x.2))
  refine ⟨hk, fun x hx τ hτ => ?_, ?_⟩
  · rcases le_total τ m with hle | hge
    · exact hptL x hx τ ⟨hτ.1, hle⟩
    · exact hptR x hx τ ⟨hge, hτ.2⟩
  · have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hm_ge : a ≤ m := by
      dsimp only [a, m]; rw [pow_succ', div_le_div_iff₀ h2d_pos (by positivity)]; push_cast; nlinarith [Real.pi_pos]
    have hb_ge : m ≤ b := by
      dsimp only [m, b]; rw [pow_succ', div_le_div_iff₀ (by positivity) h2d_pos]; push_cast; nlinarith [Real.pi_pos]
    have hb_pi : b ≤ π := by
      dsimp only [b]; rw [div_le_iff₀ (by positivity)]
      have : ((k + 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (show k + 1 ≤ 2 ^ d by omega)
      nlinarith [Real.pi_pos]
    have hiL := intervalIntegrable_max_zero_docheG (Q := Q) (densPoly := densPoly) (numsPoly := numsPoly)
      (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hden_ne x hx)
      (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hnum_ne x hx)
      ha_nn hm_ge (le_trans hb_ge hb_pi)
    have hiR := intervalIntegrable_max_zero_docheG (Q := Q) (densPoly := densPoly) (numsPoly := numsPoly)
      (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hden_ne x hx)
      (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hnum_ne x hx)
      (le_trans ha_nn hm_ge) hb_ge hb_pi
    have hadd := intervalIntegral.integral_add_adjacent_intervals hiL hiR
    have hlen_l : m - a = (b - a) / 2 := by dsimp only [a, m, b]; rw [pow_succ']; push_cast; ring
    have hlen_r : b - m = (b - a) / 2 := by dsimp only [a, m, b]; rw [pow_succ']; push_cast; ring
    have hba_pos : 0 < b - a := by
      have heq : b - a = π / (2 : ℝ) ^ d := by dsimp only [a, b]; push_cast; ring
      rw [heq]; positivity
    have hIL : ∫ τ in a..m, max 0 (docheG Q densPoly numsPoly τ) ≤ ((b - a) / 2) * ((ul : ℝ) / S_REAL) := by
      rw [hlen_l] at hintL
      have h1 := mul_le_mul_of_nonneg_left hintL (by positivity : 0 ≤ (b - a) / 2)
      rwa [mul_inv_cancel_left₀ (by positivity : (b - a) / 2 ≠ 0)] at h1
    have hIR : ∫ τ in m..b, max 0 (docheG Q densPoly numsPoly τ) ≤ ((b - a) / 2) * ((ur : ℝ) / S_REAL) := by
      rw [hlen_r] at hintR
      have h1 := mul_le_mul_of_nonneg_left hintR (by positivity : 0 ≤ (b - a) / 2)
      rwa [mul_inv_cancel_left₀ (by positivity : (b - a) / 2 ≠ 0)] at h1
    have havg : (b - a)⁻¹ * ∫ τ in a..b, max 0 (docheG Q densPoly numsPoly τ) ≤ (((ul : ℝ) + (ur : ℝ)) / 2) / S_REAL := by
      rw [← hadd]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hIL hIR) (inv_nonneg.mpr hba_pos.le)
      have h2 : (b - a)⁻¹ * ((b - a) / 2 * ((ul : ℝ) / S_REAL) + (b - a) / 2 * ((ur : ℝ) / S_REAL)) =
          (((ul : ℝ) + (ur : ℝ)) / 2) / S_REAL := by field_simp [hba_pos.ne']
      linarith
    have hcl := real_le_ceilDiv2Pow (ul + ur) 1
    simp only [pow_one, Int.cast_add] at hcl
    exact le_trans havg (div_le_div_of_nonneg_right hcl S_REAL_pos.le)

end ZhangZagierC82aUB
