module

public import C82aUB.Ord2Core
public import C82aUB.QuadPanelSound


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex MeasureTheory Filter


@[simp] theorem bNat_eq {α : Type} (x : Nat) (k : Nat → α) : bNat x k = k x := by
  cases x <;> rfl

@[simp] theorem bInt_eq {α : Type} (x : Int) (k : Int → α) : bInt x k = k x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

theorem norm_le_alpha_max_beta_min (z : ℂ) :
    ‖z‖ ≤ max |z.re| |z.im| + min |z.re| |z.im| / 2 := by
  set M := max |z.re| |z.im|
  set m := min |z.re| |z.im|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hm : 0 ≤ m := le_min (abs_nonneg _) (abs_nonneg _)
  have hmM : m ≤ M := min_le_max
  have hsum_sq : ‖z‖ ^ 2 = M ^ 2 + m ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases le_total |z.re| |z.im| with h | h
    · simp only [M, m, max_eq_right h, min_eq_left h, sq_abs]; ring
    · simp only [M, m, max_eq_left h, min_eq_right h, sq_abs]; ring
  have hsq : ‖z‖ ^ 2 ≤ (M + m / 2) ^ 2 := by rw [hsum_sq]; nlinarith
  nlinarith [norm_nonneg z, sq_nonneg (M + m / 2)]

theorem pyth_5_12_13_le_norm (z : ℂ) :
    (12 * max |z.re| |z.im| + 5 * min |z.re| |z.im|) / 13 ≤ ‖z‖ := by
  set M := max |z.re| |z.im|
  set m := min |z.re| |z.im|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hm : 0 ≤ m := le_min (abs_nonneg _) (abs_nonneg _)
  have hsum_sq : ‖z‖ ^ 2 = M ^ 2 + m ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases le_total |z.re| |z.im| with h | h
    · simp only [M, m, max_eq_right h, min_eq_left h, sq_abs]; ring
    · simp only [M, m, max_eq_left h, min_eq_right h, sq_abs]; ring
  have hcs : ((12 * M + 5 * m) / 13) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hsum_sq]; have h1 : (5 * M - 12 * m) ^ 2 ≥ 0 := sq_nonneg _; nlinarith
  nlinarith [norm_nonneg z]


private lemma one_add_tu_norm_ge {u : ℂ} {ρ t : ℝ} (_hρ1 : ρ < 1) (hu : ‖u‖ ≤ ρ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 1 - ρ ≤ ‖(1 : ℂ) + (t : ℂ) * u‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * u))
  have hsub : (1 : ℂ) - -((t : ℂ) * u) = 1 + (t : ℂ) * u := by ring
  rw [hsub, norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht0] at htri
  have htu : t * ‖u‖ ≤ ρ := by nlinarith [norm_nonneg u]
  linarith

private lemma one_add_tu_sq_eq (u : ℂ) (t : ℝ) :
    ‖(1 : ℂ) + (t : ℂ) * u‖ ^ 2 = (1 + u.re * t) ^ 2 + (u.im * t) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring

private lemma hasDerivAt_log_one_add_tu {u : ℂ} {ρ t : ℝ} (hρ1 : ρ < 1) (hu : ‖u‖ ≤ ρ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.log ((1 + u.re * s) ^ 2 + (u.im * s) ^ 2))
      ((u / (1 + (t : ℂ) * u)).re) t := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hge := one_add_tu_norm_ge hρ1 hu ht0 ht1
  have hpos : 0 < (1 + u.re * t) ^ 2 + (u.im * t) ^ 2 := by
    rw [← one_add_tu_sq_eq]; nlinarith
  have hd_inner : HasDerivAt (fun s : ℝ => (1 + u.re * s) ^ 2 + (u.im * s) ^ 2)
      (2 * u.re * (1 + u.re * t) + 2 * u.im ^ 2 * t) t := by
    have h1 : HasDerivAt (fun s : ℝ => 1 + u.re * s) u.re t := by
      simpa using ((hasDerivAt_id t).const_mul u.re).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => u.im * s) u.im t := by
      simpa using (hasDerivAt_id t).const_mul u.im
    convert (h1.pow 2).add (h2.pow 2) using 1; ring
  have hdg := (hd_inner.log hpos.ne').const_mul (1 / 2 : ℝ)
  convert hdg using 1
  rw [Complex.div_re]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, zero_add]
  have hd_eq : (1 + t * u.re) * (1 + t * u.re) + t * u.im * (t * u.im) =
      (1 + u.re * t) ^ 2 + (u.im * t) ^ 2 := by ring
  rw [← add_div, hd_eq]; ring

theorem real_log_norm_one_add_ord1 {u : ℂ} {ρ : ℝ} (_hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : ‖u‖ ≤ ρ) :
    |Real.log ‖1 + u‖ - u.re| ≤ ρ ^ 2 / (2 * (1 - ρ)) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log ((1 + u.re * t) ^ 2 + (u.im * t) ^ 2)
  set rem : ℝ → ℝ := fun t => ((-(t : ℂ) * u ^ 2) / (1 + (t : ℂ) * u)).re
  have h1tu_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) + (t : ℂ) * u ≠ 0 := by
    intro t ht h0
    have hge := one_add_tu_norm_ge hρ1 hu ht.1 ht.2
    rw [h0, norm_zero] at hge; linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (u.re + rem t) t := by
    intro t ht
    have hdg := hasDerivAt_log_one_add_tu hρ1 hu ht.1 ht.2
    convert hdg using 1
    have hne := h1tu_ne t ht
    have halg : u / (1 + (t : ℂ) * u) = u + (-(t : ℂ) * u ^ 2) / (1 + (t : ℂ) * u) := by
      apply (div_eq_iff hne).mpr; rw [add_mul, div_mul_cancel₀ _ hne]; ring
    rw [halg, Complex.add_re]
  have hrem_cont : ContinuousOn rem (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t : ℝ => (-(t : ℂ) * u ^ 2) / (1 + (t : ℂ) * u)) (Set.Icc 0 1) :=
      ContinuousOn.div (Complex.continuous_ofReal.neg.mul continuous_const).continuousOn
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn h1tu_ne
    exact Complex.continuous_re.comp_continuousOn h1
  have hpoly_int : IntervalIntegrable (fun _ : ℝ => u.re) volume 0 1 := continuous_const.intervalIntegrable 0 1
  have hrem_int : IntervalIntegrable rem volume 0 1 := hrem_cont.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hderiv t (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht))
    (hpoly_int.add hrem_int)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = Real.log ‖1 + u‖ := by
    have hsq := one_add_tu_sq_eq u 1
    simp only [Complex.ofReal_one, one_mul, mul_one] at hsq
    simp only [g, mul_one, ← hsq, Real.log_pow]; ring
  rw [intervalIntegral.integral_add hpoly_int hrem_int, intervalIntegral.integral_const,
    sub_zero, one_smul, hg1, hg0, sub_zero] at hftc
  have hdiff : Real.log ‖1 + u‖ - u.re = ∫ t in (0 : ℝ)..1, rem t := by linarith
  rw [hdiff]
  have habs_le := intervalIntegral.abs_integral_le_integral_abs (f := rem) (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, |rem t| ≤ t * (ρ ^ 2 / (1 - ρ)) := by
    intro t ht
    have hge := one_add_tu_norm_ge hρ1 hu ht.1 ht.2
    have hre_le : |rem t| ≤ ‖(-(t : ℂ) * u ^ 2) / (1 + (t : ℂ) * u)‖ := Complex.abs_re_le_norm _
    rw [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hre_le
    have hu2 : ‖u‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
    have hnum : t * ‖u‖ ^ 2 ≤ t * ρ ^ 2 := mul_le_mul_of_nonneg_left hu2 ht.1
    have hdiv : t * ‖u‖ ^ 2 / ‖(1 : ℂ) + (t : ℂ) * u‖ ≤ t * ρ ^ 2 / (1 - ρ) :=
      div_le_div₀ (mul_nonneg ht.1 (sq_nonneg ρ)) hnum h1mρ hge
    linarith [mul_div_assoc t (ρ ^ 2) (1 - ρ)]
  have hint_bd : ∫ t in (0 : ℝ)..1, |rem t| ≤ ∫ t in (0 : ℝ)..1, t * (ρ ^ 2 / (1 - ρ)) :=
    intervalIntegral.integral_mono_on (by norm_num) hrem_int.abs
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1) hpt
  have hint_t : ∫ t in (0 : ℝ)..1, t * (ρ ^ 2 / (1 - ρ)) = ρ ^ 2 / (2 * (1 - ρ)) := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * (ρ ^ 2 / (1 - ρ))) (t * (ρ ^ 2 / (1 - ρ))) t := by
      intro t _
      convert ((hasDerivAt_pow 2 t).div_const 2).mul_const (ρ ^ 2 / (1 - ρ)) using 1; ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
    rw [heq]; field_simp [h1mρ.ne']; ring
  linarith

theorem real_log_norm_one_add_ord2 {u : ℂ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : ‖u‖ ≤ ρ) :
    |Real.log ‖1 + u‖ - (u.re - (u.re ^ 2 - u.im ^ 2) / 2)| ≤ ρ ^ 3 / (3 * (1 - ρ)) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log ((1 + u.re * t) ^ 2 + (u.im * t) ^ 2)
  set rem : ℝ → ℝ := fun t => (((t : ℂ) ^ 2 * u ^ 3) / (1 + (t : ℂ) * u)).re
  have h1tu_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) + (t : ℂ) * u ≠ 0 := by
    intro t ht h0
    have hge := one_add_tu_norm_ge hρ1 hu ht.1 ht.2
    rw [h0, norm_zero] at hge; linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (u.re - t * (u.re ^ 2 - u.im ^ 2) + rem t) t := by
    intro t ht
    have hdg := hasDerivAt_log_one_add_tu hρ1 hu ht.1 ht.2
    convert hdg using 1
    have hne := h1tu_ne t ht
    have halg : u / (1 + (t : ℂ) * u) = u - (t : ℂ) * u ^ 2 + ((t : ℂ) ^ 2 * u ^ 3) / (1 + (t : ℂ) * u) := by
      apply (div_eq_iff hne).mpr; rw [add_mul, div_mul_cancel₀ _ hne]; ring
    rw [halg, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hu2 : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    rw [hu2]
  have hrem_cont : ContinuousOn rem (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t : ℝ => ((t : ℂ) ^ 2 * u ^ 3) / (1 + (t : ℂ) * u)) (Set.Icc 0 1) :=
      ContinuousOn.div ((Complex.continuous_ofReal.pow 2).mul continuous_const).continuousOn
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn h1tu_ne
    exact Complex.continuous_re.comp_continuousOn h1
  have hpoly_int : IntervalIntegrable (fun t : ℝ => u.re - t * (u.re ^ 2 - u.im ^ 2)) volume 0 1 :=
    (continuous_const.sub (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have hrem_int : IntervalIntegrable rem volume 0 1 := hrem_cont.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hderiv t (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht))
    (hpoly_int.add hrem_int)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = Real.log ‖1 + u‖ := by
    have hsq := one_add_tu_sq_eq u 1
    simp only [Complex.ofReal_one, one_mul, mul_one] at hsq
    simp only [g, mul_one, ← hsq, Real.log_pow]; ring
  have hpoly_val : ∫ t in (0 : ℝ)..1, (u.re - t * (u.re ^ 2 - u.im ^ 2)) = u.re - (u.re ^ 2 - u.im ^ 2) / 2 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => u.re * s - (u.re ^ 2 - u.im ^ 2) / 2 * s ^ 2)
          (u.re - t * (u.re ^ 2 - u.im ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => u.re * s) u.re t := by simpa using (hasDerivAt_id t).const_mul u.re
      have h2 := (hasDerivAt_pow 2 t).const_mul ((u.re ^ 2 - u.im ^ 2) / 2)
      convert h1.sub h2 using 1; ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hpoly_int
    rw [heq]; field_simp [h1mρ.ne']; ring
  rw [intervalIntegral.integral_add hpoly_int hrem_int, hpoly_val, hg1, hg0, sub_zero] at hftc
  have hdiff : Real.log ‖1 + u‖ - (u.re - (u.re ^ 2 - u.im ^ 2) / 2) = ∫ t in (0 : ℝ)..1, rem t := by linarith
  rw [hdiff]
  have habs_le := intervalIntegral.abs_integral_le_integral_abs (f := rem) (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, |rem t| ≤ t ^ 2 * (ρ ^ 3 / (1 - ρ)) := by
    intro t ht
    have hge := one_add_tu_norm_ge hρ1 hu ht.1 ht.2
    have hre_le : |rem t| ≤ ‖((t : ℂ) ^ 2 * u ^ 3) / (1 + (t : ℂ) * u)‖ := Complex.abs_re_le_norm _
    rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hre_le
    have hu3 : ‖u‖ ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (norm_nonneg u) hu 3
    have hnum : t ^ 2 * ‖u‖ ^ 3 ≤ t ^ 2 * ρ ^ 3 := mul_le_mul_of_nonneg_left hu3 (sq_nonneg t)
    have hdiv : t ^ 2 * ‖u‖ ^ 3 / ‖(1 : ℂ) + (t : ℂ) * u‖ ≤ t ^ 2 * ρ ^ 3 / (1 - ρ) :=
      div_le_div₀ (mul_nonneg (sq_nonneg t) (pow_nonneg hρ0 3)) hnum h1mρ hge
    linarith [mul_div_assoc (t ^ 2) (ρ ^ 3) (1 - ρ)]
  have hint_bd : ∫ t in (0 : ℝ)..1, |rem t| ≤ ∫ t in (0 : ℝ)..1, t ^ 2 * (ρ ^ 3 / (1 - ρ)) :=
    intervalIntegral.integral_mono_on (by norm_num) hrem_int.abs
      (((continuous_pow 2).mul continuous_const).intervalIntegrable 0 1) hpt
  have hint_t2 : ∫ t in (0 : ℝ)..1, t ^ 2 * (ρ ^ 3 / (1 - ρ)) = ρ ^ 3 / (3 * (1 - ρ)) := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (s ^ 3 / 3) * (ρ ^ 3 / (1 - ρ))) (t ^ 2 * (ρ ^ 3 / (1 - ρ))) t := by
      intro t _
      convert ((hasDerivAt_pow 3 t).div_const 3).mul_const (ρ ^ 3 / (1 - ρ)) using 1; ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_pow 2).mul continuous_const).intervalIntegrable 0 1)
    rw [heq]; field_simp [h1mρ.ne']; ring
  linarith


theorem complex_taylor3_bound {f f' f'' f''' : ℝ → ℂ} {M3 : ℝ} (_hM3 : 0 ≤ M3)
    (hf1 : ∀ t, HasDerivAt f (f' t) t) (hf2 : ∀ t, HasDerivAt f' (f'' t) t)
    (hf3 : ∀ t, HasDerivAt f'' (f''' t) t) (hcont3 : Continuous f''')
    (hb3 : ∀ t, ‖f''' t‖ ≤ M3) (tm s : ℝ) :
    ‖f (tm + s) - (f tm + f' tm * (s : ℂ) + ((1 / 2 : ℝ) : ℂ) * f'' tm * (s : ℂ) ^ 2)‖ ≤
      M3 * |s| ^ 3 / 6 := by
  set g : ℝ → ℂ := fun t =>
    f (tm + t) + f' (tm + t) * ((s - t : ℝ) : ℂ) +
      ((1 / 2 : ℝ) : ℂ) * f'' (tm + t) * ((s - t : ℝ) : ℂ) ^ 2
  set g' : ℝ → ℂ := fun t => ((1 / 2 : ℝ) : ℂ) * f''' (tm + t) * ((s - t : ℝ) : ℂ) ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h0 : HasDerivAt (fun x : ℝ => f (tm + x)) (f' (tm + t)) t := (hf1 (tm + t)).comp_const_add tm t
    have h1 : HasDerivAt (fun x : ℝ => f' (tm + x)) (f'' (tm + t)) t := (hf2 (tm + t)).comp_const_add tm t
    have h2 : HasDerivAt (fun x : ℝ => f'' (tm + x)) (f''' (tm + t)) t := (hf3 (tm + t)).comp_const_add tm t
    have hst : HasDerivAt (fun x : ℝ => ((s - x : ℝ) : ℂ)) (-1 : ℂ) t := by
      have h1 := (hasDerivAt_const t (s : ℂ)).sub (Complex.ofRealCLM.hasDerivAt (x := t))
      convert h1 using 1
      · ext x; simp [Complex.ofRealCLM_apply]
      · simp [Complex.ofRealCLM_apply]
    have hst2 : HasDerivAt (fun x : ℝ => ((s - x : ℝ) : ℂ) ^ 2) (2 * ((s - t : ℝ) : ℂ) * (-1 : ℂ)) t := by
      have h1 := hst.mul hst
      convert h1 using 1
      · ext x; simp [Pi.mul_apply, sq]
      · ring
    have htot := (h0.add (h1.mul hst)).add ((h2.const_mul ((1 / 2 : ℝ) : ℂ)).mul hst2)
    convert htot using 1; dsimp only [g']; push_cast; ring
  have hg'_cont : Continuous g' :=
    (continuous_const.mul (hcont3.comp (continuous_const.add continuous_id))).mul
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hg'_cont.intervalIntegrable 0 s)
  have hgs : g s = f (tm + s) := by simp [g]
  have hg0 : g 0 = f tm + f' tm * (s : ℂ) + ((1 / 2 : ℝ) : ℂ) * f'' tm * (s : ℂ) ^ 2 := by simp [g]
  rw [hgs, hg0] at hftc
  rw [← hftc]
  have hpt_bd : ∀ t : ℝ, ‖g' t‖ ≤ (M3 / 2) * (s - t) ^ 2 := by
    intro t
    simp only [g', norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [sq_abs]
    have h1 := hb3 (tm + t)
    nlinarith [sq_nonneg (s - t)]
  have hanti : ∀ (a b : ℝ), ∫ t in a..b, (M3 / 2) * (s - t) ^ 2 =
      -(M3 / 6) * (s - b) ^ 3 - (-(M3 / 6) * (s - a) ^ 3) := by
    intro a b
    have hF : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ => -(M3 / 6) * (s - x) ^ 3) ((M3 / 2) * (s - t) ^ 2) t := by
      intro t _
      have hr : HasDerivAt (fun x : ℝ => s - x) (-1 : ℝ) t := by simpa using (hasDerivAt_id t).const_sub s
      convert (hr.pow 3).const_mul (-(M3 / 6)) using 1; ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable a b)
  rcases le_total 0 s with hs | hs
  · have h1 := intervalIntegral.norm_integral_le_integral_norm hs (f := g') (μ := volume)
    have h2 : ∫ t in (0 : ℝ)..s, ‖g' t‖ ≤ ∫ t in (0 : ℝ)..s, (M3 / 2) * (s - t) ^ 2 :=
      intervalIntegral.integral_mono_on hs (hg'_cont.norm.intervalIntegrable 0 s)
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable 0 s)
        (fun t _ => hpt_bd t)
    have h3 := hanti 0 s
    rw [abs_of_nonneg hs]; linarith [show -(M3 / 6) * (s - s) ^ 3 - -(M3 / 6) * (s - 0) ^ 3 = M3 * s ^ 3 / 6 by ring]
  · rw [intervalIntegral.integral_symm, norm_neg]
    have h1 := intervalIntegral.norm_integral_le_integral_norm hs (f := g') (μ := volume)
    have h2 : ∫ t in s..(0 : ℝ), ‖g' t‖ ≤ ∫ t in s..(0 : ℝ), (M3 / 2) * (s - t) ^ 2 :=
      intervalIntegral.integral_mono_on hs (hg'_cont.norm.intervalIntegrable s 0)
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable s 0)
        (fun t _ => hpt_bd t)
    have h3 := hanti s 0
    rw [abs_of_nonpos hs]; linarith [show -(M3 / 6) * (s - 0) ^ 3 - -(M3 / 6) * (s - s) ^ 3 = M3 * (-s) ^ 3 / 6 by ring]

theorem quad_trig_deriv3 (u v : ℝ) :
    let z : ℝ → ℂ := fun t => circleMap 0 1 t
    let f : ℝ → ℂ := fun t => (z t - (z t) ^ 2) ^ 2 + (u : ℂ) * (z t - (z t) ^ 2) + (v : ℂ)
    let f' : ℝ → ℂ := fun t =>
      Complex.I * ((u : ℂ) * z t + (2 * (1 - u) : ℂ) * (z t) ^ 2 - 6 * (z t) ^ 3 + 4 * (z t) ^ 4)
    let f'' : ℝ → ℂ := fun t =>
      -((u : ℂ) * z t + (4 * (1 - u) : ℂ) * (z t) ^ 2 - 18 * (z t) ^ 3 + 16 * (z t) ^ 4)
    let f''' : ℝ → ℂ := fun t =>
      -Complex.I * ((u : ℂ) * z t + (8 * (1 - u) : ℂ) * (z t) ^ 2 - 54 * (z t) ^ 3 + 64 * (z t) ^ 4)
    (∀ t, HasDerivAt f (f' t) t) ∧ (∀ t, HasDerivAt f' (f'' t) t) ∧
    (∀ t, HasDerivAt f'' (f''' t) t) ∧ Continuous f''' ∧
    (∀ t, ‖f''' t‖ ≤ |u| + 8 * |1 - u| + 118) := by
  intro z f f' f'' f'''
  have hq := quad_trig_derivs u v
  refine ⟨hq.2.1, hq.2.2.1, ?_, ?_, ?_⟩
  · intro t
    have hfn : f'' = fun x => -((u : ℂ) * (z x) ^ 1 + (4 * (1 - u) : ℂ) * (z x) ^ 2 -
        18 * (z x) ^ 3 + 16 * (z x) ^ 4) := by ext x; dsimp only [f'']; rw [pow_one]
    rw [hfn]
    have h1 := ((hasDerivAt_circleMap_pow 1 t).const_mul (u : ℂ)).add
      ((hasDerivAt_circleMap_pow 2 t).const_mul (4 * (1 - u) : ℂ))
    have h2 := ((h1.sub ((hasDerivAt_circleMap_pow 3 t).const_mul (18 : ℂ))).add
      ((hasDerivAt_circleMap_pow 4 t).const_mul (16 : ℂ))).neg
    convert h2 using 1; dsimp only [f''', z]; push_cast; ring
  · have hc : Continuous (circleMap (0 : ℂ) 1) := continuous_circleMap 0 1
    dsimp only [f''', z]
    exact continuous_const.mul
      ((((continuous_const.mul hc).add (continuous_const.mul (hc.pow 2))).sub
        (continuous_const.mul (hc.pow 3))).add (continuous_const.mul (hc.pow 4)))
  · intro t
    dsimp only [f''', z]
    have hzn : ‖circleMap (0 : ℂ) 1 t‖ = 1 := by simp [circleMap]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have htri : ‖(u : ℂ) * circleMap 0 1 t + (8 * (1 - u) : ℂ) * (circleMap 0 1 t) ^ 2 -
        54 * (circleMap 0 1 t) ^ 3 + 64 * (circleMap 0 1 t) ^ 4‖ ≤
        ‖(u : ℂ) * circleMap 0 1 t‖ + ‖(8 * (1 - u) : ℂ) * (circleMap 0 1 t) ^ 2‖ +
        ‖(54 : ℂ) * (circleMap 0 1 t) ^ 3‖ + ‖(64 : ℂ) * (circleMap 0 1 t) ^ 4‖ :=
      le_trans (norm_add_le _ _)
        (add_le_add (le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    have hn1 : ‖(u : ℂ) * circleMap 0 1 t‖ = |u| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hzn, mul_one]
    have hn2 : ‖(8 * (1 - u) : ℂ) * (circleMap 0 1 t) ^ 2‖ = 8 * |1 - u| := by
      have heq : (8 * (1 - u) : ℂ) = ((8 * (1 - u) : ℝ) : ℂ) := by push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        show |(8 : ℝ)| = 8 by norm_num, norm_pow, hzn, one_pow, mul_one]
    have hn3 : ‖(54 : ℂ) * (circleMap 0 1 t) ^ 3‖ = 54 := by
      rw [norm_mul, norm_pow, hzn, one_pow, mul_one]; norm_num
    have hn4 : ‖(64 : ℂ) * (circleMap 0 1 t) ^ 4‖ = 64 := by
      rw [norm_mul, norm_pow, hzn, one_pow, mul_one]; norm_num
    linarith

theorem lin_trig_deriv3 (a : ℝ) :
    let z : ℝ → ℂ := fun t => circleMap 0 1 t
    let f : ℝ → ℂ := fun t => (z t - (z t) ^ 2) + (a : ℂ)
    let f' : ℝ → ℂ := fun t => Complex.I * (z t - 2 * (z t) ^ 2)
    let f'' : ℝ → ℂ := fun t => -(z t - 4 * (z t) ^ 2)
    let f''' : ℝ → ℂ := fun t => -Complex.I * (z t - 8 * (z t) ^ 2)
    (∀ t, HasDerivAt f (f' t) t) ∧ (∀ t, HasDerivAt f' (f'' t) t) ∧
    (∀ t, HasDerivAt f'' (f''' t) t) ∧ Continuous f''' ∧
    (∀ t, ‖f''' t‖ ≤ 9) := by
  intro z f f' f'' f'''
  have hl := lin_trig_derivs a
  refine ⟨hl.1, hl.2.1, ?_, ?_, ?_⟩
  · intro t
    have hfn : f'' = fun x => -((z x) ^ 1 - 4 * (z x) ^ 2) := by ext x; dsimp only [f'']; rw [pow_one]
    rw [hfn]
    have h1 := ((hasDerivAt_circleMap_pow 1 t).sub ((hasDerivAt_circleMap_pow 2 t).const_mul (4 : ℂ))).neg
    convert h1 using 1; dsimp only [f''', z]; ring
  · have hc : Continuous (circleMap (0 : ℂ) 1) := continuous_circleMap 0 1
    dsimp only [f''', z]
    exact continuous_const.mul (hc.sub (continuous_const.mul (hc.pow 2)))
  · intro t
    dsimp only [f''', z]
    have hzn : ‖circleMap (0 : ℂ) 1 t‖ = 1 := by simp [circleMap]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    have h1 := norm_sub_le (circleMap (0 : ℂ) 1 t) ((8 : ℂ) * (circleMap 0 1 t) ^ 2)
    rw [norm_mul, norm_pow, hzn, one_pow, mul_one] at h1
    have h8 : ‖(8 : ℂ)‖ = 8 := by norm_num
    linarith


theorem normWideLo52_sound (x k : Nat) :
    let res := normWideLo52 x k
    ((res.1 : ℝ) / S_REAL) * (2 : ℝ) ^ res.2 ≤ (x : ℝ) / S_REAL ^ (2 * k) := by
  unfold normWideLo52
  simp only [bNat_eq, Int.ofNat_eq_natCast]
  have hS : S_REAL = (2 : ℝ) ^ (S_BITS : ℤ) := by rw [S_REAL_eq_pow]; norm_cast
  have hSk : S_REAL ^ (2 * k) = (2 : ℝ) ^ ((2 * k * S_BITS : Nat) : ℤ) := by
    rw [S_REAL_eq_pow, ← pow_mul, mul_comm S_BITS (2 * k), zpow_natCast]
  split_ifs with hge
  · set sh := fastLog2Wide x - S_BITS
    have hpw : (pow2Nat sh : ℝ) = (2 : ℝ) ^ (sh : ℤ) := by rw [pow2Nat_eq]; norm_cast
    have hdiv : ((x / pow2Nat sh : Nat) : ℝ) * (pow2Nat sh : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self x (pow2Nat sh)
    have hexp : (2 : ℝ) ^ ((sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ) + (S_BITS : ℤ)) / S_REAL =
        (pow2Nat sh : ℝ) / S_REAL ^ (2 * k) := by
      rw [hSk, hS, hpw, zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num)]
      have h2s : (2 : ℝ) ^ (S_BITS : ℤ) ≠ 0 := by positivity
      have h2k : (2 : ℝ) ^ ((2 * k * S_BITS : Nat) : ℤ) ≠ 0 := by positivity
      field_simp [h2s, h2k]
    calc ((x / pow2Nat sh : Nat) : ℝ) / S_REAL *
          (2 : ℝ) ^ ((sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ) + (S_BITS : ℤ))
        = ((x / pow2Nat sh : Nat) : ℝ) *
          ((2 : ℝ) ^ ((sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ) + (S_BITS : ℤ)) / S_REAL) := by ring
      _ = ((x / pow2Nat sh : Nat) : ℝ) * (pow2Nat sh : ℝ) / S_REAL ^ (2 * k) := by rw [hexp]; ring
      _ ≤ (x : ℝ) / S_REAL ^ (2 * k) := div_le_div_of_nonneg_right hdiv (pow_nonneg S_REAL_pos.le _)
  · set sh := S_BITS - fastLog2Wide x
    have hpw : (pow2Nat sh : ℝ) = (2 : ℝ) ^ (sh : ℤ) := by rw [pow2Nat_eq]; norm_cast
    have hexp : (pow2Nat sh : ℝ) / S_REAL *
          (2 : ℝ) ^ ((S_BITS : ℤ) - (sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ)) =
        1 / S_REAL ^ (2 * k) := by
      rw [hSk, hS, hpw, zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num)]
      have h2s : (2 : ℝ) ^ (S_BITS : ℤ) ≠ 0 := by positivity
      have h2sh : (2 : ℝ) ^ (sh : ℤ) ≠ 0 := by positivity
      have h2k : (2 : ℝ) ^ ((2 * k * S_BITS : Nat) : ℤ) ≠ 0 := by positivity
      field_simp [h2s, h2sh, h2k]
    apply le_of_eq
    push_cast
    calc (x : ℝ) * (pow2Nat sh : ℝ) / S_REAL *
          (2 : ℝ) ^ ((S_BITS : ℤ) - (sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ))
        = (x : ℝ) * ((pow2Nat sh : ℝ) / S_REAL *
          (2 : ℝ) ^ ((S_BITS : ℤ) - (sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ))) := by ring
      _ = (x : ℝ) * (1 / S_REAL ^ (2 * k)) := by rw [hexp]
      _ = (x : ℝ) / S_REAL ^ (2 * k) := by ring

theorem normWideHi52_sound (x k : Nat) :
    let res := normWideHi52 x k
    (x : ℝ) / S_REAL ^ (2 * k) ≤ ((res.1 : ℝ) / S_REAL) * (2 : ℝ) ^ res.2 := by
  unfold normWideHi52
  simp only [bNat_eq, Int.ofNat_eq_natCast]
  have hS : S_REAL = (2 : ℝ) ^ (S_BITS : ℤ) := by rw [S_REAL_eq_pow]; norm_cast
  have hSk : S_REAL ^ (2 * k) = (2 : ℝ) ^ ((2 * k * S_BITS : Nat) : ℤ) := by
    rw [S_REAL_eq_pow, ← pow_mul, mul_comm S_BITS (2 * k), zpow_natCast]
  split_ifs with hge
  · set sh := fastLog2Wide x - S_BITS
    have hpw_pos : 0 < pow2Nat sh := by rw [pow2Nat_eq]; positivity
    have hpw : (pow2Nat sh : ℝ) = (2 : ℝ) ^ (sh : ℤ) := by rw [pow2Nat_eq]; norm_cast
    have hceil : x ≤ ((x + (pow2Nat sh - 1)) / pow2Nat sh) * pow2Nat sh := by
      have hdm := Nat.div_add_mod (x + (pow2Nat sh - 1)) (pow2Nat sh)
      have hlt := Nat.mod_lt (x + (pow2Nat sh - 1)) hpw_pos
      have hcm := Nat.mul_comm (pow2Nat sh) ((x + (pow2Nat sh - 1)) / pow2Nat sh)
      omega
    have hceilR : (x : ℝ) ≤ (((x + (pow2Nat sh - 1)) / pow2Nat sh : Nat) : ℝ) * (pow2Nat sh : ℝ) := by
      exact_mod_cast hceil
    have hexp : (2 : ℝ) ^ ((sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ) + (S_BITS : ℤ)) / S_REAL =
        (pow2Nat sh : ℝ) / S_REAL ^ (2 * k) := by
      rw [hSk, hS, hpw, zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num)]
      have h2s : (2 : ℝ) ^ (S_BITS : ℤ) ≠ 0 := by positivity
      have h2k : (2 : ℝ) ^ ((2 * k * S_BITS : Nat) : ℤ) ≠ 0 := by positivity
      field_simp [h2s, h2k]
    calc (x : ℝ) / S_REAL ^ (2 * k)
        ≤ (((x + (pow2Nat sh - 1)) / pow2Nat sh : Nat) : ℝ) * (pow2Nat sh : ℝ) / S_REAL ^ (2 * k) :=
          div_le_div_of_nonneg_right hceilR (pow_nonneg S_REAL_pos.le _)
      _ = (((x + (pow2Nat sh - 1)) / pow2Nat sh : Nat) : ℝ) *
          ((2 : ℝ) ^ ((sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ) + (S_BITS : ℤ)) / S_REAL) := by
          rw [hexp]; ring
      _ = (((x + (pow2Nat sh - 1)) / pow2Nat sh : Nat) : ℝ) / S_REAL *
          (2 : ℝ) ^ ((sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ) + (S_BITS : ℤ)) := by ring
  · set sh := S_BITS - fastLog2Wide x
    have hpw : (pow2Nat sh : ℝ) = (2 : ℝ) ^ (sh : ℤ) := by rw [pow2Nat_eq]; norm_cast
    have hexp : (pow2Nat sh : ℝ) / S_REAL *
          (2 : ℝ) ^ ((S_BITS : ℤ) - (sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ)) =
        1 / S_REAL ^ (2 * k) := by
      rw [hSk, hS, hpw, zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num)]
      have h2s : (2 : ℝ) ^ (S_BITS : ℤ) ≠ 0 := by positivity
      have h2sh : (2 : ℝ) ^ (sh : ℤ) ≠ 0 := by positivity
      have h2k : (2 : ℝ) ^ ((2 * k * S_BITS : Nat) : ℤ) ≠ 0 := by positivity
      field_simp [h2s, h2sh, h2k]
    apply le_of_eq; symm
    push_cast
    calc (x : ℝ) * (pow2Nat sh : ℝ) / S_REAL *
          (2 : ℝ) ^ ((S_BITS : ℤ) - (sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ))
        = (x : ℝ) * ((pow2Nat sh : ℝ) / S_REAL *
          (2 : ℝ) ^ ((S_BITS : ℤ) - (sh : ℤ) - ((2 * k * S_BITS : Nat) : ℤ))) := by ring
      _ = (x : ℝ) * (1 / S_REAL ^ (2 * k)) := by rw [hexp]
      _ = (x : ℝ) / S_REAL ^ (2 * k) := by ring

theorem mulNormPairLoS_eq (m1 : Nat) (e1 : Int) (m2 : Nat) (e2 : Int) :
    mulNormPairLoS m1 e1 m2 e2 = mulNormPairLo52 m1 e1 m2 e2 := by
  unfold mulNormPairLoS mulNormPairLo52; simp only [bNat_eq, bInt_eq]
  have h2 : TWO_S_NAT = 2 * S_NAT := rfl; rw [h2]

theorem mulNormPairHiS_eq (m1 : Nat) (e1 : Int) (m2 : Nat) (e2 : Int) :
    mulNormPairHiS m1 e1 m2 e2 = mulNormPairHi52 m1 e1 m2 e2 := by
  unfold mulNormPairHiS mulNormPairHi52; simp only [bNat_eq, bInt_eq]
  have h2 : TWO_S_NAT = 2 * S_NAT := rfl; rw [h2]


theorem shifted_mulF_eq {u z : Int} (hu : -(7 * S_INT) ≤ u ∧ u ≤ 7 * S_INT)
    (hz : -(S_INT + 512) ≤ z ∧ z ≤ S_INT + 512) :
    let uOff := (u + (U_OFF : Int)).toNat
    let zOff := (z + TWO_S_INT).toNat
    (((uOff * zOff) / S_NAT + MUL_BASE - 2 * uOff - U_MULT * zOff : Nat) : Int) =
      mulF u z + (U_OFF : Int) := by
  intro uOff zOff
  have hSval : S_INT = 4503599627370496 := rfl
  have hUval : (U_OFF : Int) = 8 * S_INT := by decide
  have hUM : (U_MULT : Int) = 8 := rfl
  have h2S : TWO_S_INT = 2 * S_INT := by decide
  have hMB : (MUL_BASE : Int) = 3 * (U_OFF : Int) := by decide
  have hSpos : (0 : Int) < S_INT := by decide
  have huOff : (uOff : Int) = u + (U_OFF : Int) := Int.toNat_of_nonneg (by omega)
  have hzOff : (zOff : Int) = z + TWO_S_INT := Int.toNat_of_nonneg (by omega)
  have hmulF : mulF u z = (u * z) / S_INT := by
    unfold mulF S_INT S_NAT; cases u * z <;> rfl
  have hprod : ((uOff * zOff : Nat) : Int) =
      u * z + (2 * u + (U_MULT : Int) * z + 2 * (U_OFF : Int)) * S_INT := by
    rw [Nat.cast_mul, huOff, hzOff, h2S, hUval, hUM]; ring
  have hdiv : (((uOff * zOff) / S_NAT : Nat) : Int) =
      (u * z) / S_INT + (2 * u + (U_MULT : Int) * z + 2 * (U_OFF : Int)) := by
    have h1 : (((uOff * zOff) / S_NAT : Nat) : Int) = ((uOff * zOff : Nat) : Int) / S_INT := rfl
    rw [h1, hprod, Int.add_mul_ediv_right _ _ hSpos.ne']
  have hdiv_lb : -(U_OFF : Int) ≤ (u * z) / S_INT := by
    have hlo : -((U_OFF : Int) * S_INT) ≤ u * z := by nlinarith [hu.1, hu.2, hz.1, hz.2, hUval, hSval]
    have h1 := Int.ediv_le_ediv hSpos hlo
    have h2 : (-((U_OFF : Int) * S_INT)) / S_INT = -(U_OFF : Int) := by
      rw [← Int.neg_mul, Int.mul_ediv_cancel _ hSpos.ne']
    linarith
  have hlin_id : (((uOff * zOff) / S_NAT : Nat) : Int) + (MUL_BASE : Int) -
      (2 * uOff : Nat) - (U_MULT * zOff : Nat) = (u * z) / S_INT + (U_OFF : Int) := by
    rw [hdiv, hMB, Nat.cast_mul, Nat.cast_mul, huOff, hzOff, h2S, hUval, hUM]; push_cast; ring
  have hge1 : 2 * uOff + U_MULT * zOff ≤ (uOff * zOff) / S_NAT + MUL_BASE := by omega
  have hsub : (((uOff * zOff) / S_NAT + MUL_BASE - 2 * uOff - U_MULT * zOff : Nat) : Int) =
      (((uOff * zOff) / S_NAT : Nat) : Int) + (MUL_BASE : Int) - (2 * uOff : Nat) - (U_MULT * zOff : Nat) := by
    omega
  rw [hsub, hlin_id, hmulF]

theorem avgMaxQuadHi52_sound {d0 d1 d2 : Int} {rHi r2Lo r2S : Nat} {r : ℝ}
    (hr_pos : 0 < r) (hr_lo : (r2Lo : ℝ) / S_REAL ≤ r ^ 2) (hr_hi : r ≤ (rHi : ℝ) / S_REAL)
    (hr2_hi : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    {g : ℝ → ℝ} (hg_int : IntervalIntegrable (fun s => max 0 (g s)) volume (-r) r)
    (hg_le : ∀ s ∈ Set.Icc (-r) r,
      g s ≤ (d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s + ((d2 : ℝ) / S_REAL) * s ^ 2) :
    (2 * r)⁻¹ * ∫ s in (-r)..r, max 0 (g s) ≤ (avgMaxQuadHi52 d0 d1 d2 rHi r2Lo r2S : ℝ) / S_REAL := by
  unfold avgMaxQuadHi52
  simp only [bNat_eq, bInt_eq]
  set d1r := (d1.natAbs * rHi + S_NAT - 1) / S_NAT + (rHi + S_NAT - 1) / S_NAT + 1
  set d2Pos := if d2 ≥ 0 then (d2.natAbs * r2S + S_NAT - 1) / S_NAT else 0
  set d2Neg := if d2 < 0 then (d2.natAbs * r2S + S_NAT - 1) / S_NAT else 0
  have hd1r_bd : ∀ s ∈ Set.Icc (-r) r, |((d1 : ℝ) / S_REAL) * s| ≤ (d1r : ℝ) / S_REAL := by
    intro s hs
    have habs : |s| ≤ (rHi : ℝ) / S_REAL := le_trans (abs_le.mpr hs) hr_hi
    have hd1_abs : |(d1 : ℝ)| = (d1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h1 : |((d1 : ℝ) / S_REAL) * s| ≤ ((d1.natAbs : ℝ) * (rHi : ℝ) / S_REAL) / S_REAL := by
      rw [abs_mul, abs_div, abs_of_pos S_REAL_pos, hd1_abs]
      have := mul_le_mul_of_nonneg_left habs (div_nonneg (Nat.cast_nonneg d1.natAbs) S_REAL_pos.le)
      linarith [show (d1.natAbs : ℝ) / S_REAL * ((rHi : ℝ) / S_REAL) =
        (d1.natAbs : ℝ) * (rHi : ℝ) / S_REAL / S_REAL by ring]
    have hceil : d1.natAbs * rHi ≤ ((d1.natAbs * rHi + S_NAT - 1) / S_NAT) * S_NAT := by
      have hdm := Nat.div_add_mod (d1.natAbs * rHi + S_NAT - 1) S_NAT
      have hlt := Nat.mod_lt (d1.natAbs * rHi + S_NAT - 1) (by decide : 0 < S_NAT)
      have hcm := Nat.mul_comm S_NAT ((d1.natAbs * rHi + S_NAT - 1) / S_NAT)
      omega
    have hc1 : ((d1.natAbs : ℝ) * (rHi : ℝ)) / S_REAL ≤ (((d1.natAbs * rHi + S_NAT - 1) / S_NAT : Nat) : ℝ) := by
      rw [div_le_iff₀ S_REAL_pos]
      have hR : ((d1.natAbs * rHi : Nat) : ℝ) ≤ ((((d1.natAbs * rHi + S_NAT - 1) / S_NAT) * S_NAT : Nat) : ℝ) := by
        exact_mod_cast hceil
      push_cast at hR; unfold S_REAL; linarith
    have hd1r_ge : (((d1.natAbs * rHi + S_NAT - 1) / S_NAT : Nat) : ℝ) ≤ (d1r : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1) :
        (d1.natAbs * rHi + S_NAT - 1) / S_NAT ≤ d1r)
    exact le_trans h1 (div_le_div_of_nonneg_right (le_trans hc1 hd1r_ge) S_REAL_pos.le)
  have hd2Pos_bd : ∀ s ∈ Set.Icc (-r) r, ((d2 : ℝ) / S_REAL) * s ^ 2 ≤ (d2Pos : ℝ) / S_REAL := by
    intro s hs
    have hs2 : s ^ 2 ≤ (r2S : ℝ) / S_REAL := le_trans (by nlinarith [hs.1, hs.2]) hr2_hi
    by_cases hge : d2 ≥ 0
    · simp only [d2Pos, hge, ↓reduceIte]
      have hd2_eq : (d2 : ℝ) = (d2.natAbs : ℝ) := by
        rw [← Int.cast_natCast]; congr 1; exact (Int.natAbs_of_nonneg hge).symm
      rw [hd2_eq]
      have hnat : d2.natAbs * r2S ≤ ((d2.natAbs * r2S + S_NAT - 1) / S_NAT) * S_NAT := by
        have hdm := Nat.div_add_mod (d2.natAbs * r2S + S_NAT - 1) S_NAT
        have hlt := Nat.mod_lt (d2.natAbs * r2S + S_NAT - 1) (by decide : 0 < S_NAT)
        have hcm := Nat.mul_comm S_NAT ((d2.natAbs * r2S + S_NAT - 1) / S_NAT)
        omega
      have hc : (d2.natAbs : ℝ) * (r2S : ℝ) / S_REAL ≤ (((d2.natAbs * r2S + S_NAT - 1) / S_NAT : Nat) : ℝ) := by
        rw [div_le_iff₀ S_REAL_pos]
        have hR : ((d2.natAbs * r2S : Nat) : ℝ) ≤ ((((d2.natAbs * r2S + S_NAT - 1) / S_NAT) * S_NAT : Nat) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hR; unfold S_REAL; linarith
      have h1 := mul_le_mul_of_nonneg_left hs2 (div_nonneg (Nat.cast_nonneg d2.natAbs) S_REAL_pos.le)
      have h2 := div_le_div_of_nonneg_right hc S_REAL_pos.le
      linarith [show (d2.natAbs : ℝ) / S_REAL * ((r2S : ℝ) / S_REAL) =
        (d2.natAbs : ℝ) * (r2S : ℝ) / S_REAL / S_REAL by ring]
    · simp only [d2Pos, hge, ↓reduceIte, Nat.cast_zero, zero_div]
      have hd2_le : (d2 : ℝ) ≤ 0 := by exact_mod_cast (show d2 ≤ 0 by omega)
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hd2_le S_REAL_pos.le) (sq_nonneg s)
  have hd2Neg_bd : ∀ s ∈ Set.Icc (-r) r, -((d2Neg : ℝ) / S_REAL) ≤ ((d2 : ℝ) / S_REAL) * s ^ 2 := by
    intro s hs
    have hs2 : s ^ 2 ≤ (r2S : ℝ) / S_REAL := le_trans (by nlinarith [hs.1, hs.2]) hr2_hi
    by_cases hlt : d2 < 0
    · simp only [d2Neg, hlt, ↓reduceIte]
      have hd2_eq : -(d2 : ℝ) = (d2.natAbs : ℝ) := by
        rw [← Int.cast_neg, ← Int.cast_natCast]; congr 1; omega
      have hnat : d2.natAbs * r2S ≤ ((d2.natAbs * r2S + S_NAT - 1) / S_NAT) * S_NAT := by
        have hdm := Nat.div_add_mod (d2.natAbs * r2S + S_NAT - 1) S_NAT
        have hm := Nat.mod_lt (d2.natAbs * r2S + S_NAT - 1) (by decide : 0 < S_NAT)
        have hcm := Nat.mul_comm S_NAT ((d2.natAbs * r2S + S_NAT - 1) / S_NAT)
        omega
      have hc : (d2.natAbs : ℝ) * (r2S : ℝ) / S_REAL ≤ (((d2.natAbs * r2S + S_NAT - 1) / S_NAT : Nat) : ℝ) := by
        rw [div_le_iff₀ S_REAL_pos]
        have hR : ((d2.natAbs * r2S : Nat) : ℝ) ≤ ((((d2.natAbs * r2S + S_NAT - 1) / S_NAT) * S_NAT : Nat) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hR; unfold S_REAL; linarith
      have h1 := mul_le_mul_of_nonneg_left hs2 (div_nonneg (Nat.cast_nonneg d2.natAbs) S_REAL_pos.le)
      have h2 := div_le_div_of_nonneg_right hc S_REAL_pos.le
      have h3 : -((d2 : ℝ) / S_REAL * s ^ 2) = (d2.natAbs : ℝ) / S_REAL * s ^ 2 := by rw [← hd2_eq]; ring
      linarith [show (d2.natAbs : ℝ) / S_REAL * ((r2S : ℝ) / S_REAL) =
        (d2.natAbs : ℝ) * (r2S : ℝ) / S_REAL / S_REAL by ring]
    · simp only [d2Neg, hlt, ↓reduceIte, Nat.cast_zero, zero_div, neg_zero]
      have hd2_ge : 0 ≤ (d2 : ℝ) := by exact_mod_cast (show 0 ≤ d2 by omega)
      exact mul_nonneg (div_nonneg hd2_ge S_REAL_pos.le) (sq_nonneg s)
  by_cases hzero : d0 + Int.ofNat d1r + Int.ofNat d2Pos ≤ 0
  · simp only [hzero, ↓reduceIte]
    have hpt : ∀ s ∈ Set.Icc (-r) r, max 0 (g s) ≤ 0 := by
      intro s hs
      have hg := hg_le s hs; have h1 := hd1r_bd s hs; have h2 := hd2Pos_bd s hs
      have hle_sum : (d0 : ℝ) / S_REAL + (d1r : ℝ) / S_REAL + (d2Pos : ℝ) / S_REAL ≤ 0 := by
        have hI : ((d0 + Int.ofNat d1r + Int.ofNat d2Pos : Int) : ℝ) ≤ 0 := by exact_mod_cast hzero
        simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast] at hI
        rw [← add_div, ← add_div]; exact div_nonpos_of_nonpos_of_nonneg hI S_REAL_pos.le
      have h3 : ((d1 : ℝ) / S_REAL) * s ≤ |((d1 : ℝ) / S_REAL) * s| := le_abs_self _
      exact max_le le_rfl (by linarith)
    have hint : ∫ s in (-r)..r, max 0 (g s) ≤ ∫ _ in (-r)..r, (0 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) hg_int (continuous_const.intervalIntegrable _ _) hpt
    simp only [intervalIntegral.integral_zero] at hint
    have hmul := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by positivity : 0 ≤ 2 * r)) hint
    simpa using hmul
  · simp only [hzero, ↓reduceIte]
    by_cases hpos : d0 - Int.ofNat d1r - Int.ofNat d2Neg ≥ 0
    · simp only [hpos, ↓reduceIte]
      set p : ℝ → ℝ := fun s => (d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s + ((d2 : ℝ) / S_REAL) * s ^ 2
      have hp_nn : ∀ s ∈ Set.Icc (-r) r, 0 ≤ p s := by
        intro s hs
        have h1 := hd1r_bd s hs; have h2 := hd2Neg_bd s hs
        have hge_sum : 0 ≤ (d0 : ℝ) / S_REAL - (d1r : ℝ) / S_REAL - (d2Neg : ℝ) / S_REAL := by
          have hI : (0 : ℝ) ≤ ((d0 - Int.ofNat d1r - Int.ofNat d2Neg : Int) : ℝ) := by exact_mod_cast hpos
          simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast] at hI
          rw [← sub_div, ← sub_div]; exact div_nonneg hI S_REAL_pos.le
        have h3 : -|((d1 : ℝ) / S_REAL) * s| ≤ ((d1 : ℝ) / S_REAL) * s := neg_abs_le _
        dsimp only [p]; linarith
      have hpt : ∀ s ∈ Set.Icc (-r) r, max 0 (g s) ≤ p s := fun s hs => max_le (hp_nn s hs) (hg_le s hs)
      have hp_int : IntervalIntegrable p volume (-r) r :=
        ((continuous_const.add (continuous_const.mul continuous_id)).add
          (continuous_const.mul (continuous_pow 2))).intervalIntegrable (-r) r
      have hint_le : ∫ s in (-r)..r, max 0 (g s) ≤ ∫ s in (-r)..r, p s :=
        intervalIntegral.integral_mono_on (by linarith) hg_int hp_int hpt
      have hp_val : ∫ s in (-r)..r, p s = (2 * r) * ((d0 : ℝ) / S_REAL + ((d2 : ℝ) / S_REAL) * (r ^ 2 / 3)) := by
        have hF : ∀ s ∈ Set.uIcc (-r) r,
            HasDerivAt (fun x : ℝ => ((d0 : ℝ) / S_REAL) * x + ((d1 : ℝ) / S_REAL) * (x ^ 2 / 2) +
              ((d2 : ℝ) / S_REAL) * (x ^ 3 / 3)) (p s) s := by
          intro s _
          have h1 : HasDerivAt (fun x : ℝ => ((d0 : ℝ) / S_REAL) * x) ((d0 : ℝ) / S_REAL) s := by
            simpa using (hasDerivAt_id s).const_mul ((d0 : ℝ) / S_REAL)
          have h2 : HasDerivAt (fun x : ℝ => ((d1 : ℝ) / S_REAL) * (x ^ 2 / 2)) (((d1 : ℝ) / S_REAL) * s) s := by
            convert ((hasDerivAt_pow 2 s).div_const 2).const_mul ((d1 : ℝ) / S_REAL) using 1; ring
          have h3 : HasDerivAt (fun x : ℝ => ((d2 : ℝ) / S_REAL) * (x ^ 3 / 3)) (((d2 : ℝ) / S_REAL) * s ^ 2) s := by
            convert ((hasDerivAt_pow 3 s).div_const 3).const_mul ((d2 : ℝ) / S_REAL) using 1; ring
          exact (h1.add h2).add h3
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hp_int
        rw [heq]; ring
      have havg : (2 * r)⁻¹ * ∫ s in (-r)..r, max 0 (g s) ≤ (d0 : ℝ) / S_REAL + ((d2 : ℝ) / S_REAL) * (r ^ 2 / 3) := by
        have h1 := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity : 0 ≤ 2 * r))
        rw [hp_val, inv_mul_cancel_left₀ (by positivity : 2 * r ≠ 0)] at h1
        exact h1
      set qAvg : Int := if d2 ≥ 0 then divCeilInt (d2 * Int.ofNat r2S) (3 * S_NAT)
        else -(Int.ofNat ((d2.natAbs * r2Lo) / (3 * S_NAT)))
      have hqAvg : ((d2 : ℝ) / S_REAL) * (r ^ 2 / 3) ≤ (qAvg : ℝ) / S_REAL := by
        have h3Spos : (0 : ℝ) < 3 * S_REAL := by have := S_REAL_pos; linarith
        by_cases hge : d2 ≥ 0
        · simp only [qAvg, hge, ↓reduceIte]
          have hd2_nn : 0 ≤ (d2 : ℝ) := by exact_mod_cast hge
          have h1 : ((d2 : ℝ) / S_REAL) * (r ^ 2 / 3) ≤ ((d2 : ℝ) * (r2S : ℝ) / (3 * S_REAL)) / S_REAL := by
            have hr3 : r ^ 2 / 3 ≤ ((r2S : ℝ) / S_REAL) / 3 := div_le_div_of_nonneg_right hr2_hi (by norm_num)
            have hm := mul_le_mul_of_nonneg_left hr3 (div_nonneg hd2_nn S_REAL_pos.le)
            linarith [show (d2 : ℝ) / S_REAL * ((r2S : ℝ) / S_REAL / 3) =
              (d2 : ℝ) * (r2S : ℝ) / (3 * S_REAL) / S_REAL by ring]
          have hcl := real_le_divCeilInt (d2 * Int.ofNat r2S) (by decide : 0 < 3 * S_NAT)
          have hclR : ((d2 : ℝ) * (r2S : ℝ)) / (3 * S_REAL) ≤ (divCeilInt (d2 * Int.ofNat r2S) (3 * S_NAT) : ℝ) := by
            have h1' : ((d2 * Int.ofNat r2S : Int) : ℝ) / ((3 * S_NAT : Nat) : ℝ) =
                ((d2 : ℝ) * (r2S : ℝ)) / (3 * S_REAL) := by
              simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
              unfold S_REAL; ring
            linarith
          exact le_trans h1 (div_le_div_of_nonneg_right hclR S_REAL_pos.le)
        · simp only [qAvg, hge, ↓reduceIte]
          have hd2_neg : -(d2 : ℝ) = (d2.natAbs : ℝ) := by
            rw [← Int.cast_neg, ← Int.cast_natCast]; congr 1; omega
          have hdiv : (((d2.natAbs * r2Lo) / (3 * S_NAT) : Nat) : ℝ) * (3 * S_REAL) ≤ (d2.natAbs : ℝ) * (r2Lo : ℝ) := by
            have hR : ((((d2.natAbs * r2Lo) / (3 * S_NAT)) * (3 * S_NAT) : Nat) : ℝ) ≤ ((d2.natAbs * r2Lo : Nat) : ℝ) := by
              exact_mod_cast Nat.div_mul_le_self (d2.natAbs * r2Lo) (3 * S_NAT)
            push_cast at hR; unfold S_REAL; linarith
          have hfl : (((d2.natAbs * r2Lo) / (3 * S_NAT) : Nat) : ℝ) ≤ (d2.natAbs : ℝ) * (r2Lo : ℝ) / (3 * S_REAL) := by
            rwa [le_div_iff₀ h3Spos]
          have h1 : (d2.natAbs : ℝ) * (r2Lo : ℝ) / (3 * S_REAL) / S_REAL ≤ (d2.natAbs : ℝ) / S_REAL * (r ^ 2 / 3) := by
            have hr3 : (r2Lo : ℝ) / S_REAL / 3 ≤ r ^ 2 / 3 := div_le_div_of_nonneg_right hr_lo (by norm_num)
            have hm := mul_le_mul_of_nonneg_left hr3 (div_nonneg (Nat.cast_nonneg d2.natAbs) S_REAL_pos.le)
            linarith [show (d2.natAbs : ℝ) / S_REAL * ((r2Lo : ℝ) / S_REAL / 3) =
              (d2.natAbs : ℝ) * (r2Lo : ℝ) / (3 * S_REAL) / S_REAL by ring]
          have h2 := div_le_div_of_nonneg_right hfl S_REAL_pos.le
          have h3 : ((-(Int.ofNat ((d2.natAbs * r2Lo) / (3 * S_NAT))) : Int) : ℝ) / S_REAL =
              -((((d2.natAbs * r2Lo) / (3 * S_NAT) : Nat) : ℝ) / S_REAL) := by
            simp only [Int.cast_neg, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
          rw [h3]
          have h4 : ((d2 : ℝ) / S_REAL) * (r ^ 2 / 3) = -((d2.natAbs : ℝ) / S_REAL * (r ^ 2 / 3)) := by
            rw [← hd2_neg]; ring
          linarith
      have hval_le : (2 * r)⁻¹ * ∫ s in (-r)..r, max 0 (g s) ≤ ((d0 + qAvg : Int) : ℝ) / S_REAL := by
        push_cast; rw [add_div]; linarith
      change (2 * r)⁻¹ * ∫ s in (-r)..r, max 0 (g s) ≤ ((if d0 + qAvg ≥ 0 then d0 + qAvg else 0 : Int) : ℝ) / S_REAL
      by_cases hv : d0 + qAvg ≥ 0
      · simp only [hv, ↓reduceIte]; exact hval_le
      · simp only [hv, ↓reduceIte, Int.cast_zero, zero_div]
        have hneg : ((d0 + qAvg : Int) : ℝ) ≤ 0 := by exact_mod_cast (show d0 + qAvg ≤ 0 by omega)
        exact le_trans hval_le (div_nonpos_of_nonpos_of_nonneg hneg S_REAL_pos.le)
    · simp only [hpos, ↓reduceIte]
      have hpt : ∀ s ∈ Set.Icc (-r) r,
          max 0 (g s) ≤ max 0 (((d0 + Int.ofNat d2Pos : Int) : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s) := by
        intro s hs
        have hg := hg_le s hs; have hd2 := hd2Pos_bd s hs
        have hcast : ((d0 + Int.ofNat d2Pos : Int) : ℝ) / S_REAL = (d0 : ℝ) / S_REAL + (d2Pos : ℝ) / S_REAL := by
          simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast]; rw [add_div]
        exact max_le_max_left 0 (by linarith)
      have hlin_int : IntervalIntegrable
          (fun s => max 0 (((d0 + Int.ofNat d2Pos : Int) : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s)) volume (-r) r :=
        (continuous_const.max (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable (-r) r
      have hint_le : ∫ s in (-r)..r, max 0 (g s) ≤
          ∫ s in (-r)..r, max 0 (((d0 + Int.ofNat d2Pos : Int) : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s) :=
        intervalIntegral.integral_mono_on (by linarith) hg_int hlin_int hpt
      have hbr_le_R : |(d1 : ℝ) / S_REAL| * r ≤ (d1r : ℝ) / S_REAL := by
        have h1 := hd1r_bd r ⟨by linarith, le_rfl⟩
        rwa [abs_mul, abs_of_pos hr_pos] at h1
      exact le_trans (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity : 0 ≤ 2 * r)))
        (avgMaxLinHi52_aux (d0 + Int.ofNat d2Pos) d1 d1r hr_pos hbr_le_R)

end ZhangZagierC82aUB
