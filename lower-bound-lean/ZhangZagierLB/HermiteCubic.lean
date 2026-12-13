module

public import Mathlib.Analysis.Calculus.MeanValue
public import ZhangZagierLB.EssentialMinReduction
public import ZhangZagierLB.LogSound
public import ZhangZagierLB.TrigSound


@[expose] public section

namespace ZhangZagierC82a

open Real

noncomputable def hermiteCubic (a b y0 y1 d0 d1 t : ℝ) : ℝ :=
  let h := b - a
  let u := (t - (a + b) / 2) / h
  let g0 := (y0 + y1) / 2 + h * (d0 - d1) / 8
  let g1 := 3 * (y1 - y0) / 2 - h * (d0 + d1) / 4
  let g2 := h * (d1 - d0) / 2
  let g3 := 2 * (y0 - y1) + h * (d0 + d1)
  g0 + g1 * u + g2 * u ^ 2 + g3 * u ^ 3

noncomputable def hermiteCubicD1 (a b y0 y1 d0 d1 t : ℝ) : ℝ :=
  let h := b - a
  let u := (t - (a + b) / 2) / h
  let g1 := 3 * (y1 - y0) / 2 - h * (d0 + d1) / 4
  let g2 := h * (d1 - d0) / 2
  let g3 := 2 * (y0 - y1) + h * (d0 + d1)
  (g1 + 2 * g2 * u + 3 * g3 * u ^ 2) / h

noncomputable def hermiteCubicD2 (a b y0 y1 d0 d1 t : ℝ) : ℝ :=
  let h := b - a
  let u := (t - (a + b) / 2) / h
  let g2 := h * (d1 - d0) / 2
  let g3 := 2 * (y0 - y1) + h * (d0 + d1)
  (2 * g2 + 6 * g3 * u) / h ^ 2

noncomputable def hermiteCubicD3 (a b y0 y1 d0 d1 : ℝ) : ℝ :=
  let h := b - a
  let g3 := 2 * (y0 - y1) + h * (d0 + d1)
  6 * g3 / h ^ 3

theorem hermiteCubic_left {a b : ℝ} (hab : a < b) (y0 y1 d0 d1 : ℝ) :
    hermiteCubic a b y0 y1 d0 d1 a = y0 := by
  unfold hermiteCubic
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only
  rw [show (a - (a + b) / 2) / (b - a) = -(1 / 2 : ℝ) by field_simp [hne]; ring]; ring

theorem hermiteCubic_right {a b : ℝ} (hab : a < b) (y0 y1 d0 d1 : ℝ) :
    hermiteCubic a b y0 y1 d0 d1 b = y1 := by
  unfold hermiteCubic
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only
  rw [show (b - (a + b) / 2) / (b - a) = (1 / 2 : ℝ) by field_simp [hne]; ring]; ring

theorem hermiteCubicD1_left {a b : ℝ} (hab : a < b) (y0 y1 d0 d1 : ℝ) :
    hermiteCubicD1 a b y0 y1 d0 d1 a = d0 := by
  unfold hermiteCubicD1
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only
  rw [show (a - (a + b) / 2) / (b - a) = -(1 / 2 : ℝ) by field_simp [hne]; ring]
  field_simp [hne]; ring

theorem hermiteCubicD1_right {a b : ℝ} (hab : a < b) (y0 y1 d0 d1 : ℝ) :
    hermiteCubicD1 a b y0 y1 d0 d1 b = d1 := by
  unfold hermiteCubicD1
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only
  rw [show (b - (a + b) / 2) / (b - a) = (1 / 2 : ℝ) by field_simp [hne]; ring]
  field_simp [hne]; ring

theorem hasDerivAt_hermiteCubic {a b : ℝ} (hab : a < b) (y0 y1 d0 d1 t : ℝ) :
    HasDerivAt (hermiteCubic a b y0 y1 d0 d1) (hermiteCubicD1 a b y0 y1 d0 d1 t) t := by
  unfold hermiteCubic hermiteCubicD1
  dsimp only
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  set h := b - a
  set g0 := (y0 + y1) / 2 + h * (d0 - d1) / 8
  set g1 := 3 * (y1 - y0) / 2 - h * (d0 + d1) / 4
  set g2 := h * (d1 - d0) / 2
  set g3 := 2 * (y0 - y1) + h * (d0 + d1)
  have hu : HasDerivAt (fun x : ℝ => (x - (a + b) / 2) / h) (1 / h) t := by
    convert ((hasDerivAt_id' t).sub_const ((a + b) / 2)).div_const h using 1
  convert (((hu.const_mul g1).const_add g0).add ((hu.pow 2).const_mul g2)).add
    ((hu.pow 3).const_mul g3) using 1
  simp only [Nat.reduceSub, pow_one]; field_simp [hne]; ring

theorem hasDerivAt_hermiteCubicD1 {a b : ℝ} (hab : a < b) (y0 y1 d0 d1 t : ℝ) :
    HasDerivAt (hermiteCubicD1 a b y0 y1 d0 d1) (hermiteCubicD2 a b y0 y1 d0 d1 t) t := by
  unfold hermiteCubicD1 hermiteCubicD2
  dsimp only
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  set h := b - a
  set g1 := 3 * (y1 - y0) / 2 - h * (d0 + d1) / 4
  set g2 := h * (d1 - d0) / 2
  set g3 := 2 * (y0 - y1) + h * (d0 + d1)
  have hu : HasDerivAt (fun x : ℝ => (x - (a + b) / 2) / h) (1 / h) t := by
    convert ((hasDerivAt_id' t).sub_const ((a + b) / 2)).div_const h using 1
  convert ((((hu.const_mul (2 * g2)).const_add g1).add ((hu.pow 2).const_mul (3 * g3))).div_const h) using 1
  simp only [Nat.reduceSub, pow_one]; field_simp [hne]; ring

theorem hasDerivAt_hermiteCubicD2 {a b : ℝ} (hab : a < b) (y0 y1 d0 d1 t : ℝ) :
    HasDerivAt (hermiteCubicD2 a b y0 y1 d0 d1) (hermiteCubicD3 a b y0 y1 d0 d1) t := by
  unfold hermiteCubicD2 hermiteCubicD3
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  set h := b - a
  set g2 := h * (d1 - d0) / 2
  set g3 := 2 * (y0 - y1) + h * (d0 + d1)
  have hu : HasDerivAt (fun x : ℝ => (x - (a + b) / 2) / h) (1 / h) t := by
    convert ((hasDerivAt_id' t).sub_const ((a + b) / 2)).div_const h using 1
  convert ((hu.const_mul (6 * g3)).const_add (2 * g2)).div_const (h ^ 2) using 1
  field_simp [hne]; ring

theorem hermite_remainder {a b M₄ : ℝ} (hab : a < b) (hM : 0 ≤ M₄)
    {f f1 f2 f3 f4 : ℝ → ℝ}
    (hd1 : ∀ x ∈ Set.Icc a b, HasDerivAt f (f1 x) x)
    (hd2 : ∀ x ∈ Set.Icc a b, HasDerivAt f1 (f2 x) x)
    (hd3 : ∀ x ∈ Set.Icc a b, HasDerivAt f2 (f3 x) x)
    (hd4 : ∀ x ∈ Set.Icc a b, HasDerivAt f3 (f4 x) x)
    (hb4 : ∀ x ∈ Set.Ioo a b, |f4 x| ≤ M₄)
    {t : ℝ} (ht1 : a ≤ t) (ht2 : t ≤ b) :
    |f t - hermiteCubic a b (f a) (f b) (f1 a) (f1 b) t| ≤ M₄ * (b - a) ^ 4 / 384 := by
  by_cases hta : t = a
  · subst hta; rw [hermiteCubic_left hab, sub_self, abs_zero]
    exact div_nonneg (mul_nonneg hM (pow_nonneg (sub_pos.mpr hab).le 4)) (by norm_num)
  by_cases htb : t = b
  · subst htb; rw [hermiteCubic_right hab, sub_self, abs_zero]
    exact div_nonneg (mul_nonneg hM (pow_nonneg (sub_pos.mpr hab).le 4)) (by norm_num)
  have hta' : a < t := lt_of_le_of_ne ht1 (Ne.symm hta)
  have htb' : t < b := lt_of_le_of_ne ht2 htb
  set w : ℝ → ℝ := fun x => (x - a) ^ 2 * (b - x) ^ 2
  have hwtPos : 0 < w t := mul_pos (sq_pos_of_pos (sub_pos.mpr hta')) (sq_pos_of_pos (sub_pos.mpr htb'))
  set K : ℝ := (f t - hermiteCubic a b (f a) (f b) (f1 a) (f1 b) t) / w t
  let w1 : ℝ → ℝ := fun x => 2 * (x - a) * (b - x) * (a + b - 2 * x)
  let w2 : ℝ → ℝ := fun x => 2 * ((b - x) ^ 2 - 4 * (x - a) * (b - x) + (x - a) ^ 2)
  let w3 : ℝ → ℝ := fun x => 12 * (2 * x - a - b)
  have hw1 : ∀ x, HasDerivAt w (w1 x) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => (u - a) ^ 2) (2 * (x - a)) x := by
      convert ((hasDerivAt_id' x).sub_const a).pow 2 using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => (b - u) ^ 2) (-2 * (b - x)) x := by
      convert ((hasDerivAt_id' x).const_sub b).pow 2 using 1; ring
    convert h1.mul h2 using 1; dsimp [w1]; ring
  have hw2 : ∀ x, HasDerivAt w1 (w2 x) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => 2 * (u - a)) 2 x := by
      convert ((hasDerivAt_id' x).sub_const a).const_mul 2 using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => b - u) (-1) x := by simpa using (hasDerivAt_id' x).const_sub b
    have h3 : HasDerivAt (fun u : ℝ => a + b - 2 * u) (-2) x := by
      convert ((hasDerivAt_id' x).const_mul 2).const_sub (a + b) using 1; ring
    convert (h1.mul h2).mul h3 using 1; dsimp [w2]; ring
  have hw3 : ∀ x, HasDerivAt w2 (w3 x) x := fun x => by
    have h1 : HasDerivAt (fun u : ℝ => (b - u) ^ 2) (-2 * (b - x)) x := by
      convert ((hasDerivAt_id' x).const_sub b).pow 2 using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => 4 * (u - a) * (b - u)) (4 * (b - x) - 4 * (x - a)) x := by
      have ha' : HasDerivAt (fun u : ℝ => 4 * (u - a)) 4 x := by
        convert ((hasDerivAt_id' x).sub_const a).const_mul 4 using 1; ring
      have hb' : HasDerivAt (fun u : ℝ => b - u) (-1) x := by simpa using (hasDerivAt_id' x).const_sub b
      convert ha'.mul hb' using 1; ring
    have h3 : HasDerivAt (fun u : ℝ => (u - a) ^ 2) (2 * (x - a)) x := by
      convert ((hasDerivAt_id' x).sub_const a).pow 2 using 1; ring
    convert ((h1.sub h2).add h3).const_mul 2 using 1; dsimp [w3]; ring
  have hw4 : ∀ x, HasDerivAt w3 24 x := fun x => by
    convert ((((hasDerivAt_id' x).const_mul 2).sub_const a).sub_const b).const_mul 12 using 1; ring
  let φ : ℝ → ℝ := fun x => f x - hermiteCubic a b (f a) (f b) (f1 a) (f1 b) x - K * w x
  let φ1 : ℝ → ℝ := fun x => f1 x - hermiteCubicD1 a b (f a) (f b) (f1 a) (f1 b) x - K * w1 x
  let φ2 : ℝ → ℝ := fun x => f2 x - hermiteCubicD2 a b (f a) (f b) (f1 a) (f1 b) x - K * w2 x
  let φ3 : ℝ → ℝ := fun x => f3 x - hermiteCubicD3 a b (f a) (f b) (f1 a) (f1 b) - K * w3 x
  have hφ1 : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ1 x) x := fun x hx =>
    ((hd1 x hx).sub (hasDerivAt_hermiteCubic hab _ _ _ _ x)).sub ((hw1 x).const_mul K)
  have hφ2 : ∀ x ∈ Set.Icc a b, HasDerivAt φ1 (φ2 x) x := fun x hx =>
    ((hd2 x hx).sub (hasDerivAt_hermiteCubicD1 hab _ _ _ _ x)).sub ((hw2 x).const_mul K)
  have hφ3 : ∀ x ∈ Set.Icc a b, HasDerivAt φ2 (φ3 x) x := fun x hx =>
    ((hd3 x hx).sub (hasDerivAt_hermiteCubicD2 hab _ _ _ _ x)).sub ((hw3 x).const_mul K)
  have hφ4 : ∀ x ∈ Set.Icc a b, HasDerivAt φ3 (f4 x - 24 * K) x := fun x hx => by
    convert ((hd4 x hx).sub (hasDerivAt_const x _)).sub ((hw4 x).const_mul K) using 1; ring
  have hrolle : ∀ (g g' : ℝ → ℝ) (u v : ℝ), a ≤ u → u < v → v ≤ b →
      (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) → g u = 0 → g v = 0 →
      ∃ c ∈ Set.Ioo u v, g' c = 0 := by
    intro g g' u v hau huv hvb hdg hgu hgv
    have hcont : ContinuousOn g (Set.Icc u v) :=
      fun x hx => (hdg x ⟨le_trans hau hx.1, le_trans hx.2 hvb⟩).continuousAt.continuousWithinAt
    rcases exists_deriv_eq_zero huv hcont (by rw [hgu, hgv]) with ⟨c, hc, hdc⟩
    exact ⟨c, hc, by rwa [(hdg c ⟨le_trans hau hc.1.le, le_trans hc.2.le hvb⟩).deriv] at hdc⟩
  have hφa : φ a = 0 := by simp [φ, hermiteCubic_left hab, w]
  have hφb : φ b = 0 := by simp [φ, hermiteCubic_right hab, w]
  have hφt : φ t = 0 := by simp only [φ, K]; rw [div_mul_cancel₀ _ hwtPos.ne', sub_self]
  have hφ1a : φ1 a = 0 := by simp [φ1, hermiteCubicD1_left hab, w1]
  have hφ1b : φ1 b = 0 := by simp [φ1, hermiteCubicD1_right hab, w1]
  rcases hrolle φ φ1 a t le_rfl hta' htb'.le hφ1 hφa hφt with ⟨c1, hc1, hφ1c1⟩
  rcases hrolle φ φ1 t b hta'.le htb' le_rfl hφ1 hφt hφb with ⟨c2, hc2, hφ1c2⟩
  rcases hrolle φ1 φ2 a c1 le_rfl hc1.1 (le_trans hc1.2.le htb'.le) hφ2 hφ1a hφ1c1 with ⟨d1, hd1', hφ2d1⟩
  rcases hrolle φ1 φ2 c1 c2 hc1.1.le (lt_trans hc1.2 hc2.1) hc2.2.le hφ2 hφ1c1 hφ1c2 with ⟨d2, hd2', hφ2d2⟩
  rcases hrolle φ1 φ2 c2 b (le_trans hta'.le hc2.1.le) hc2.2 le_rfl hφ2 hφ1c2 hφ1b with ⟨d3, hd3', hφ2d3⟩
  rcases hrolle φ2 φ3 d1 d2 hd1'.1.le (lt_trans hd1'.2 hd2'.1) (le_trans hd2'.2.le hc2.2.le) hφ3 hφ2d1 hφ2d2 with ⟨e1, he1, hφ3e1⟩
  rcases hrolle φ2 φ3 d2 d3 (le_trans hc1.1.le hd2'.1.le) (lt_trans hd2'.2 hd3'.1) hd3'.2.le hφ3 hφ2d2 hφ2d3 with ⟨e2, he2, hφ3e2⟩
  rcases hrolle φ3 (fun x => f4 x - 24 * K) e1 e2 (le_trans hd1'.1.le he1.1.le) (lt_trans he1.2 he2.1)
    (le_trans he2.2.le hd3'.2.le) hφ4 hφ3e1 hφ3e2 with ⟨ξ, hξ, hξ0⟩
  have hξMem : ξ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_lt (le_trans hd1'.1.le he1.1.le) hξ.1, lt_of_lt_of_le hξ.2 (le_trans he2.2.le hd3'.2.le)⟩
  have hKabs : |K| ≤ M₄ / 24 := by
    rw [show K = f4 ξ / 24 by linarith, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    exact div_le_div_of_nonneg_right (hb4 ξ hξMem) (by norm_num)
  have hwLe : w t ≤ (b - a) ^ 4 / 16 := by
    have ham : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
      have hid : (b - a) ^ 2 - 4 * ((t - a) * (b - t)) = ((t - a) - (b - t)) ^ 2 := by ring
      linarith [sq_nonneg ((t - a) - (b - t))]
    have hnn : 0 ≤ (t - a) * (b - t) := mul_nonneg (sub_pos.mpr hta').le (sub_pos.mpr htb').le
    rw [show w t = ((t - a) * (b - t)) ^ 2 by dsimp [w]; ring]
    have hpow := pow_le_pow_left₀ hnn ham 2
    linarith [show ((b - a) ^ 2 / 4) ^ 2 = (b - a) ^ 4 / 16 by ring]
  rw [show f t - hermiteCubic a b (f a) (f b) (f1 a) (f1 b) t = K * w t by
    dsimp [K]; exact (div_mul_cancel₀ _ hwtPos.ne').symm, abs_mul, abs_of_pos hwtPos]
  calc |K| * w t ≤ (M₄ / 24) * ((b - a) ^ 4 / 16) :=
        mul_le_mul hKabs hwLe hwtPos.le (div_nonneg hM (by norm_num))
    _ = M₄ * (b - a) ^ 4 / 384 := by ring

end ZhangZagierC82a
