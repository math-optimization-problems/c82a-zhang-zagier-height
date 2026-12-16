module

public import ZhangZagierLB.CertPolys
public import ZhangZagierLB.EvalNodeMainB

@[expose] public section

namespace ZhangZagierC82a

open Real Complex Polynomial


noncomputable def evalCubic (st : CubicState) (u : ℝ) : ℝ :=
  ((st.g0 : ℝ) + (st.g1 : ℝ) * u + (st.g2 : ℝ) * u ^ 2 + (st.g3 : ℝ) * u ^ 3 - (st.rem : ℝ)) / S_REAL

theorem fpMulLo_le_real (a b : Int) :
    (fpMulLo a b : ℝ) / S_REAL ≤ ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) := by
  have hS := S_REAL_pos
  have h1 := divScaleFloor_le_real (a * b)
  push_cast at h1
  have h2 := (div_le_div_iff_of_pos_right hS).mpr h1
  have hmul : ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) = ((a : ℝ) * (b : ℝ)) / S_REAL / S_REAL := by field_simp [hS.ne']
  unfold fpMulLo; linarith

theorem fpMulLo_ge_real_sub (a b : Int) :
    ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) - 1 / S_REAL ≤ (fpMulLo a b : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have h1 := real_lt_divScaleFloor_add_one (a * b)
  push_cast at h1
  have h2 := (div_lt_div_iff_of_pos_right hS).mpr h1
  have hmul : ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) = ((a : ℝ) * (b : ℝ)) / S_REAL / S_REAL := by field_simp [hS.ne']
  rw [add_div] at h2; unfold fpMulLo; linarith

theorem real_le_fpMulHi (a b : Int) :
    ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) ≤ (fpMulHi a b : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have h1 := real_le_divScaleCeil (a * b)
  push_cast at h1
  have h2 := (div_le_div_iff_of_pos_right hS).mpr h1
  have hmul : ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) = ((a : ℝ) * (b : ℝ)) / S_REAL / S_REAL := by field_simp [hS.ne']
  unfold fpMulHi; linarith

theorem fpMulHi_le_real_add (a b : Int) :
    (fpMulHi a b : ℝ) / S_REAL ≤ ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) + 1 / S_REAL := by
  have hS := S_REAL_pos
  unfold fpMulHi divScaleCeil
  have h1 := real_lt_divScaleFloor_add_one (-(a * b))
  push_cast at h1 ⊢; rw [neg_div] at h1
  have h2 := (div_lt_div_iff_of_pos_right hS).mpr
    (show (-(divScaleFloor (-(a * b)) : ℝ)) < ((a : ℝ) * (b : ℝ)) / S_REAL + 1 by linarith)
  have hmul : ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) = ((a : ℝ) * (b : ℝ)) / S_REAL / S_REAL := by field_simp [hS.ne']
  rw [add_div] at h2; linarith

theorem intAbs_cast (x : Int) : (intAbs x : ℝ) = |(x : ℝ)| := by
  unfold intAbs; rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]

theorem intDivFloor_le_S (a : Int) {b : Nat} (hb : 0 < b) :
    (intDivFloor a b : ℝ) / S_REAL ≤ ((a : ℝ) / S_REAL) / (b : ℝ) := by
  have h := (div_le_div_iff_of_pos_right S_REAL_pos).mpr (intDivFloor_le_real a hb)
  rwa [div_right_comm] at h

theorem intDivFloor_ge_S_sub (a : Int) {b : Nat} (hb : 0 < b) :
    ((a : ℝ) / S_REAL) / (b : ℝ) - 1 / S_REAL ≤ (intDivFloor a b : ℝ) / S_REAL := by
  have h := (abs_le.mp (intDivFloor_approx_real a hb)).1
  have heq : (a : ℝ) / ((b : ℝ) * S_REAL) = ((a : ℝ) / S_REAL) / (b : ℝ) := by ring
  linarith

theorem real_le_intDivCeil_S (a : Int) {b : Nat} (hb : 0 < b) :
    ((a : ℝ) / S_REAL) / (b : ℝ) ≤ (intDivCeil a b : ℝ) / S_REAL := by
  have h := (div_le_div_iff_of_pos_right S_REAL_pos).mpr (real_le_intDivCeil a hb)
  rwa [div_right_comm] at h

theorem intDivCeil_le_S_add (a : Int) {b : Nat} (hb : 0 < b) :
    (intDivCeil a b : ℝ) / S_REAL ≤ ((a : ℝ) / S_REAL) / (b : ℝ) + 1 / S_REAL := by
  have hS := S_REAL_pos
  unfold intDivCeil
  have hsp := intDivFloor_bounds (-a) hb
  have h2 : ((-a : Int) : ℝ) < (((intDivFloor (-a) b + 1) * (b : Int) : Int) : ℝ) := by exact_mod_cast hsp.2
  push_cast at h2
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h3 : -(intDivFloor (-a) b : ℝ) < (a : ℝ) / (b : ℝ) + 1 := by
    rw [show (a : ℝ) / (b : ℝ) + 1 = ((a : ℝ) + (b : ℝ)) / (b : ℝ) by field_simp [hbR.ne'], lt_div_iff₀ hbR]; linarith
  have h4 := (div_lt_div_iff_of_pos_right hS).mpr h3
  rw [add_div, div_right_comm] at h4; push_cast; linarith

private theorem newtonSqrtStep_le_self {n g : Nat} (hg : 0 < g) (hge : n ≤ g * g) : newtonSqrtStep n g ≤ g := by
  unfold newtonSqrtStep
  have hne : (g == 0) = false := beq_false_of_ne (by omega)
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hlt : n + g - 1 < (g + 1) * g := by
    have h1 : n + g - 1 < g * g + g := by omega
    have h2 : (g + 1) * g = g * g + g := by ring
    omega
  have hdiv : (n + g - 1) / g ≤ g :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hg).mpr (by simpa [Nat.succ_eq_add_one] using hlt))
  omega

private theorem normCeil52_le_upper (x y : Int) :
    normCeil52 x y ≤ 2 * max x.natAbs y.natAbs + 1 := by
  unfold normCeil52; dsimp only
  by_cases h0 : (x.natAbs == 0 && y.natAbs == 0) = true
  · simp only [h0, ↓reduceIte]; omega
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    set a := x.natAbs; set b := y.natAbs
    set big := if a ≥ b then a else b
    set sml := if a ≥ b then b else a
    have hbig_eq : big = max a b := by
      dsimp only [big]; by_cases h : a ≥ b
      · simp only [h, ↓reduceIte, max_eq_left h]
      · simp only [h, ↓reduceIte, max_eq_right (le_of_not_ge h)]
    have hbig_pos : 0 < big := by
      simp only [Bool.and_eq_true, beq_iff_eq, not_and] at h0
      dsimp only [big]; split_ifs <;> omega
    have hsml_le : sml ≤ big := by dsimp only [big, sml]; split_ifs <;> omega
    set n := a * a + b * b
    have hn_eq : n = big * big + sml * sml := by dsimp only [n, big, sml]; split_ifs <;> ring
    set g0 := big + (sml * sml) / (2 * big) + 1
    have hg0_pos : 0 < g0 := Nat.succ_pos _
    have hg0_sq : n ≤ g0 * g0 := by
      have hdiv := Nat.lt_div_mul_add (a := sml * sml) (b := 2 * big) (by omega)
      have hmul : sml * sml < 2 * big * ((sml * sml) / (2 * big) + 1) := by nlinarith
      dsimp only [g0]; rw [hn_eq]; nlinarith
    have hg0_le : g0 ≤ 2 * big + 1 := by
      have hdiv : (sml * sml) / (2 * big) ≤ big := by
        refine Nat.div_le_of_le_mul ?_; nlinarith
      dsimp only [g0]; omega
    have h1 := newtonSqrtStep_sq_ge n g0 hg0_pos; have h1p := newtonSqrtStep_pos (n := n) hg0_pos; have h1l := newtonSqrtStep_le_self hg0_pos hg0_sq
    have h2 := newtonSqrtStep_sq_ge n _ h1p; have h2p := newtonSqrtStep_pos (n := n) h1p; have h2l := newtonSqrtStep_le_self h1p h1
    have h3 := newtonSqrtStep_sq_ge n _ h2p; have h3p := newtonSqrtStep_pos (n := n) h2p; have h3l := newtonSqrtStep_le_self h2p h2
    have h4l := newtonSqrtStep_le_self h3p h3
    have hsml_eq : sml = min a b := by
      dsimp only [sml]; by_cases h : a ≥ b
      · simp only [h, ↓reduceIte, min_eq_right h]
      · simp only [h, ↓reduceIte, min_eq_left (le_of_not_ge h)]
    rw [← hbig_eq, ← hsml_eq]
    exact le_trans h4l (le_trans h3l (le_trans h2l (le_trans h1l hg0_le)))

theorem normCeil52_real_le (x y : Int) :
    (normCeil52 x y : ℝ) / S_REAL ≤ 2 * ‖toC (x, y)‖ + 1 / S_REAL := by
  have hS := S_REAL_pos
  have hu : (normCeil52 x y : ℝ) ≤ 2 * (max x.natAbs y.natAbs : Nat) + 1 := by exact_mod_cast normCeil52_le_upper x y
  have hx : (x.natAbs : ℝ) / S_REAL ≤ ‖toC (x, y)‖ := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos hS, ← abs_div, ← toC_re (x, y)]; exact Complex.abs_re_le_norm _
  have hy : (y.natAbs : ℝ) / S_REAL ≤ ‖toC (x, y)‖ := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos hS, ← abs_div, ← toC_im (x, y)]; exact Complex.abs_im_le_norm _
  have hmax : ((max x.natAbs y.natAbs : Nat) : ℝ) / S_REAL ≤ ‖toC (x, y)‖ := by
    rcases le_total x.natAbs y.natAbs with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  have hdiv := (div_le_div_iff_of_pos_right hS).mpr hu
  rw [add_div, mul_div_assoc] at hdiv; linarith

theorem cdiv_approx {ax ay vx vy : Int} (hden : 0 < vx * vx + vy * vy) :
    let den := (vx * vx + vy * vy).toNat
    let qx := intDivFloor ((ax * vx + ay * vy) * SCALE_INT) den
    let qy := intDivFloor ((ay * vx - ax * vy) * SCALE_INT) den
    ‖toC (qx, qy) - toC (ax, ay) / toC (vx, vy)‖ ≤ 3 / (2 * S_REAL) := by
  intro den qx qy
  have hS := S_REAL_pos
  have hden_nat : 0 < den := by dsimp only [den]; omega
  have hden_cast : (den : ℝ) = (vx : ℝ) ^ 2 + (vy : ℝ) ^ 2 := by
    have hZ : (den : Int) = vx * vx + vy * vy := by dsimp only [den]; omega
    have hR : (den : ℝ) = ((vx * vx + vy * vy : Int) : ℝ) := by exact_mod_cast hZ
    rw [hR]; push_cast; ring
  have hden_pos : (0 : ℝ) < (vx : ℝ) ^ 2 + (vy : ℝ) ^ 2 := by rw [← hden_cast]; exact Nat.cast_pos.mpr hden_nat
  have hdiv_re : (toC (ax, ay) / toC (vx, vy)).re = ((ax : ℝ) * (vx : ℝ) + (ay : ℝ) * (vy : ℝ)) / ((vx : ℝ) ^ 2 + (vy : ℝ) ^ 2) := by
    rw [Complex.div_re, Complex.normSq_apply, toC_re, toC_re, toC_im, toC_im]; field_simp [hS.ne', hden_pos.ne']
  have hdiv_im : (toC (ax, ay) / toC (vx, vy)).im = ((ay : ℝ) * (vx : ℝ) - (ax : ℝ) * (vy : ℝ)) / ((vx : ℝ) ^ 2 + (vy : ℝ) ^ 2) := by
    rw [Complex.div_im, Complex.normSq_apply, toC_re, toC_re, toC_im, toC_im]; field_simp [hS.ne', hden_pos.ne']
  have hqx : |(qx : ℝ) / S_REAL - (toC (ax, ay) / toC (vx, vy)).re| ≤ 1 / S_REAL := by
    have h := intDivFloor_approx_real ((ax * vx + ay * vy) * SCALE_INT) hden_nat
    rw [hdiv_re]
    have hrew : (((ax * vx + ay * vy) * SCALE_INT : Int) : ℝ) / ((den : ℝ) * S_REAL) =
        ((ax : ℝ) * (vx : ℝ) + (ay : ℝ) * (vy : ℝ)) / ((vx : ℝ) ^ 2 + (vy : ℝ) ^ 2) := by
      rw [hden_cast]; push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', hden_pos.ne']
    rwa [hrew] at h
  have hqy : |(qy : ℝ) / S_REAL - (toC (ax, ay) / toC (vx, vy)).im| ≤ 1 / S_REAL := by
    have h := intDivFloor_approx_real ((ay * vx - ax * vy) * SCALE_INT) hden_nat
    rw [hdiv_im]
    have hrew : (((ay * vx - ax * vy) * SCALE_INT : Int) : ℝ) / ((den : ℝ) * S_REAL) =
        ((ay : ℝ) * (vx : ℝ) - (ax : ℝ) * (vy : ℝ)) / ((vx : ℝ) ^ 2 + (vy : ℝ) ^ 2) := by
      rw [hden_cast]; push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', hden_pos.ne']
    rwa [hrew] at h
  have hsq : ‖toC (qx, qy) - toC (ax, ay) / toC (vx, vy)‖ ^ 2 ≤ (3 / (2 * S_REAL)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, toC_re, toC_im]
    have hx2 : ((qx : ℝ) / S_REAL - (toC (ax, ay) / toC (vx, vy)).re) ^ 2 ≤ (1 / S_REAL) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hqx 2
    have hy2 : ((qy : ℝ) / S_REAL - (toC (ax, ay) / toC (vx, vy)).im) ^ 2 ≤ (1 / S_REAL) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hqy 2
    have h29 : (1 / S_REAL) ^ 2 + (1 / S_REAL) ^ 2 ≤ (3 / (2 * S_REAL)) ^ 2 := by
      have : (3 / (2 * S_REAL)) ^ 2 - ((1 / S_REAL) ^ 2 + (1 / S_REAL) ^ 2) = 1 / (4 * S_REAL ^ 2) := by ring
      have : 0 ≤ 1 / (4 * S_REAL ^ 2) := by positivity
      linarith
    linarith
  nlinarith [norm_nonneg (toC (qx, qy) - toC (ax, ay) / toC (vx, vy)), show (0 : ℝ) ≤ 3 / (2 * S_REAL) by positivity]

theorem wLog_ub {wLo wHi : Int} {w x : ℝ} {ivl : FpInterval}
    (hwLo : 0 < wLo) (hw_lo : (wLo : ℝ) / S_REAL ≤ w) (hw_hi : w ≤ (wHi : ℝ) / S_REAL)
    (hx : x ≤ (ivl.hi : ℝ) / S_REAL) :
    w * x ≤ ((if ivl.hi ≥ 0 then fpMulHi wHi ivl.hi else fpMulHi wLo ivl.hi : Int) : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have hw_pos : 0 < w := lt_of_lt_of_le (div_pos (by exact_mod_cast hwLo) hS) hw_lo
  have h1 : w * x ≤ w * ((ivl.hi : ℝ) / S_REAL) := mul_le_mul_of_nonneg_left hx hw_pos.le
  split_ifs with hge
  · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hw_hi (div_nonneg (by exact_mod_cast hge) hS.le)) (real_le_fpMulHi wHi ivl.hi))
  · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_right hw_lo (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (show ivl.hi ≤ 0 by omega)) hS.le)) (real_le_fpMulHi wLo ivl.hi))

theorem applyOnePoly_nearZero_sound
    {zx zy radHi rad2Hi rad3Hi : Int} {ps : PolySpec} {w tm h u : ℝ} {Q : Polynomial ℤ}
    (hps : PolySpecSound ps w Q)
    (hz_err : ‖toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ 2000 / S_REAL)
    (hh_pos : 0 < h)
    (hrad1 : h / 2 ≤ (radHi : ℝ) / S_REAL) (hrad1_le : (radHi : ℝ) / S_REAL ≤ 1 / 1000)
    (hrad2 : (h / 2) ^ 2 ≤ (rad2Hi : ℝ) / S_REAL) (hrad2_le : (rad2Hi : ℝ) / S_REAL ≤ 1 / 1000)
    (hrad3 : (h / 2) ^ 3 ≤ (rad3Hi : ℝ) / S_REAL) (hrad3_le : (rad3Hi : ℝ) / S_REAL ≤ 1 / 1000)
    (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2)
    (hRne : ((symPoly Q).map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + u * h)) ≠ 0) :
    let v := evalPolyLoop zx zy ps.coeffs 0 SCALE_INT 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    let av0Hi : Nat := normCeil52 v.v0x v.v0y + ps.ev0
    let av1Hi : Int := Int.ofNat (normCeil52 v.v1x v.v1y + ps.ev1)
    let av2Hi : Int := Int.ofNat (normCeil52 v.v2x v.v2y + ps.ev2)
    let uHi : Int := Int.ofNat av0Hi + fpMulHi av1Hi radHi + intDivCeil (fpMulHi av2Hi rad2Hi) 2 +
      intDivCeil (Int.ofNat ps.m3 * rad3Hi) 6
    let lU := fastLogNat52 (max uHi.toNat 1)
    let wLog := if lU.hi ≥ 0 then fpMulHi ps.wHi lU.hi else fpMulHi ps.wLo lU.hi
    w * Real.log ‖((symPoly Q).map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + u * h))‖ ≤
      (wLog : ℝ) / S_REAL := by
  intro v av0Hi av1Hi av2Hi uHi lU wLog
  have hS := S_REAL_pos
  have hev := evalPolyLoop_sound ps.coeffs hps.hlen zx zy tm hz_err
  dsimp only at hev
  have hv0_err : ‖toC (v.v0x, v.v0y) - polyEvalDeriv ps.coeffs 0 tm‖ ≤ (ps.ev0 : ℝ) / S_REAL :=
    le_trans hev.1 (by have := div_le_div_of_nonneg_right hps.hev0 hS.le; linarith [show (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ)) * (2003 / S_REAL) = ((∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ)) * 2003) / S_REAL by ring])
  have hv1_err : ‖toC (v.v1x, v.v1y) - polyEvalDeriv ps.coeffs 1 tm‖ ≤ (ps.ev1 : ℝ) / S_REAL :=
    le_trans hev.2.1 (by have := div_le_div_of_nonneg_right hps.hev1 hS.le; linarith [show (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2) * (2003 / S_REAL) = ((∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2) * 2003) / S_REAL by ring])
  have hv2_err : ‖toC (v.v2x, v.v2y) - polyEvalDeriv ps.coeffs 2 tm‖ ≤ (ps.ev2 : ℝ) / S_REAL :=
    le_trans hev.2.2.1 (by have := div_le_div_of_nonneg_right hps.hev2 hS.le; linarith [show (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 3) * (2003 / S_REAL) = ((∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 3) * 2003) / S_REAL by ring])
  have hav1_cast : (av1Hi : ℝ) = ((normCeil52 v.v1x v.v1y + ps.ev1 : Nat) : ℝ) := by dsimp only [av1Hi]; rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  have hav2_cast : (av2Hi : ℝ) = ((normCeil52 v.v2x v.v2y + ps.ev2 : Nat) : ℝ) := by dsimp only [av2Hi]; rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  have hav1_nn : 0 ≤ (av1Hi : ℝ) / S_REAL := by rw [hav1_cast]; positivity
  have hav2_nn : 0 ≤ (av2Hi : ℝ) / S_REAL := by rw [hav2_cast]; positivity
  have hrad2_nn : 0 ≤ (rad2Hi : ℝ) / S_REAL := le_trans (by positivity) hrad2
  have hrad3_nn : 0 ≤ (rad3Hi : ℝ) / S_REAL := le_trans (by positivity) hrad3
  have hnorm_v0 : ‖polyEvalDeriv ps.coeffs 0 tm‖ ≤ (av0Hi : ℝ) / S_REAL := by
    have htri := norm_add_le (polyEvalDeriv ps.coeffs 0 tm - toC (v.v0x, v.v0y)) (toC (v.v0x, v.v0y))
    rw [sub_add_cancel, norm_sub_rev (polyEvalDeriv ps.coeffs 0 tm) (toC (v.v0x, v.v0y))] at htri
    have hhyp := norm_toC_le_normCeil52 v.v0x v.v0y
    dsimp only [av0Hi]; push_cast; rw [add_div]; linarith
  have hnorm_v1 : ‖polyEvalDeriv ps.coeffs 1 tm‖ ≤ (av1Hi : ℝ) / S_REAL := by
    have htri := norm_add_le (polyEvalDeriv ps.coeffs 1 tm - toC (v.v1x, v.v1y)) (toC (v.v1x, v.v1y))
    rw [sub_add_cancel, norm_sub_rev (polyEvalDeriv ps.coeffs 1 tm) (toC (v.v1x, v.v1y))] at htri
    have hhyp := norm_toC_le_normCeil52 v.v1x v.v1y
    rw [hav1_cast]; push_cast; rw [add_div]; linarith
  have hnorm_v2 : ‖polyEvalDeriv ps.coeffs 2 tm‖ ≤ (av2Hi : ℝ) / S_REAL := by
    have htri := norm_add_le (polyEvalDeriv ps.coeffs 2 tm - toC (v.v2x, v.v2y)) (toC (v.v2x, v.v2y))
    rw [sub_add_cancel, norm_sub_rev (polyEvalDeriv ps.coeffs 2 tm) (toC (v.v2x, v.v2y))] at htri
    have hhyp := norm_toC_le_normCeil52 v.v2x v.v2y
    rw [hav2_cast]; push_cast; rw [add_div]; linarith
  have htay := complex_taylor_rem (n := 3) (M := (ps.m3 : ℝ)) (by positivity)
    (f := polyEvalDeriv ps.coeffs) (fun j _ t => hasDerivAt_polyEvalDeriv ps.coeffs j t)
    (continuous_polyEvalDeriv ps.coeffs 3)
    (fun t => le_trans (norm_polyEvalDeriv_le ps.coeffs 3 t) hps.hm3) tm (u * h)
  have huh : |u * h| ≤ h / 2 := by
    rw [abs_mul, abs_of_pos hh_pos]; have : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu1, hu2⟩; nlinarith
  have hR_le_uHi : ‖((symPoly Q).map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + u * h))‖ ≤ (uHi : ℝ) / S_REAL := by
    rw [hps.heval]
    have htri := norm_add_le
      (polyEvalDeriv ps.coeffs 0 (tm + u * h) - ∑ j ∈ Finset.range 3, polyEvalDeriv ps.coeffs j tm * (((u * h : ℝ) : ℂ) ^ j / (j.factorial : ℂ)))
      (∑ j ∈ Finset.range 3, polyEvalDeriv ps.coeffs j tm * (((u * h : ℝ) : ℂ) ^ j / (j.factorial : ℂ)))
    rw [sub_add_cancel] at htri
    have hsum3 : ‖∑ j ∈ Finset.range 3, polyEvalDeriv ps.coeffs j tm * (((u * h : ℝ) : ℂ) ^ j / (j.factorial : ℂ))‖ ≤
        ‖polyEvalDeriv ps.coeffs 0 tm‖ + ‖polyEvalDeriv ps.coeffs 1 tm‖ * (h / 2) + ‖polyEvalDeriv ps.coeffs 2 tm‖ * (h / 2) ^ 2 / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have ha := norm_add_le (polyEvalDeriv ps.coeffs 0 tm * (((u * h : ℝ) : ℂ) ^ 0 / ((0 : Nat).factorial : ℂ)) +
          polyEvalDeriv ps.coeffs 1 tm * (((u * h : ℝ) : ℂ) ^ 1 / ((1 : Nat).factorial : ℂ)))
          (polyEvalDeriv ps.coeffs 2 tm * (((u * h : ℝ) : ℂ) ^ 2 / ((2 : Nat).factorial : ℂ)))
      have hb := norm_add_le (polyEvalDeriv ps.coeffs 0 tm * (((u * h : ℝ) : ℂ) ^ 0 / ((0 : Nat).factorial : ℂ)))
          (polyEvalDeriv ps.coeffs 1 tm * (((u * h : ℝ) : ℂ) ^ 1 / ((1 : Nat).factorial : ℂ)))
      have ht0 : ‖polyEvalDeriv ps.coeffs 0 tm * (((u * h : ℝ) : ℂ) ^ 0 / ((0 : Nat).factorial : ℂ))‖ = ‖polyEvalDeriv ps.coeffs 0 tm‖ := by simp
      have ht1 : ‖polyEvalDeriv ps.coeffs 1 tm * (((u * h : ℝ) : ℂ) ^ 1 / ((1 : Nat).factorial : ℂ))‖ ≤ ‖polyEvalDeriv ps.coeffs 1 tm‖ * (h / 2) := by
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [← abs_mul]; exact mul_le_mul_of_nonneg_left huh (norm_nonneg _)
      have ht2 : ‖polyEvalDeriv ps.coeffs 2 tm * (((u * h : ℝ) : ℂ) ^ 2 / ((2 : Nat).factorial : ℂ))‖ ≤ ‖polyEvalDeriv ps.coeffs 2 tm‖ * (h / 2) ^ 2 / 2 := by
        rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            show ((2 : Nat).factorial : ℂ) = 2 by norm_num [Nat.factorial], Complex.norm_ofNat, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) huh 2) (norm_nonneg _)) (by norm_num)
      linarith
    have hrem3 : (ps.m3 : ℝ) * |u * h| ^ 3 / ((3 : Nat).factorial : ℝ) ≤ (intDivCeil (Int.ofNat ps.m3 * rad3Hi) 6 : ℝ) / S_REAL := by
      rw [show ((3 : Nat).factorial : ℝ) = 6 by norm_num [Nat.factorial]]
      have h1 : (ps.m3 : ℝ) * |u * h| ^ 3 / 6 ≤ (ps.m3 : ℝ) * ((rad3Hi : ℝ) / S_REAL) / 6 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_left₀ (abs_nonneg _) huh 3) hrad3) (Nat.cast_nonneg _)) (by norm_num)
      have h2 := real_le_intDivCeil_S (Int.ofNat ps.m3 * rad3Hi) (b := 6) (by omega)
      push_cast at h2; rw [mul_div_assoc] at h2
      exact le_trans h1 h2
    have ht1_le : ‖polyEvalDeriv ps.coeffs 1 tm‖ * (h / 2) ≤ (fpMulHi av1Hi radHi : ℝ) / S_REAL :=
      le_trans (mul_le_mul hnorm_v1 hrad1 (by positivity) hav1_nn) (real_le_fpMulHi av1Hi radHi)
    have ht2_le : ‖polyEvalDeriv ps.coeffs 2 tm‖ * (h / 2) ^ 2 / 2 ≤ (intDivCeil (fpMulHi av2Hi rad2Hi) 2 : ℝ) / S_REAL := by
      have h1 := le_trans (mul_le_mul hnorm_v2 hrad2 (by positivity) hav2_nn) (real_le_fpMulHi av2Hi rad2Hi)
      exact le_trans (div_le_div_of_nonneg_right h1 (by norm_num)) (by simpa using real_le_intDivCeil_S (fpMulHi av2Hi rad2Hi) (b := 2) (by omega))
    have huHi_eq : (uHi : ℝ) / S_REAL = (av0Hi : ℝ) / S_REAL + (fpMulHi av1Hi radHi : ℝ) / S_REAL +
        (intDivCeil (fpMulHi av2Hi rad2Hi) 2 : ℝ) / S_REAL + (intDivCeil (Int.ofNat ps.m3 * rad3Hi) 6 : ℝ) / S_REAL := by
      dsimp only [uHi]; rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast]
      rw [add_div, add_div, add_div]
    rw [huHi_eq]; linarith
  have hmax_pos : 0 < max uHi.toNat 1 := by omega
  have hmax_lt : max uHi.toNat 1 < 2 ^ 115 := by
    have hv0_ub : (av0Hi : ℝ) / S_REAL ≤ 10000 := by
      have h0 : ‖polyEvalDeriv ps.coeffs 0 tm‖ ≤ 3000 := le_trans (by simpa using norm_polyEvalDeriv_le ps.coeffs 0 tm) hps.hm0
      have h1 : ‖toC (v.v0x, v.v0y)‖ ≤ 3000 + (ps.ev0 : ℝ) / S_REAL := by
        have := norm_add_le (toC (v.v0x, v.v0y) - polyEvalDeriv ps.coeffs 0 tm) (polyEvalDeriv ps.coeffs 0 tm); rw [sub_add_cancel] at this; linarith
      have h2 := normCeil52_real_le v.v0x v.v0y
      have hev0R : (ps.ev0 : ℝ) ≤ 50000000 := by exact_mod_cast hps.hev0_cap
      have hcap : 2 * (3000 + 50000000 / S_REAL) + 1 / S_REAL + 50000000 / S_REAL ≤ 10000 := by rw [S_REAL_eq]; norm_num
      dsimp only [av0Hi]; push_cast; rw [add_div]
      have : (ps.ev0 : ℝ) / S_REAL ≤ 50000000 / S_REAL := div_le_div_of_nonneg_right hev0R hS.le
      linarith
    have hv1_ub : (av1Hi : ℝ) / S_REAL ≤ 100000 := by
      have h0 : ‖polyEvalDeriv ps.coeffs 1 tm‖ ≤ 25000 := le_trans (by simpa using norm_polyEvalDeriv_le ps.coeffs 1 tm) hps.hm1
      have h1 : ‖toC (v.v1x, v.v1y)‖ ≤ 25000 + (ps.ev1 : ℝ) / S_REAL := by
        have := norm_add_le (toC (v.v1x, v.v1y) - polyEvalDeriv ps.coeffs 1 tm) (polyEvalDeriv ps.coeffs 1 tm); rw [sub_add_cancel] at this; linarith
      have h2 := normCeil52_real_le v.v1x v.v1y
      have hev1R : (ps.ev1 : ℝ) ≤ 500000000 := by exact_mod_cast hps.hev1_cap
      have hcap : 2 * (25000 + 500000000 / S_REAL) + 1 / S_REAL + 500000000 / S_REAL ≤ 100000 := by rw [S_REAL_eq]; norm_num
      rw [hav1_cast]; push_cast; rw [add_div]
      have : (ps.ev1 : ℝ) / S_REAL ≤ 500000000 / S_REAL := div_le_div_of_nonneg_right hev1R hS.le
      linarith
    have hv2_ub : (av2Hi : ℝ) / S_REAL ≤ 5000000 := by
      have h0 : ‖polyEvalDeriv ps.coeffs 2 tm‖ ≤ 2000000 := le_trans (le_trans (norm_polyEvalDeriv_le ps.coeffs 2 tm) hps.hm2) (by exact_mod_cast hps.hm3_cap)
      have h1 : ‖toC (v.v2x, v.v2y)‖ ≤ 2000000 + (ps.ev2 : ℝ) / S_REAL := by
        have := norm_add_le (toC (v.v2x, v.v2y) - polyEvalDeriv ps.coeffs 2 tm) (polyEvalDeriv ps.coeffs 2 tm); rw [sub_add_cancel] at this; linarith
      have h2 := normCeil52_real_le v.v2x v.v2y
      have hev2R : (ps.ev2 : ℝ) ≤ 5000000000 := by exact_mod_cast hps.hev2_cap
      have hcap : 2 * (2000000 + 5000000000 / S_REAL) + 1 / S_REAL + 5000000000 / S_REAL ≤ 5000000 := by rw [S_REAL_eq]; norm_num
      rw [hav2_cast]; push_cast; rw [add_div]
      have : (ps.ev2 : ℝ) / S_REAL ≤ 5000000000 / S_REAL := div_le_div_of_nonneg_right hev2R hS.le
      linarith
    have huHi_ub : (uHi : ℝ) / S_REAL ≤ 1000000 := by
      have h1 : (fpMulHi av1Hi radHi : ℝ) / S_REAL ≤ 100000 * (1 / 1000) + 1 / S_REAL :=
        le_trans (fpMulHi_le_real_add av1Hi radHi) (add_le_add (mul_le_mul hv1_ub hrad1_le (by linarith [hh_pos]) (by norm_num)) le_rfl)
      have h2 : (intDivCeil (fpMulHi av2Hi rad2Hi) 2 : ℝ) / S_REAL ≤ (5000000 * (1 / 1000) + 1 / S_REAL) / 2 + 1 / S_REAL := by
        have hm := le_trans (fpMulHi_le_real_add av2Hi rad2Hi) (add_le_add (mul_le_mul hv2_ub hrad2_le hrad2_nn (by norm_num)) le_rfl)
        exact le_trans (intDivCeil_le_S_add _ (b := 2) (by omega)) (by linarith)
      have h3 : (intDivCeil (Int.ofNat ps.m3 * rad3Hi) 6 : ℝ) / S_REAL ≤ 2000000 * (1 / 1000) / 6 + 1 / S_REAL := by
        have hm3R : (ps.m3 : ℝ) ≤ 2000000 := by exact_mod_cast hps.hm3_cap
        have hd : (intDivCeil (Int.ofNat ps.m3 * rad3Hi) 6 : ℝ) / S_REAL ≤
            (ps.m3 : ℝ) * ((rad3Hi : ℝ) / S_REAL) / 6 + 1 / S_REAL := by
          have h0 := intDivCeil_le_S_add (Int.ofNat ps.m3 * rad3Hi) (b := 6) (by omega)
          have hrew : (((Int.ofNat ps.m3 * rad3Hi : Int) : ℝ) / S_REAL) / ((6 : Nat) : ℝ) =
              (ps.m3 : ℝ) * ((rad3Hi : ℝ) / S_REAL) / 6 := by
            simp only [Int.ofNat_eq_natCast]; push_cast; ring
          linarith only [h0, hrew]
        have hp : (ps.m3 : ℝ) * ((rad3Hi : ℝ) / S_REAL) / 6 ≤ 2000000 * (1 / 1000) / 6 :=
          div_le_div_of_nonneg_right (mul_le_mul hm3R hrad3_le hrad3_nn (by norm_num)) (by norm_num)
        linarith only [hd, hp]
      have huHi_eq : (uHi : ℝ) / S_REAL = (av0Hi : ℝ) / S_REAL + (fpMulHi av1Hi radHi : ℝ) / S_REAL +
          (intDivCeil (fpMulHi av2Hi rad2Hi) 2 : ℝ) / S_REAL + (intDivCeil (Int.ofNat ps.m3 * rad3Hi) 6 : ℝ) / S_REAL := by
        dsimp only [uHi]; rw [Int.cast_add, Int.cast_add, Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast]
        rw [add_div, add_div, add_div]
      rw [huHi_eq]
      have hS1 : 1 / S_REAL ≤ 1 := by rw [S_REAL_eq]; norm_num
      linarith
    have huHi_lt : uHi < (2 ^ 115 : Int) := by
      have hR : (uHi : ℝ) < ((2 ^ 115 : Int) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right huHi_ub hS.le; rw [div_mul_cancel₀ _ hS.ne'] at h1
        have h2 : (1000000 : ℝ) * S_REAL < ((2 ^ 115 : Int) : ℝ) := by rw [S_REAL_eq]; norm_num
        linarith
      exact_mod_cast hR
    omega
  have hlog_mem := fastLogNat52_contains hmax_pos hmax_lt
  have hR_le_max : ‖((symPoly Q).map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + u * h))‖ ≤ ((max uHi.toNat 1 : Nat) : ℝ) / S_REAL := by
    refine le_trans hR_le_uHi ?_
    have h1 : (uHi : ℝ) ≤ (uHi.toNat : ℝ) := by
      rcases le_total 0 uHi with h0 | h0
      · have hZ : (uHi.toNat : Int) = uHi := by omega
        have hR : (uHi.toNat : ℝ) = (uHi : ℝ) := by exact_mod_cast hZ
        linarith
      · have : (uHi : ℝ) ≤ 0 := by exact_mod_cast h0
        linarith [Nat.cast_nonneg (α := ℝ) uHi.toNat]
    have h2 : (uHi.toNat : ℝ) ≤ ((max uHi.toNat 1 : Nat) : ℝ) := by exact_mod_cast le_max_left uHi.toNat 1
    exact div_le_div_of_nonneg_right (by linarith) hS.le
  exact wLog_ub hps.hwLo_pos hps.hw_lo hps.hw_hi
    (le_trans (Real.log_le_log (norm_pos_iff.mpr hRne) hR_le_max) hlog_mem.2)

end ZhangZagierC82a
