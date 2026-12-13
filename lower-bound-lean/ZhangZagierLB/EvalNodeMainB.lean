module

public import ZhangZagierLB.EvalNodeOutHelpers

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


private theorem out_p2_sound {t : ℝ} (ht3 : π / 3 ≤ t) (htpi : t ≤ π) {zx zy ux uy : Int} {rHi : Nat}
    (hz_err : ‖toC (zx, zy) - circleMap 0 1 t‖ ≤ 1572 / S_REAL)
    (hu_err : ‖toC (ux, uy) - (1 - circleMap 0 1 t)⁻¹‖ ≤ 3147 / S_REAL)
    (hur : ‖(1 - circleMap 0 1 t)⁻¹‖ ≤ (rHi : ℝ) / S_REAL) :
    let d := chooseDepthAux 8 4 rHi
    let ps := pow2SquaresStrict d ux uy
    let vp := prefixFrom11 d aVal52Lit
    let dp := prefixFrom11 d aDer52Lit
    let v := estrinEval vp.1 ps vp.2
    let dv := estrinEval dp.1 ps dp.2
    let p2v := (fpComplexMul ux uy v.1 v.2).1
    let q2 := fpComplexMul ux uy ux uy
    let iz := fpComplexMul (-zy) zx q2.1 q2.2
    let p2d := (fpComplexMul iz.1 iz.2 dv.1 dv.2).1
    |(p2v : ℝ) / S_REAL - p2Out certA 2000 t| ≤ 488050 / S_REAL ∧
    |(p2d : ℝ) / S_REAL - p2OutD1 certA 2000 t| ≤ 8507000 / S_REAL := by
  intro d ps vp dp v dv p2v q2 iz p2d
  have hS := S_REAL_pos
  set z : ℂ := circleMap 0 1 t
  set u : ℂ := (1 - z)⁻¹
  have hu1 : ‖u‖ ≤ 1 := by dsimp only [u]; rw [norm_inv]; exact inv_le_one_of_one_le₀ (one_le_norm_one_sub_circleMap ht3 htpi)
  have hest := estrin_p2_sound hu1 (e0 := 3147 / S_REAL) (by positivity)
    (div_le_div_of_nonneg_right (by norm_num) hS.le) hu_err hur
  dsimp only at hest
  constructor
  · have hre : (toC (fpComplexMul ux uy v.1 v.2) - trigPoly certA 2000 u).re = (p2v : ℝ) / S_REAL - p2Out certA 2000 t := by
      rw [Complex.sub_re, toC_re]; rfl
    rw [← hre]
    exact le_trans (Complex.abs_re_le_norm _) ((show 150 * (3147 / S_REAL) + 16000 / S_REAL = 488050 / S_REAL by ring) ▸ hest.1)
  · set Dsum : ℂ := ∑ k ∈ Finset.Icc 1 2000, (certA k : ℂ) * u ^ (k - 1)
    have hD_norm : ‖Dsum‖ ≤ 1 := by
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun k _ => ?_) l1_d1_bound)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg u) hu1)
    have hq2_err : ‖toC q2 - u ^ 2‖ ≤ 6297 / S_REAL := by
      have hcm := norm_toC_fpComplexMul_sub ux uy ux uy
      have htri : toC q2 - u ^ 2 = (toC q2 - toC (ux, uy) * toC (ux, uy)) +
          2 * u * (toC (ux, uy) - u) + (toC (ux, uy) - u) * (toC (ux, uy) - u) := by ring
      rw [htri]
      have h2 : ‖2 * u * (toC (ux, uy) - u)‖ ≤ 2 * (3147 / S_REAL) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        linarith [mul_le_mul (show 2 * ‖u‖ ≤ 2 by linarith) hu_err (norm_nonneg _) (by positivity)]
      have h3 : ‖(toC (ux, uy) - u) * (toC (ux, uy) - u)‖ ≤ (3147 / S_REAL) ^ 2 := by
        rw [norm_mul, sq]; exact mul_le_mul hu_err hu_err (norm_nonneg _) (by positivity)
      have ha := norm_add_le ((toC q2 - toC (ux, uy) * toC (ux, uy)) + 2 * u * (toC (ux, uy) - u)) ((toC (ux, uy) - u) * (toC (ux, uy) - u))
      have hb := norm_add_le (toC q2 - toC (ux, uy) * toC (ux, uy)) (2 * u * (toC (ux, uy) - u))
      have hnum : 2 / S_REAL + 2 * (3147 / S_REAL) + (3147 / S_REAL) ^ 2 ≤ 6297 / S_REAL := by rw [S_REAL_eq]; norm_num
      linarith
    have hIZ : toC (-zy, zx) = Complex.I * toC (zx, zy) := by apply Complex.ext <;> simp [toC, neg_div]
    have hIZ_err : ‖toC (-zy, zx) - Complex.I * z‖ ≤ 1572 / S_REAL := by
      rw [hIZ, ← mul_sub, norm_mul, Complex.norm_I, one_mul]; exact hz_err
    have hIZ_norm : ‖toC (-zy, zx)‖ ≤ 1 + 1572 / S_REAL := by
      have h1 := norm_add_le (toC (-zy, zx) - Complex.I * z) (Complex.I * z)
      rw [sub_add_cancel, norm_mul, Complex.norm_I, one_mul, show ‖z‖ = 1 by simp [z, circleMap]] at h1; linarith
    have hiz_err : ‖toC iz - Complex.I * z * u ^ 2‖ ≤ 7872 / S_REAL := by
      have hcm := norm_toC_fpComplexMul_sub (-zy) zx q2.1 q2.2
      have htri : toC iz - Complex.I * z * u ^ 2 = (toC iz - toC (-zy, zx) * toC q2) +
          toC (-zy, zx) * (toC q2 - u ^ 2) + (toC (-zy, zx) - Complex.I * z) * u ^ 2 := by ring
      rw [htri]
      have h2 : ‖toC (-zy, zx) * (toC q2 - u ^ 2)‖ ≤ (1 + 1572 / S_REAL) * (6297 / S_REAL) := by
        rw [norm_mul]; exact mul_le_mul hIZ_norm hq2_err (norm_nonneg _) (by positivity)
      have h3 : ‖(toC (-zy, zx) - Complex.I * z) * u ^ 2‖ ≤ 1572 / S_REAL := by
        rw [norm_mul, norm_pow]; exact le_trans (mul_le_mul hIZ_err (pow_le_one₀ (norm_nonneg u) hu1) (by positivity) (by positivity)) (by linarith)
      have ha := norm_add_le ((toC iz - toC (-zy, zx) * toC q2) + toC (-zy, zx) * (toC q2 - u ^ 2)) ((toC (-zy, zx) - Complex.I * z) * u ^ 2)
      have hb := norm_add_le (toC iz - toC (-zy, zx) * toC q2) (toC (-zy, zx) * (toC q2 - u ^ 2))
      have hnum : 2 / S_REAL + (1 + 1572 / S_REAL) * (6297 / S_REAL) + 1572 / S_REAL ≤ 7872 / S_REAL := by rw [S_REAL_eq]; norm_num
      linarith
    have hiz_norm : ‖toC iz‖ ≤ 1 + 7872 / S_REAL := by
      have h1 := norm_add_le (toC iz - Complex.I * z * u ^ 2) (Complex.I * z * u ^ 2)
      rw [sub_add_cancel, norm_mul, norm_mul, Complex.norm_I, one_mul, show ‖z‖ = 1 by simp [z, circleMap], one_mul, norm_pow] at h1
      linarith [pow_le_one₀ (norm_nonneg u) hu1 (n := 2)]
    have hprod_eq : p2OutD1 certA 2000 t = ((Complex.I * z * u ^ 2) * Dsum).re := by
      unfold p2OutD1; dsimp only [Dsum, z, u]; rw [Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k hk => by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; rw [show k + 1 = 2 + (k - 1) by omega, pow_add]; ring
    have hcm := norm_toC_fpComplexMul_sub iz.1 iz.2 dv.1 dv.2
    have hdecomp : toC (fpComplexMul iz.1 iz.2 dv.1 dv.2) - (Complex.I * z * u ^ 2) * Dsum =
        (toC (fpComplexMul iz.1 iz.2 dv.1 dv.2) - toC iz * toC dv) + toC iz * (toC dv - Dsum) + (toC iz - Complex.I * z * u ^ 2) * Dsum := by ring
    have ha := norm_add_le ((toC (fpComplexMul iz.1 iz.2 dv.1 dv.2) - toC iz * toC dv) + toC iz * (toC dv - Dsum)) ((toC iz - Complex.I * z * u ^ 2) * Dsum)
    have hb := norm_add_le (toC (fpComplexMul iz.1 iz.2 dv.1 dv.2) - toC iz * toC dv) (toC iz * (toC dv - Dsum))
    have ht2 : ‖toC iz * (toC dv - Dsum)‖ ≤ (1 + 7872 / S_REAL) * (2060 * (3147 / S_REAL) + 2016000 / S_REAL) := by
      rw [norm_mul]; exact mul_le_mul hiz_norm hest.2 (norm_nonneg _) (by positivity)
    have ht3 : ‖(toC iz - Complex.I * z * u ^ 2) * Dsum‖ ≤ 7872 / S_REAL := by
      rw [norm_mul]; exact le_trans (mul_le_mul hiz_err hD_norm (norm_nonneg _) (by positivity)) (by linarith)
    have htot : 2 / S_REAL + (1 + 7872 / S_REAL) * (2060 * (3147 / S_REAL) + 2016000 / S_REAL) + 7872 / S_REAL ≤ 8507000 / S_REAL := by
      rw [S_REAL_eq]; norm_num
    have hre : (toC (fpComplexMul iz.1 iz.2 dv.1 dv.2) - (Complex.I * z * u ^ 2) * Dsum).re = (p2d : ℝ) / S_REAL - p2OutD1 certA 2000 t := by
      rw [Complex.sub_re, toC_re, hprod_eq]
    rw [← hre]; refine le_trans (Complex.abs_re_le_norm _) ?_; rw [hdecomp]; linarith

private theorem evalNode_true_step (zx zy ux uy : Int) (f : Int → Int → NodeVals)
    (hux : intDivFloor ((SCALE_INT - zx) * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat = ux)
    (huy : intDivFloor (zy * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat = uy) :
    evalStrictInt (if !true then SCALE_INT - zx else intDivFloor ((SCALE_INT - zx) * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat)
      (fun ux' => evalStrictInt (if !true then -zy else intDivFloor (zy * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat)
        (fun uy' => f ux' uy')) = f ux uy := by
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hux, huy, evalStrictInt_eq]

private theorem evalNode_true_simp (j : Nat) (zx zy ux uy : Int) (rHi : Nat)
    (hz : expHalfStep (2 * j) = (zx, zy))
    (hux : intDivFloor ((SCALE_INT - zx) * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat = ux)
    (huy : intDivFloor (zy * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat = uy)
    (hrHi : normCeil52 ux uy + 3200 = rHi) :
    let hh := expHalfStep j
    let l2s := logNat52 (2 * hh.2.toNat)
    let pl := intDivFloor (l2s.lo + l2s.hi) 2
    let pld := intDivFloor (hh.1 * SCALE_INT) (2 * hh.2).toNat
    let d := chooseDepthAux 8 4 rHi
    let ps := pow2SquaresStrict d ux uy
    let vp := prefixFrom11 d aVal52Lit
    let dp := prefixFrom11 d aDer52Lit
    let v := estrinEval vp.1 ps vp.2
    let dv := estrinEval dp.1 ps dp.2
    let p2v := (fpComplexMul ux uy v.1 v.2).1
    let q2 := fpComplexMul ux uy ux uy
    let iz := fpComplexMul (-zy) zx q2.1 q2.2
    let p2d := (fpComplexMul iz.1 iz.2 dv.1 dv.2).1
    evalNode true j =
      ⟨fpMulLo oneMinusA0Lo52 pl + p1Node j + p2v + E_LO_52,
       fpMulLo oneMinusA0Lo52 pld + d1Node j + p2d,
       fpMulLo a0Lo52 pl - p2v, fpMulLo a0Lo52 pld - p2d⟩ := by
  let body : Int → Int → Nat → NodeVals := fun ux' uy' rHi' =>
    let d := chooseDepthAux 8 4 rHi'
    let ps := pow2SquaresStrict d ux' uy'
    let vp := prefixFrom11 d aVal52Lit
    let dp := prefixFrom11 d aDer52Lit
    evalStrictPair (estrinEval vp.1 ps vp.2) fun vx vy =>
    evalStrictPair (estrinEval dp.1 ps dp.2) fun dx dy =>
    evalStrictInt (fpComplexMul ux' uy' vx vy).1 fun p2v =>
    evalStrictPair (fpComplexMul ux' uy' ux' uy') fun q2x q2y =>
    evalStrictPair (fpComplexMul (-zy) zx q2x q2y) fun izx izy =>
    evalStrictInt (fpComplexMul izx izy dx dy).1 fun p2d =>
    let hh := expHalfStep j
    let l2s := logNat52 (2 * hh.2.toNat)
    evalStrictInt (intDivFloor (l2s.lo + l2s.hi) 2) fun pl =>
    evalStrictInt (intDivFloor (hh.1 * SCALE_INT) (2 * hh.2).toNat) fun pld =>
      ⟨fpMulLo oneMinusA0Lo52 pl + p1Node j + p2v + E_LO_52,
       fpMulLo oneMinusA0Lo52 pld + d1Node j + p2d,
       fpMulLo a0Lo52 pl - p2v, fpMulLo a0Lo52 pld - p2d⟩
  have hstep1 : evalNode true j = body ux uy (normCeil52 ux uy + 3200) := by
    unfold evalNode; rw [hz]
    exact evalNode_true_step zx zy ux uy (fun ux' uy' => body ux' uy' (normCeil52 ux' uy' + 3200)) hux huy
  rw [hstep1, hrHi]
  dsimp only [body]
  rw [evalStrictPair_eq, evalStrictPair_eq, evalStrictInt_eq,
      evalStrictPair_eq, evalStrictPair_eq, evalStrictInt_eq, evalStrictInt_eq, evalStrictInt_eq]

theorem evalNode_out_sound (j : Nat) (hj1 : 2048 ≤ j) (hj2 : j ≤ 6144) :
    let t : ℝ := (j : ℝ) * π / 6144
    let n := evalNode true j
    |(n.gv : ℝ) / S_REAL - ((1 - certA 0) * Real.log (2 * Real.sin (t / 2)) + p1Cos certA 2000 t + p2Out certA 2000 t + (E_LO_52 : ℝ) / S_REAL)| ≤ 601500 / S_REAL ∧
    |(n.gd : ℝ) / S_REAL - ((1 - certA 0) * (Real.cos (t / 2) / (2 * Real.sin (t / 2))) + p1CosD1 certA 2000 t + p2OutD1 certA 2000 t)| ≤ 8640500 / S_REAL ∧
    |(n.uv : ℝ) / S_REAL - (certA 0 * Real.log (2 * Real.sin (t / 2)) - p2Out certA 2000 t)| ≤ 491500 / S_REAL ∧
    |(n.ud : ℝ) / S_REAL - (certA 0 * (Real.cos (t / 2) / (2 * Real.sin (t / 2))) - p2OutD1 certA 2000 t)| ≤ 8510500 / S_REAL := by
  intro t n
  have hS := S_REAL_pos
  have ht3 : π / 3 ≤ t := by
    dsimp only [t]
    have : (2048 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    nlinarith [Real.pi_pos]
  have htpi : t ≤ π := by
    dsimp only [t]
    have : (j : ℝ) ≤ 6144 := by exact_mod_cast hj2
    nlinarith [Real.pi_pos]
  have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin (t / 2) := by
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := t / 2)
      (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rwa [Real.sin_pi_div_six] at this
  have hsin_le : Real.sin (t / 2) ≤ 1 := Real.sin_le_one _
  have hcos_nn : 0 ≤ Real.cos (t / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_le : Real.cos (t / 2) ≤ 1 := Real.cos_le_one _
  have hz_err : ‖toC (expHalfStep (2 * j)) - circleMap 0 1 t‖ ≤ 1572 / S_REAL := by
    have hz_eq : Complex.exp ((((2 * j : Nat) : ℝ) * π / 12288 : ℝ) * Complex.I) = circleMap 0 1 t := by
      simp only [t, circleMap, zero_add, Complex.ofReal_one, one_mul]; push_cast; ring_nf
    rw [← hz_eq]; exact expHalfStep_sound (2 * j) (by omega)
  have hhh_err : ‖toC (expHalfStep j) - Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ 1572 / S_REAL := by
    have ht2_eq : ((j : ℝ) * π / 12288 : ℝ) = t / 2 := by dsimp only [t]; ring
    rw [← ht2_eq]; exact expHalfStep_sound j (by omega)
  have hlog := out_log_sound ht3 htpi hhh_err
  have ha0_eq : certA 0 = (certA0Num : ℝ) / (certDenom : ℝ) := by unfold certA certANum; simp
  have ha0_err : |(a0Lo52 : ℝ) / S_REAL - certA 0| ≤ 1 / S_REAL := by
    rw [a0Ivl_eq.1, ha0_eq]
    have h := intDivFloor_approx_real (certA0Num * SCALE_INT) (b := certDenom) (by unfold certDenom; positivity)
    have hrew : ((certA0Num * SCALE_INT : Int) : ℝ) / ((certDenom : ℝ) * S_REAL) = (certA0Num : ℝ) / (certDenom : ℝ) := by
      push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num]
    rwa [hrew] at h
  have h1ma0_err : |(oneMinusA0Lo52 : ℝ) / S_REAL - (1 - certA 0)| ≤ 1 / S_REAL := by
    rw [a0Ivl_eq.2.2.1, a0Ivl_eq.2.1, ha0_eq]
    have hcl := real_le_intDivCeil (certA0Num * SCALE_INT) (b := certDenom) (by unfold certDenom; positivity)
    have hcl_lt : (intDivCeil (certA0Num * SCALE_INT) certDenom : ℝ) < ((certA0Num * SCALE_INT : Int) : ℝ) / (certDenom : ℝ) + 1 := by
      unfold intDivCeil
      have hsp := intDivFloor_bounds (-(certA0Num * SCALE_INT)) (b := certDenom) (by unfold certDenom; positivity)
      have h2 : ((-(certA0Num * SCALE_INT) : Int) : ℝ) < (((intDivFloor (-(certA0Num * SCALE_INT)) certDenom + 1) * (certDenom : Int) : Int) : ℝ) := by
        exact_mod_cast hsp.2
      push_cast at h2 ⊢
      have hden_pos : (0 : ℝ) < (certDenom : ℝ) := by unfold certDenom; positivity
      rw [show (certA0Num : ℝ) * (SCALE_INT : ℝ) / (certDenom : ℝ) + 1 = ((certA0Num : ℝ) * (SCALE_INT : ℝ) + (certDenom : ℝ)) / (certDenom : ℝ) by field_simp [hden_pos.ne'],
          lt_div_iff₀ hden_pos]
      linarith
    have hrew : ((certA0Num * SCALE_INT : Int) : ℝ) / (certDenom : ℝ) / S_REAL = (certA0Num : ℝ) / (certDenom : ℝ) := by
      push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num]
    have h1 := (div_le_div_iff_of_pos_right hS).mpr hcl
    have h2 := (div_lt_div_iff_of_pos_right hS).mpr hcl_lt
    rw [hrew] at h1; rw [add_div, hrew] at h2
    rw [Int.cast_sub, sub_div, SCALE_INT_cast, div_self hS.ne', abs_le]; constructor <;> linarith
  have hlog_bd : |Real.log (2 * Real.sin (t / 2))| ≤ 1 := by
    have h1 : 0 ≤ Real.log (2 * Real.sin (t / 2)) := Real.log_nonneg (by linarith)
    have h2 : Real.log (2 * Real.sin (t / 2)) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
    have hln2 : Real.log 2 ≤ 1 := by have := log_two_mem_52.2; unfold ln2Hi52 at this; rw [S_REAL_eq] at this; linarith
    rw [abs_of_nonneg h1]; linarith
  have hcot_bd : |Real.cos (t / 2) / (2 * Real.sin (t / 2))| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hcos_nn (by linarith)), div_le_iff₀ (by linarith)]; linarith
  have hmul_prod : ∀ (c x : Int) (c0 x0 e : ℝ), 0 ≤ (c : ℝ) / S_REAL → (c : ℝ) / S_REAL ≤ 1 →
      |(c : ℝ) / S_REAL - c0| ≤ 1 / S_REAL → |(x : ℝ) / S_REAL - x0| ≤ e → |x0| ≤ 1 →
      |(fpMulLo c x : ℝ) / S_REAL - c0 * x0| ≤ e + 2 / S_REAL := by
    intro c x c0 x0 e hc0 hc1 hce hxe hx0
    have hm := fpMulLo_real_err c x
    have htri : (fpMulLo c x : ℝ) / S_REAL - c0 * x0 =
        ((fpMulLo c x : ℝ) / S_REAL - ((c : ℝ) / S_REAL) * ((x : ℝ) / S_REAL)) +
        ((c : ℝ) / S_REAL) * ((x : ℝ) / S_REAL - x0) + ((c : ℝ) / S_REAL - c0) * x0 := by ring
    rw [htri]
    have ht2 : |((c : ℝ) / S_REAL) * ((x : ℝ) / S_REAL - x0)| ≤ e := by
      rw [abs_mul, abs_of_nonneg hc0]; exact le_trans (mul_le_mul hc1 hxe (abs_nonneg _) (by norm_num)) (by linarith)
    have ht3 : |((c : ℝ) / S_REAL - c0) * x0| ≤ 1 / S_REAL := by
      rw [abs_mul]; exact le_trans (mul_le_mul hce hx0 (abs_nonneg _) (by positivity)) (by linarith)
    have ha := abs_add_le (((fpMulLo c x : ℝ) / S_REAL - ((c : ℝ) / S_REAL) * ((x : ℝ) / S_REAL)) + ((c : ℝ) / S_REAL) * ((x : ℝ) / S_REAL - x0)) (((c : ℝ) / S_REAL - c0) * x0)
    have hb := abs_add_le ((fpMulLo c x : ℝ) / S_REAL - ((c : ℝ) / S_REAL) * ((x : ℝ) / S_REAL)) (((c : ℝ) / S_REAL) * ((x : ℝ) / S_REAL - x0))
    linarith [show 1 / S_REAL + 1 / S_REAL = 2 / S_REAL by ring]
  have ha0_01 : 0 ≤ (a0Lo52 : ℝ) / S_REAL ∧ (a0Lo52 : ℝ) / S_REAL ≤ 1 := by unfold a0Lo52; rw [S_REAL_eq]; norm_num
  have h1m_01 : 0 ≤ (oneMinusA0Lo52 : ℝ) / S_REAL ∧ (oneMinusA0Lo52 : ℝ) / S_REAL ≤ 1 := by unfold oneMinusA0Lo52; rw [S_REAL_eq]; norm_num
  let hh := expHalfStep j
  let l2s := logNat52 (2 * hh.2.toNat)
  let pl := intDivFloor (l2s.lo + l2s.hi) 2
  let pld := intDivFloor (hh.1 * SCALE_INT) (2 * hh.2).toNat
  rcases hz_def : expHalfStep (2 * j) with ⟨zx, zy⟩
  rw [hz_def] at hz_err
  generalize hux_def : intDivFloor ((SCALE_INT - zx) * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat = ux
  generalize huy_def : intDivFloor (zy * SCALE_INT) (2 * SCALE_INT - 2 * zx).toNat = uy
  have hu_err : ‖toC (ux, uy) - (1 - circleMap 0 1 t)⁻¹‖ ≤ 3147 / S_REAL := by
    rw [← hux_def, ← huy_def]; exact out_u_sound ht3 htpi hz_err
  generalize hrHi_def : normCeil52 ux uy + 3200 = rHi
  have hur : ‖(1 - circleMap 0 1 t)⁻¹‖ ≤ (rHi : ℝ) / S_REAL := by
    have htri := norm_add_le ((1 - circleMap 0 1 t)⁻¹ - toC (ux, uy)) (toC (ux, uy))
    rw [sub_add_cancel, norm_sub_rev] at htri
    have hhyp := norm_toC_le_normCeil52 ux uy
    have h3200 : (rHi : ℝ) / S_REAL = (normCeil52 ux uy : ℝ) / S_REAL + 3200 / S_REAL := by
      rw [← hrHi_def]; push_cast; rw [add_div]
    have h3147 : 3147 / S_REAL ≤ 3200 / S_REAL := div_le_div_of_nonneg_right (by norm_num) hS.le
    linarith
  have hp2 := out_p2_sound ht3 htpi hz_err hu_err hur
  let d := chooseDepthAux 8 4 rHi
  let ps := pow2SquaresStrict d ux uy
  let vp := prefixFrom11 d aVal52Lit
  let dp := prefixFrom11 d aDer52Lit
  let v := estrinEval vp.1 ps vp.2
  let dv := estrinEval dp.1 ps dp.2
  let p2v := (fpComplexMul ux uy v.1 v.2).1
  let q2 := fpComplexMul ux uy ux uy
  let iz := fpComplexMul (-zy) zx q2.1 q2.2
  let p2d := (fpComplexMul iz.1 iz.2 dv.1 dv.2).1
  have hp2v : |(p2v : ℝ) / S_REAL - p2Out certA 2000 t| ≤ 488050 / S_REAL := hp2.1
  have hp2d : |(p2d : ℝ) / S_REAL - p2OutD1 certA 2000 t| ≤ 8507000 / S_REAL := hp2.2
  have hpl : |(pl : ℝ) / S_REAL - Real.log (2 * Real.sin (t / 2))| ≤ 3345 / S_REAL := hlog.1
  have hpld : |(pld : ℝ) / S_REAL - Real.cos (t / 2) / (2 * Real.sin (t / 2))| ≤ 3146 / S_REAL := hlog.2
  have h_1m_pl := hmul_prod oneMinusA0Lo52 pl (1 - certA 0) (Real.log (2 * Real.sin (t / 2))) (3345 / S_REAL) h1m_01.1 h1m_01.2 h1ma0_err hpl hlog_bd
  have h_1m_pld := hmul_prod oneMinusA0Lo52 pld (1 - certA 0) (Real.cos (t / 2) / (2 * Real.sin (t / 2))) (3146 / S_REAL) h1m_01.1 h1m_01.2 h1ma0_err hpld hcot_bd
  have h_a0_pl := hmul_prod a0Lo52 pl (certA 0) (Real.log (2 * Real.sin (t / 2))) (3345 / S_REAL) ha0_01.1 ha0_01.2 ha0_err hpl hlog_bd
  have h_a0_pld := hmul_prod a0Lo52 pld (certA 0) (Real.cos (t / 2) / (2 * Real.sin (t / 2))) (3146 / S_REAL) ha0_01.1 ha0_01.2 ha0_err hpld hcot_bd
  have hp1 : |(p1Node j : ℝ) / S_REAL - p1Cos certA 2000 t| ≤ 110000 / S_REAL := p1Node_sound j (by omega)
  have hd1 : |(d1Node j : ℝ) / S_REAL - p1CosD1 certA 2000 t| ≤ 130000 / S_REAL := by
    have h := d1Node_sound j (by omega)
    have heq : -∑ k ∈ Finset.Icc 1 2000, certA k * Real.sin ((k : ℝ) * t) = p1CosD1 certA 2000 t := by
      unfold p1CosD1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rwa [heq] at h
  have hn_eq : n = ⟨fpMulLo oneMinusA0Lo52 pl + p1Node j + p2v + E_LO_52,
      fpMulLo oneMinusA0Lo52 pld + d1Node j + p2d,
      fpMulLo a0Lo52 pl - p2v, fpMulLo a0Lo52 pld - p2d⟩ :=
    evalNode_true_simp j zx zy ux uy rHi hz_def hux_def huy_def hrHi_def
  rw [hn_eq]; dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiff : (((fpMulLo oneMinusA0Lo52 pl + p1Node j + p2v + E_LO_52 : Int) : ℝ) / S_REAL) -
        ((1 - certA 0) * Real.log (2 * Real.sin (t / 2)) + p1Cos certA 2000 t + p2Out certA 2000 t + (E_LO_52 : ℝ) / S_REAL) =
        ((fpMulLo oneMinusA0Lo52 pl : ℝ) / S_REAL - (1 - certA 0) * Real.log (2 * Real.sin (t / 2))) +
        ((p1Node j : ℝ) / S_REAL - p1Cos certA 2000 t) + ((p2v : ℝ) / S_REAL - p2Out certA 2000 t) := by push_cast; ring
    rw [hdiff]
    have ha := abs_add_le (((fpMulLo oneMinusA0Lo52 pl : ℝ) / S_REAL - (1 - certA 0) * Real.log (2 * Real.sin (t / 2))) + ((p1Node j : ℝ) / S_REAL - p1Cos certA 2000 t)) ((p2v : ℝ) / S_REAL - p2Out certA 2000 t)
    have hb := abs_add_le ((fpMulLo oneMinusA0Lo52 pl : ℝ) / S_REAL - (1 - certA 0) * Real.log (2 * Real.sin (t / 2))) ((p1Node j : ℝ) / S_REAL - p1Cos certA 2000 t)
    have hnum : (3345 / S_REAL + 2 / S_REAL) + 110000 / S_REAL + 488050 / S_REAL ≤ 601500 / S_REAL := by rw [S_REAL_eq]; norm_num
    linarith
  · have hdiff : (((fpMulLo oneMinusA0Lo52 pld + d1Node j + p2d : Int) : ℝ) / S_REAL) -
        ((1 - certA 0) * (Real.cos (t / 2) / (2 * Real.sin (t / 2))) + p1CosD1 certA 2000 t + p2OutD1 certA 2000 t) =
        ((fpMulLo oneMinusA0Lo52 pld : ℝ) / S_REAL - (1 - certA 0) * (Real.cos (t / 2) / (2 * Real.sin (t / 2)))) +
        ((d1Node j : ℝ) / S_REAL - p1CosD1 certA 2000 t) + ((p2d : ℝ) / S_REAL - p2OutD1 certA 2000 t) := by push_cast; ring
    rw [hdiff]
    have ha := abs_add_le (((fpMulLo oneMinusA0Lo52 pld : ℝ) / S_REAL - (1 - certA 0) * (Real.cos (t / 2) / (2 * Real.sin (t / 2)))) + ((d1Node j : ℝ) / S_REAL - p1CosD1 certA 2000 t)) ((p2d : ℝ) / S_REAL - p2OutD1 certA 2000 t)
    have hb := abs_add_le ((fpMulLo oneMinusA0Lo52 pld : ℝ) / S_REAL - (1 - certA 0) * (Real.cos (t / 2) / (2 * Real.sin (t / 2)))) ((d1Node j : ℝ) / S_REAL - p1CosD1 certA 2000 t)
    have hnum : (3146 / S_REAL + 2 / S_REAL) + 130000 / S_REAL + 8507000 / S_REAL ≤ 8640500 / S_REAL := by rw [S_REAL_eq]; norm_num
    linarith
  · have hdiff : (((fpMulLo a0Lo52 pl - p2v : Int) : ℝ) / S_REAL) - (certA 0 * Real.log (2 * Real.sin (t / 2)) - p2Out certA 2000 t) =
        ((fpMulLo a0Lo52 pl : ℝ) / S_REAL - certA 0 * Real.log (2 * Real.sin (t / 2))) - ((p2v : ℝ) / S_REAL - p2Out certA 2000 t) := by push_cast; ring
    rw [hdiff]
    have hnum : (3345 / S_REAL + 2 / S_REAL) + 488050 / S_REAL ≤ 491500 / S_REAL := by rw [S_REAL_eq]; norm_num
    exact le_trans (abs_sub _ _) (by linarith)
  · have hdiff : (((fpMulLo a0Lo52 pld - p2d : Int) : ℝ) / S_REAL) - (certA 0 * (Real.cos (t / 2) / (2 * Real.sin (t / 2))) - p2OutD1 certA 2000 t) =
        ((fpMulLo a0Lo52 pld : ℝ) / S_REAL - certA 0 * (Real.cos (t / 2) / (2 * Real.sin (t / 2)))) - ((p2d : ℝ) / S_REAL - p2OutD1 certA 2000 t) := by push_cast; ring
    rw [hdiff]
    have hnum : (3146 / S_REAL + 2 / S_REAL) + 8507000 / S_REAL ≤ 8510500 / S_REAL := by rw [S_REAL_eq]; norm_num
    exact le_trans (abs_sub _ _) (by linarith)

end ZhangZagierC82a
