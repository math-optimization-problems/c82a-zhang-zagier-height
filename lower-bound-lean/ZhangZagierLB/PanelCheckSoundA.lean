module

public import ZhangZagierLB.PolyApplyMainB
public import ZhangZagierLB.IbpSound

@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory


theorem hermiteCubic_perturb {a b y0 y1 d0 d1 y0' y1' d0' d1' t eY eD : ℝ}
    (hab : a < b) (ht1 : a ≤ t) (ht2 : t ≤ b)
    (hy0 : |y0' - y0| ≤ eY) (hy1 : |y1' - y1| ≤ eY)
    (hd0 : |d0' - d0| ≤ eD) (hd1 : |d1' - d1| ≤ eD) :
    |hermiteCubic a b y0' y1' d0' d1' t - hermiteCubic a b y0 y1 d0 d1 t| ≤
      eY + ((b - a) / 4) * eD := by
  have hh : 0 < b - a := sub_pos.mpr hab
  set h := b - a
  set u := (t - (a + b) / 2) / h
  have hu1 : -(1 / 2 : ℝ) ≤ u := by dsimp only [u, h]; rw [le_div_iff₀ hh]; linarith
  have hu2 : u ≤ 1 / 2 := by dsimp only [u, h]; rw [div_le_iff₀ hh]; linarith
  have hdiff : hermiteCubic a b y0' y1' d0' d1' t - hermiteCubic a b y0 y1 d0 d1 t =
      ((1 / 2 - u) ^ 2 * (2 + 2 * u)) * (y0' - y0) +
      ((1 / 2 + u) ^ 2 * (2 - 2 * u)) * (y1' - y1) +
      (h * ((1 / 2 - u) ^ 2 * (1 / 2 + u))) * (d0' - d0) +
      (-(h * ((1 / 2 + u) ^ 2 * (1 / 2 - u)))) * (d1' - d1) := by
    unfold hermiteCubic; dsimp only [u, h]; ring
  rw [hdiff]
  have h00 : 0 ≤ (1 / 2 - u) ^ 2 * (2 + 2 * u) := by nlinarith [sq_nonneg (1 / 2 - u)]
  have h01 : 0 ≤ (1 / 2 + u) ^ 2 * (2 - 2 * u) := by nlinarith [sq_nonneg (1 / 2 + u)]
  have h10 : 0 ≤ h * ((1 / 2 - u) ^ 2 * (1 / 2 + u)) := by
    have : 0 ≤ (1 / 2 - u) ^ 2 * (1 / 2 + u) := by nlinarith [sq_nonneg (1 / 2 - u)]
    positivity
  have h11 : 0 ≤ h * ((1 / 2 + u) ^ 2 * (1 / 2 - u)) := by
    have : 0 ≤ (1 / 2 + u) ^ 2 * (1 / 2 - u) := by nlinarith [sq_nonneg (1 / 2 + u)]
    positivity
  have hsum_y : (1 / 2 - u) ^ 2 * (2 + 2 * u) + (1 / 2 + u) ^ 2 * (2 - 2 * u) = 1 := by ring
  have hsum_d : h * ((1 / 2 - u) ^ 2 * (1 / 2 + u)) + h * ((1 / 2 + u) ^ 2 * (1 / 2 - u)) ≤ h / 4 := by
    have hid : h * ((1 / 2 - u) ^ 2 * (1 / 2 + u)) + h * ((1 / 2 + u) ^ 2 * (1 / 2 - u)) = h * (1 / 4 - u ^ 2) := by ring
    rw [hid]; nlinarith [sq_nonneg u]
  have heY_nn : 0 ≤ eY := le_trans (abs_nonneg _) hy0
  have heD_nn : 0 ≤ eD := le_trans (abs_nonneg _) hd0
  have ht1' : |((1 / 2 - u) ^ 2 * (2 + 2 * u)) * (y0' - y0)| ≤ ((1 / 2 - u) ^ 2 * (2 + 2 * u)) * eY := by
    rw [abs_mul, abs_of_nonneg h00]; exact mul_le_mul_of_nonneg_left hy0 h00
  have ht2' : |((1 / 2 + u) ^ 2 * (2 - 2 * u)) * (y1' - y1)| ≤ ((1 / 2 + u) ^ 2 * (2 - 2 * u)) * eY := by
    rw [abs_mul, abs_of_nonneg h01]; exact mul_le_mul_of_nonneg_left hy1 h01
  have ht3' : |(h * ((1 / 2 - u) ^ 2 * (1 / 2 + u))) * (d0' - d0)| ≤ (h * ((1 / 2 - u) ^ 2 * (1 / 2 + u))) * eD := by
    rw [abs_mul, abs_of_nonneg h10]; exact mul_le_mul_of_nonneg_left hd0 h10
  have ht4' : |(-(h * ((1 / 2 + u) ^ 2 * (1 / 2 - u)))) * (d1' - d1)| ≤ (h * ((1 / 2 + u) ^ 2 * (1 / 2 - u))) * eD := by
    rw [abs_mul, abs_neg, abs_of_nonneg h11]; exact mul_le_mul_of_nonneg_left hd1 h11
  have ha := abs_add_le (((1 / 2 - u) ^ 2 * (2 + 2 * u)) * (y0' - y0) + ((1 / 2 + u) ^ 2 * (2 - 2 * u)) * (y1' - y1) +
      (h * ((1 / 2 - u) ^ 2 * (1 / 2 + u))) * (d0' - d0)) ((-(h * ((1 / 2 + u) ^ 2 * (1 / 2 - u)))) * (d1' - d1))
  have hb := abs_add_le (((1 / 2 - u) ^ 2 * (2 + 2 * u)) * (y0' - y0) + ((1 / 2 + u) ^ 2 * (2 - 2 * u)) * (y1' - y1))
      ((h * ((1 / 2 - u) ^ 2 * (1 / 2 + u))) * (d0' - d0))
  have hc := abs_add_le (((1 / 2 - u) ^ 2 * (2 + 2 * u)) * (y0' - y0)) (((1 / 2 + u) ^ 2 * (2 - 2 * u)) * (y1' - y1))
  have hmul_y : ((1 / 2 - u) ^ 2 * (2 + 2 * u)) * eY + ((1 / 2 + u) ^ 2 * (2 - 2 * u)) * eY = eY := by
    rw [← add_mul, hsum_y, one_mul]
  have hmul_d : (h * ((1 / 2 - u) ^ 2 * (1 / 2 + u))) * eD + (h * ((1 / 2 + u) ^ 2 * (1 / 2 - u))) * eD ≤ (h / 4) * eD := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right hsum_d heD_nn
  linarith

private theorem checkPanel52Aux_succ (evalSub : Int → Int → Int → Int → CubicState → Bool)
    (d : Nat) (zx zy hLo hHi : Int) (st : CubicState)
    (hok : checkPanel52Aux evalSub (d + 1) zx zy hLo hHi st = true) :
    evalSub zx zy hLo hHi st = true ∨
    (let rot := subRot (3 - (d + 1))
     let hLo2 := intDivFloor hLo 2; let hHi2 := intDivCeil hHi 2
     let checkHalf (sgn : Int) : Bool :=
       let z2 := fpComplexMul zx zy rot.1 (sgn * rot.2)
       let ng0 := st.g0 + intDivFloor (sgn * st.g1) 4 + intDivFloor st.g2 16 + intDivFloor (sgn * st.g3) 64
       let ng1 := intDivFloor st.g1 2 + intDivFloor (sgn * st.g2) 4 + intDivFloor (3 * st.g3) 32
       let ng2 := intDivFloor st.g2 4 + intDivFloor (3 * sgn * st.g3) 16
       let ng3 := intDivFloor st.g3 8
       checkPanel52Aux evalSub d z2.1 z2.2 hLo2 hHi2 ⟨ng0, ng1, ng2, ng3, st.rem + 8⟩
     checkHalf (-1) = true ∧ checkHalf 1 = true) := by
  unfold checkPanel52Aux at hok
  cases h : evalSub zx zy hLo hHi st
  · right
    simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, evalStrictInt_eq, matchPair_eq] at hok
    exact hok
  · left; rfl

private theorem checkPanel52Aux_sound
    (evalSub : Int → Int → Int → Int → CubicState → Bool)
    (hevalSub : ∀ {lvl : Nat}, lvl < 4 → ∀ {zx zy : Int} {st0 : CubicState} {tm u : ℝ},
      ‖toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ 2000 / S_REAL →
      -(1 / 2 : ℝ) ≤ u → u ≤ 1 / 2 →
      circleMap 0 1 (tm + u * (π / (12288 * (2 : ℝ) ^ lvl))) ∉ symZeroSet certPolys →
      evalSub zx zy (hBoundsAt lvl).1 (hBoundsAt lvl).2 st0 = true →
      (target52 : ℝ) / S_REAL ≤ evalCubic st0 u -
        (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval
          (circleMap 0 1 (tm + u * (π / (12288 * (2 : ℝ) ^ lvl))))‖)).sum) :
    ∀ (depth : Nat), depth ≤ 3 →
      ∀ {zx zy : Int} {st : CubicState} {tm : ℝ},
        ‖toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ (1572 + 131 * ((3 - depth : Nat) : ℝ)) / S_REAL →
        checkPanel52Aux evalSub depth zx zy (hBoundsAt (3 - depth)).1 (hBoundsAt (3 - depth)).2 st = true →
        ∀ u : ℝ, -(1 / 2 : ℝ) ≤ u → u ≤ 1 / 2 →
          circleMap 0 1 (tm + u * (π / (12288 * (2 : ℝ) ^ (3 - depth)))) ∉ symZeroSet certPolys →
          (target52 : ℝ) / S_REAL ≤ evalCubic st u -
            (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval
              (circleMap 0 1 (tm + u * (π / (12288 * (2 : ℝ) ^ (3 - depth)))))‖)).sum
  | 0, _, zx, zy, st, tm, hz_err, hok, u, hu1, hu2, hnotz => by
      have hz2000 : ‖toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ 2000 / S_REAL := by
        refine le_trans hz_err (div_le_div_of_nonneg_right ?_ S_REAL_pos.le); norm_num
      exact hevalSub (lvl := 3) (by omega) hz2000 hu1 hu2 hnotz hok
  | d + 1, hd, zx, zy, st, tm, hz_err, hok, u, hu1, hu2, hnotz => by
      have hS := S_REAL_pos
      have hlvl : 3 - (d + 1) < 4 := by omega
      have hz2000 : ‖toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ 2000 / S_REAL := by
        have h3d : ((3 - (d + 1) : Nat) : ℝ) ≤ 2 := by exact_mod_cast (show 3 - (d + 1) ≤ 2 by omega)
        exact le_trans hz_err (div_le_div_of_nonneg_right (by linarith) hS.le)
      rcases checkPanel52Aux_succ evalSub d zx zy (hBoundsAt (3 - (d + 1))).1 (hBoundsAt (3 - (d + 1))).2 st hok with hev | hboth
      · exact hevalSub hlvl hz2000 hu1 hu2 hnotz hev
      · dsimp only at hboth
        set lvl := 3 - (d + 1)
        have hlvl3 : lvl < 3 := by omega
        have hlvl_next : 3 - d = lvl + 1 := by omega
        have hB_next : (intDivFloor (hBoundsAt lvl).1 2, intDivCeil (hBoundsAt lvl).2 2) = hBoundsAt (3 - d) := by
          rw [hlvl_next]; rfl
        have hrot := subRot_sound lvl hlvl3
        set h : ℝ := π / (12288 * (2 : ℝ) ^ lvl)
        have hrot_ang : π / (49152 * (2 ^ lvl : Nat) : ℝ) = h / 4 := by
          dsimp only [h]; push_cast; ring
        rw [hrot_ang] at hrot
        have hhalf : ∀ (sgn : Int) (hsgn : sgn = -1 ∨ sgn = 1) (v : ℝ),
            -(1 / 2 : ℝ) ≤ v → v ≤ 1 / 2 → u = (sgn : ℝ) / 4 + v / 2 →
            checkPanel52Aux evalSub d (fpComplexMul zx zy (subRot lvl).1 (sgn * (subRot lvl).2)).1
              (fpComplexMul zx zy (subRot lvl).1 (sgn * (subRot lvl).2)).2
              (intDivFloor (hBoundsAt lvl).1 2) (intDivCeil (hBoundsAt lvl).2 2)
              ⟨st.g0 + intDivFloor (sgn * st.g1) 4 + intDivFloor st.g2 16 + intDivFloor (sgn * st.g3) 64,
               intDivFloor st.g1 2 + intDivFloor (sgn * st.g2) 4 + intDivFloor (3 * st.g3) 32,
               intDivFloor st.g2 4 + intDivFloor (3 * sgn * st.g3) 16,
               intDivFloor st.g3 8, st.rem + 8⟩ = true →
            (target52 : ℝ) / S_REAL ≤ evalCubic st u -
              (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + u * h))‖)).sum := by
          intro sgn hsgn v hv1 hv2 huv hchk_half
          set rot := subRot lvl
          set tm2 : ℝ := tm + (sgn : ℝ) * (h / 4)
          have htm_eq : tm2 + v * (π / (12288 * (2 : ℝ) ^ (3 - d))) = tm + u * h := by
            rw [hlvl_next, pow_succ]; dsimp only [tm2, h]; rw [huv]; ring
          have hrot_sgn : ‖toC (rot.1, sgn * rot.2) - Complex.exp ((((sgn : ℝ) * (h / 4) : ℝ) : ℂ) * Complex.I)‖ ≤ 92 / S_REAL := by
            rcases hsgn with rfl | rfl
            · have hconj : toC (rot.1, (-1) * rot.2) - Complex.exp (((((-1 : Int) : ℝ) * (h / 4) : ℝ) : ℂ) * Complex.I) =
                  starRingEnd ℂ (toC rot - Complex.exp (((h / 4 : ℝ) : ℂ) * Complex.I)) := by
                apply Complex.ext
                · simp only [Complex.sub_re, Complex.conj_re, toC_re, Complex.exp_mul_I, Complex.add_re,
                    Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero]
                  rw [show ((-1 : Int) : ℝ) * (h / 4) = -(h / 4) by norm_num, Real.cos_neg]
                · simp only [Complex.sub_im, Complex.conj_im, toC_im, Complex.exp_mul_I, Complex.add_im,
                    Complex.cos_ofReal_im, Complex.mul_I_im, Complex.sin_ofReal_re, zero_add,
                    Int.cast_neg, Int.cast_one, neg_one_mul, neg_div]
                  rw [Real.sin_neg]; ring
              rw [hconj, Complex.norm_conj]; exact hrot
            · simpa using hrot
          have hz2_err : ‖toC (fpComplexMul zx zy rot.1 (sgn * rot.2)) - Complex.exp ((tm2 : ℂ) * Complex.I)‖ ≤
              (1572 + 131 * ((3 - d : Nat) : ℝ)) / S_REAL := by
            have hexp2 : Complex.exp ((tm2 : ℂ) * Complex.I) =
                Complex.exp ((tm : ℂ) * Complex.I) * Complex.exp ((((sgn : ℝ) * (h / 4) : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; dsimp only [tm2]; congr 1; push_cast; ring
            rw [hexp2]
            have hdecomp : toC (fpComplexMul zx zy rot.1 (sgn * rot.2)) -
                Complex.exp ((tm : ℂ) * Complex.I) * Complex.exp ((((sgn : ℝ) * (h / 4) : ℝ) : ℂ) * Complex.I) =
                (toC (fpComplexMul zx zy rot.1 (sgn * rot.2)) - toC (zx, zy) * toC (rot.1, sgn * rot.2)) +
                toC (zx, zy) * (toC (rot.1, sgn * rot.2) - Complex.exp ((((sgn : ℝ) * (h / 4) : ℝ) : ℂ) * Complex.I)) +
                (toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)) * Complex.exp ((((sgn : ℝ) * (h / 4) : ℝ) : ℂ) * Complex.I) := by ring
            rw [hdecomp]
            have hcm := norm_toC_fpComplexMul_sub zx zy rot.1 (sgn * rot.2)
            have hz_norm : ‖toC (zx, zy)‖ ≤ 1 + 2000 / S_REAL := by
              have := norm_add_le (toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)) (Complex.exp ((tm : ℂ) * Complex.I))
              rw [sub_add_cancel, Complex.norm_exp_ofReal_mul_I] at this; linarith
            have ht2 : ‖toC (zx, zy) * (toC (rot.1, sgn * rot.2) - Complex.exp ((((sgn : ℝ) * (h / 4) : ℝ) : ℂ) * Complex.I))‖ ≤
                (1 + 2000 / S_REAL) * (92 / S_REAL) := by
              rw [norm_mul]; exact mul_le_mul hz_norm hrot_sgn (norm_nonneg _) (by positivity)
            have ht3 : ‖(toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)) * Complex.exp ((((sgn : ℝ) * (h / 4) : ℝ) : ℂ) * Complex.I)‖ ≤
                (1572 + 131 * (lvl : ℝ)) / S_REAL := by
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz_err
            have ha := norm_add_le
                ((toC (fpComplexMul zx zy rot.1 (sgn * rot.2)) - toC (zx, zy) * toC (rot.1, sgn * rot.2)) +
                  toC (zx, zy) * (toC (rot.1, sgn * rot.2) - Complex.exp ((((sgn : ℝ) * (h / 4) : ℝ) : ℂ) * Complex.I)))
                ((toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)) * Complex.exp ((((sgn : ℝ) * (h / 4) : ℝ) : ℂ) * Complex.I))
            have hb := norm_add_le (toC (fpComplexMul zx zy rot.1 (sgn * rot.2)) - toC (zx, zy) * toC (rot.1, sgn * rot.2))
                (toC (zx, zy) * (toC (rot.1, sgn * rot.2) - Complex.exp ((((sgn : ℝ) * (h / 4) : ℝ) : ℂ) * Complex.I)))
            have h131 : 2 / S_REAL + (1 + 2000 / S_REAL) * (92 / S_REAL) ≤ 131 / S_REAL := by rw [S_REAL_eq]; norm_num
            have hcast : ((3 - d : Nat) : ℝ) = (lvl : ℝ) + 1 := by rw [hlvl_next]; push_cast; ring
            rw [hcast]
            linarith [show (1572 + 131 * ((lvl : ℝ) + 1)) / S_REAL = (1572 + 131 * (lvl : ℝ)) / S_REAL + 131 / S_REAL by ring]
          set st2 : CubicState :=
            ⟨st.g0 + intDivFloor (sgn * st.g1) 4 + intDivFloor st.g2 16 + intDivFloor (sgn * st.g3) 64,
             intDivFloor st.g1 2 + intDivFloor (sgn * st.g2) 4 + intDivFloor (3 * st.g3) 32,
             intDivFloor st.g2 4 + intDivFloor (3 * sgn * st.g3) 16,
             intDivFloor st.g3 8, st.rem + 8⟩
          have hchk' : checkPanel52Aux evalSub d (fpComplexMul zx zy rot.1 (sgn * rot.2)).1 (fpComplexMul zx zy rot.1 (sgn * rot.2)).2
              (hBoundsAt (3 - d)).1 (hBoundsAt (3 - d)).2 st2 = true := by
            have h1 : (hBoundsAt (3 - d)).1 = intDivFloor (hBoundsAt lvl).1 2 := congrArg Prod.fst hB_next.symm
            have h2 : (hBoundsAt (3 - d)).2 = intDivCeil (hBoundsAt lvl).2 2 := congrArg Prod.snd hB_next.symm
            rw [h1, h2]; exact hchk_half
          have hih := checkPanel52Aux_sound evalSub hevalSub d (by omega) hz2_err hchk' v hv1 hv2 (by rwa [htm_eq])
          rw [htm_eq] at hih
          have hrecenter : evalCubic st2 v ≤ evalCubic st u := by
            have hs2 : (sgn : ℝ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
            have hs3 : (sgn : ℝ) ^ 3 = (sgn : ℝ) := by rcases hsgn with rfl | rfl <;> norm_num
            have hv_abs : |v| ≤ 1 / 2 := abs_le.mpr ⟨hv1, hv2⟩
            have hv2_le : v ^ 2 ≤ 1 / 4 := by nlinarith [hv_abs, sq_abs v, abs_nonneg v]
            have hv3_abs : |v ^ 3| ≤ 1 / 8 := by rw [abs_pow]; nlinarith [hv_abs, sq_abs v, abs_nonneg v]
            have hfl01 := intDivFloor_le_S (sgn * st.g1) (b := 4) (by omega)
            have hfl02 := intDivFloor_le_S st.g2 (b := 16) (by omega)
            have hfl03 := intDivFloor_le_S (sgn * st.g3) (b := 64) (by omega)
            have hfl11 := intDivFloor_le_S st.g1 (b := 2) (by omega); have hge11 := intDivFloor_ge_S_sub st.g1 (b := 2) (by omega)
            have hfl12 := intDivFloor_le_S (sgn * st.g2) (b := 4) (by omega); have hge12 := intDivFloor_ge_S_sub (sgn * st.g2) (b := 4) (by omega)
            have hfl13 := intDivFloor_le_S (3 * st.g3) (b := 32) (by omega); have hge13 := intDivFloor_ge_S_sub (3 * st.g3) (b := 32) (by omega)
            have hfl21 := intDivFloor_le_S st.g2 (b := 4) (by omega); have hge21 := intDivFloor_ge_S_sub st.g2 (b := 4) (by omega)
            have hfl22 := intDivFloor_le_S (3 * sgn * st.g3) (b := 16) (by omega); have hge22 := intDivFloor_ge_S_sub (3 * sgn * st.g3) (b := 16) (by omega)
            have hfl31 := intDivFloor_le_S st.g3 (b := 8) (by omega); have hge31 := intDivFloor_ge_S_sub st.g3 (b := 8) (by omega)
            push_cast at hfl01 hfl02 hfl03 hfl11 hge11 hfl12 hge12 hfl13 hge13 hfl21 hge21 hfl22 hge22 hfl31 hge31
            set e0 : ℝ := ((intDivFloor (sgn * st.g1) 4 : ℝ) / S_REAL - (sgn : ℝ) * (st.g1 : ℝ) / S_REAL / 4) +
                ((intDivFloor st.g2 16 : ℝ) / S_REAL - (st.g2 : ℝ) / S_REAL / 16) +
                ((intDivFloor (sgn * st.g3) 64 : ℝ) / S_REAL - (sgn : ℝ) * (st.g3 : ℝ) / S_REAL / 64)
            set e1 : ℝ := ((intDivFloor st.g1 2 : ℝ) / S_REAL - (st.g1 : ℝ) / S_REAL / 2) +
                ((intDivFloor (sgn * st.g2) 4 : ℝ) / S_REAL - (sgn : ℝ) * (st.g2 : ℝ) / S_REAL / 4) +
                ((intDivFloor (3 * st.g3) 32 : ℝ) / S_REAL - 3 * (st.g3 : ℝ) / S_REAL / 32)
            set e2 : ℝ := ((intDivFloor st.g2 4 : ℝ) / S_REAL - (st.g2 : ℝ) / S_REAL / 4) +
                ((intDivFloor (3 * sgn * st.g3) 16 : ℝ) / S_REAL - 3 * (sgn : ℝ) * (st.g3 : ℝ) / S_REAL / 16)
            set e3 : ℝ := (intDivFloor st.g3 8 : ℝ) / S_REAL - (st.g3 : ℝ) / S_REAL / 8
            have he0 : e0 ≤ 0 := by dsimp only [e0]; linarith
            have he1 : |e1| ≤ 3 / S_REAL := by
              dsimp only [e1]; rw [abs_le]
              constructor <;> linarith [show 3 / S_REAL = 3 * (1 / S_REAL) by ring, show (0 : ℝ) < 1 / S_REAL by positivity]
            have he2 : |e2| ≤ 2 / S_REAL := by
              dsimp only [e2]; rw [abs_le]
              constructor <;> linarith [show 2 / S_REAL = 2 * (1 / S_REAL) by ring, show (0 : ℝ) < 1 / S_REAL by positivity]
            have he3 : |e3| ≤ 1 / S_REAL := by dsimp only [e3]; rw [abs_le]; constructor <;> linarith
            have hdiff : evalCubic st2 v - evalCubic st u =
                e0 + e1 * v + e2 * v ^ 2 + e3 * v ^ 3 - 8 / S_REAL := by
              dsimp only [st2]; unfold evalCubic; rw [huv]; dsimp only [e0, e1, e2, e3]; push_cast
              have h1 : (st.g1 : ℝ) * ((sgn : ℝ) / 4 + v / 2) = (sgn : ℝ) * (st.g1 : ℝ) / 4 + (st.g1 : ℝ) / 2 * v := by ring
              have h2 : (st.g2 : ℝ) * ((sgn : ℝ) / 4 + v / 2) ^ 2 =
                  (st.g2 : ℝ) / 16 + (sgn : ℝ) * (st.g2 : ℝ) / 4 * v + (st.g2 : ℝ) / 4 * v ^ 2 := by
                linear_combination ((st.g2 : ℝ) / 16) * hs2
              have h3 : (st.g3 : ℝ) * ((sgn : ℝ) / 4 + v / 2) ^ 3 =
                  (sgn : ℝ) * (st.g3 : ℝ) / 64 + 3 * (st.g3 : ℝ) / 32 * v +
                  3 * (sgn : ℝ) * (st.g3 : ℝ) / 16 * v ^ 2 + (st.g3 : ℝ) / 8 * v ^ 3 := by
                linear_combination ((st.g3 : ℝ) / 64) * hs3 + (3 * (st.g3 : ℝ) * v / 32) * hs2
              rw [h1, h2, h3]; ring
            have ht1 : e1 * v ≤ (3 / S_REAL) * (1 / 2) :=
              le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul he1 hv_abs (abs_nonneg _) (by positivity))
            have ht2 : e2 * v ^ 2 ≤ (2 / S_REAL) * (1 / 4) :=
              le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg v)) (mul_le_mul he2 hv2_le (sq_nonneg v) (by positivity))
            have ht3 : e3 * v ^ 3 ≤ (1 / S_REAL) * (1 / 8) :=
              le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul he3 hv3_abs (abs_nonneg _) (by positivity))
            have hS1 : 0 < 1 / S_REAL := by positivity
            linarith [show (3 / S_REAL) * (1 / 2) + (2 / S_REAL) * (1 / 4) + (1 / S_REAL) * (1 / 8) = (17 / 8) * (1 / S_REAL) by ring,
              show 8 / S_REAL = 8 * (1 / S_REAL) by ring]
          linarith
        rcases le_total u 0 with hu_neg | hu_pos
        · exact hhalf (-1) (Or.inl rfl) (2 * u + 1 / 2) (by linarith) (by linarith) (by push_cast; ring) hboth.1
        · exact hhalf 1 (Or.inr rfl) (2 * u - 1 / 2) (by linarith) (by linarith) (by push_cast; ring) hboth.2

theorem checkPanel52_sound
    (depth : Nat) (hd : depth ≤ 3)
    {zx zy : Int} {st : CubicState} {tm : ℝ}
    (hz_err : ‖toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ (1572 + 131 * ((3 - depth : Nat) : ℝ)) / S_REAL)
    (hok : checkPanel52 depth zx zy (hBoundsAt (3 - depth)).1 (hBoundsAt (3 - depth)).2 st = true)
    (u : ℝ) (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2)
    (hnotz : circleMap 0 1 (tm + u * (π / (12288 * (2 : ℝ) ^ (3 - depth)))) ∉ symZeroSet certPolys) :
    (target52 : ℝ) / S_REAL ≤ evalCubic st u -
      (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval
        (circleMap 0 1 (tm + u * (π / (12288 * (2 : ℝ) ^ (3 - depth)))))‖)).sum :=
  checkPanel52Aux_sound evalSub52 evalSub52_sound depth hd hz_err hok u hu1 hu2 hnotz

end ZhangZagierC82a
