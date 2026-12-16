module

public import ZhangZagierLB.PolyApplyMainA

@[expose] public section

namespace ZhangZagierC82a

open Real Complex Polynomial


private theorem evalCubic_sub_g0 (st : CubicState) (a0 : Int) (u w r : ℝ)
    (h : w * r ≤ (a0 : ℝ) / S_REAL) :
    evalCubic ⟨st.g0 - a0, st.g1, st.g2, st.g3, st.rem⟩ u ≤ evalCubic st u - w * r := by
  unfold evalCubic; push_cast
  have hsplit : ((st.g0 : ℝ) - (a0 : ℝ) + (st.g1 : ℝ) * u + (st.g2 : ℝ) * u ^ 2 +
        (st.g3 : ℝ) * u ^ 3 - (st.rem : ℝ)) / S_REAL =
      ((st.g0 : ℝ) + (st.g1 : ℝ) * u + (st.g2 : ℝ) * u ^ 2 + (st.g3 : ℝ) * u ^ 3 - (st.rem : ℝ)) / S_REAL -
      (a0 : ℝ) / S_REAL := by ring
  linarith only [h, hsplit]

private theorem evalCubic_sub_step (st : CubicState) (a0 a1 a2 a3 ar : Int) (u w r : ℝ)
    (h : w * r ≤ ((a0 : ℝ) + (a1 : ℝ) * u + (a2 : ℝ) * u ^ 2 + (a3 : ℝ) * u ^ 3 + (ar : ℝ)) / S_REAL) :
    evalCubic ⟨st.g0 - a0, st.g1 - a1, st.g2 - a2, st.g3 - a3, st.rem + ar⟩ u ≤ evalCubic st u - w * r := by
  unfold evalCubic; push_cast
  have hsplit : ((st.g0 : ℝ) - (a0 : ℝ) + ((st.g1 : ℝ) - (a1 : ℝ)) * u + ((st.g2 : ℝ) - (a2 : ℝ)) * u ^ 2 +
        ((st.g3 : ℝ) - (a3 : ℝ)) * u ^ 3 - ((st.rem : ℝ) + (ar : ℝ))) / S_REAL =
      ((st.g0 : ℝ) + (st.g1 : ℝ) * u + (st.g2 : ℝ) * u ^ 2 + (st.g3 : ℝ) * u ^ 3 - (st.rem : ℝ)) / S_REAL -
      ((a0 : ℝ) + (a1 : ℝ) * u + (a2 : ℝ) * u ^ 2 + (a3 : ℝ) * u ^ 3 + (ar : ℝ)) / S_REAL := by ring
  linarith only [h, hsplit]

private theorem evalStrictInt_of {α : Type} {x y : Int} (h : x = y) (k : Int → α) :
    evalStrictInt x k = k y := by rw [h, evalStrictInt_eq]

private theorem bNat_of {α : Type} {x y : Nat} (h : x = y) (k : Nat → α) :
    bNat x k = k y := by rw [h, bNat_eq]

theorem applyOnePoly_sound
    {zx zy hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid : Int}
    {ps : PolySpec} {st : CubicState} {w tm h u : ℝ} {Q : Polynomial ℤ}
    (hps : PolySpecSound ps w Q)
    (hz_err : ‖toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ 2000 / S_REAL)
    (hh_pos : 0 < h) (hh_le : h ≤ (hHi : ℝ) / S_REAL) (hh2_le : h ^ 2 ≤ (h2Hi : ℝ) / S_REAL) (hh3_le : h ^ 3 ≤ (h3Hi : ℝ) / S_REAL)
    (hhMid_lo : (hMid : ℝ) / S_REAL ≤ h) (hhMid_err : h - (hMid : ℝ) / S_REAL ≤ 1 / S_REAL)
    (hrad1 : h / 2 ≤ (radHi : ℝ) / S_REAL) (hrad1_le : (radHi : ℝ) / S_REAL ≤ 1 / 1000)
    (hrad2 : (h / 2) ^ 2 ≤ (rad2Hi : ℝ) / S_REAL) (hrad2_le : (rad2Hi : ℝ) / S_REAL ≤ 1 / 1000)
    (hrad3 : (h / 2) ^ 3 ≤ (rad3Hi : ℝ) / S_REAL) (hrad3_le : (rad3Hi : ℝ) / S_REAL ≤ 1 / 1000)
    (hslack : (ps.m4 : ℝ) * (h / 2) ^ 4 / 24 +
        ((∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2) + (ps.ev2 : ℝ) / S_REAL) *
          |h ^ 2 - (h2Mid : ℝ) / S_REAL| / 8 +
        ((ps.m3 : ℝ) + (ps.ev3 : ℝ) / S_REAL) * |h ^ 3 - (h3Mid : ℝ) / S_REAL| / 48 ≤
        (ps.m4 : ℝ) * ((rad4Hi : ℝ) / S_REAL) / 24)
    (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2)
    (hRne : ((symPoly Q).map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + u * h)) ≠ 0) :
    evalCubic (applyOnePoly zx zy hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid ps st) u ≤
      evalCubic st u - w * Real.log ‖((symPoly Q).map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + u * h))‖ := by
  have hS := S_REAL_pos
  let v := evalPolyLoop zx zy ps.coeffs 0 SCALE_INT 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  let av0Lo : Int := Int.ofNat (normFloor52 v.v0x v.v0y) - Int.ofNat ps.ev0
  by_cases hnear : av0Lo < AV_THRESH
  · have hret : applyOnePoly zx zy hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid ps st =
        let av0Hi : Nat := normCeil52 v.v0x v.v0y + ps.ev0
        let av1Hi : Int := Int.ofNat (normCeil52 v.v1x v.v1y + ps.ev1)
        let av2Hi : Int := Int.ofNat (normCeil52 v.v2x v.v2y + ps.ev2)
        let uHi : Int := Int.ofNat av0Hi + fpMulHi av1Hi radHi + intDivCeil (fpMulHi av2Hi rad2Hi) 2 +
          intDivCeil (Int.ofNat ps.m3 * rad3Hi) 6
        let lU := fastLogNat52 (max uHi.toNat 1)
        let wLog := if lU.hi ≥ 0 then fpMulHi ps.wHi lU.hi else fpMulHi ps.wLo lU.hi
        ⟨st.g0 - wLog, st.g1, st.g2, st.g3, st.rem⟩ := by
      unfold applyOnePoly applyOnePolyFromVals
      rw [evalStrictPolyDeriv_eq]
      cases st with
      | mk sg0 sg1 sg2 sg3 srem =>
        dsimp only
        rw [evalStrictInt_of (y := av0Lo) rfl, bNat_eq]
        simp only [hnear, ↓reduceIte, evalStrictInt_eq]; rfl
    rw [hret]
    exact evalCubic_sub_g0 st _ u w _
      (applyOnePoly_nearZero_sound hps hz_err hh_pos hrad1 hrad1_le hrad2 hrad2_le hrad3 hrad3_le hu1 hu2 hRne)
  · have herr := applyOnePoly_errQ_sound hps hz_err hh_pos hh_le hh2_le hh3_le hhMid_lo hhMid_err hslack hu1 hu2 hnear
    dsimp only at herr
    let av0Hi : Nat := normCeil52 v.v0x v.v0y + ps.ev0
    let av0LoN : Nat := av0Lo.toNat
    have hev := evalPolyLoop_sound ps.coeffs hps.hlen zx zy tm hz_err
    dsimp only at hev
    have hv0_err : ‖toC (v.v0x, v.v0y) - polyEvalDeriv ps.coeffs 0 tm‖ ≤ (ps.ev0 : ℝ) / S_REAL :=
      le_trans hev.1 (by
        have := div_le_div_of_nonneg_right hps.hev0 hS.le
        linarith [show (∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ)) * (2003 / S_REAL) =
          ((∑ k ∈ Finset.range ps.coeffs.length, ((ps.coeffs.getD k 0).natAbs : ℝ) * (k : ℝ)) * 2003) / S_REAL by ring])
    have hv0_le : ‖polyEvalDeriv ps.coeffs 0 tm‖ ≤ (av0Hi : ℝ) / S_REAL := by
      have htri := norm_add_le (polyEvalDeriv ps.coeffs 0 tm - toC (v.v0x, v.v0y)) (toC (v.v0x, v.v0y))
      rw [sub_add_cancel, norm_sub_rev (polyEvalDeriv ps.coeffs 0 tm) (toC (v.v0x, v.v0y))] at htri
      have hhyp := norm_toC_le_normCeil52 v.v0x v.v0y
      dsimp only [av0Hi]; push_cast; rw [add_div]; linarith
    have hav_pos : 0 < av0Hi := by
      have hR : (0 : ℝ) < (av0Hi : ℝ) / S_REAL := lt_of_lt_of_le (norm_pos_iff.mpr herr.1) hv0_le
      have hR2 : (0 : ℝ) < (av0Hi : ℝ) := by have := mul_pos hR hS; rwa [div_mul_cancel₀ _ hS.ne'] at this
      exact_mod_cast hR2
    have hav_lt : av0Hi < 2 ^ 115 := by
      have h0 : ‖polyEvalDeriv ps.coeffs 0 tm‖ ≤ 3000 := le_trans (by simpa using norm_polyEvalDeriv_le ps.coeffs 0 tm) hps.hm0
      have h1 : ‖toC (v.v0x, v.v0y)‖ ≤ 3000 + (ps.ev0 : ℝ) / S_REAL := by
        have := norm_add_le (toC (v.v0x, v.v0y) - polyEvalDeriv ps.coeffs 0 tm) (polyEvalDeriv ps.coeffs 0 tm)
        rw [sub_add_cancel] at this; linarith
      have h2 := normCeil52_real_le v.v0x v.v0y
      have hev0R : (ps.ev0 : ℝ) ≤ 50000000 := by exact_mod_cast hps.hev0_cap
      have hcap : (av0Hi : ℝ) / S_REAL ≤ 10000 := by
        have hc : 2 * (3000 + 50000000 / S_REAL) + 1 / S_REAL + 50000000 / S_REAL ≤ 10000 := by rw [S_REAL_eq]; norm_num
        dsimp only [av0Hi]; push_cast; rw [add_div]
        have : (ps.ev0 : ℝ) / S_REAL ≤ 50000000 / S_REAL := div_le_div_of_nonneg_right hev0R hS.le
        linarith
      have hR : (av0Hi : ℝ) < ((2 ^ 115 : Nat) : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hcap hS.le; rw [div_mul_cancel₀ _ hS.ne'] at hm
        have hbig : (10000 : ℝ) * S_REAL < ((2 ^ 115 : Nat) : ℝ) := by rw [S_REAL_eq]; norm_num
        linarith
      exact_mod_cast hR
    let den : Nat := (v.v0x * v.v0x + v.v0y * v.v0y).toNat
    let a1x := fpMulLo v.v1x hMid; let a1y := fpMulLo v.v1y hMid
    let a2x := intDivFloor (fpMulLo v.v2x h2Mid) 2; let a2y := intDivFloor (fpMulLo v.v2y h2Mid) 2
    let a3x := intDivFloor (fpMulLo v.v3x h3Mid) 6; let a3y := intDivFloor (fpMulLo v.v3y h3Mid) 6
    let q1x := intDivFloor ((a1x * v.v0x + a1y * v.v0y) * SCALE_INT) den
    let q1y := intDivFloor ((a1y * v.v0x - a1x * v.v0y) * SCALE_INT) den
    let q2x := intDivFloor ((a2x * v.v0x + a2y * v.v0y) * SCALE_INT) den
    let q2y := intDivFloor ((a2y * v.v0x - a2x * v.v0y) * SCALE_INT) den
    let q3x := intDivFloor ((a3x * v.v0x + a3y * v.v0y) * SCALE_INT) den
    let q3y := intDivFloor ((a3y * v.v0x - a3x * v.v0y) * SCALE_INT) den
    let q1n : Int := Int.ofNat (normCeil52 q1x q1y)
    let q2n : Int := Int.ofNat (normCeil52 q2x q2y)
    let q3n : Int := Int.ofNat (normCeil52 q3x q3y)
    let errA1 := fpMulHi (Int.ofNat ps.ev1) hHi + intDivCeil (Int.ofNat (normCeil52 v.v1x v.v1y)) SCALE_NAT + 4
    let errA2 := intDivCeil (fpMulHi (Int.ofNat ps.ev2) h2Hi + 2 * intDivCeil (fpMulHi (Int.ofNat (normCeil52 v.v2x v.v2y)) hHi) SCALE_NAT) 2 + 4
    let errA3 := intDivCeil (fpMulHi (Int.ofNat ps.ev3) h3Hi + 3 * intDivCeil (fpMulHi (Int.ofNat (normCeil52 v.v3x v.v3y)) h2Hi) SCALE_NAT) 6 + 4
    let eq1 := intDivCeil ((errA1 + fpMulHi q1n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    let eq2 := intDivCeil ((errA2 + fpMulHi q2n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    let eq3 := intDivCeil ((errA3 + fpMulHi q3n (Int.ofNat ps.ev0)) * SCALE_INT) av0LoN + 2
    let errQ := intDivCeil (Int.ofNat ps.m4 * rad4Hi * SCALE_INT) (24 * av0LoN) +
      intDivCeil eq1 2 + intDivCeil eq2 4 + intDivCeil eq3 8
    have herrQ_nn : 0 ≤ errQ := by
      have hR : (0 : ℝ) ≤ (errQ : ℝ) / S_REAL := le_trans (norm_nonneg _) herr.2
      have hR2 : (0 : ℝ) ≤ (errQ : ℝ) := by have := mul_nonneg hR hS.le; rwa [div_mul_cancel₀ _ hS.ne'] at this
      exact_mod_cast hR2
    have hstep := applyOnePoly_cubic_step herr.1 hRne hu1 hu2 herrQ_nn herr.2 hv0_le hav_pos hav_lt
      hps.hwLo_pos hps.hwHi_eq hps.hw_lo hps.hw_hi
    let u1 := 2 * q1x
    let u2 := 2 * q2x + fpMulLo q1x q1x + fpMulLo q1y q1y
    let u3 := 2 * q3x + 2 * (fpMulLo q1x q2x + fpMulLo q1y q2y)
    let qMax := intDivCeil q1n 2 + intDivCeil q2n 4 + intDivCeil q3n 8 + errQ
    let q23 := intDivCeil q2n 4 + intDivCeil q3n 8
    let remU := fpMulHi q23 q23 + intDivCeil (2 * fpMulHi q1n q3n) 16 + 2 * fpMulHi (SCALE_INT + qMax) errQ + 8
    let A := intDivCeil (intAbs u1) 2
    let B := intDivCeil (intAbs u2 + 2) 4 + intDivCeil (intAbs u3 + 4) 8
    let uMax := A + B + remU
    let l1 := u1
    let l2 := u2 - intDivFloor (fpMulLo u1 u1) 2
    let l3 := u3 - fpMulLo u1 u2 + intDivFloor (fpMulLo (fpMulLo u1 u1) u1) 3
    let AB := A + B
    let ab3mA3 := fpMulHi (fpMulHi AB AB) AB - fpMulLo (fpMulLo A A) A
    let uRound := intDivCeil (intAbs u1 * 4) SCALE_NAT + 32
    let remLog := fpMulHi (SCALE_INT + uMax + fpMulHi uMax uMax) remU +
      intDivCeil (fpMulHi (intAbs u1) (intAbs u3 + 4)) 16 + intDivCeil ab3mA3 3 + uRound
    let lav0 := fastLogNat52 av0Hi
    let wLog0 := if lav0.hi ≥ 0 then fpMulHi ps.wHi lav0.hi else fpMulHi ps.wLo lav0.hi
    let dl1 := intDivFloor (fpMulLo ps.wLo l1) 2
    let dl2 := intDivFloor (fpMulLo ps.wLo l2) 2
    let dl3 := intDivFloor (fpMulLo ps.wLo l3) 2
    let wCoeffErr := intDivCeil (intAbs l1 + 4) 2 + intDivCeil (intAbs l2 + 4) 4 + intDivCeil (intAbs l3 + 4) 8
    let dRem := intDivCeil (fpMulHi ps.wHi remLog) 2 + intDivCeil wCoeffErr SCALE_NAT + 8
    have hret : applyOnePoly zx zy hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid ps st =
        ⟨st.g0 - wLog0, st.g1 - dl1, st.g2 - dl2, st.g3 - dl3, st.rem + dRem⟩ := by
      unfold applyOnePoly applyOnePolyFromVals
      rw [evalStrictPolyDeriv_eq]
      cases st with
      | mk sg0 sg1 sg2 sg3 srem =>
        dsimp only
        rw [evalStrictInt_of (y := av0Lo) rfl, bNat_of (y := av0Hi) rfl]
        simp only [hnear, ↓reduceIte]
        rw [bNat_of (y := den) rfl, bNat_of (y := av0LoN) rfl,
            evalStrictInt_of (y := a1x) rfl, evalStrictInt_of (y := a1y) rfl,
            evalStrictInt_of (y := a2x) rfl, evalStrictInt_of (y := a2y) rfl,
            evalStrictInt_of (y := a3x) rfl, evalStrictInt_of (y := a3y) rfl,
            evalStrictInt_of (y := q1x) rfl, evalStrictInt_of (y := q1y) rfl,
            evalStrictInt_of (y := q2x) rfl, evalStrictInt_of (y := q2y) rfl,
            evalStrictInt_of (y := q3x) rfl, evalStrictInt_of (y := q3y) rfl,
            evalStrictInt_of (y := q1n) rfl, evalStrictInt_of (y := q2n) rfl,
            evalStrictInt_of (y := q3n) rfl, evalStrictInt_of (y := errQ) rfl,
            evalStrictInt_of (y := u1) rfl, evalStrictInt_of (y := u2) rfl,
            evalStrictInt_of (y := u3) rfl, evalStrictInt_of (y := remU) rfl,
            evalStrictInt_of (y := A) rfl, evalStrictInt_of (y := B) rfl,
            evalStrictInt_of (y := uMax) rfl, evalStrictInt_of (y := l2) rfl,
            evalStrictInt_of (y := l3) rfl, evalStrictInt_of (y := AB) rfl,
            evalStrictInt_of (y := remLog) rfl, evalStrictInt_of (y := lav0.hi) rfl,
            evalStrictInt_eq, evalStrictInt_eq, evalStrictInt_eq, evalStrictInt_eq, evalStrictInt_eq]
    rw [hret]
    exact evalCubic_sub_step st _ _ _ _ _ u w _ hstep

theorem evalSub52_sound
    {lvl : Nat} (hlvl : lvl < 4) {zx zy : Int} {st0 : CubicState} {tm u : ℝ}
    (hz_err : ‖toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ 2000 / S_REAL)
    (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2)
    (hnotz : circleMap 0 1 (tm + u * (π / (12288 * (2 : ℝ) ^ lvl))) ∉ symZeroSet certPolys)
    (hok : evalSub52 zx zy (hBoundsAt lvl).1 (hBoundsAt lvl).2 st0 = true) :
    (target52 : ℝ) / S_REAL ≤ evalCubic st0 u -
      (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval
        (circleMap 0 1 (tm + u * (π / (12288 * (2 : ℝ) ^ lvl))))‖)).sum := by
  have hS := S_REAL_pos
  have hslack := depth_rad4_slack lvl hlvl
  dsimp only at hslack
  set hLo := (hBoundsAt lvl).1
  set hHi := (hBoundsAt lvl).2
  set h : ℝ := π / (12288 * (2 : ℝ) ^ lvl)
  set hMid := intDivFloor (hLo + hHi) 2
  set radHi := intDivCeil hHi 2
  set h2Hi := fpMulHi hHi hHi; set h3Hi := fpMulHi h2Hi hHi
  set rad2Hi := fpMulHi radHi radHi; set rad3Hi := fpMulHi rad2Hi radHi; set rad4Hi := fpMulHi rad2Hi rad2Hi
  set h2Mid := fpMulLo hMid hMid; set h3Mid := fpMulLo h2Mid hMid
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_bds : (hLo : ℝ) / S_REAL ≤ h ∧ h ≤ (hHi : ℝ) / S_REAL ∧ (hHi : ℝ) / S_REAL ≤ 1 / 1000 ∧
      (hMid : ℝ) / S_REAL ≤ h ∧ h - (hMid : ℝ) / S_REAL ≤ 1 / S_REAL := by
    have hpi := pi_mem_52
    have hpi_lo : (piLo52 : ℝ) / S_REAL ≤ π := hpi.1.le
    have hpi_hi : π ≤ (piHi52 : ℝ) / S_REAL := hpi.2.le
    unfold piLo52 at hpi_lo; unfold piHi52 at hpi_hi
    rw [S_REAL_eq] at hpi_lo hpi_hi
    dsimp only [hLo, hHi, h, hMid]
    interval_cases lvl
    · have h1 : (hBoundsAt 0).1 = 1151405884119 := rfl
      have h2 : (hBoundsAt 0).2 = 1151405884120 := rfl
      have h3 : intDivFloor ((hBoundsAt 0).1 + (hBoundsAt 0).2) 2 = 1151405884119 := rfl
      rw [h3, h1, h2, S_REAL_eq]; norm_num at hpi_lo hpi_hi
      exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num; linarith, by norm_num; linarith⟩
    · have h1 : (hBoundsAt 1).1 = 575702942059 := rfl
      have h2 : (hBoundsAt 1).2 = 575702942060 := rfl
      have h3 : intDivFloor ((hBoundsAt 1).1 + (hBoundsAt 1).2) 2 = 575702942059 := rfl
      rw [h3, h1, h2, S_REAL_eq]; norm_num at hpi_lo hpi_hi
      exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num; linarith, by norm_num; linarith⟩
    · have h1 : (hBoundsAt 2).1 = 287851471029 := rfl
      have h2 : (hBoundsAt 2).2 = 287851471030 := rfl
      have h3 : intDivFloor ((hBoundsAt 2).1 + (hBoundsAt 2).2) 2 = 287851471029 := rfl
      rw [h3, h1, h2, S_REAL_eq]; norm_num at hpi_lo hpi_hi
      exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num; linarith, by norm_num; linarith⟩
    · have h1 : (hBoundsAt 3).1 = 143925735514 := rfl
      have h2 : (hBoundsAt 3).2 = 143925735515 := rfl
      have h3 : intDivFloor ((hBoundsAt 3).1 + (hBoundsAt 3).2) 2 = 143925735514 := rfl
      rw [h3, h1, h2, S_REAL_eq]; norm_num at hpi_lo hpi_hi
      exact ⟨by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num; linarith, by norm_num; linarith⟩
  have hh_le : h ≤ (hHi : ℝ) / S_REAL := hh_bds.2.1
  have hh_ub : (hHi : ℝ) / S_REAL ≤ 1 / 1000 := hh_bds.2.2.1
  have hhMid_lo : (hMid : ℝ) / S_REAL ≤ h := hh_bds.2.2.2.1
  have hhMid_err : h - (hMid : ℝ) / S_REAL ≤ 1 / S_REAL := hh_bds.2.2.2.2
  have hh2_le : h ^ 2 ≤ (h2Hi : ℝ) / S_REAL := by
    have h1 : h ^ 2 ≤ ((hHi : ℝ) / S_REAL) ^ 2 := pow_le_pow_left₀ hh_pos.le hh_le 2
    have hm := real_le_fpMulHi hHi hHi; rw [← sq] at hm; exact le_trans h1 hm
  have hh3_le : h ^ 3 ≤ (h3Hi : ℝ) / S_REAL := by
    have h1 : h ^ 3 ≤ ((h2Hi : ℝ) / S_REAL) * ((hHi : ℝ) / S_REAL) := by
      rw [pow_succ]; exact mul_le_mul hh2_le hh_le hh_pos.le (le_trans (by positivity) hh2_le)
    exact le_trans h1 (real_le_fpMulHi h2Hi hHi)
  have hrad1 : h / 2 ≤ (radHi : ℝ) / S_REAL :=
    le_trans (div_le_div_of_nonneg_right hh_le (by norm_num : (0 : ℝ) ≤ 2)) (real_le_intDivCeil_S hHi (b := 2) (by omega))
  have hrad1_le : (radHi : ℝ) / S_REAL ≤ 1 / 1000 := by
    have h1 := intDivCeil_le_S_add hHi (b := 2) (by omega)
    push_cast at h1
    have hS1 : 1 / S_REAL ≤ 1 / 10000 := by rw [S_REAL_eq]; norm_num
    linarith
  have hrad2 : (h / 2) ^ 2 ≤ (rad2Hi : ℝ) / S_REAL := by
    have h1 : (h / 2) ^ 2 ≤ ((radHi : ℝ) / S_REAL) ^ 2 := pow_le_pow_left₀ (by positivity) hrad1 2
    have hm := real_le_fpMulHi radHi radHi; rw [← sq] at hm; exact le_trans h1 hm
  have hrad2_le : (rad2Hi : ℝ) / S_REAL ≤ 1 / 1000 := by
    have h1 := fpMulHi_le_real_add radHi radHi
    have h2 : ((radHi : ℝ) / S_REAL) * ((radHi : ℝ) / S_REAL) ≤ (1 / 1000) * (1 / 1000) :=
      mul_le_mul hrad1_le hrad1_le (by linarith [hh_pos]) (by norm_num)
    have hS1 : 1 / S_REAL ≤ 1 / 10000 := by rw [S_REAL_eq]; norm_num
    linarith
  have hrad3 : (h / 2) ^ 3 ≤ (rad3Hi : ℝ) / S_REAL := by
    have h1 : (h / 2) ^ 3 ≤ ((rad2Hi : ℝ) / S_REAL) * ((radHi : ℝ) / S_REAL) := by
      rw [pow_succ]; exact mul_le_mul hrad2 hrad1 (by positivity) (le_trans (by positivity) hrad2)
    exact le_trans h1 (real_le_fpMulHi rad2Hi radHi)
  have hrad3_le : (rad3Hi : ℝ) / S_REAL ≤ 1 / 1000 := by
    have h1 := fpMulHi_le_real_add rad2Hi radHi
    have h2 : ((rad2Hi : ℝ) / S_REAL) * ((radHi : ℝ) / S_REAL) ≤ (1 / 1000) * (1 / 1000) :=
      mul_le_mul hrad2_le hrad1_le (by linarith [hh_pos]) (by norm_num)
    have hS1 : 1 / S_REAL ≤ 1 / 10000 := by rw [S_REAL_eq]; norm_num
    linarith
  have hne : ∀ p ∈ certPolys, ((symPoly p.2).map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + u * h)) ≠ 0 := by
    intro p hp h0; exact hnotz ⟨p, hp, h0⟩
  have hne1 := hne ((polyWNum1 : ℝ) / (certDenom : ℝ), certQ1) (by simp [certPolys])
  have hne2 := hne ((polyWNum2 : ℝ) / (certDenom : ℝ), certQ2) (by simp [certPolys])
  have hne3 := hne ((polyWNum3 : ℝ) / (certDenom : ℝ), certQ3) (by simp [certPolys])
  have hne4 := hne ((polyWNum4 : ℝ) / (certDenom : ℝ), certQ4) (by simp [certPolys])
  set f := fun (s : CubicState) (p : PolySpec) =>
    applyOnePoly zx zy hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid p s
  set st1 := f st0 ⟨w52Lo1, w52Hi1, [0, 1, (-1)], rM3_1, rM4_1, 7512, 12516, 22524, 42540⟩
  set st2 := f st1 ⟨w52Lo2, w52Hi2, [(-1), 1, (-1)], rM3_2, rM4_2, 7512, 12516, 22524, 42540⟩
  set st3 := f st2 ⟨w52Lo3, w52Hi3, [1, (-3), 7, (-10), 11, (-10), 8, (-4), 1], rM3_3, rM4_3, 562968, 2739708, 14749308, 85215636⟩
  set st4 := f st3 ⟨w52Lo4, w52Hi4, [1, (-6), 23, (-61), 124, (-201), 271, (-315), 328, (-311), 269, (-209), 141, (-77), 31, (-8), 1],
    rM3_4, rM4_4, 48143518, 432015370, 4184069614, 43005747130⟩
  have h1 := applyOnePoly_sound (hLo := hLo) (st := st0) polySpecSound_1 hz_err hh_pos hh_le hh2_le hh3_le hhMid_lo hhMid_err
    hrad1 hrad1_le hrad2 hrad2_le hrad3 hrad3_le hslack.1 hu1 hu2 hne1
  have h2 := applyOnePoly_sound (hLo := hLo) (st := st1) polySpecSound_2 hz_err hh_pos hh_le hh2_le hh3_le hhMid_lo hhMid_err
    hrad1 hrad1_le hrad2 hrad2_le hrad3 hrad3_le hslack.2.1 hu1 hu2 hne2
  have h3 := applyOnePoly_sound (hLo := hLo) (st := st2) polySpecSound_3 hz_err hh_pos hh_le hh2_le hh3_le hhMid_lo hhMid_err
    hrad1 hrad1_le hrad2 hrad2_le hrad3 hrad3_le hslack.2.2.1 hu1 hu2 hne3
  have h4 := applyOnePoly_sound (hLo := hLo) (st := st3) polySpecSound_4 hz_err hh_pos hh_le hh2_le hh3_le hhMid_lo hhMid_err
    hrad1 hrad1_le hrad2 hrad2_le hrad3 hrad3_le hslack.2.2.2 hu1 hu2 hne4
  have hchk : checkCubicMin52 st4.g0 st4.g1 st4.g2 st4.g3 st4.rem target52 = true := by
    unfold evalSub52 at hok
    rw [evalStrictInt_of (y := hMid) rfl, evalStrictInt_of (y := radHi) rfl,
        evalStrictInt_of (y := h2Hi) rfl, evalStrictInt_of (y := h3Hi) rfl,
        evalStrictInt_of (y := rad2Hi) rfl, evalStrictInt_of (y := rad3Hi) rfl,
        evalStrictInt_of (y := rad4Hi) rfl, evalStrictInt_of (y := h2Mid) rfl,
        evalStrictInt_of (y := h3Mid) rfl, withZPows17_eq] at hok
    dsimp only [certPolySpecs, List.foldl] at hok
    rw [applyOnePolyWithPows_eq (hlen := by decide),
        applyOnePolyWithPows_eq (hlen := by decide),
        applyOnePolyWithPows_eq (hlen := by decide),
        applyOnePolyWithPows_eq (hlen := by decide)] at hok
    change (match st4 with | ⟨fg0, fg1, fg2, fg3, frem⟩ => checkCubicMin52 fg0 fg1 fg2 fg3 frem target52) = true at hok
    exact hok
  have hmin_div : (target52 : ℝ) / S_REAL ≤ evalCubic st4 u := by
    unfold evalCubic
    exact checkCubicMin52_sound hchk hu1 hu2
  simp only [certPolys, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith

end ZhangZagierC82a
