module

public import C82aUB.Ord2SoundC1c


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex MeasureTheory Filter


theorem den_poly_perturb_step {r tm : ℝ}
    {coeffs : List Int} {alphas : List (Int × Int)}
    (hfac : ∀ w : ℂ, ‖w‖ ≤ 2 →
      ‖evalListC coeffs w - (alphas.map (fun a => denQuadExact a w)).prod‖ ≤ (TOL_320 : ℝ) / F_REAL)
    {mant dSum ptSum : Nat} {exp baseLog : Int} {P_s : ℝ → ℝ}
    (hm_pos : 0 < mant)
    (hbase_le : (baseLog : ℝ) / S_REAL ≤ Real.log (((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp) / 2)
    (hge60 : ¬ baseLog - Int.ofNat ptSum < -60 * S_INT)
    (hqt : ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ a ∈ alphas, denQuadExact a w ≠ 0) ∧
      ((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp * Real.exp (2 * (-(dSum : ℝ) / S_REAL + P_s s)) ≤
        (alphas.map (fun a => ‖denQuadExact a w‖ ^ 2)).prod ∧
      ((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp * Real.exp (2 * (-(ptSum : ℝ) / S_REAL)) ≤
        (alphas.map (fun a => ‖denQuadExact a w‖ ^ 2)).prod) :
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ a ∈ alphas, denQuadExact a w ≠ 0) ∧
      -(60 : ℝ) ≤ (alphas.map (fun a => Real.log ‖denQuadExact a w‖)).sum ∧
      ((baseLog - Int.ofNat dSum - 100000 : Int) : ℝ) / S_REAL + P_s s ≤ Real.log ‖evalListC coeffs w‖ := by
  intro s hs
  rcases hqt s hs with ⟨hne, hlin_m, hpt_m⟩
  set z := circleMap (0 : ℂ) 1 (tm + s)
  set w := z - z ^ 2
  set G : ℂ := (alphas.map (fun a => denQuadExact a w)).prod
  have hG_ne : G ≠ 0 := List.prod_ne_zero (fun h0 => by
    rcases List.mem_map.mp h0 with ⟨a, ha, ha0⟩; exact hne a ha ha0)
  have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr hG_ne
  have hprod_sq : (alphas.map (fun a => ‖denQuadExact a w‖ ^ 2)).prod = ‖G‖ ^ 2 :=
    (sq_norm_list_prod alphas (fun a => denQuadExact a w)).symm
  have hlogG_eq : Real.log ‖G‖ = (alphas.map (fun a => Real.log ‖denQuadExact a w‖)).sum := by
    dsimp only [G]
    clear hlin_m hpt_m hG_ne hG_pos hfac hqt hprod_sq
    induction alphas with
    | nil => simp
    | cons a rest ih =>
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
  have hlog_lin : (baseLog : ℝ) / S_REAL - (dSum : ℝ) / S_REAL + P_s s ≤ Real.log ‖G‖ := by
    have h1 := Real.log_le_log (mul_pos hm_posR (Real.exp_pos _)) hlin_m
    rw [Real.log_mul hm_posR.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, neg_div] at h1
    push_cast at h1; linarith
  have hm60 : -(60 : ℝ) ≤ (baseLog : ℝ) / S_REAL - (ptSum : ℝ) / S_REAL := by
    have hge : -60 * S_INT ≤ baseLog - Int.ofNat ptSum := not_lt.mp hge60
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
    have hinv : ‖G‖⁻¹ ≤ Real.exp 60 := (inv_le_iff_one_le_mul₀ hG_pos).mpr (by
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
  have hlogR_ge : Real.log ‖G‖ - (100000 : ℝ) / S_REAL ≤ Real.log ‖evalListC coeffs w‖ := by
    have h1 := Real.log_le_log (mul_pos hG_pos (by linarith)) hR_ge
    rw [Real.log_mul hG_pos.ne' (by linarith)] at h1
    have h2 := log_one_sub_ge_neg_two_mul hδ0 hδ_half
    have h2δ : 2 * δ ≤ (100000 : ℝ) / S_REAL := by
      have hnum : 2 * (10 : ℝ) ^ (-11 : ℤ) ≤ (100000 : ℝ) / S_REAL := by rw [S_REAL_eq]; norm_num
      exact le_trans (mul_le_mul_of_nonneg_left hδ_le (by norm_num)) hnum
    linarith only [h1, h2, h2δ]
  refine ⟨hne, by linarith [hlogG_eq], ?_⟩
  simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_ofNat]
  rw [sub_div, sub_div]; linarith

theorem num_poly_perturb_step {r tm : ℝ}
    {logLcHi baseLog : Int} {dSum span : Nat} {P_s : ℝ → ℝ}
    {coeffs : List Int} {lc : Int} {q320 : List (Int × Int)} {l320 : List Int}
    (hlc_pos : 0 < lc)
    (hlogLc : Real.log (lc : ℝ) ≤ (logLcHi : ℝ) / S_REAL)
    (hfac : ∀ w : ℂ, ‖w‖ ≤ 2 →
      ‖evalListC coeffs w - (lc : ℂ) * (q320.map (fun q => numQuad320 q w)).prod *
        (l320.map (fun a => numLin320 a w)).prod‖ ≤ (TOL_320 : ℝ) / F_REAL)
    {mc : Nat} {ec : Int} (hmc_pos : 0 < mc)
    (hbase_ge : Real.log (((mc : ℝ) / S_REAL) * (2 : ℝ) ^ ec) / 2 ≤ (baseLog : ℝ) / S_REAL)
    (hspan : ∀ s : ℝ, |s| ≤ r → |P_s s| ≤ (span : ℝ) / S_REAL)
    (hQL : ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod * (l320.map (fun a => ‖numLin320 a w‖ ^ 2)).prod ≤
        ((mc : ℝ) / S_REAL) * (2 : ℝ) ^ ec * Real.exp (2 * ((dSum : ℝ) / S_REAL + P_s s))) :
    let a0p : Int := logLcHi + baseLog + Int.ofNat dSum
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      evalListC coeffs w ≠ 0 →
      (a0p - Int.ofNat span ≥ -59 * S_INT →
        Real.log ‖evalListC coeffs w‖ ≤ ((a0p + 100000 : Int) : ℝ) / S_REAL + P_s s) ∧
      (Real.log ‖evalListC coeffs w‖ ≤
        ((if a0p + Int.ofNat span + 100000 ≥ -59 * S_INT then a0p + Int.ofNat span + 100000 else -59 * S_INT : Int) : ℝ) / S_REAL) := by
  intro a0p s hs w hne
  have hSpos := S_REAL_pos
  set z := circleMap (0 : ℂ) 1 (tm + s)
  set H : ℂ := (lc : ℂ) * (q320.map (fun q => numQuad320 q w)).prod * (l320.map (fun a => numLin320 a w)).prod
  have hH_le : ‖H‖ ≤ Real.exp ((a0p : ℝ) / S_REAL + P_s s) := by
    have hmc_posR : (0 : ℝ) < ((mc : ℝ) / S_REAL) * (2 : ℝ) ^ ec :=
      mul_pos (div_pos (Nat.cast_pos.mpr hmc_pos) hSpos) (by positivity)
    have hprod_sq : ‖(q320.map (fun q => numQuad320 q w)).prod * (l320.map (fun a => numLin320 a w)).prod‖ ^ 2 ≤
        Real.exp (2 * ((baseLog : ℝ) / S_REAL + (dSum : ℝ) / S_REAL + P_s s)) := by
      rw [norm_mul, mul_pow, sq_norm_list_prod, sq_norm_list_prod]
      have hmc_exp : ((mc : ℝ) / S_REAL) * (2 : ℝ) ^ ec ≤ Real.exp (2 * ((baseLog : ℝ) / S_REAL)) := by
        rw [← Real.exp_log hmc_posR]; exact Real.exp_le_exp.mpr (by linarith)
      have hstep := mul_le_mul_of_nonneg_right hmc_exp (Real.exp_pos (2 * ((dSum : ℝ) / S_REAL + P_s s))).le
      rw [← Real.exp_add] at hstep
      have hfin := le_trans (hQL s hs) hstep
      convert hfin using 2; ring
    have hprod_le : ‖(q320.map (fun q => numQuad320 q w)).prod * (l320.map (fun a => numLin320 a w)).prod‖ ≤
        Real.exp ((baseLog : ℝ) / S_REAL + (dSum : ℝ) / S_REAL + P_s s) := by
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
    dsimp only [a0p]; simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
  have hw2 : ‖w‖ ≤ 2 := by
    have hz1 : ‖z‖ = 1 := by simpa [z, circleMap] using Complex.norm_exp_ofReal_mul_I (tm + s)
    exact le_trans (norm_sub_le _ _) (by rw [norm_pow, hz1]; norm_num)
  have herr := le_trans (hfac w hw2) tol320_div_F_le
  have hyh : ‖evalListC coeffs w‖ ≤ ‖H‖ + (10 : ℝ) ^ (-38 : ℤ) := by
    have htri := norm_add_le (evalListC coeffs w - H) H; rw [sub_add_cancel] at htri; linarith
  have hy_pos : 0 < ‖evalListC coeffs w‖ := norm_pos_iff.mpr hne
  have hsp := hspan s hs
  constructor
  · intro hge
    have hM_ge : -(60 : ℝ) ≤ (a0p : ℝ) / S_REAL + P_s s := by
      have h1 : (-59 : ℝ) * S_REAL ≤ (a0p : ℝ) - (span : ℝ) := by
        have : ((-59 * S_INT : Int) : ℝ) ≤ ((a0p - Int.ofNat span : Int) : ℝ) := by exact_mod_cast hge
        simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, S_INT_cast, Int.cast_sub, Int.ofNat_eq_natCast,
          Int.cast_natCast] at this
        linarith
      have h2 : -(59 : ℝ) ≤ (a0p : ℝ) / S_REAL - (span : ℝ) / S_REAL := by rw [← sub_div, le_div_iff₀ hSpos]; linarith
      linarith [(abs_le.mp hsp).1]
    have hlog := (log_add_tol_le hy_pos hyh hH_le).1 hM_ge
    rw [Int.cast_add, Int.cast_ofNat, add_div]; linarith
  · set M : ℝ := (a0p : ℝ) / S_REAL + (span : ℝ) / S_REAL
    have hH_M : ‖H‖ ≤ Real.exp M := le_trans hH_le (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hsp).2]))
    have hlog_pair := log_add_tol_le hy_pos hyh hH_M
    have hc1_cast : ((a0p + Int.ofNat span + 100000 : Int) : ℝ) / S_REAL = M + 100000 / S_REAL := by
      dsimp only [M]; simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_ofNat]; ring
    have hm59_cast : ((-59 * S_INT : Int) : ℝ) / S_REAL = -(59 : ℝ) := by
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, S_INT_cast]; rw [mul_div_cancel_right₀ _ hSpos.ne']
    split_ifs with hge
    · have hgeR : -(59 : ℝ) ≤ M + 100000 / S_REAL := by
        have : ((-59 * S_INT : Int) : ℝ) ≤ ((a0p + Int.ofNat span + 100000 : Int) : ℝ) := by exact_mod_cast hge
        rw [← hm59_cast, ← hc1_cast]; exact div_le_div_of_nonneg_right this hSpos.le
      rw [hc1_cast]
      rcases le_total (-60 : ℝ) M with hM | hM
      · exact hlog_pair.1 hM
      · exact le_trans (hlog_pair.2 hM) hgeR
    · rw [hm59_cast]
      have hltR : M + 100000 / S_REAL < -(59 : ℝ) := by
        have : ((a0p + Int.ofNat span + 100000 : Int) : ℝ) < ((-59 * S_INT : Int) : ℝ) := by exact_mod_cast not_le.mp hge
        rw [← hm59_cast, ← hc1_cast]; exact div_lt_div_of_pos_right this hSpos
      rcases le_total (-60 : ℝ) M with hM | hM
      · exact le_trans (hlog_pair.1 hM) hltR.le
      · exact hlog_pair.2 hM


theorem ceil_mul_div_S_bound (a : Int) (rHi : Nat) {r s : ℝ}
    (hs : |s| ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) :
    |((a : ℝ) / S_REAL) * s| ≤ (((a.natAbs * rHi + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL := by
  have hSpos := S_REAL_pos; have hSnat_pos : 0 < S_NAT := by decide
  rw [abs_mul, abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hm := mul_le_mul_of_nonneg_left (le_trans hs hr) (div_nonneg (Nat.cast_nonneg a.natAbs) hSpos.le)
  have hc := nat_le_ceil_mul (a := a.natAbs * rHi) hSnat_pos
  have h1 : ((a.natAbs * rHi : Nat) : ℝ) / S_REAL ≤ (((a.natAbs * rHi + S_NAT - 1) / S_NAT : Nat) : ℝ) := by
    rw [div_le_iff₀ hSpos]; have hR : ((a.natAbs * rHi : Nat) : ℝ) ≤ ((((a.natAbs * rHi + S_NAT - 1) / S_NAT) * S_NAT : Nat) : ℝ) := by exact_mod_cast hc
    simpa only [Nat.cast_mul, S_REAL] using hR
  calc (a.natAbs : ℝ) / S_REAL * |s| ≤ (a.natAbs : ℝ) / S_REAL * ((rHi : ℝ) / S_REAL) := hm
    _ = (((a.natAbs * rHi : Nat) : ℝ) / S_REAL) / S_REAL := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right h1 hSpos.le

theorem ceil_mul_div_S_sq_bound (a : Int) (r2S : Nat) {r s : ℝ}
    (hs : |s| ≤ r) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL) :
    |((a : ℝ) / S_REAL) * s ^ 2| ≤ (((a.natAbs * r2S + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL := by
  have hSpos := S_REAL_pos; have hSnat_pos : 0 < S_NAT := by decide
  rw [abs_mul, abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, abs_of_nonneg (sq_nonneg s)]
  have hs2 : s ^ 2 ≤ (r2S : ℝ) / S_REAL := le_trans (by nlinarith [abs_le.mp hs]) hr2
  have hm := mul_le_mul_of_nonneg_left hs2 (div_nonneg (Nat.cast_nonneg a.natAbs) hSpos.le)
  have hc := nat_le_ceil_mul (a := a.natAbs * r2S) hSnat_pos
  have h1 : ((a.natAbs * r2S : Nat) : ℝ) / S_REAL ≤ (((a.natAbs * r2S + S_NAT - 1) / S_NAT : Nat) : ℝ) := by
    rw [div_le_iff₀ hSpos]; have hR : ((a.natAbs * r2S : Nat) : ℝ) ≤ ((((a.natAbs * r2S + S_NAT - 1) / S_NAT) * S_NAT : Nat) : ℝ) := by exact_mod_cast hc
    simpa only [Nat.cast_mul, S_REAL] using hR
  calc (a.natAbs : ℝ) / S_REAL * s ^ 2 ≤ (a.natAbs : ℝ) / S_REAL * ((r2S : ℝ) / S_REAL) := hm
    _ = (((a.natAbs * r2S : Nat) : ℝ) / S_REAL) / S_REAL := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right h1 hSpos.le

theorem sumDensO1Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    {ds : List FactorPoly52} {specs : List (ℕ × List Int × List (Int × Int))}
    (hm : DensMatch ds specs) (hbd : ds.all factorPolyBoundsOk = true)
    (b0 b1 : Int) {b0' b1' : Int}
    (hsum :
      let zp := buildZPowers52 k d
      let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
      let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
      let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
      let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
      sumDensO1Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S
        (ds.map toFactorPolyNat52) b0 b1 = some (b0', b1')) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ x ∈ specs, (∀ a ∈ x.2.2, denQuadExact a w ≠ 0) ∧
        -(60 : ℝ) ≤ (x.2.2.map (fun a => Real.log ‖denQuadExact a w‖)).sum) ∧
      ((b0' - b0 : Int) : ℝ) / S_REAL + (((b1' - b1 : Int) : ℝ) / S_REAL) * s ≤
        (specs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2.1 w‖)).sum := by
  intro tm
  dsimp only at hsum
  set zp := buildZPowers52 k d
  set z1x := (zp.z1x + TWO_S_INT).toNat; set z1y := (zp.z1y + TWO_S_INT).toNat
  set z2x := (zp.z2x + TWO_S_INT).toNat; set z2y := (zp.z2y + TWO_S_INT).toNat
  set z3x := (zp.z3x + TWO_S_INT).toNat; set z3y := (zp.z3y + TWO_S_INT).toNat
  set z4x := (zp.z4x + TWO_S_INT).toNat; set z4y := (zp.z4y + TWO_S_INT).toNat
  induction hm generalizing b0 b1 with
  | nil =>
    simp only [List.map_nil, sumDensO1Nat, Option.some.injEq, Prod.mk.injEq] at hsum
    rcases hsum with ⟨rfl, rfl⟩; intro s _; simp
  | @cons p x ds_rest sp_rest hp hrest ih =>
    rcases hp with ⟨hw_eq, hlog0, halign, hfac⟩
    simp only [List.all_cons, Bool.and_eq_true, factorPolyBoundsOk] at hbd
    rcases hbd with ⟨⟨hqb, _⟩, hbd_rest⟩
    simp only [List.map_cons, sumDensO1Nat, toFactorPolyNat52] at hsum
    cases hqt : evalDenQuadsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S
        (p.quads.map (·.map mkQFactorNat)) S_NAT 0 0 0 0 0 with
    | none => simp only [hqt] at hsum; cases hsum
    | some v =>
      rcases v with ⟨mant, exp, dSum, q1p, q1n, ptS⟩
      simp only [hqt] at hsum
      cases hhl : halfLogNormLo52 mant exp with
      | none => simp only [hhl] at hsum; cases hsum
      | some baseLog =>
        simp only [hhl, bInt_eq, hlog0, zero_add] at hsum
        by_cases hlt : baseLog - Int.ofNat ptS < -60 * S_INT
        · simp only [hlt, ↓reduceIte] at hsum; cases hsum
        simp only [hlt, ↓reduceIte] at hsum
        rcases halfLogNormLo52_sound hhl with ⟨hm_pos, hbase_le⟩
        have hqt_s := evalDenQuadsO1Nat_sound hk hr0 hr hr2 hrHi_lt p.quads x.2.2 halign hqb S_NAT 0 0 0 0 0 hqt
        have hqt' : ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
            (∀ a ∈ x.2.2, denQuadExact a w ≠ 0) ∧
            ((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp * Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)) ≤
              (x.2.2.map (fun a => ‖denQuadExact a w‖ ^ 2)).prod ∧
            ((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) ≤
              (x.2.2.map (fun a => ‖denQuadExact a w‖ ^ 2)).prod := by
          intro s hs; rcases hqt_s s hs with ⟨h1, h2, h3⟩
          have hs1 : (S_NAT : ℝ) / S_REAL = 1 := div_self S_REAL_pos.ne'
          simp only [hs1, zpow_zero, mul_one, Nat.cast_zero, neg_zero, zero_div, Int.cast_zero, sub_self, zero_mul, mul_zero, add_zero, Real.exp_zero, one_mul] at h2 h3
          exact ⟨h1, h2, h3⟩
        have hpt := den_poly_perturb_step hfac hm_pos hbase_le hlt hqt'
        have hrec := ih hbd_rest _ _ hsum
        intro s hs
        rcases hpt s hs with ⟨hne, hm60, hlin⟩
        rcases hrec s hs with ⟨hR1, hR2⟩
        refine ⟨fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ ⟨hne, hm60⟩) (hR1 y), ?_⟩
        simp only [List.map_cons, List.sum_cons]
        have hmul := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg p.weight)
        rw [hw_eq] at hmul
        have hsplit : ((b0' - b0 : Int) : ℝ) / S_REAL + (((b1' - b1 : Int) : ℝ) / S_REAL) * s =
            ((x.1 : ℝ) * (((baseLog - Int.ofNat dSum - 100000 : Int) : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)) +
            (((b0' - (b0 + Int.ofNat p.weight * (baseLog - Int.ofNat dSum - 100000)) : Int) : ℝ) / S_REAL +
              (((b1' - (b1 + Int.ofNat p.weight * (Int.ofNat q1p - Int.ofNat q1n)) : Int) : ℝ) / S_REAL) * s) := by
          rw [hw_eq]; simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
        linarith only [hmul, hR2, hsplit]

private theorem bNat_elim2 {α : Type} {v : Nat} {f : Nat → α} {y : α}
    (h : bNat v f = y) {P : Prop} (k : ∀ x : Nat, x = v → f x = y → P) : P := by
  rw [bNat_eq] at h; exact k v rfl h

private theorem bInt_elim2 {α : Type} {v : Int} {f : Int → α} {y : α}
    (h : bInt v f = y) {P : Prop} (k : ∀ x : Int, x = v → f x = y → P) : P := by
  rw [bInt_eq] at h; exact k v rfl h

theorem quad_lin_combine {Q L a b c E1 E2 : ℝ}
    (hL0 : 0 ≤ L) (ha0 : 0 ≤ a) (hE20 : 0 ≤ E2)
    (hQ : Q ≤ a * E1) (hL : L * E1 ≤ b * E2) (hbc : a * b ≤ c) :
    Q * L ≤ c * E2 := by
  calc Q * L = L * Q := mul_comm _ _
    _ ≤ L * (a * E1) := mul_le_mul_of_nonneg_left hQ hL0
    _ = a * (L * E1) := by ring
    _ ≤ a * (b * E2) := mul_le_mul_of_nonneg_left hL ha0
    _ = (a * b) * E2 := by ring
    _ ≤ c * E2 := mul_le_mul_of_nonneg_right hbc hE20

private theorem sumNumO1WithRL_sound {rHi weight : Nat} {logLcHi a0 a1 a0m a1m : Int}
    {r tm : ℝ} {coeffs : List Int} {lc : Int} {q320 : List (Int × Int)} {l320 : List Int}
    {rq : Nat × Int × Nat × Nat × Nat} {rl : Nat × Nat × Nat × Nat × Nat}
    (hr : r ≤ (rHi : ℝ) / S_REAL) (hlc : 0 < lc) (hlog : Real.log (lc : ℝ) ≤ (logLcHi : ℝ) / S_REAL)
    (hfac : ∀ w : ℂ, ‖w‖ ≤ 2 → ‖evalListC coeffs w - (lc : ℂ) * (q320.map (fun q => numQuad320 q w)).prod * (l320.map (fun a => numLin320 a w)).prod‖ ≤ (TOL_320 : ℝ) / F_REAL)
    (hQs : ∀ s : ℝ, |s| ≤ r → let w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod ≤ ((rq.1 : ℝ) / S_REAL) * (2 : ℝ) ^ rq.2.1 *
        Real.exp (2 * ((rq.2.2.1 : ℝ) / S_REAL + (((rq.2.2.2.1 : Int) - (rq.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)))
    (hLs : ∀ s : ℝ, |s| ≤ r → let w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (l320.map (fun a => ‖numLin320 a w‖ ^ 2)).prod * Real.exp (2 * ((rq.2.2.1 : ℝ) / S_REAL + (((rq.2.2.2.1 : Int) - (rq.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) ≤
        ((rl.1 : ℝ) / S_REAL ^ (2 * rl.2.1)) * Real.exp (2 * ((rl.2.2.1 : ℝ) / S_REAL + (((rl.2.2.2.1 : Int) - (rl.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)))
    (hst : sumNumO1WithRL rHi weight logLcHi a0 a1 rq rl = some (a0m, a1m)) :
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      evalListC coeffs w ≠ 0 →
      (weight : ℝ) * Real.log ‖evalListC coeffs w‖ ≤
        ((a0m - a0 : Int) : ℝ) / S_REAL + (((a1m - a1 : Int) : ℝ) / S_REAL) * s := by
  rcases Option.map_eq_some_iff.mp hst with ⟨baseLog, hhl, hst⟩
  have hne := normWideHi52_sound rl.1 rl.2.1; dsimp only at hne
  have hmp := mulNormPairHi52_sound rq.1 rq.2.1 (normWideHi52 rl.1 rl.2.1).1 (normWideHi52 rl.1 rl.2.1).2
  dsimp only at hmp; rw [← mulNormPairHiS_eq] at hmp
  generalize normWideHi52 rl.1 rl.2.1 = npl at hne hmp hhl
  generalize mulNormPairHiS rq.1 rq.2.1 npl.1 npl.2 = mp at hmp hhl
  rcases halfLogNormHi52_sound hhl with ⟨hmc_pos, hbase_ge⟩
  have ha0 : (0 : ℝ) ≤ ((rq.1 : ℝ) / S_REAL) * (2 : ℝ) ^ rq.2.1 :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg rq.1) S_REAL_pos.le) (by positivity)
  have hbc : ((rq.1 : ℝ) / S_REAL) * (2 : ℝ) ^ rq.2.1 * ((rl.1 : ℝ) / S_REAL ^ (2 * rl.2.1)) ≤
      ((mp.1 : ℝ) / S_REAL) * (2 : ℝ) ^ mp.2 :=
    le_trans (mul_le_mul_of_nonneg_left hne ha0) hmp
  have hQL : ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod * (l320.map (fun a => ‖numLin320 a w‖ ^ 2)).prod ≤
        ((mp.1 : ℝ) / S_REAL) * (2 : ℝ) ^ mp.2 * Real.exp (2 * ((rl.2.2.1 : ℝ) / S_REAL + (((rl.2.2.2.1 : Int) - (rl.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) :=
    fun s hs => quad_lin_combine (list_sq_prod_nonneg l320 _) ha0 (Real.exp_pos _).le (hQs s hs) (hLs s hs) hbc
  unfold sumNumO1Finalize at hst
  refine bInt_elim2 hst fun q1s hq1s hst => ?_
  refine bInt_elim2 hst fun a0p ha0p hst => ?_
  refine bNat_elim2 hst fun span hspan_def hst => ?_
  have hspan : ∀ s : ℝ, |s| ≤ r → |((q1s : ℝ) / S_REAL) * s| ≤ (span : ℝ) / S_REAL := by
    rw [hspan_def]; exact fun s hs => ceil_mul_div_S_bound q1s rHi hs hr
  have hQL' : ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod * (l320.map (fun a => ‖numLin320 a w‖ ^ 2)).prod ≤
        ((mp.1 : ℝ) / S_REAL) * (2 : ℝ) ^ mp.2 * Real.exp (2 * ((rl.2.2.1 : ℝ) / S_REAL + ((q1s : ℝ) / S_REAL) * s)) := by
    intro s hs; simpa [hq1s, Int.ofNat_eq_natCast] using hQL s hs
  have hpt := num_poly_perturb_step hlc hlog hfac hmc_pos hbase_ge hspan hQL'
  by_cases hge : a0p - Int.ofNat span ≥ -59 * S_INT
  · simp only [hge, ↓reduceIte] at hst
    refine bInt_elim2 hst fun a0' ha0' hst => bInt_elim2 hst fun a1' ha1' hst => ?_
    rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
    intro s hs w hne
    have hge' : logLcHi + baseLog + Int.ofNat rl.2.2.1 - Int.ofNat span ≥ -59 * S_INT := by rwa [← ha0p]
    have h1 := (hpt s hs hne).1 hge'
    have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg weight)
    have hrew : ((a0' - a0 : Int) : ℝ) / S_REAL + (((a1' - a1 : Int) : ℝ) / S_REAL) * s =
        (weight : ℝ) * (((logLcHi + baseLog + Int.ofNat rl.2.2.1 + 100000 : Int) : ℝ) / S_REAL + ((q1s : ℝ) / S_REAL) * s) := by
      rw [ha0', ha1', ha0p]; simp only [add_sub_cancel_left, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    linarith only [hmul, hrew]
  · simp only [hge, ↓reduceIte] at hst
    refine bInt_elim2 hst fun c1 hc1 hst => bInt_elim2 hst fun hiC hhiC hst => bInt_elim2 hst fun a0' ha0' hst => ?_
    rcases Prod.mk.inj hst with ⟨rfl, rfl⟩
    intro s hs w hne
    have h2 := (hpt s hs hne).2
    have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg weight)
    have hhiC_eq : hiC = if logLcHi + baseLog + Int.ofNat rl.2.2.1 + Int.ofNat span + 100000 ≥ -59 * S_INT
        then logLcHi + baseLog + Int.ofNat rl.2.2.1 + Int.ofNat span + 100000 else -59 * S_INT := by
      rw [hhiC, hc1, ha0p]
    have hrew : ((a0' - a0 : Int) : ℝ) / S_REAL + (((a1 - a1 : Int) : ℝ) / S_REAL) * s =
        (weight : ℝ) * ((hiC : ℝ) / S_REAL) := by
      rw [ha0']; simp only [add_sub_cancel_left, sub_self, Int.cast_zero, zero_div, zero_mul, add_zero, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    rw [← hhiC_eq] at hmul
    linarith only [hmul, hrew]

theorem sumNumsO1NatChunk_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    {ns : List FactorPoly52} {specs : List (ℕ × List Int)}
    (hm : List.Forall₂ NumPolyMatch ns specs) (hbd : ns.all factorPolyBoundsOk = true)
    (a0 a1 : Int) {a0' a1' : Int}
    (hsum :
      let zp := buildZPowers52 k d
      let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
      let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
      let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
      let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
      sumNumsO1NatChunk z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S
        (ns.map toFactorPolyNat52) a0 a1 = some (a0', a1')) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ x ∈ specs, evalListC x.2 w ≠ 0) →
      (specs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 w‖)).sum ≤
        ((a0' - a0 : Int) : ℝ) / S_REAL + (((a1' - a1 : Int) : ℝ) / S_REAL) * s := by
  intro tm
  dsimp only at hsum
  set zp := buildZPowers52 k d
  set z1x := (zp.z1x + TWO_S_INT).toNat; set z1y := (zp.z1y + TWO_S_INT).toNat
  set z2x := (zp.z2x + TWO_S_INT).toNat; set z2y := (zp.z2y + TWO_S_INT).toNat
  set z3x := (zp.z3x + TWO_S_INT).toNat; set z3y := (zp.z3y + TWO_S_INT).toNat
  set z4x := (zp.z4x + TWO_S_INT).toNat; set z4y := (zp.z4y + TWO_S_INT).toNat
  induction hm generalizing a0 a1 with
  | nil =>
    simp only [List.map_nil, sumNumsO1NatChunk, Option.some.injEq, Prod.mk.injEq] at hsum
    rcases hsum with ⟨rfl, rfl⟩; intro s _ _; simp
  | @cons p x ns_rest sp_rest hp hrest ih =>
    rcases hp with ⟨hw_eq, lc, q320, l320, hlc, hlog, hqa, hla, hfac⟩
    simp only [List.all_cons, Bool.and_eq_true, factorPolyBoundsOk] at hbd
    rcases hbd with ⟨⟨hqb, hlb⟩, hbd_rest⟩
    simp only [List.map_cons, sumNumsO1NatChunk] at hsum
    cases hst : sumNumO1Step z1x z1y z2x z2y z3x z3y z4x z4y (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S (toFactorPolyNat52 p) a0 a1 with
    | none => simp only [hst, Option.bind_none] at hsum; cases hsum
    | some am =>
      rcases am with ⟨a0m, a1m⟩; simp only [hst, Option.bind_some] at hsum
      have hrec := ih hbd_rest a0m a1m hsum
      set rq := evalNumQuadsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S (p.quads.map (·.map mkQFactorNat)) S_NAT 0 0 0 0
      set rl := evalNumLinsO1Nat z1x z1y z2x z2y rHi r2S (p.lins.map (fun a => (a + Int.ofNat A_OFF).toNat)) 1 0 rq.2.2.1 rq.2.2.2.1 rq.2.2.2.2
      have hQs0 := (evalNumQuadsO1Nat_sound hk hr0 hr hr2 hrHi_lt p.quads q320 hqa hqb S_NAT (by decide) 0 0 0 0).2
      have hLs0 := (evalNumLinsO1Nat_sound hk hr0 hr hr2 hrHi_lt p.lins l320 hla hlb 1 0 rq.2.2.1 rq.2.2.2.1 rq.2.2.2.2 (by norm_num)).2
      have hQs' : ∀ s : ℝ, |s| ≤ r → let w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
          (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod ≤ ((rq.1 : ℝ) / S_REAL) * (2 : ℝ) ^ rq.2.1 *
            Real.exp (2 * ((rq.2.2.1 : ℝ) / S_REAL + (((rq.2.2.2.1 : Int) - (rq.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) := by
        intro s hs; have h1 := hQs0 s hs; have hs1 : (S_NAT : ℝ) / S_REAL = 1 := div_self S_REAL_pos.ne'
        simpa only [hs1, zpow_zero, mul_one, Nat.cast_zero, zero_div, Int.cast_zero, sub_self, zero_mul, add_zero, mul_zero, Real.exp_zero] using h1
      have hLs' : ∀ s : ℝ, |s| ≤ r → let w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
          (l320.map (fun a => ‖numLin320 a w‖ ^ 2)).prod *
            Real.exp (2 * ((rq.2.2.1 : ℝ) / S_REAL + (((rq.2.2.2.1 : Int) - (rq.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) ≤
          ((rl.1 : ℝ) / S_REAL ^ (2 * rl.2.1)) *
            Real.exp (2 * ((rl.2.2.1 : ℝ) / S_REAL + (((rl.2.2.2.1 : Int) - (rl.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) := by
        intro s hs; have h1 := hLs0 s hs
        simpa only [Nat.cast_one, mul_zero, pow_zero, div_one, one_mul] using h1
      have hhd := sumNumO1WithRL_sound hr hlc hlog hfac hQs' hLs' hst
      intro s hs w hne
      have h1 := hhd s hs (hne x (List.mem_cons_self ..))
      dsimp only [toFactorPolyNat52] at h1
      have hR := hrec s hs (fun y hy => hne y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons]; rw [← hw_eq]
      have hcomb : ((a0' - a0 : Int) : ℝ) / S_REAL + (((a1' - a1 : Int) : ℝ) / S_REAL) * s =
          (((a0m - a0 : Int) : ℝ) / S_REAL + (((a1m - a1 : Int) : ℝ) / S_REAL) * s) +
          (((a0' - a0m : Int) : ℝ) / S_REAL + (((a1' - a1m : Int) : ℝ) / S_REAL) * s) := by
        simp only [Int.cast_sub]; ring
      linarith only [h1, hR, hcomb]

theorem forall₂_append_left_split {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {bs : List β}, List.Forall₂ R (l1 ++ l2) bs →
      ∃ b1 b2, bs = b1 ++ b2 ∧ List.Forall₂ R l1 b1 ∧ List.Forall₂ R l2 b2
  | [], _, bs, h => ⟨[], bs, rfl, .nil, h⟩
  | _ :: _, _, [], h => nomatch h
  | _ :: _, _, b :: bs, .cons hab hrest =>
      let ⟨b1, b2, heq, h1, h2⟩ := forall₂_append_left_split hrest
      ⟨b :: b1, b2, by simp [heq], .cons hab h1, h2⟩

theorem sumNumsO1Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    {ns : List (List FactorPoly52)} {specs : List (ℕ × List Int)}
    (hm : NumsMatch ns specs) (hbd : ns.all (·.all factorPolyBoundsOk) = true)
    (a0 a1 : Int) {a0' a1' : Int}
    (hsum :
      let zp := buildZPowers52 k d
      let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
      let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
      let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
      let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
      sumNumsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S
        (ns.map (·.map toFactorPolyNat52)) a0 a1 = some (a0', a1')) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ x ∈ specs, evalListC x.2 w ≠ 0) →
      (specs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 w‖)).sum ≤
        ((a0' - a0 : Int) : ℝ) / S_REAL + (((a1' - a1 : Int) : ℝ) / S_REAL) * s := by
  intro tm
  dsimp only at hsum
  set zp := buildZPowers52 k d
  set z1x := (zp.z1x + TWO_S_INT).toNat; set z1y := (zp.z1y + TWO_S_INT).toNat
  set z2x := (zp.z2x + TWO_S_INT).toNat; set z2y := (zp.z2y + TWO_S_INT).toNat
  set z3x := (zp.z3x + TWO_S_INT).toNat; set z3y := (zp.z3y + TWO_S_INT).toNat
  set z4x := (zp.z4x + TWO_S_INT).toNat; set z4y := (zp.z4y + TWO_S_INT).toNat
  induction ns generalizing specs a0 a1 with
  | nil =>
    cases specs with
    | cons _ _ => cases hm
    | nil =>
      simp only [List.map_nil, sumNumsO1Nat, Option.some.injEq, Prod.mk.injEq] at hsum
      rcases hsum with ⟨rfl, rfl⟩; intro s _ _; simp
  | cons c cs ih =>
    unfold NumsMatch at hm; rw [List.flatten_cons] at hm
    rcases forall₂_append_left_split hm with ⟨l1, l2, rfl, hsp1, hsp2⟩
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    simp only [List.map_cons, sumNumsO1Nat] at hsum
    cases hc : sumNumsO1NatChunk z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S
        (c.map toFactorPolyNat52) a0 a1 with
    | none => simp only [hc] at hsum; cases hsum
    | some v =>
      rcases v with ⟨a0m, a1m⟩; simp only [hc] at hsum
      have hL := sumNumsO1NatChunk_sound hk hr0 hr hr2 hrHi_lt hsp1 hbd.1 a0 a1 hc
      have hR := ih hsp2 hbd.2 a0m a1m hsum
      intro s hs w hne
      have hL' := hL s hs (fun x hx => hne x (List.mem_append_left l2 hx))
      have hR' := hR s hs (fun x hx => hne x (List.mem_append_right l1 hx))
      rw [List.map_append, List.sum_append]
      have hcomb : ((a0' - a0 : Int) : ℝ) / S_REAL + (((a1' - a1 : Int) : ℝ) / S_REAL) * s =
          (((a0m - a0 : Int) : ℝ) / S_REAL + (((a1m - a1 : Int) : ℝ) / S_REAL) * s) +
          (((a0' - a0m : Int) : ℝ) / S_REAL + (((a1' - a1m : Int) : ℝ) / S_REAL) * s) := by
        simp only [Int.cast_sub]; ring
      linarith only [hL', hR', hcomb]

end ZhangZagierC82aUB
