module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ZhangZagierLB.PanelCore
public import ZhangZagierLB.FftSoundBridge
import ZhangZagierLB.FrullaniKernel

@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory


noncomputable def polyEvalDeriv (coeffs : List Int) (m : Nat) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range coeffs.length,
    ((coeffs.getD k 0 : Int) : ℂ) * (Complex.I * (k : ℂ)) ^ m * Complex.exp (((k : ℝ) * t : ℝ) * Complex.I)

theorem hasDerivAt_polyEvalDeriv (coeffs : List Int) (m : Nat) (t : ℝ) :
    HasDerivAt (polyEvalDeriv coeffs m) (polyEvalDeriv coeffs (m + 1) t) t := by
  unfold polyEvalDeriv
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 : HasDerivAt (fun x : ℝ => (((k : ℝ) * x : ℝ) : ℂ) * Complex.I) (Complex.I * (k : ℂ)) t := by
    have hof : HasDerivAt (fun x : ℝ => (((k : ℝ) * x : ℝ) : ℂ)) (k : ℂ) t := by
      have hr : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) t := by
        simpa using (hasDerivAt_id' t).const_mul (k : ℝ)
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
    convert hof.mul_const Complex.I using 1; ring
  have hexp := h1.cexp
  convert hexp.const_mul (((coeffs.getD k 0 : Int) : ℂ) * (Complex.I * (k : ℂ)) ^ m) using 1
  rw [pow_succ]; ring

theorem continuous_polyEvalDeriv (coeffs : List Int) (m : Nat) :
    Continuous (polyEvalDeriv coeffs m) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_polyEvalDeriv coeffs m t).continuousAt

theorem norm_polyEvalDeriv_le (coeffs : List Int) (m : Nat) (t : ℝ) :
    ‖polyEvalDeriv coeffs m t‖ ≤
      ∑ k ∈ Finset.range coeffs.length, ((coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ m := by
  unfold polyEvalDeriv
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_intCast, Complex.norm_natCast,
      Nat.cast_natAbs, Int.cast_abs]

theorem complex_taylor_rem {n : Nat} {M : ℝ} (hM : 0 ≤ M) {f : Nat → ℝ → ℂ}
    (hd : ∀ j < n, ∀ t, HasDerivAt (f j) (f (j + 1) t) t)
    (hcont_top : Continuous (f n))
    (hbd : ∀ t, ‖f n t‖ ≤ M) (a δ : ℝ) :
    ‖f 0 (a + δ) - ∑ j ∈ Finset.range n, f j a * (((δ : ℂ) ^ j) / (j.factorial : ℂ))‖ ≤
      M * |δ| ^ n / (n.factorial : ℝ) := by
  induction n generalizing f δ with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
    exact hbd (a + δ)
  | succ n ih =>
    have hcont1 : Continuous (f 1) := by
      cases n with
      | zero => exact hcont_top
      | succ m => exact continuous_iff_continuousAt.mpr fun t => (hd 1 (by omega) t).continuousAt
    have h_ih : ∀ s : ℝ,
        ‖f 1 (a + s) - ∑ j ∈ Finset.range n, f (j + 1) a * (((s : ℂ) ^ j) / (j.factorial : ℂ))‖ ≤
          M * |s| ^ n / (n.factorial : ℝ) := fun s =>
      ih (f := fun j => f (j + 1)) (fun j hj t => hd (j + 1) (by omega) t) hcont_top hbd s
    let g : ℝ → ℂ := fun s =>
      f 0 (a + s) - ∑ j ∈ Finset.range (n + 1), f j a * (((s : ℂ) ^ j) / (j.factorial : ℂ))
    let g' : ℝ → ℂ := fun s =>
      f 1 (a + s) - ∑ j ∈ Finset.range n, f (j + 1) a * (((s : ℂ) ^ j) / (j.factorial : ℂ))
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [add_zero, Finset.sum_range_succ']
      simp [Finset.sum_eq_zero]
    have hg_deriv : ∀ s, HasDerivAt g (g' s) s := fun s => by
      have hf0 : HasDerivAt (fun x : ℝ => f 0 (a + x)) (f 1 (a + s)) s := by
        have hadd : HasDerivAt (fun x : ℝ => a + x) 1 s := by simpa using (hasDerivAt_id' s).const_add a
        have hc := (hd 0 (by omega) (a + s)).scomp s hadd
        simpa only [Function.comp_def, one_smul] using hc
      have hpoly : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), f j a * (((x : ℂ) ^ j) / (j.factorial : ℂ)))
          (∑ j ∈ Finset.range n, f (j + 1) a * (((s : ℂ) ^ j) / (j.factorial : ℂ))) s := by
        have hsplit : (fun x : ℝ => ∑ j ∈ Finset.range (n + 1), f j a * (((x : ℂ) ^ j) / (j.factorial : ℂ))) =
            (fun x : ℝ => (∑ j ∈ Finset.range n, f (j + 1) a * (((x : ℂ) ^ (j + 1)) / ((j + 1).factorial : ℂ))) + f 0 a) := by
          ext x; rw [Finset.sum_range_succ']; simp
        rw [hsplit]
        have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range n, f (j + 1) a * (((x : ℂ) ^ (j + 1)) / ((j + 1).factorial : ℂ)))
            (∑ j ∈ Finset.range n, f (j + 1) a * (((s : ℂ) ^ j) / (j.factorial : ℂ))) s := by
          refine HasDerivAt.fun_sum fun j _ => ?_
          have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) s :=
            Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id' s)
          have hpow := ((hof.pow (j + 1)).div_const ((j + 1).factorial : ℂ)).const_mul (f (j + 1) a)
          convert hpow using 1
          have hfac : (((j + 1).factorial : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hne1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hne2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          rw [Nat.add_sub_cancel, hfac]; field_simp [hne1, hne2]
        simpa using hsum.add_const (f 0 a)
      exact hf0.sub hpoly
    have hcont_g' : Continuous g' := by
      dsimp only [g']
      refine (hcont1.comp (continuous_const.add continuous_id)).sub ?_
      exact continuous_finsetSum _ fun j _ => continuous_const.mul ((Complex.continuous_ofReal.pow j).div_const _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := δ)
      (fun s _ => hg_deriv s) (hcont_g'.intervalIntegrable 0 δ)
    rw [hg0, sub_zero] at hftc
    change ‖g δ‖ ≤ _
    rw [← hftc]
    have hnorm_le : ‖∫ s in (0 : ℝ)..δ, g' s‖ ≤ |∫ s in (0 : ℝ)..δ, M * |s| ^ n / (n.factorial : ℝ)| := by
      have hint_M : IntervalIntegrable (fun s : ℝ => M * |s| ^ n / (n.factorial : ℝ)) volume 0 δ :=
        ((continuous_const.mul (continuous_abs.pow n)).div_const _).intervalIntegrable 0 δ
      rcases le_total 0 δ with hδ | hδ
      · have h1 := intervalIntegral.norm_integral_le_of_norm_le hδ
          (Filter.Eventually.of_forall fun s _ => h_ih s) hint_M
        exact le_trans h1 (le_abs_self _)
      · have h1 := intervalIntegral.norm_integral_le_of_norm_le hδ
          (Filter.Eventually.of_forall fun s _ => h_ih s) hint_M.symm
        calc
          ‖∫ s in (0 : ℝ)..δ, g' s‖ = ‖∫ s in δ..(0 : ℝ), g' s‖ := by
            rw [intervalIntegral.integral_symm, norm_neg]
          _ ≤ ∫ s in δ..(0 : ℝ), M * |s| ^ n / (n.factorial : ℝ) := h1
          _ ≤ |∫ s in δ..(0 : ℝ), M * |s| ^ n / (n.factorial : ℝ)| := le_abs_self _
          _ = |∫ s in (0 : ℝ)..δ, M * |s| ^ n / (n.factorial : ℝ)| := by
            rw [intervalIntegral.integral_symm (a := δ) (b := 0), abs_neg]
    have hint_val : |∫ s in (0 : ℝ)..δ, M * |s| ^ n / (n.factorial : ℝ)| =
        M * |δ| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hconst : ∫ s in (0 : ℝ)..δ, M * |s| ^ n / (n.factorial : ℝ) =
          (M / (n.factorial : ℝ)) * ∫ s in (0 : ℝ)..δ, |s| ^ n := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => by ring
      rw [hconst, abs_mul, abs_of_nonneg (div_nonneg hM (Nat.cast_nonneg _))]
      have habs_int : |∫ s in (0 : ℝ)..δ, |s| ^ n| = |δ| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
        rcases le_total 0 δ with hδ | hδ
        · have hcongr : ∫ s in (0 : ℝ)..δ, |s| ^ n = ∫ s in (0 : ℝ)..δ, s ^ n :=
            intervalIntegral.integral_congr fun s hs => by
              rw [Set.uIcc_of_le hδ] at hs; rw [abs_of_nonneg hs.1]
          rw [hcongr, integral_pow, zero_pow (by omega), sub_zero, abs_of_nonneg hδ]
          rw [abs_of_nonneg (div_nonneg (pow_nonneg hδ _) (by positivity))]
          push_cast; rfl
        · rw [intervalIntegral.integral_symm, abs_neg]
          have hneg : 0 ≤ -δ := neg_nonneg.mpr hδ
          have hcongr : ∫ s in δ..(0 : ℝ), |s| ^ n = ∫ s in (0 : ℝ)..(-δ), s ^ n := by
            have hchg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -δ) (f := fun x : ℝ => |x| ^ n)
            simp only [neg_zero, neg_neg, abs_neg] at hchg
            rw [← hchg]
            refine intervalIntegral.integral_congr fun s hs => by
              rw [Set.uIcc_of_le hneg] at hs; rw [abs_of_nonneg hs.1]
          rw [hcongr, integral_pow, zero_pow (by omega), sub_zero, abs_of_nonpos hδ]
          rw [abs_of_nonneg (div_nonneg (pow_nonneg hneg _) (by positivity))]
          push_cast; rfl
      rw [habs_int, Nat.factorial_succ, div_mul_div_comm]
      push_cast; ring
    linarith


private theorem zpow_step_err {zx zy zpx zpy : Int} {z : ℂ} {k : Nat}
    (hk : k < 18) (hz_norm : ‖z‖ = 1)
    (hz_err : ‖toC (zx, zy) - z‖ ≤ 2000 / S_REAL)
    (hp_err : ‖toC (zpx, zpy) - z ^ k‖ ≤ (k : ℝ) * (2003 / S_REAL)) :
    ‖toC (fpComplexMul zpx zpy zx zy) - z ^ (k + 1)‖ ≤ ((k + 1 : Nat) : ℝ) * (2003 / S_REAL) := by
  have hS := S_REAL_pos
  have h1 := norm_toC_fpComplexMul_sub zpx zpy zx zy
  have hz_le : ‖toC (zx, zy)‖ ≤ 1 + 2000 / S_REAL := by
    have := norm_add_le (toC (zx, zy) - z) z
    rw [sub_add_cancel, hz_norm] at this; linarith
  have htri : toC (fpComplexMul zpx zpy zx zy) - z ^ (k + 1) =
      (toC (fpComplexMul zpx zpy zx zy) - toC (zpx, zpy) * toC (zx, zy)) +
      (toC (zpx, zpy) - z ^ k) * toC (zx, zy) +
      z ^ k * (toC (zx, zy) - z) := by rw [pow_succ]; ring
  rw [htri]
  have h2 : ‖(toC (zpx, zpy) - z ^ k) * toC (zx, zy)‖ ≤ (k : ℝ) * (2003 / S_REAL) * (1 + 2000 / S_REAL) := by
    rw [norm_mul]; exact mul_le_mul hp_err hz_le (norm_nonneg _) (by positivity)
  have h3 : ‖z ^ k * (toC (zx, zy) - z)‖ ≤ 2000 / S_REAL := by
    rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul]; exact hz_err
  have ha := norm_add_le
    ((toC (fpComplexMul zpx zpy zx zy) - toC (zpx, zpy) * toC (zx, zy)) + (toC (zpx, zpy) - z ^ k) * toC (zx, zy))
    (z ^ k * (toC (zx, zy) - z))
  have hb := norm_add_le
    (toC (fpComplexMul zpx zpy zx zy) - toC (zpx, zpy) * toC (zx, zy))
    ((toC (zpx, zpy) - z ^ k) * toC (zx, zy))
  have htiny : (k : ℝ) * (2003 / S_REAL) * (2000 / S_REAL) ≤ 1 / S_REAL := by
    have hkR : (k : ℝ) ≤ 18 := by exact_mod_cast (show k ≤ 18 by omega)
    have h18 : (18 : ℝ) * (2003 / S_REAL) * (2000 / S_REAL) ≤ 1 / S_REAL := by rw [S_REAL_eq]; norm_num
    have hnn : 0 ≤ (2003 / S_REAL) * (2000 / S_REAL) := by positivity
    nlinarith
  have hexp : (k : ℝ) * (2003 / S_REAL) * (1 + 2000 / S_REAL) =
      (k : ℝ) * (2003 / S_REAL) + (k : ℝ) * (2003 / S_REAL) * (2000 / S_REAL) := by ring
  have hsum_eq : ((k + 1 : Nat) : ℝ) * (2003 / S_REAL) =
      2 / S_REAL + (k : ℝ) * (2003 / S_REAL) + 1 / S_REAL + 2000 / S_REAL := by
    push_cast; ring
  linarith

private theorem evalPolyLoop_aux_sound (zx zy : Int) (tm : ℝ)
    (hz_err : ‖toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ 2000 / S_REAL) :
    ∀ (rest : List Int) (k0 : Nat) (zpx zpy : Int) (acc : PolyDerivVals)
      (t0 t1 t2 t3 : ℂ) (e0 e1 e2 e3 : ℝ),
      k0 + rest.length ≤ 18 →
      ‖toC (zpx, zpy) - Complex.exp ((tm : ℂ) * Complex.I) ^ k0‖ ≤ (k0 : ℝ) * (2003 / S_REAL) →
      ‖toC (acc.v0x, acc.v0y) - t0‖ ≤ e0 →
      ‖toC (acc.v1x, acc.v1y) - t1‖ ≤ e1 →
      ‖toC (acc.v2x, acc.v2y) - t2‖ ≤ e2 →
      ‖toC (acc.v3x, acc.v3y) - t3‖ ≤ e3 →
      let res := evalPolyLoop zx zy rest k0 zpx zpy acc
      let s0 := t0 + ∑ j ∈ Finset.range rest.length, ((rest.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 0 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I)
      let s1 := t1 + ∑ j ∈ Finset.range rest.length, ((rest.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 1 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I)
      let s2 := t2 + ∑ j ∈ Finset.range rest.length, ((rest.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 2 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I)
      let s3 := t3 + ∑ j ∈ Finset.range rest.length, ((rest.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 3 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I)
      ‖toC (res.v0x, res.v0y) - s0‖ ≤ e0 + ∑ j ∈ Finset.range rest.length, ((rest.getD j 0).natAbs : ℝ) * ((k0 + j : Nat) : ℝ) * (2003 / S_REAL) ∧
      ‖toC (res.v1x, res.v1y) - s1‖ ≤ e1 + ∑ j ∈ Finset.range rest.length, ((rest.getD j 0).natAbs : ℝ) * ((k0 + j : Nat) : ℝ) ^ 2 * (2003 / S_REAL) ∧
      ‖toC (res.v2x, res.v2y) - s2‖ ≤ e2 + ∑ j ∈ Finset.range rest.length, ((rest.getD j 0).natAbs : ℝ) * ((k0 + j : Nat) : ℝ) ^ 3 * (2003 / S_REAL) ∧
      ‖toC (res.v3x, res.v3y) - s3‖ ≤ e3 + ∑ j ∈ Finset.range rest.length, ((rest.getD j 0).natAbs : ℝ) * ((k0 + j : Nat) : ℝ) ^ 4 * (2003 / S_REAL) := by
  intro rest
  induction rest with
  | nil =>
    intro k0 zpx zpy acc t0 t1 t2 t3 e0 e1 e2 e3 _ _ h0 h1 h2 h3
    simpa [evalPolyLoop] using ⟨h0, h1, h2, h3⟩
  | cons rk tail ih =>
    intro k0 zpx zpy acc t0 t1 t2 t3 e0 e1 e2 e3 hlen hzp h0 h1 h2 h3
    have hS := S_REAL_pos
    have hz_norm : ‖Complex.exp ((tm : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hpow_eq : Complex.exp ((tm : ℂ) * Complex.I) ^ k0 =
        Complex.exp ((((k0 : Nat) : ℝ) * tm : ℝ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hnext_zp := zpow_step_err (by simp at hlen; omega) hz_norm hz_err hzp
    set nxt := fpComplexMul zpx zpy zx zy
    have hlen' : k0 + 1 + tail.length ≤ 18 := by simp at hlen; omega
    have hadd_assoc_idx : ∀ j, k0 + (j + 1) = k0 + 1 + j := fun j => by omega
    set zpC : ℂ := Complex.exp ((((k0 : Nat) : ℝ) * tm : ℝ) * Complex.I)
    have hzp' : ‖toC (zpx, zpy) - zpC‖ ≤ (k0 : ℝ) * (2003 / S_REAL) := hpow_eq ▸ hzp
    let c0 : ℂ := (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ 0 * zpC
    let c1 : ℂ := (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ 1 * zpC
    let c2 : ℂ := (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ 2 * zpC
    let c3 : ℂ := (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ 3 * zpC
    have h_step : ∀ (x y : Int) (m : Nat) (accx accy : Int) (tm_acc : ℂ) (em : ℝ) (hacc : ‖toC (accx, accy) - tm_acc‖ ≤ em),
        toC (x, y) = (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ m * toC (zpx, zpy) →
        ‖toC (accx + x, accy + y) - (tm_acc + (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ m * zpC)‖ ≤
          em + (rk.natAbs : ℝ) * (k0 : ℝ) ^ (m + 1) * (2003 / S_REAL) := by
      intro x y m accx accy tm_acc em hacc hxy
      rw [toC_add (accx, accy) (x, y), hxy]
      have htri : (toC (accx, accy) + (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ m * toC (zpx, zpy)) -
          (tm_acc + (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ m * zpC) =
          (toC (accx, accy) - tm_acc) + (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ m * (toC (zpx, zpy) - zpC) := by ring
      rw [htri]
      have hterm : ‖(rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ m * (toC (zpx, zpy) - zpC)‖ ≤
          (rk.natAbs : ℝ) * (k0 : ℝ) ^ (m + 1) * (2003 / S_REAL) := by
        rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_intCast, Complex.norm_natCast, Nat.cast_natAbs, Int.cast_abs]
        have hmul := mul_le_mul_of_nonneg_left hzp' (show (0 : ℝ) ≤ (rk.natAbs : ℝ) * (k0 : ℝ) ^ m by positivity)
        rw [Nat.cast_natAbs, Int.cast_abs] at hmul
        rw [pow_succ]; linarith
      exact le_trans (norm_add_le _ _) (add_le_add hacc hterm)
    by_cases hrk0 : rk = 0
    · subst hrk0
      have hb : ((0 : Int) == 0) = true := rfl
      simp only [evalPolyLoop, hb, ↓reduceIte, evalStrictPair_eq]
      have ih_res := ih (k0 + 1) nxt.1 nxt.2 acc t0 t1 t2 t3 e0 e1 e2 e3 hlen' hnext_zp h0 h1 h2 h3
      dsimp only at ih_res ⊢
      have hre : ∀ (F : Nat → ℂ),
          ∑ j ∈ Finset.range (tail.length + 1), (((0 :: tail).getD j 0 : Int) : ℂ) * F (k0 + j) =
          ∑ j ∈ Finset.range tail.length, ((tail.getD j 0 : Int) : ℂ) * F (k0 + 1 + j) := fun F => by
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Int.cast_zero, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun j _ => by rw [hadd_assoc_idx]
      have hreR : ∀ (F : Nat → ℝ),
          ∑ j ∈ Finset.range (tail.length + 1), (((0 :: tail).getD j 0).natAbs : ℝ) * F (k0 + j) =
          ∑ j ∈ Finset.range tail.length, ((tail.getD j 0).natAbs : ℝ) * F (k0 + 1 + j) := fun F => by
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Int.natAbs_zero, Nat.cast_zero, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun j _ => by rw [hadd_assoc_idx]
      have h0' : ∑ j ∈ Finset.range ((0 :: tail).length), (((0 :: tail).getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 0 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) =
          ∑ j ∈ Finset.range tail.length, ((tail.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + 1 + j : Nat) : ℂ)) ^ 0 * Complex.exp ((((k0 + 1 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) := by
        simpa only [List.length_cons, mul_assoc] using hre (fun n => (Complex.I * (n : ℂ)) ^ 0 * Complex.exp (((n : ℝ) * tm : ℝ) * Complex.I))
      have h1' : ∑ j ∈ Finset.range ((0 :: tail).length), (((0 :: tail).getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 1 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) =
          ∑ j ∈ Finset.range tail.length, ((tail.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + 1 + j : Nat) : ℂ)) ^ 1 * Complex.exp ((((k0 + 1 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) := by
        simpa only [List.length_cons, mul_assoc] using hre (fun n => (Complex.I * (n : ℂ)) ^ 1 * Complex.exp (((n : ℝ) * tm : ℝ) * Complex.I))
      have h2' : ∑ j ∈ Finset.range ((0 :: tail).length), (((0 :: tail).getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 2 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) =
          ∑ j ∈ Finset.range tail.length, ((tail.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + 1 + j : Nat) : ℂ)) ^ 2 * Complex.exp ((((k0 + 1 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) := by
        simpa only [List.length_cons, mul_assoc] using hre (fun n => (Complex.I * (n : ℂ)) ^ 2 * Complex.exp (((n : ℝ) * tm : ℝ) * Complex.I))
      have h3' : ∑ j ∈ Finset.range ((0 :: tail).length), (((0 :: tail).getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 3 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) =
          ∑ j ∈ Finset.range tail.length, ((tail.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + 1 + j : Nat) : ℂ)) ^ 3 * Complex.exp ((((k0 + 1 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) := by
        simpa only [List.length_cons, mul_assoc] using hre (fun n => (Complex.I * (n : ℂ)) ^ 3 * Complex.exp (((n : ℝ) * tm : ℝ) * Complex.I))
      have hr0' := hreR (fun n => (n : ℝ) * (2003 / S_REAL))
      have hr1' := hreR (fun n => (n : ℝ) ^ 2 * (2003 / S_REAL))
      have hr2' := hreR (fun n => (n : ℝ) ^ 3 * (2003 / S_REAL))
      have hr3' := hreR (fun n => (n : ℝ) ^ 4 * (2003 / S_REAL))
      rw [h0', h1', h2', h3']
      simp only [List.length_cons, mul_assoc] at hr0' hr1' hr2' hr3' ⊢
      rw [hr0', hr1', hr2', hr3']
      simpa only [mul_assoc] using ih_res
    · have hb : (rk == 0) = false := beq_false_of_ne hrk0
      simp only [evalPolyLoop, hb, Bool.false_eq_true, ↓reduceIte, evalStrictInt_eq, evalStrictPair_eq]
      set kI : Int := Int.ofNat k0; set k2 : Int := kI * kI; set k3 : Int := k2 * kI
      set tx : Int := rk * zpx; set ty : Int := rk * zpy
      have hxy0 : toC (tx, ty) = (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ 0 * toC (zpx, zpy) := by
        apply Complex.ext <;> simp [toC, tx, ty, mul_div_assoc]
      have hxy1 : toC (-(kI * ty), kI * tx) = (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ 1 * toC (zpx, zpy) := by
        apply Complex.ext <;> simp [toC, tx, ty, kI] <;> ring
      have hxy2 : toC (-(k2 * tx), -(k2 * ty)) = (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ 2 * toC (zpx, zpy) := by
        apply Complex.ext <;> simp [toC, tx, ty, k2, kI, sq] <;> ring
      have hxy3 : toC (k3 * ty, -(k3 * tx)) = (rk : ℂ) * (Complex.I * (k0 : ℂ)) ^ 3 * toC (zpx, zpy) := by
        have hI3 : (Complex.I * (k0 : ℂ)) ^ 3 = -(Complex.I * (((k0 : ℝ) ^ 3 : ℝ) : ℂ)) := by
          rw [mul_pow, show (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
          push_cast; ring
        rw [hI3]
        apply Complex.ext
        · simp only [toC_re, toC_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]
          dsimp only [tx, ty, k3, k2, kI]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
        · simp only [toC_re, toC_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]
          dsimp only [tx, ty, k3, k2, kI]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
      have hn0 : ‖toC (acc.v0x + tx, acc.v0y + ty) - (t0 + c0)‖ ≤ e0 + (rk.natAbs : ℝ) * (k0 : ℝ) * (2003 / S_REAL) := by
        have h := h_step tx ty 0 acc.v0x acc.v0y t0 e0 h0 hxy0
        simpa only [zero_add, pow_one] using h
      have hn1 : ‖toC (acc.v1x - kI * ty, acc.v1y + kI * tx) - (t1 + c1)‖ ≤ e1 + (rk.natAbs : ℝ) * (k0 : ℝ) ^ 2 * (2003 / S_REAL) := by
        have h := h_step (-(kI * ty)) (kI * tx) 1 acc.v1x acc.v1y t1 e1 h1 hxy1
        simpa only [sub_eq_add_neg] using h
      have hn2 : ‖toC (acc.v2x - k2 * tx, acc.v2y - k2 * ty) - (t2 + c2)‖ ≤ e2 + (rk.natAbs : ℝ) * (k0 : ℝ) ^ 3 * (2003 / S_REAL) := by
        have h := h_step (-(k2 * tx)) (-(k2 * ty)) 2 acc.v2x acc.v2y t2 e2 h2 hxy2
        simpa only [sub_eq_add_neg] using h
      have hn3 : ‖toC (acc.v3x + k3 * ty, acc.v3y - k3 * tx) - (t3 + c3)‖ ≤ e3 + (rk.natAbs : ℝ) * (k0 : ℝ) ^ 4 * (2003 / S_REAL) := by
        have h := h_step (k3 * ty) (-(k3 * tx)) 3 acc.v3x acc.v3y t3 e3 h3 hxy3
        simpa only [sub_eq_add_neg] using h
      let acc' : PolyDerivVals := ⟨acc.v0x + tx, acc.v0y + ty, acc.v1x - kI * ty, acc.v1y + kI * tx,
        acc.v2x - k2 * tx, acc.v2y - k2 * ty, acc.v3x + k3 * ty, acc.v3y - k3 * tx⟩
      have ih_res := ih (k0 + 1) nxt.1 nxt.2 acc' (t0 + c0) (t1 + c1) (t2 + c2) (t3 + c3)
        (e0 + (rk.natAbs : ℝ) * (k0 : ℝ) * (2003 / S_REAL))
        (e1 + (rk.natAbs : ℝ) * (k0 : ℝ) ^ 2 * (2003 / S_REAL))
        (e2 + (rk.natAbs : ℝ) * (k0 : ℝ) ^ 3 * (2003 / S_REAL))
        (e3 + (rk.natAbs : ℝ) * (k0 : ℝ) ^ 4 * (2003 / S_REAL))
        hlen' hnext_zp hn0 hn1 hn2 hn3
      dsimp only at ih_res ⊢
      have hre : ∀ (F : Nat → ℂ),
          ∑ j ∈ Finset.range (tail.length + 1), (((rk :: tail).getD j 0 : Int) : ℂ) * F (k0 + j) =
          (rk : ℂ) * F k0 + ∑ j ∈ Finset.range tail.length, ((tail.getD j 0 : Int) : ℂ) * F (k0 + 1 + j) := fun F => by
        rw [Finset.sum_range_succ', add_comm]
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
        congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hadd_assoc_idx]
      have hreR : ∀ (F : Nat → ℝ),
          ∑ j ∈ Finset.range (tail.length + 1), (((rk :: tail).getD j 0).natAbs : ℝ) * F (k0 + j) =
          (rk.natAbs : ℝ) * F k0 + ∑ j ∈ Finset.range tail.length, ((tail.getD j 0).natAbs : ℝ) * F (k0 + 1 + j) := fun F => by
        rw [Finset.sum_range_succ', add_comm]
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
        congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hadd_assoc_idx]
      have h0' : ∑ j ∈ Finset.range ((rk :: tail).length), (((rk :: tail).getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 0 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) =
          c0 + ∑ j ∈ Finset.range tail.length, ((tail.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + 1 + j : Nat) : ℂ)) ^ 0 * Complex.exp ((((k0 + 1 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) := by
        simpa only [List.length_cons, mul_assoc, c0, zpC] using hre (fun n => (Complex.I * (n : ℂ)) ^ 0 * Complex.exp (((n : ℝ) * tm : ℝ) * Complex.I))
      have h1' : ∑ j ∈ Finset.range ((rk :: tail).length), (((rk :: tail).getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 1 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) =
          c1 + ∑ j ∈ Finset.range tail.length, ((tail.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + 1 + j : Nat) : ℂ)) ^ 1 * Complex.exp ((((k0 + 1 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) := by
        simpa only [List.length_cons, mul_assoc, c1, zpC] using hre (fun n => (Complex.I * (n : ℂ)) ^ 1 * Complex.exp (((n : ℝ) * tm : ℝ) * Complex.I))
      have h2' : ∑ j ∈ Finset.range ((rk :: tail).length), (((rk :: tail).getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 2 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) =
          c2 + ∑ j ∈ Finset.range tail.length, ((tail.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + 1 + j : Nat) : ℂ)) ^ 2 * Complex.exp ((((k0 + 1 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) := by
        simpa only [List.length_cons, mul_assoc, c2, zpC] using hre (fun n => (Complex.I * (n : ℂ)) ^ 2 * Complex.exp (((n : ℝ) * tm : ℝ) * Complex.I))
      have h3' : ∑ j ∈ Finset.range ((rk :: tail).length), (((rk :: tail).getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + j : Nat) : ℂ)) ^ 3 * Complex.exp ((((k0 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) =
          c3 + ∑ j ∈ Finset.range tail.length, ((tail.getD j 0 : Int) : ℂ) * (Complex.I * ((k0 + 1 + j : Nat) : ℂ)) ^ 3 * Complex.exp ((((k0 + 1 + j : Nat) : ℝ) * tm : ℝ) * Complex.I) := by
        simpa only [List.length_cons, mul_assoc, c3, zpC] using hre (fun n => (Complex.I * (n : ℂ)) ^ 3 * Complex.exp (((n : ℝ) * tm : ℝ) * Complex.I))
      have hr0' := hreR (fun n => (n : ℝ) * (2003 / S_REAL))
      have hr1' := hreR (fun n => (n : ℝ) ^ 2 * (2003 / S_REAL))
      have hr2' := hreR (fun n => (n : ℝ) ^ 3 * (2003 / S_REAL))
      have hr3' := hreR (fun n => (n : ℝ) ^ 4 * (2003 / S_REAL))
      rw [h0', h1', h2', h3']
      simp only [List.length_cons, mul_assoc] at hr0' hr1' hr2' hr3' ⊢
      rw [hr0', hr1', hr2', hr3']
      simpa only [add_assoc, mul_assoc] using ih_res

theorem evalPolyLoop_sound (coeffs : List Int) (hlen : coeffs.length ≤ 18) (zx zy : Int) (tm : ℝ)
    (hz_err : ‖toC (zx, zy) - Complex.exp ((tm : ℂ) * Complex.I)‖ ≤ 2000 / S_REAL) :
    let v := evalPolyLoop zx zy coeffs 0 SCALE_INT 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    ‖toC (v.v0x, v.v0y) - polyEvalDeriv coeffs 0 tm‖ ≤ (∑ k ∈ Finset.range coeffs.length, ((coeffs.getD k 0).natAbs : ℝ) * (k : ℝ)) * (2003 / S_REAL) ∧
    ‖toC (v.v1x, v.v1y) - polyEvalDeriv coeffs 1 tm‖ ≤ (∑ k ∈ Finset.range coeffs.length, ((coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 2) * (2003 / S_REAL) ∧
    ‖toC (v.v2x, v.v2y) - polyEvalDeriv coeffs 2 tm‖ ≤ (∑ k ∈ Finset.range coeffs.length, ((coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 3) * (2003 / S_REAL) ∧
    ‖toC (v.v3x, v.v3y) - polyEvalDeriv coeffs 3 tm‖ ≤ (∑ k ∈ Finset.range coeffs.length, ((coeffs.getD k 0).natAbs : ℝ) * (k : ℝ) ^ 4) * (2003 / S_REAL) := by
  have h1 : toC (SCALE_INT, 0) = 1 := by
    apply Complex.ext <;> simp [toC, SCALE_INT_cast, div_self S_REAL_pos.ne']
  have h0 : toC (0, 0) = 0 := by apply Complex.ext <;> simp [toC]
  have h := evalPolyLoop_aux_sound zx zy tm hz_err coeffs 0 SCALE_INT 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    0 0 0 0 0 0 0 0 (by omega) (by simp [h1]) (by simp [h0]) (by simp [h0]) (by simp [h0]) (by simp [h0])
  dsimp only at h ⊢
  simpa only [zero_add, polyEvalDeriv, Finset.sum_mul] using h

theorem evalStrictPolyDeriv_eq {α : Type} (v : PolyDerivVals) (k : PolyDerivVals → α) :
    evalStrictPolyDeriv v k = k v := by
  rcases v with ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩
  simp only [evalStrictPolyDeriv, evalStrictInt_eq]

theorem buildZPows_cons (zx zy : Int) (n : Nat) (px py : Int) :
    buildZPows zx zy (n + 1) px py =
      let nxt := fpComplexMul px py zx zy
      (px, py) :: buildZPows zx zy n nxt.1 nxt.2 := by
  simp only [buildZPows, matchPair_eq]

theorem evalPolyFromPows_eq_loop (zx zy : Int) :
    ∀ (coeffs : List Int) (k n : Nat) (zpx zpy : Int) (acc : PolyDerivVals),
      coeffs.length ≤ n →
      evalPolyFromPows coeffs k (buildZPows zx zy n zpx zpy) acc =
        evalPolyLoop zx zy coeffs k zpx zpy acc
  | [], _, _, _, _, _, _ => by rfl
  | _ :: _, _, 0, _, _, _, hlen => by simp at hlen
  | rk :: rest, k, n + 1, zpx, zpy, acc, hlen => by
      rw [buildZPows_cons]
      simp only [evalPolyFromPows, evalPolyLoop, evalStrictPair_eq, evalStrictInt_eq]
      split_ifs
      · exact evalPolyFromPows_eq_loop zx zy rest (k + 1) n _ _ acc (by simp at hlen; omega)
      · exact evalPolyFromPows_eq_loop zx zy rest (k + 1) n _ _ _ (by simp at hlen; omega)

theorem withZPows17_eq {α : Type} (zx zy : Int) (k : List (Int × Int) → α) :
    withZPows17 zx zy k = k (buildZPows zx zy 17 SCALE_INT 0) := by
  unfold withZPows17
  simp only [buildZPows, matchPair_eq]

theorem applyOnePolyWithPows_eq (zx zy hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid : Int)
    (ps : PolySpec) (st : CubicState) (hlen : ps.coeffs.length ≤ 17) :
    applyOnePolyWithPows (buildZPows zx zy 17 SCALE_INT 0) hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid ps st =
      applyOnePoly zx zy hLo hHi hMid radHi h2Hi h3Hi rad2Hi rad3Hi rad4Hi h2Mid h3Mid ps st := by
  unfold applyOnePolyWithPows applyOnePoly
  rw [evalPolyFromPows_eq_loop zx zy ps.coeffs 0 17 SCALE_INT 0 _ hlen]

end ZhangZagierC82a
