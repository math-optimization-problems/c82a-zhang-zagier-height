module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import ZhangZagierLB.WeightedCircle
import ZhangZagierLB.FftSound


@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory

noncomputable def gaussEnergy (ms : List WeightedCircle) (t : ℝ) : ℝ :=
  evalSum ms (fun x => evalSum ms (fun y => Real.exp (-t * ‖x - y‖ ^ 2)))

theorem exp_neg_mul_sq_eq_integral_cos {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Real.exp (-t * u ^ 2) =
      (Real.sqrt (4 * π * t))⁻¹ * ∫ ξ : ℝ, Real.cos (u * ξ) * Real.exp (-(ξ ^ 2 / (4 * t))) := by
  let br : ℝ := (4 * t)⁻¹
  let b : ℂ := (br : ℂ)
  have hbPos : 0 < br := by positivity
  have hre := congrArg Complex.re (fourierIntegral_gaussian (b := b) (by simpa [b] using hbPos) (u : ℂ))
  have hlhs : (∫ ξ : ℝ, Complex.exp (Complex.I * (u : ℂ) * (ξ : ℂ)) * Complex.exp (-b * (ξ : ℂ) ^ 2)).re =
      ∫ ξ : ℝ, Real.cos (u * ξ) * Real.exp (-(ξ ^ 2 / (4 * t))) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      change (Complex.exp (Complex.I * (u : ℂ) * (ξ : ℂ)) * Complex.exp (-b * (ξ : ℂ) ^ 2)).re = _
      have he1 : Complex.exp (Complex.I * (u : ℂ) * (ξ : ℂ)) =
          (Real.cos (u * ξ) : ℂ) + (Real.sin (u * ξ) : ℂ) * Complex.I := by
        rw [show Complex.I * (u : ℂ) * (ξ : ℂ) = ((u * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have he2 : Complex.exp (-b * (ξ : ℂ) ^ 2) = (Real.exp (-(ξ ^ 2 / (4 * t))) : ℂ) := by
        rw [show -b * (ξ : ℂ) ^ 2 = ((-(ξ ^ 2 / (4 * t)) : ℝ) : ℂ) by simp only [b, br]; push_cast; ring,
          Complex.ofReal_exp]
      rw [he1, he2]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · refine (integrable_exp_neg_mul_sq hbPos).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, show Complex.I * (u : ℂ) * (ξ : ℂ) = ((u * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        show -b * (ξ : ℂ) ^ 2 = ((-br * ξ ^ 2 : ℝ) : ℂ) by simp only [b]; push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hrhs : (((π : ℂ) / b) ^ (1 / 2 : ℂ) * Complex.exp (-(u : ℂ) ^ 2 / (4 * b))).re =
      Real.sqrt (4 * π * t) * Real.exp (-t * u ^ 2) := by
    rw [show (π : ℂ) / b = ((4 * π * t : ℝ) : ℂ) by simp only [b, br]; push_cast; field_simp [ht.ne'],
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * π * t), ← Real.sqrt_eq_rpow,
      show -(u : ℂ) ^ 2 / (4 * b) = ((-t * u ^ 2 : ℝ) : ℂ) by simp only [b, br]; push_cast; field_simp [ht.ne'],
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  rw [hre, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private theorem evalSum_double_swap_real (ms : List WeightedCircle) (c : ℝ)
    (w : ℝ → ℝ) (hwInt : Integrable w volume) (hwPos : ∀ ξ, 0 < w ξ)
    (K : ℝ → ℂ → ℂ → ℝ)
    (hKCont : Continuous (fun p : (ℝ × ℂ) × ℂ => K p.1.1 p.1.2 p.2))
    (hKLe : ∀ ξ x y, |K ξ x y| ≤ w ξ) :
    evalSum ms (fun x => evalSum ms (fun y => c * ∫ ξ : ℝ, K ξ x y)) =
      c * ∫ ξ : ℝ, evalSum ms (fun x => evalSum ms (fun y => K ξ x y)) := by
  have hKy : ∀ x : ℂ, evalSum ms (fun y => c * ∫ ξ : ℝ, K ξ x y) =
      c * ∫ ξ : ℝ, evalSum ms (fun y => K ξ x y) := fun x => by
    rw [evalSum_const_mul]; congr 1
    exact evalSum_integral_swap ms (fun ξ y => K ξ x y)
      (hKCont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
      ⟨w, hwInt, fun ξ y => hKLe ξ x y⟩
  simp_rw [hKy]; rw [evalSum_const_mul]; congr 1
  refine evalSum_integral_swap ms (fun ξ x => evalSum ms (fun y => K ξ x y))
    (evalSum_continuous ms (fun p : ℝ × ℂ => fun y => K p.1 p.2 y) hKCont)
    ⟨fun ξ => absMassSum ms * w ξ, hwInt.const_mul _, fun ξ x => ?_⟩
  exact abs_evalSum_le ms
    (hKCont.comp ((continuous_const (y := (ξ, x))).prodMk continuous_id)) (hwPos ξ).le fun y => hKLe ξ x y

private theorem evalSum_four_squares (ms : List WeightedCircle)
    (φ₁ φ₂ φ₃ φ₄ : ℂ → ℝ) (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (h₃ : Continuous φ₃) (h₄ : Continuous φ₄) :
    evalSum ms (fun x => evalSum ms (fun y =>
      ((φ₁ x * φ₁ y + φ₂ x * φ₂ y) + φ₃ x * φ₃ y) + φ₄ x * φ₄ y)) =
      (evalSum ms φ₁) ^ 2 + (evalSum ms φ₂) ^ 2 + (evalSum ms φ₃) ^ 2 + (evalSum ms φ₄) ^ 2 := by
  have hinner : ∀ x : ℂ, evalSum ms (fun y => ((φ₁ x * φ₁ y + φ₂ x * φ₂ y) + φ₃ x * φ₃ y) + φ₄ x * φ₄ y) =
      ((evalSum ms φ₁ * φ₁ x + evalSum ms φ₂ * φ₂ x) + evalSum ms φ₃ * φ₃ x) + evalSum ms φ₄ * φ₄ x := fun x => by
    have hc1 : Continuous (fun y => φ₁ x * φ₁ y) := continuous_const.mul h₁
    have hc2 : Continuous (fun y => φ₂ x * φ₂ y) := continuous_const.mul h₂
    have hc3 : Continuous (fun y => φ₃ x * φ₃ y) := continuous_const.mul h₃
    have hc4 : Continuous (fun y => φ₄ x * φ₄ y) := continuous_const.mul h₄
    rw [evalSum_add ms (by fun_prop) hc4, evalSum_add ms (by fun_prop) hc3,
      evalSum_add ms hc1 hc2, evalSum_const_mul, evalSum_const_mul, evalSum_const_mul, evalSum_const_mul]
    ring
  simp_rw [hinner]
  have hx1 : Continuous (fun x => evalSum ms φ₁ * φ₁ x) := continuous_const.mul h₁
  have hx2 : Continuous (fun x => evalSum ms φ₂ * φ₂ x) := continuous_const.mul h₂
  have hx3 : Continuous (fun x => evalSum ms φ₃ * φ₃ x) := continuous_const.mul h₃
  have hx4 : Continuous (fun x => evalSum ms φ₄ * φ₄ x) := continuous_const.mul h₄
  rw [evalSum_add ms (by fun_prop) hx4, evalSum_add ms (by fun_prop) hx3,
    evalSum_add ms hx1 hx2, evalSum_const_mul, evalSum_const_mul, evalSum_const_mul, evalSum_const_mul]
  ring

theorem gaussEnergy_nonneg (ms : List WeightedCircle) {t : ℝ} (ht : 0 < t) :
    0 ≤ gaussEnergy ms t := by
  let c : ℝ := (Real.sqrt (4 * π * t))⁻¹
  let w : ℝ → ℝ := fun ξ => Real.exp (-(ξ ^ 2 / (4 * t)))
  have hcPos : 0 < c := by positivity
  have hwPos : ∀ ξ, 0 < w ξ := fun _ => Real.exp_pos _
  have hwCont : Continuous w := by fun_prop
  have hwInt : Integrable w volume := by
    convert integrable_exp_neg_mul_sq (show 0 < (4 * t)⁻¹ by positivity) using 1
    ext ξ; dsimp only [w]; congr 1; ring
  have hkern1 : ∀ x y : ℂ, Real.exp (-t * ‖x - y‖ ^ 2) =
      c * ∫ ξ : ℝ, (Real.cos ((x.re - y.re) * ξ) * Real.exp (-t * (x.im - y.im) ^ 2)) * w ξ := fun x y => by
    have hsq : ‖x - y‖ ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hsq, show -t * ((x.re - y.re) ^ 2 + (x.im - y.im) ^ 2) =
        (-t * (x.re - y.re) ^ 2) + (-t * (x.im - y.im) ^ 2) by ring,
      Real.exp_add, exp_neg_mul_sq_eq_integral_cos ht (x.re - y.re)]
    change (c * ∫ ξ : ℝ, Real.cos ((x.re - y.re) * ξ) * w ξ) * Real.exp (-t * (x.im - y.im) ^ 2) = _
    rw [mul_assoc, ← integral_mul_const]; congr 1; congr 1; ext ξ; ring
  have hswap1 : gaussEnergy ms t =
      c * ∫ ξ : ℝ, evalSum ms (fun x => evalSum ms (fun y =>
        (Real.cos ((x.re - y.re) * ξ) * Real.exp (-t * (x.im - y.im) ^ 2)) * w ξ)) := by
    unfold gaussEnergy; simp_rw [hkern1]
    refine evalSum_double_swap_real ms c w hwInt hwPos _ ?_ fun ξ x y => ?_
    · fun_prop
    · rw [abs_mul, abs_mul, abs_of_pos (hwPos ξ)]
      have h1 := Real.abs_cos_le_one ((x.re - y.re) * ξ)
      have h2 : |Real.exp (-t * (x.im - y.im) ^ 2)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x.im - y.im)])
      have hprodLe : |Real.cos ((x.re - y.re) * ξ)| * |Real.exp (-t * (x.im - y.im) ^ 2)| ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (by linarith)
      exact mul_le_of_le_one_left (hwPos ξ).le hprodLe
  rw [hswap1]
  refine mul_nonneg hcPos.le (integral_nonneg fun ξ => ?_)
  have hpullW : evalSum ms (fun x => evalSum ms (fun y =>
      (Real.cos ((x.re - y.re) * ξ) * Real.exp (-t * (x.im - y.im) ^ 2)) * w ξ)) =
      w ξ * evalSum ms (fun x => evalSum ms (fun y =>
        Real.cos ((x.re - y.re) * ξ) * Real.exp (-t * (x.im - y.im) ^ 2))) := by
    simp_rw [show ∀ x y : ℂ, (Real.cos ((x.re - y.re) * ξ) * Real.exp (-t * (x.im - y.im) ^ 2)) * w ξ =
      w ξ * (Real.cos ((x.re - y.re) * ξ) * Real.exp (-t * (x.im - y.im) ^ 2)) by intro _ _; ring,
      evalSum_const_mul]
  rw [hpullW]; refine mul_nonneg (hwPos ξ).le ?_
  have hkern2 : ∀ x y : ℂ, Real.cos ((x.re - y.re) * ξ) * Real.exp (-t * (x.im - y.im) ^ 2) =
      c * ∫ η : ℝ, (Real.cos ((x.re - y.re) * ξ) * Real.cos ((x.im - y.im) * η)) * w η := fun x y => by
    rw [exp_neg_mul_sq_eq_integral_cos ht (x.im - y.im)]
    change Real.cos ((x.re - y.re) * ξ) * (c * ∫ η : ℝ, Real.cos ((x.im - y.im) * η) * w η) = _
    rw [← mul_assoc, mul_comm (Real.cos _) c, mul_assoc, ← integral_const_mul]
    congr 1; congr 1; ext η; ring
  simp_rw [hkern2]
  rw [evalSum_double_swap_real ms c w hwInt hwPos _ (by fun_prop) fun η x y => by
    rw [abs_mul, abs_mul, abs_of_pos (hwPos η)]
    have h1 := Real.abs_cos_le_one ((x.re - y.re) * ξ)
    have h2 := Real.abs_cos_le_one ((x.im - y.im) * η)
    have hprodLe : |Real.cos ((x.re - y.re) * ξ)| * |Real.cos ((x.im - y.im) * η)| ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (by linarith)
    exact mul_le_of_le_one_left (hwPos η).le hprodLe]
  refine mul_nonneg hcPos.le (integral_nonneg fun η => ?_)
  let φ₁ : ℂ → ℝ := fun z => Real.cos (z.re * ξ) * Real.cos (z.im * η)
  let φ₂ : ℂ → ℝ := fun z => Real.cos (z.re * ξ) * Real.sin (z.im * η)
  let φ₃ : ℂ → ℝ := fun z => Real.sin (z.re * ξ) * Real.cos (z.im * η)
  let φ₄ : ℂ → ℝ := fun z => Real.sin (z.re * ξ) * Real.sin (z.im * η)
  have hquad : ∀ x y : ℂ, (Real.cos ((x.re - y.re) * ξ) * Real.cos ((x.im - y.im) * η)) * w η =
      w η * (((φ₁ x * φ₁ y + φ₂ x * φ₂ y) + φ₃ x * φ₃ y) + φ₄ x * φ₄ y) := fun x y => by
    rw [sub_mul, Real.cos_sub, sub_mul, Real.cos_sub]; dsimp only [φ₁, φ₂, φ₃, φ₄]; ring
  simp_rw [hquad, evalSum_const_mul]
  rw [evalSum_four_squares ms φ₁ φ₂ φ₃ φ₄ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  exact mul_nonneg (hwPos η).le (by positivity)

end ZhangZagierC82a
