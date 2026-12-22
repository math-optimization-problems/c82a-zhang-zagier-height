module

public import ZhangZagierLB.TrigSound
public import ZhangZagierLB.DyadicFFTSound
public import ZhangZagierLB.PanelCore
import ZhangZagierLB.WeightedCircle

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


noncomputable def certA (k : ℕ) : ℝ := (certANum k : ℝ) / (certDenom : ℝ)


def scWidthOk (num den : Nat) : Bool :=
  let t : FpInterval := ⟨intDivFloor (Int.ofNat num * piLo52) den, intDivCeil (Int.ofNat num * piHi52) den⟩
  let cs := sinCosSmall52 t
  decide (cs.1.hi - cs.1.lo ≤ 70 ∧ cs.2.hi - cs.2.lo ≤ 70)

theorem allSeedsWidth_ok :
    List.all
      [(4096, 49152), (2048, 49152), (1024, 49152), (512, 49152), (256, 49152), (128, 49152), (64, 49152), (32, 49152), (16, 49152), (8, 49152), (4, 49152), (2, 49152), (1, 49152), (1024, 4096), (512, 4096), (256, 4096), (128, 4096), (64, 4096), (32, 4096), (16, 4096), (8, 4096), (4, 4096), (2, 4096), (1, 4096), (2048, 24576), (1024, 24576), (512, 24576), (256, 24576), (128, 24576), (64, 24576), (32, 24576), (16, 24576), (8, 24576), (4, 24576), (2, 24576), (1, 24576), (4096, 24576), (6144, 24576), (3072, 24576), (1536, 24576), (768, 24576), (384, 24576), (192, 24576), (96, 24576), (48, 24576), (24, 24576), (12, 24576), (6, 24576), (3, 24576), (8192, 24576), (10240, 24576), (5120, 24576), (2560, 24576), (1280, 24576), (640, 24576), (320, 24576), (160, 24576), (80, 24576), (40, 24576), (20, 24576), (10, 24576), (5, 24576), (1, 6), (1, 3), (1, 98304), (1, 196608), (1, 393216)]
      (fun p => scWidthOk p.1 p.2) = true := by rfl

theorem scMidPiFrac_sound {num den : Nat} (hden : 0 < den)
    (hθ : (num : ℝ) / (den : ℝ) * π ≤ 8 / 5) (hw : scWidthOk num den = true) :
    ‖toC (scMidPiFrac num den) - Complex.exp ((((num : ℝ) / (den : ℝ) * π : ℝ) : ℂ) * Complex.I)‖ ≤
      7 / S_REAL := by
  have hS := S_REAL_pos
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  set θ : ℝ := (num : ℝ) / (den : ℝ) * π
  set tI : FpInterval := ⟨intDivFloor (Int.ofNat num * piLo52) den, intDivCeil (Int.ofNat num * piHi52) den⟩
  have hθ_nn : 0 ≤ θ := by positivity
  have htI : tI.contains θ := by
    unfold FpInterval.contains; dsimp only [tI]
    constructor
    · have hfl := intDivFloor_le_real (Int.ofNat num * piLo52) hden
      have h1 : (intDivFloor (Int.ofNat num * piLo52) den : ℝ) / S_REAL ≤
          (((Int.ofNat num * piLo52 : Int) : ℝ) / (den : ℝ)) / S_REAL :=
        (div_le_div_iff_of_pos_right hS).mpr hfl
      have h2 : (((Int.ofNat num * piLo52 : Int) : ℝ) / (den : ℝ)) / S_REAL =
          ((num : ℝ) / (den : ℝ)) * ((piLo52 : ℝ) / S_REAL) := by
        simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
      have hpi := pi_mem_52.1
      have h3 : ((num : ℝ) / (den : ℝ)) * ((piLo52 : ℝ) / S_REAL) ≤ θ := by
        dsimp only [θ]; exact mul_le_mul_of_nonneg_left hpi.le (by positivity)
      linarith
    · have hcl := real_le_intDivCeil (Int.ofNat num * piHi52) hden
      have h1 : (((Int.ofNat num * piHi52 : Int) : ℝ) / (den : ℝ)) / S_REAL ≤
          (intDivCeil (Int.ofNat num * piHi52) den : ℝ) / S_REAL :=
        (div_le_div_iff_of_pos_right hS).mpr hcl
      have h2 : (((Int.ofNat num * piHi52 : Int) : ℝ) / (den : ℝ)) / S_REAL =
          ((num : ℝ) / (den : ℝ)) * ((piHi52 : ℝ) / S_REAL) := by
        simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
      have hpi := pi_mem_52.2
      have h3 : θ ≤ ((num : ℝ) / (den : ℝ)) * ((piHi52 : ℝ) / S_REAL) := by
        dsimp only [θ]; exact mul_le_mul_of_nonneg_left hpi.le (by positivity)
      linarith
  have hcs := sinCosSmall52_tight_sound htI (by rw [abs_of_nonneg hθ_nn]; exact hθ)
  dsimp only at hcs
  have hw' : (sinCosSmall52 tI).1.hi - (sinCosSmall52 tI).1.lo ≤ 70 ∧
             (sinCosSmall52 tI).2.hi - (sinCosSmall52 tI).2.lo ≤ 70 := by
    unfold scWidthOk at hw; exact of_decide_eq_true hw
  have hmid : ∀ (v : FpInterval) (x : ℝ), (⟨v.lo + 31, v.hi - 31⟩ : FpInterval).contains x → v.hi - v.lo ≤ 70 →
      |(intDivFloor (v.lo + v.hi) 2 : ℝ) / S_REAL - x| ≤ 9 / 2 / S_REAL := by
    intro v x hv hvw
    have hfl := intDivFloor_bounds (v.lo + v.hi) (by omega : 0 < 2)
    have h1 : ((intDivFloor (v.lo + v.hi) 2 : Int) : ℝ) * 2 ≤ (v.lo : ℝ) + (v.hi : ℝ) := by
      exact_mod_cast hfl.1
    have h2 : (v.lo : ℝ) + (v.hi : ℝ) ≤ ((intDivFloor (v.lo + v.hi) 2 : Int) : ℝ) * 2 + 1 := by
      have h2i : v.lo + v.hi ≤ intDivFloor (v.lo + v.hi) 2 * 2 + 1 := by omega
      exact_mod_cast h2i
    have hvwR : (v.hi : ℝ) - (v.lo : ℝ) ≤ 70 := by exact_mod_cast hvw
    unfold FpInterval.contains at hv
    rw [abs_le]
    have hlo' : (v.lo : ℝ) + 31 ≤ x * S_REAL := by
      have := (div_le_iff₀ hS).mp hv.1; push_cast at this; linarith
    have hhi' : x * S_REAL ≤ (v.hi : ℝ) - 31 := by
      have := (le_div_iff₀ hS).mp hv.2; push_cast at this; linarith
    constructor
    · rw [le_sub_iff_add_le]
      have h_mul : -(9 / 2 : ℝ) + x * S_REAL ≤ (intDivFloor (v.lo + v.hi) 2 : ℝ) := by linarith
      have h_div := (div_le_div_iff_of_pos_right hS).mpr h_mul
      rw [add_div, neg_div, mul_div_cancel_right₀ x hS.ne'] at h_div
      linarith
    · rw [sub_le_iff_le_add]
      have h_mul : (intDivFloor (v.lo + v.hi) 2 : ℝ) ≤ (9 / 2 : ℝ) + x * S_REAL := by linarith
      have h_div := (div_le_div_iff_of_pos_right hS).mpr h_mul
      rw [add_div, mul_div_cancel_right₀ x hS.ne'] at h_div
      linarith
  have hre := hmid _ (Real.cos θ) hcs.1 hw'.1
  have him := hmid _ (Real.sin θ) hcs.2 hw'.2
  have hexp_re : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
    rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero]
  have hexp_im : (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
    rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im, Complex.sin_ofReal_re, zero_add]
  have hsq : ‖toC (scMidPiFrac num den) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 ≤ (7 / S_REAL) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre' : |(toC (scMidPiFrac num den) - Complex.exp ((θ : ℂ) * Complex.I)).re| ≤ 9 / 2 / S_REAL := by
      simpa [Complex.sub_re, toC_re, hexp_re, scMidPiFrac, tI] using hre
    have him' : |(toC (scMidPiFrac num den) - Complex.exp ((θ : ℂ) * Complex.I)).im| ≤ 9 / 2 / S_REAL := by
      simpa [Complex.sub_im, toC_im, hexp_im, scMidPiFrac, tI] using him
    have h1 : (toC (scMidPiFrac num den) - Complex.exp ((θ : ℂ) * Complex.I)).re ^ 2 ≤ (9 / 2 / S_REAL) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (toC (scMidPiFrac num den) - Complex.exp ((θ : ℂ) * Complex.I)).re]) hre'
    have h2 : (toC (scMidPiFrac num den) - Complex.exp ((θ : ℂ) * Complex.I)).im ^ 2 ≤ (9 / 2 / S_REAL) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (toC (scMidPiFrac num den) - Complex.exp ((θ : ℂ) * Complex.I)).im]) him'
    have hnum : (9 / 2 / S_REAL) ^ 2 + (9 / 2 / S_REAL) ^ 2 ≤ (7 / S_REAL) ^ 2 := by rw [S_REAL_eq]; norm_num
    nlinarith
  nlinarith [norm_nonneg (toC (scMidPiFrac num den) - Complex.exp ((θ : ℂ) * Complex.I)), show (0 : ℝ) ≤ 7 / S_REAL by positivity]


theorem powVecFromSquares_sound :
    ∀ (d : Nat) (sq : List (Int × Int)) (ζ w : ℂ) (cx cy : Int) (ε₀ ε_sc : ℝ),
      sq.length = d →
      0 ≤ ε₀ → 0 ≤ ε_sc → ‖ζ‖ = 1 → ‖w‖ = 1 →
      ‖toC (cx, cy) - w‖ ≤ ε₀ →
      (∀ (j : Nat) (hj : j < sq.length),
        ‖toC (sq[j]'hj) - ζ ^ (2 ^ (sq.length - 1 - j))‖ ≤ ε_sc) →
      ∀ k < 2 ^ d,
        ‖toC (DyadicVec.get d (powVecFromSquares d sq cx cy) k) - w * ζ ^ k‖ ≤
          ε₀ * (1 + ε_sc) ^ d +
          (d : ℝ) * (ε_sc + 2 / S_REAL) * (1 + ε_sc) ^ d := by
  intro d
  induction d with
  | zero =>
    intro sq ζ w cx cy ε₀ ε_sc _ _ _ _ _ h0 _ k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simpa [powVecFromSquares, DyadicVec.get] using h0
  | succ d ih =>
    intro sq ζ w cx cy ε₀ ε_sc hlen hε₀ hεs hζ hw h0 hsq
    cases sq with
    | nil => simp at hlen
    | cons p rest =>
      rcases p with ⟨px, py⟩
      have hlenRest : rest.length = d := by simp at hlen; omega
      have hS := S_REAL_pos
      have hrest_sq : ∀ (j : Nat) (hj : j < rest.length),
          ‖toC (rest[j]'hj) - ζ ^ (2 ^ (rest.length - 1 - j))‖ ≤ ε_sc := by
        intro j hj
        have h := hsq (j + 1) (by simp; omega)
        have hidx : ((px, py) :: rest).length - 1 - (j + 1) = rest.length - 1 - j := by simp; omega
        rw [hidx] at h
        simpa using h
      have hp_err : ‖toC (px, py) - ζ ^ (2 ^ d)‖ ≤ ε_sc := by
        have h := hsq 0 (by simp)
        have hidx : ((px, py) :: rest).length - 1 - 0 = d := by simp [hlenRest]
        rw [hidx] at h
        simpa using h
      have hL := ih rest ζ w cx cy ε₀ ε_sc hlenRest hε₀ hεs hζ hw h0 hrest_sq
      set nx := (fpComplexMul cx cy px py).1
      set ny := (fpComplexMul cx cy px py).2
      set w' : ℂ := w * ζ ^ (2 ^ d)
      have hw' : ‖w'‖ = 1 := by rw [norm_mul, norm_pow, hw, hζ, one_pow, mul_one]
      have hε₀' : ‖toC (nx, ny) - w'‖ ≤ ε₀ * (1 + ε_sc) + (ε_sc + 2 / S_REAL) := by
        have h1 := norm_toC_fpComplexMul_sub cx cy px py
        have hcx_norm : ‖toC (cx, cy)‖ ≤ 1 + ε₀ := by
          have := norm_add_le (toC (cx, cy) - w) w
          rw [sub_add_cancel, hw] at this; linarith
        have h2 : ‖toC (cx, cy) * (toC (px, py) - ζ ^ (2 ^ d))‖ ≤ (1 + ε₀) * ε_sc := by
          rw [norm_mul]
          exact mul_le_mul hcx_norm hp_err (norm_nonneg _) (by linarith)
        have h3 : ‖(toC (cx, cy) - w) * ζ ^ (2 ^ d)‖ ≤ ε₀ := by
          rw [norm_mul, norm_pow, hζ, one_pow, mul_one]; exact h0
        have htri : toC (nx, ny) - w' =
            (toC (fpComplexMul cx cy px py) - toC (cx, cy) * toC (px, py)) +
            toC (cx, cy) * (toC (px, py) - ζ ^ (2 ^ d)) +
            (toC (cx, cy) - w) * ζ ^ (2 ^ d) := by
          dsimp only [nx, ny, w']; ring
        rw [htri]
        have ha := norm_add_le
          ((toC (fpComplexMul cx cy px py) - toC (cx, cy) * toC (px, py)) + toC (cx, cy) * (toC (px, py) - ζ ^ (2 ^ d)))
          ((toC (cx, cy) - w) * ζ ^ (2 ^ d))
        have hb := norm_add_le
          (toC (fpComplexMul cx cy px py) - toC (cx, cy) * toC (px, py))
          (toC (cx, cy) * (toC (px, py) - ζ ^ (2 ^ d)))
        linarith
      have hR := ih rest ζ w' nx ny (ε₀ * (1 + ε_sc) + (ε_sc + 2 / S_REAL)) ε_sc hlenRest
        (by positivity) hεs hζ hw' hε₀' hrest_sq
      intro k hk
      simp only [powVecFromSquares]
      erw [evalStrictPair_eq]
      have h1pe : 1 ≤ 1 + ε_sc := by linarith
      have hpow_le : (1 + ε_sc) ^ d ≤ (1 + ε_sc) ^ (d + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (show 0 ≤ 1 + ε_sc by linarith) d]
      by_cases hk1 : k < 2 ^ d
      · rw [DyadicVec.get_pair_left d _ _ hk1]
        have hbound := hL k hk1
        have hstep : ε₀ * (1 + ε_sc) ^ d + (d : ℝ) * (ε_sc + 2 / S_REAL) * (1 + ε_sc) ^ d ≤
            ε₀ * (1 + ε_sc) ^ (d + 1) + ((d + 1 : Nat) : ℝ) * (ε_sc + 2 / S_REAL) * (1 + ε_sc) ^ (d + 1) := by
          push_cast
          have h1 : ε₀ * (1 + ε_sc) ^ d ≤ ε₀ * (1 + ε_sc) ^ (d + 1) :=
            mul_le_mul_of_nonneg_left hpow_le hε₀
          have h2 : (d : ℝ) * (ε_sc + 2 / S_REAL) * (1 + ε_sc) ^ d ≤
              (d : ℝ) * (ε_sc + 2 / S_REAL) * (1 + ε_sc) ^ (d + 1) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
          have h3 : 0 ≤ (ε_sc + 2 / S_REAL) * (1 + ε_sc) ^ (d + 1) := by positivity
          linarith
        exact le_trans hbound hstep
      · have hk2 : k - 2 ^ d < 2 ^ d := by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
        have hkeq : k = (k - 2 ^ d) + 2 ^ d := by omega
        rw [hkeq, DyadicVec.get_pair_right d _ _ hk2]
        have hbound := hR (k - 2 ^ d) hk2
        have hw_pow : w' * ζ ^ (k - 2 ^ d) = w * ζ ^ ((k - 2 ^ d) + 2 ^ d) := by
          dsimp only [w']; rw [pow_add]; ring
        rw [hw_pow] at hbound
        have hstep : (ε₀ * (1 + ε_sc) + (ε_sc + 2 / S_REAL)) * (1 + ε_sc) ^ d +
            (d : ℝ) * (ε_sc + 2 / S_REAL) * (1 + ε_sc) ^ d ≤
            ε₀ * (1 + ε_sc) ^ (d + 1) + ((d + 1 : Nat) : ℝ) * (ε_sc + 2 / S_REAL) * (1 + ε_sc) ^ (d + 1) := by
          push_cast
          have hmul : ε₀ * (1 + ε_sc) * (1 + ε_sc) ^ d = ε₀ * (1 + ε_sc) ^ (d + 1) := by
            rw [pow_succ]; ring
          have h2 : ((d : ℝ) + 1) * (ε_sc + 2 / S_REAL) * (1 + ε_sc) ^ d ≤
              ((d : ℝ) + 1) * (ε_sc + 2 / S_REAL) * (1 + ε_sc) ^ (d + 1) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
          linarith
        exact le_trans hbound hstep


theorem zeroPairVec_get (d k : Nat) : DyadicVec.get d (zeroPairVec d) k = (0, 0) := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp only [zeroPairVec, DyadicVec.get]
    split_ifs <;> exact ih k

theorem radix2Butterfly_zero_right : ∀ (d : Nat) (l tw : DyadicVec (Int × Int) d),
    (radix2Butterfly d l (zeroPairVec d) tw).1 = l ∧
    (radix2Butterfly d l (zeroPairVec d) tw).2 = mulPairVec d l tw
  | 0, (ax, ay), (wx, wy) => by
    simp only [radix2Butterfly, zeroPairVec, mulPairVec]
    erw [evalStrictInt_eq, evalStrictInt_eq, evalStrictPair_eq, evalStrictPair_eq]
    simp only [add_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  | d + 1, (l1, r1), (lw, rw_) => by
    have h1 := radix2Butterfly_zero_right d l1 lw
    have h2 := radix2Butterfly_zero_right d r1 rw_
    simp only [zeroPairVec, radix2Butterfly, mulPairVec, h1.1, h1.2, h2.1, h2.2]
    exact ⟨rfl, rfl⟩

theorem radix2Butterfly_eq_add_subMul : ∀ (d : Nat) (l r tw : DyadicVec (Int × Int) d),
    (radix2Butterfly d l r tw).1 = addPairVec d l r ∧
    (radix2Butterfly d l r tw).2 = subMulPairVec d l r tw
  | 0, (ax, ay), (bx, by_), (wx, wy) => by
    simp only [radix2Butterfly, addPairVec, subMulPairVec]
    erw [evalStrictInt_eq, evalStrictInt_eq, evalStrictPair_eq, evalStrictInt_eq, evalStrictInt_eq, evalStrictPair_eq]
    exact ⟨rfl, rfl⟩
  | d + 1, (l1, r1), (l2, r2), (lw, rw_) => by
    have h1 := radix2Butterfly_eq_add_subMul d l1 l2 lw
    have h2 := radix2Butterfly_eq_add_subMul d r1 r2 rw_
    simp only [radix2Butterfly, addPairVec, subMulPairVec, h1.1, h1.2, h2.1, h2.2]
    exact ⟨rfl, rfl⟩

theorem vecMatchHalfRe_getRev : ∀ (d : Nat) (fftOut : DyadicVec (Int × Int) (d + 1)) (lit : DyadicVec Int d),
    vecMatchHalfRe d fftOut lit = true →
    ∀ q < 2 ^ d, DyadicVec.getRev d lit q = (DyadicVec.getRev (d + 1) fftOut q).1
  | 0, ((rx, ry), _), lx, hm, q, hq => by
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0
    have heq : rx = lx := beq_iff_eq.mp (by simpa [vecMatchHalfRe] using hm)
    exact heq.symm
  | d + 1, (l1, r1), (l2, r2), hm, q, hq => by
    simp only [vecMatchHalfRe, Bool.and_eq_true] at hm
    have hq2 : q >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have : 2 ^ (d + 1) = 2 ^ d * 2 := by ring
      omega
    by_cases hbit : (q &&& 1 == 0) = true
    · simp only [DyadicVec.getRev, hbit, ↓reduceIte]
      exact vecMatchHalfRe_getRev d l1 l2 hm.1 (q >>> 1) hq2
    · simp only [DyadicVec.getRev, hbit, Bool.false_eq_true, ↓reduceIte]
      exact vecMatchHalfRe_getRev d r1 r2 hm.2 (q >>> 1) hq2

theorem vecMatchHalfIm_getRev : ∀ (d : Nat) (fftOut : DyadicVec (Int × Int) (d + 1)) (lit : DyadicVec Int d),
    vecMatchHalfIm d fftOut lit = true →
    ∀ q < 2 ^ d, DyadicVec.getRev d lit q = (DyadicVec.getRev (d + 1) fftOut q).2
  | 0, ((rx, ry), _), ly, hm, q, hq => by
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0
    have heq : ry = ly := beq_iff_eq.mp (by simpa [vecMatchHalfIm] using hm)
    exact heq.symm
  | d + 1, (l1, r1), (l2, r2), hm, q, hq => by
    simp only [vecMatchHalfIm, Bool.and_eq_true] at hm
    have hq2 : q >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have : 2 ^ (d + 1) = 2 ^ d * 2 := by ring
      omega
    by_cases hbit : (q &&& 1 == 0) = true
    · simp only [DyadicVec.getRev, hbit, ↓reduceIte]
      exact vecMatchHalfIm_getRev d l1 l2 hm.1 (q >>> 1) hq2
    · simp only [DyadicVec.getRev, hbit, Bool.false_eq_true, ↓reduceIte]
      exact vecMatchHalfIm_getRev d r1 r2 hm.2 (q >>> 1) hq2

end ZhangZagierC82a
