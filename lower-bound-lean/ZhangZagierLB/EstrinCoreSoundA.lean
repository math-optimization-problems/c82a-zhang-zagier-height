module

public import ZhangZagierLB.PanelCore
public import ZhangZagierLB.HermiteCubic
public import ZhangZagierLB.FftSoundBridge
import ZhangZagierLB.PolyCubicLog

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


private theorem binaryNormalize_in_range {fuel m : Nat} {e : Int}
    (hlo : (3 * SCALE_NAT) >>> 2 ≤ m) (hhi : m < (3 * SCALE_NAT) >>> 1) :
    binaryNormalize fuel m e = (m, e) := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp only [binaryNormalize]
    have h1 : ¬(m < (3 * SCALE_NAT) >>> 2) := by omega
    have h2 : ¬(m ≥ (3 * SCALE_NAT) >>> 1) := by omega
    simp [h1, h2]

private theorem binaryNormalize_down :
    ∀ (fuel m : Nat) (e : Int),
      0 < m → m < (3 * SCALE_NAT) >>> 2 → (3 * SCALE_NAT) >>> 2 ≤ m * 2 ^ fuel →
      let r := binaryNormalize fuel m e
      r.2 ≤ e ∧ (3 * SCALE_NAT) >>> 2 ≤ m * 2 ^ (e - r.2).toNat ∧
        m * 2 ^ (e - r.2).toNat < (3 * SCALE_NAT) >>> 1
  | 0, m, e, _, hlt, hge => by simp at hge; omega
  | fuel + 1, m, e, hpos, hlt, hge => by
    simp only [binaryNormalize, hlt, ↓reduceIte]
    have hsh : m <<< 1 = 2 * m := by simp [Nat.shiftLeft_eq]; omega
    rw [hsh]
    by_cases h2 : 2 * m < (3 * SCALE_NAT) >>> 2
    · have hge' : (3 * SCALE_NAT) >>> 2 ≤ (2 * m) * 2 ^ fuel := by
        have : (2 * m) * 2 ^ fuel = m * 2 ^ (fuel + 1) := by rw [pow_succ]; ring
        omega
      have ih := binaryNormalize_down fuel (2 * m) (e - 1) (by omega) h2 hge'
      dsimp only at ih ⊢
      set r := binaryNormalize fuel (2 * m) (e - 1)
      have hsub : (e - r.2).toNat = (e - 1 - r.2).toNat + 1 := by omega
      have hpow : m * 2 ^ (e - r.2).toNat = 2 * m * 2 ^ (e - 1 - r.2).toNat := by
        rw [hsub, pow_succ]; ring
      exact ⟨by omega, by omega, by omega⟩
    · have hhi2 : 2 * m < (3 * SCALE_NAT) >>> 1 := by
        have : (3 * SCALE_NAT) >>> 1 = 2 * ((3 * SCALE_NAT) >>> 2) := by rfl
        omega
      rw [binaryNormalize_in_range (by omega) hhi2]
      dsimp only
      have h1 : (e - (e - 1)).toNat = 1 := by omega
      rw [h1]; refine ⟨by omega, by omega, by omega⟩

private theorem binaryNormalize_up :
    ∀ (fuel m : Nat) (e : Int),
      (3 * SCALE_NAT) >>> 1 ≤ m → m < ((3 * SCALE_NAT) >>> 1) * 2 ^ fuel →
      let r := binaryNormalize fuel m e
      e ≤ r.2 ∧ ((3 * SCALE_NAT) >>> 2) * 2 ^ (r.2 - e).toNat ≤ m ∧
        m < ((3 * SCALE_NAT) >>> 1) * 2 ^ (r.2 - e).toNat
  | 0, m, e, hge, hlt => by simp at hlt; omega
  | fuel + 1, m, e, hge, hlt => by
    have hnotlo : ¬(m < (3 * SCALE_NAT) >>> 2) := by
      have : (3 * SCALE_NAT) >>> 2 < (3 * SCALE_NAT) >>> 1 := by decide
      omega
    simp only [binaryNormalize, hnotlo, hge, ↓reduceIte]
    have hsh : m >>> 1 = m / 2 := by simp [Nat.shiftRight_eq_div_pow]
    rw [hsh]
    by_cases h2 : (3 * SCALE_NAT) >>> 1 ≤ m / 2
    · have hlt' : m / 2 < ((3 * SCALE_NAT) >>> 1) * 2 ^ fuel := by
        have : ((3 * SCALE_NAT) >>> 1) * 2 ^ (fuel + 1) = 2 * (((3 * SCALE_NAT) >>> 1) * 2 ^ fuel) := by
          rw [pow_succ]; ring
        omega
      have ih := binaryNormalize_up fuel (m / 2) (e + 1) h2 hlt'
      dsimp only at ih ⊢
      set r := binaryNormalize fuel (m / 2) (e + 1)
      have hsub : (r.2 - e).toNat = (r.2 - (e + 1)).toNat + 1 := by omega
      have hpow1 : ((3 * SCALE_NAT) >>> 2) * 2 ^ (r.2 - e).toNat = 2 * (((3 * SCALE_NAT) >>> 2) * 2 ^ (r.2 - (e + 1)).toNat) := by
        rw [hsub, pow_succ]; ring
      have hpow2 : ((3 * SCALE_NAT) >>> 1) * 2 ^ (r.2 - e).toNat = 2 * (((3 * SCALE_NAT) >>> 1) * 2 ^ (r.2 - (e + 1)).toNat) := by
        rw [hsub, pow_succ]; ring
      exact ⟨by omega, by omega, by omega⟩
    · have hlo2 : (3 * SCALE_NAT) >>> 2 ≤ m / 2 := by
        have : (3 * SCALE_NAT) >>> 1 = 2 * ((3 * SCALE_NAT) >>> 2) := by rfl
        omega
      rw [binaryNormalize_in_range hlo2 (by omega)]
      dsimp only
      have h1 : (e + 1 - e).toNat = 1 := by omega
      rw [h1]
      have : (3 * SCALE_NAT) >>> 1 = 2 * ((3 * SCALE_NAT) >>> 2) := by rfl
      refine ⟨by omega, by omega, by omega⟩

theorem logNat52_contains {x : Nat} (hx0 : 0 < x) (hxhi : x < 2 ^ 115) :
    (logNat52 x).contains (Real.log ((x : ℝ) / S_REAL)) := by
  have hlo_eq : (3 * SCALE_NAT) >>> 2 = 3377699720527872 := rfl
  have hhi_eq : (3 * SCALE_NAT) >>> 1 = 6755399441055744 := rfl
  have hS_eq : SCALE_INT = 4503599627370496 := rfl
  have hsome : ∃ ivl, logNat52Opt x = some ivl := by
    unfold logNat52Opt
    have hxne : (x == 0) = false := beq_false_of_ne (by omega)
    simp only [hxne, Bool.false_eq_true, ↓reduceIte]
    set e := (binaryNormalize 64 x 0).2
    set pScale : Int := if e ≥ 0 then SCALE_INT <<< e.toNat else SCALE_INT
    set xScale : Int := if e ≥ 0 then Int.ofNat x else Int.ofNat x <<< (-e).toNat
    set num : Int := xScale - pScale
    set den : Nat := (xScale + pScale).toNat
    have hbounds : 0 < pScale ∧ 3 * pScale ≤ 4 * xScale ∧ 2 * xScale < 3 * pScale := by
      by_cases h1 : x < (3 * SCALE_NAT) >>> 2
      · have h2_64 : (3 * SCALE_NAT) >>> 2 ≤ x * 2 ^ 64 := by
          rw [hlo_eq]
          have h1c : 3377699720527872 ≤ 2 ^ 64 := by norm_num
          nlinarith
        have hd := binaryNormalize_down 64 x 0 hx0 h1 h2_64
        dsimp only at hd
        have he_le : e ≤ 0 := hd.1
        have hkeq : (-e).toNat = (0 - e).toNat := by omega
        by_cases he0 : e = 0
        · change (binaryNormalize 64 x 0).2 = 0 at he0
          rw [he0] at hd; simp at hd; omega
        · have heneg : ¬(e ≥ 0) := by omega
          have hpS : pScale = SCALE_INT := by simp [pScale, heneg]
          have hxS : xScale = ((x * 2 ^ (-e).toNat : Nat) : Int) := by
            simp only [xScale, heneg, ↓reduceIte, Int.shiftLeft_eq]; push_cast; rfl
          have hdlo : 3377699720527872 ≤ x * 2 ^ (0 - e).toNat := by rw [← hlo_eq]; exact hd.2.1
          have hdhi : x * 2 ^ (0 - e).toNat < 6755399441055744 := by rw [← hhi_eq]; exact hd.2.2
          rw [hpS, hxS, hkeq, hS_eq]; omega
      · by_cases h2 : x < (3 * SCALE_NAT) >>> 1
        · have he0 : e = 0 := by
            change (binaryNormalize 64 x 0).2 = 0
            rw [binaryNormalize_in_range (by omega) h2]
          have hpS : pScale = SCALE_INT := by simp [pScale, he0]
          have hxS : xScale = (x : Int) := by simp [xScale, he0]
          rw [hlo_eq] at h1; rw [hhi_eq] at h2
          rw [hpS, hxS, hS_eq]; omega
        · have h2_115 : x < ((3 * SCALE_NAT) >>> 1) * 2 ^ 64 := by
            rw [hhi_eq]
            have hbig : 2 ^ 115 ≤ 6755399441055744 * 2 ^ 64 := by norm_num
            omega
          have hu := binaryNormalize_up 64 x 0 (by omega) h2_115
          dsimp only at hu
          have he_ge : e ≥ 0 := hu.1
          have hkeq : e.toNat = (e - 0).toNat := by omega
          have hpS : pScale = SCALE_INT * (2 : Int) ^ e.toNat := by
            simp only [pScale, he_ge, ↓reduceIte, Int.shiftLeft_eq]
          have hxS : xScale = Int.ofNat x := by simp [xScale, he_ge]
          have hulo : 3377699720527872 * 2 ^ (e - 0).toNat ≤ x := by rw [← hlo_eq]; exact hu.2.1
          have huhi : x < 6755399441055744 * 2 ^ (e - 0).toNat := by rw [← hhi_eq]; exact hu.2.2
          rw [hpS, hxS, hkeq, hS_eq]
          have h2p : (0 : Int) < (2 : Int) ^ (e - 0).toNat := Int.pow_pos (by omega)
          have hloI : (3377699720527872 : Int) * (2 : Int) ^ (e - 0).toNat ≤ Int.ofNat x := by
            have := Int.ofNat_le.mpr hulo; simpa only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
          have hhiI : Int.ofNat x < (6755399441055744 : Int) * (2 : Int) ^ (e - 0).toNat := by
            have := Int.ofNat_lt.mpr huhi; simpa only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hok : (den == 0 || decide (4 * num.natAbs > den)) = false := by
      rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      constructor <;> omega
    simp only [hok, Bool.false_eq_true, ↓reduceIte, evalStrictIvl_eq]
    exact ⟨_, rfl⟩
  rcases hsome with ⟨ivl, hivl⟩
  unfold logNat52
  rw [hivl]; exact logNat52Opt_sound hivl


noncomputable def sqErr (e0 : ℝ) : Nat → ℝ
  | 0 => e0
  | m + 1 => 2 * sqErr e0 m + (sqErr e0 m) ^ 2 + 2 / S_REAL

theorem sqErr_nonneg {e0 : ℝ} (he : 0 ≤ e0) : ∀ m, 0 ≤ sqErr e0 m
  | 0 => he
  | m + 1 => by
    have hS := S_REAL_pos
    have hm := sqErr_nonneg he m
    unfold sqErr; positivity

private theorem pow2SquaresStrictAux_sound (u : ℂ) (hu : ‖u‖ ≤ 1) (e0 : ℝ) (he0 : 0 ≤ e0) :
    ∀ (k j0 : Nat) (px py : Int) (acc : List (Int × Int)),
      acc.length = j0 →
      (∀ i (hi : i < acc.length), ‖toC (acc[i]'hi) - u ^ (2 ^ (j0 - 1 - i))‖ ≤ sqErr e0 (j0 - 1 - i)) →
      ‖toC (px, py) - u ^ (2 ^ j0)‖ ≤ sqErr e0 j0 →
      (pow2SquaresStrictAux k px py acc).length = k + j0 ∧
      ∀ i (hi : i < (pow2SquaresStrictAux k px py acc).length),
        ‖toC ((pow2SquaresStrictAux k px py acc)[i]'hi) - u ^ (2 ^ (k + j0 - 1 - i))‖ ≤
          sqErr e0 (k + j0 - 1 - i)
  | 0, j0, _, _, acc, hlen, hacc, _ => by
    simpa [pow2SquaresStrictAux] using ⟨hlen, hacc⟩
  | k + 1, j0, px, py, acc, hlen, hacc, hpx => by
    simp only [pow2SquaresStrictAux, evalStrictPair_eq]
    set q := fpComplexMul px py px py
    have hq_err : ‖toC q - u ^ (2 ^ (j0 + 1))‖ ≤ sqErr e0 (j0 + 1) := by
      have h1 := norm_toC_fpComplexMul_sub px py px py
      set p := toC (px, py); set w := u ^ (2 ^ j0)
      have hw_le : ‖w‖ ≤ 1 := by dsimp only [w]; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg u) hu
      have hw2 : u ^ (2 ^ (j0 + 1)) = w * w := by
        dsimp only [w]; rw [← pow_add, pow_succ]; ring_nf
      rw [hw2]
      have htri : toC q - w * w = (toC q - p * p) + 2 * w * (p - w) + (p - w) * (p - w) := by ring
      rw [htri]
      have h2 : ‖2 * w * (p - w)‖ ≤ 2 * sqErr e0 j0 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        have hle1 : 2 * ‖w‖ ≤ 2 := by linarith
        exact le_trans (mul_le_mul hle1 hpx (norm_nonneg _) (by positivity)) (by linarith)
      have h3 : ‖(p - w) * (p - w)‖ ≤ (sqErr e0 j0) ^ 2 := by
        rw [norm_mul, sq]; exact mul_le_mul hpx hpx (norm_nonneg _) (sqErr_nonneg he0 j0)
      have ha := norm_add_le ((toC q - p * p) + 2 * w * (p - w)) ((p - w) * (p - w))
      have hb := norm_add_le (toC q - p * p) (2 * w * (p - w))
      unfold sqErr; linarith
    have hacc' : ∀ i (hi : i < ((px, py) :: acc).length),
        ‖toC (((px, py) :: acc)[i]'hi) - u ^ (2 ^ (j0 + 1 - 1 - i))‖ ≤ sqErr e0 (j0 + 1 - 1 - i) := by
      intro i hi
      cases i with
      | zero => simpa using hpx
      | succ i' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
        simp only [List.getElem_cons_succ]
        rw [show j0 + 1 - 1 - (i' + 1) = j0 - 1 - i' by omega]
        exact hacc i' hi
    have ih := pow2SquaresStrictAux_sound u hu e0 he0 k (j0 + 1) q.1 q.2 ((px, py) :: acc)
      (by simp [hlen]) hacc' hq_err
    have hadd : k + (j0 + 1) = k + 1 + j0 := by omega
    rw [hadd] at ih
    exact ih

theorem pow2SquaresStrict_sound (u : ℂ) (hu : ‖u‖ ≤ 1) (d : Nat) (ux uy : Int) (e0 : ℝ) (he0 : 0 ≤ e0)
    (hu_err : ‖toC (ux, uy) - u‖ ≤ e0) :
    (pow2SquaresStrict d ux uy).length = d ∧
    ∀ i (hi : i < (pow2SquaresStrict d ux uy).length),
      ‖toC ((pow2SquaresStrict d ux uy)[i]'hi) - u ^ (2 ^ (d - 1 - i))‖ ≤ sqErr e0 (d - 1 - i) := by
  have h := pow2SquaresStrictAux_sound u hu e0 he0 d 0 ux uy [] rfl (fun i hi => by simp at hi)
    (by simpa [sqErr] using hu_err)
  simpa [pow2SquaresStrict] using h

theorem fpMulLo_real_err (a b : Int) :
    |(fpMulLo a b : ℝ) / S_REAL - ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL)| ≤ 1 / S_REAL := by
  have hS := S_REAL_pos
  have heq_f : fpMulLo a b = divScaleFloor (a * b) := rfl
  rw [heq_f]
  have hle := divScaleFloor_le_real (a * b)
  have hlt := real_lt_divScaleFloor_add_one (a * b)
  push_cast at hle hlt
  have hmul : ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) = (((a : ℝ) * (b : ℝ)) / S_REAL) / S_REAL := by
    field_simp [hS.ne']
  rw [hmul, abs_le]
  constructor
  · have h1 := (div_lt_div_iff_of_pos_right hS).mpr (show ((a : ℝ) * (b : ℝ)) / S_REAL - 1 < (divScaleFloor (a * b) : ℝ) by linarith)
    rw [sub_div] at h1; linarith
  · have h1 := (div_le_div_iff_of_pos_right hS).mpr hle
    linarith [show 0 < 1 / S_REAL by positivity]

end ZhangZagierC82a
