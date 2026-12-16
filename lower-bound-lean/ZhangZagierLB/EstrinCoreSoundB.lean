module

public import ZhangZagierLB.EstrinCoreSoundA
import ZhangZagierLB.FastLogSound

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


theorem estrinEval_sound (u : ℂ) (hu : ‖u‖ ≤ 1) (e0 : ℝ) (he0 : 0 ≤ e0) (b : Nat → ℝ) :
    ∀ (d : Nat) (ps : List (Int × Int)) (v : DyadicVec Int d) (base : Nat),
      ps.length = d →
      (∀ i (hi : i < ps.length), ‖toC (ps[i]'hi) - u ^ (2 ^ (d - 1 - i))‖ ≤ sqErr e0 (d - 1 - i)) →
      (∀ m < 2 ^ d, |((DyadicVec.get d v m : Int) : ℝ) / S_REAL - b (base + m)| ≤ 1 / S_REAL) →
      ‖toC (estrinEval d ps v) - ∑ m ∈ Finset.range (2 ^ d), (b (base + m) : ℂ) * u ^ m‖ ≤
        (∏ j ∈ Finset.range d, (1 + sqErr e0 j)) *
          (((3 * (2 : ℝ) ^ d - 2) / S_REAL) +
            (∑ m ∈ Finset.range (2 ^ d), |b (base + m)|) * (∑ j ∈ Finset.range d, sqErr e0 j)) := by
  have hS := S_REAL_pos
  intro d
  induction d with
  | zero =>
    intro ps v base hlen _ hcoef
    cases ps with
    | cons _ _ => simp at hlen
    | nil =>
      change Int at v
      simp only [estrinEval, Finset.range_zero, Finset.prod_empty, Finset.sum_empty,
        pow_zero, Finset.range_one, Finset.sum_singleton, add_zero, mul_one, mul_zero, one_mul]
      have hdiff : toC (v, 0) - (b base : ℂ) = (((v : ℝ) / S_REAL - b base : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [toC]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
      have hc := hcoef 0 (by omega)
      simp only [add_zero, DyadicVec.get] at hc
      exact le_trans hc (by rw [S_REAL_eq]; norm_num)
  | succ d ih =>
    intro ps v base hlen hps hcoef
    cases ps with
    | nil => simp at hlen
    | cons p rest =>
      rcases v with ⟨l, r⟩
      rcases p with ⟨px, py⟩
      have hlen_rest : rest.length = d := by simp at hlen; omega
      have hp_err : ‖toC (px, py) - u ^ (2 ^ d)‖ ≤ sqErr e0 d := by
        simpa [hlen] using hps 0 (by simp)
      have hrest_err : ∀ i (hi : i < rest.length),
          ‖toC (rest[i]'hi) - u ^ (2 ^ (d - 1 - i))‖ ≤ sqErr e0 (d - 1 - i) := by
        intro i hi
        have h1 := hps (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h1
        rwa [show d + 1 - 1 - (i + 1) = d - 1 - i by omega] at h1
      have hsum_split : ∑ m ∈ Finset.range (2 ^ (d + 1)), (b (base + m) : ℂ) * u ^ m =
          (∑ m ∈ Finset.range (2 ^ d), (b (base + m) : ℂ) * u ^ m) +
          (∑ m ∈ Finset.range (2 ^ d), (b (base + 2 ^ d + m) : ℂ) * u ^ m) * u ^ (2 ^ d) := by
        rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show base + (2 ^ d + m) = base + 2 ^ d + m by omega, pow_add]; ring
      have hL1_split : ∑ m ∈ Finset.range (2 ^ (d + 1)), |b (base + m)| =
          (∑ m ∈ Finset.range (2 ^ d), |b (base + m)|) +
          (∑ m ∈ Finset.range (2 ^ d), |b (base + 2 ^ d + m)|) := by
        rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add]
        congr 1; refine Finset.sum_congr rfl fun m _ => by rw [show base + (2 ^ d + m) = base + 2 ^ d + m by omega]
      have h_prod_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range d, (1 + sqErr e0 j) := by
        clear l r ih hsum_split hL1_split hrest_err hp_err hlen_rest hlen hps hcoef
        induction d with
        | zero => simp
        | succ n ihn =>
          rw [Finset.prod_range_succ]
          exact one_le_mul_of_one_le_of_one_le ihn (by linarith [sqErr_nonneg he0 n])
      have hed_nn : 0 ≤ sqErr e0 d := sqErr_nonneg he0 d
      cases rest with
      | nil =>
        have hd0 : d = 0 := by simp at hlen_rest; omega
        subst hd0
        change Int at l; change Int at r
        have heval1 : estrinEval 1 [(px, py)] (l, r) = (l + fpMulLo r px, fpMulLo r py) := by
          simp only [estrinEval]
          erw [evalStrictInt_eq, evalStrictInt_eq]
        change ‖toC (estrinEval 1 [(px, py)] (l, r)) - ∑ m ∈ Finset.range 2, (b (base + m) : ℂ) * u ^ m‖ ≤
          (∏ j ∈ Finset.range 1, (1 + sqErr e0 j)) *
            ((3 * (2 : ℝ) ^ 1 - 2) / S_REAL +
              (∑ m ∈ Finset.range 2, |b (base + m)|) * (∑ j ∈ Finset.range 1, sqErr e0 j))
        rw [heval1]
        simp only [Finset.range_one, Finset.prod_singleton, Finset.sum_singleton,
          Finset.sum_range_succ, add_zero, pow_zero, mul_one, pow_one]
        have hc0 : |(l : ℝ) / S_REAL - b base| ≤ 1 / S_REAL := by
          have := hcoef 0 (by omega); simpa [DyadicVec.get] using this
        have hc1 : |(r : ℝ) / S_REAL - b (base + 1)| ≤ 1 / S_REAL := by
          have := hcoef 1 (by omega); simpa [DyadicVec.get] using this
        have hp_norm : ‖toC (px, py)‖ ≤ 1 + sqErr e0 0 := by
          have := norm_add_le (toC (px, py) - u) u
          rw [sub_add_cancel] at this
          have hp0 : ‖toC (px, py) - u‖ ≤ sqErr e0 0 := by simpa using hp_err
          linarith [hp0, hu]
        have hmul_err : ‖toC (fpMulLo r px, fpMulLo r py) - (((r : ℝ) / S_REAL : ℝ) : ℂ) * toC (px, py)‖ ≤ 2 / S_REAL := by
          calc
            ‖toC (fpMulLo r px, fpMulLo r py) - (((r : ℝ) / S_REAL : ℝ) : ℂ) * toC (px, py)‖
              ≤ |(toC (fpMulLo r px, fpMulLo r py) - (((r : ℝ) / S_REAL : ℝ) : ℂ) * toC (px, py)).re| +
                |(toC (fpMulLo r px, fpMulLo r py) - (((r : ℝ) / S_REAL : ℝ) : ℂ) * toC (px, py)).im| :=
                  Complex.norm_le_abs_re_add_abs_im _
            _ ≤ 1 / S_REAL + 1 / S_REAL := by
                  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
                    Complex.ofReal_re, Complex.ofReal_im, toC_re, toC_im, zero_mul, sub_zero, add_zero]
                  exact add_le_add (fpMulLo_real_err r px) (fpMulLo_real_err r py)
            _ = 2 / S_REAL := by ring
        have hsplit : toC (l + fpMulLo r px, fpMulLo r py) - ((b base : ℂ) + (b (base + 1) : ℂ) * u) =
            (((l : ℝ) / S_REAL - b base : ℝ) : ℂ) +
            (toC (fpMulLo r px, fpMulLo r py) - (((r : ℝ) / S_REAL : ℝ) : ℂ) * toC (px, py)) +
            (((r : ℝ) / S_REAL - b (base + 1) : ℝ) : ℂ) * toC (px, py) +
            (b (base + 1) : ℂ) * (toC (px, py) - u) := by
          apply Complex.ext <;> simp [toC, Int.cast_add, add_div] <;> ring
        rw [hsplit]
        have h1 : ‖(((l : ℝ) / S_REAL - b base : ℝ) : ℂ)‖ ≤ 1 / S_REAL := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hc0
        have h3 : ‖(((r : ℝ) / S_REAL - b (base + 1) : ℝ) : ℂ) * toC (px, py)‖ ≤ (1 / S_REAL) * (1 + sqErr e0 0) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul hc1 hp_norm (norm_nonneg _) (by positivity)
        have h4 : ‖(b (base + 1) : ℂ) * (toC (px, py) - u)‖ ≤ |b (base + 1)| * sqErr e0 0 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (by simpa using hp_err) (abs_nonneg _)
        have htri := norm_add_le
          ((((l : ℝ) / S_REAL - b base : ℝ) : ℂ) +
            (toC (fpMulLo r px, fpMulLo r py) - (((r : ℝ) / S_REAL : ℝ) : ℂ) * toC (px, py)) +
            (((r : ℝ) / S_REAL - b (base + 1) : ℝ) : ℂ) * toC (px, py))
          ((b (base + 1) : ℂ) * (toC (px, py) - u))
        have htri2 := norm_add_le
          ((((l : ℝ) / S_REAL - b base : ℝ) : ℂ) +
            (toC (fpMulLo r px, fpMulLo r py) - (((r : ℝ) / S_REAL : ℝ) : ℂ) * toC (px, py)))
          ((((r : ℝ) / S_REAL - b (base + 1) : ℝ) : ℂ) * toC (px, py))
        have htri3 := norm_add_le
          (((l : ℝ) / S_REAL - b base : ℝ) : ℂ)
          (toC (fpMulLo r px, fpMulLo r py) - (((r : ℝ) / S_REAL : ℝ) : ℂ) * toC (px, py))
        have he0nn := sqErr_nonneg he0 0
        have hb0nn : 0 ≤ |b base| := abs_nonneg _
        have hb1nn : 0 ≤ |b (base + 1)| := abs_nonneg _
        have hSpos : 0 < 1 / S_REAL := by positivity
        have h2eq : (3 * (2 : ℝ) - 2) / S_REAL = 4 / S_REAL := by norm_num
        rw [h2eq]
        have hcub : 0 ≤ (|b base| + |b (base + 1)|) * (sqErr e0 0 * sqErr e0 0) :=
          mul_nonneg (add_nonneg hb0nn hb1nn) (mul_nonneg he0nn he0nn)
        have hlin : 0 ≤ sqErr e0 0 * (1 / S_REAL) := mul_nonneg he0nn hSpos.le
        have hb0e : 0 ≤ |b base| * sqErr e0 0 := mul_nonneg hb0nn he0nn
        have hdiff : (1 + sqErr e0 0) * (4 / S_REAL + (|b base| + |b (base + 1)|) * sqErr e0 0) -
            (1 / S_REAL + 2 / S_REAL + (1 / S_REAL) * (1 + sqErr e0 0) + |b (base + 1)| * sqErr e0 0) =
            3 * (sqErr e0 0 * (1 / S_REAL)) + |b base| * sqErr e0 0 +
            (|b base| + |b (base + 1)|) * (sqErr e0 0 * sqErr e0 0) := by ring
        linarith
      | cons p2 rest2 =>
        cases d with
        | zero => simp at hlen_rest
        | succ d' =>
          have heval : estrinEval (d' + 2) ((px, py) :: p2 :: rest2) (l, r) =
              let L := estrinEval (d' + 1) (p2 :: rest2) l
              let R := estrinEval (d' + 1) (p2 :: rest2) r
              let M := fpComplexMul R.1 R.2 px py
              (L.1 + M.1, L.2 + M.2) := by
            simp [estrinEval, evalStrictPair_eq, evalStrictInt_eq]
          rw [heval, hsum_split]
          dsimp only
          set L := estrinEval (d' + 1) (p2 :: rest2) l
          set R := estrinEval (d' + 1) (p2 :: rest2) r
          set Lt := ∑ m ∈ Finset.range (2 ^ (d' + 1)), (b (base + m) : ℂ) * u ^ m
          set Rt := ∑ m ∈ Finset.range (2 ^ (d' + 1)), (b (base + 2 ^ (d' + 1) + m) : ℂ) * u ^ m
          have hL_err := ih (p2 :: rest2) l base hlen_rest hrest_err (fun m hm => by
            have := hcoef m (by
              have : 2 ^ (d' + 2) = 2 ^ (d' + 1) + 2 ^ (d' + 1) := by ring
              omega)
            rwa [DyadicVec.get_pair_left (d' + 1) l r hm] at this)
          have hR_err := ih (p2 :: rest2) r (base + 2 ^ (d' + 1)) hlen_rest hrest_err (fun m hm => by
            have := hcoef (m + 2 ^ (d' + 1)) (by
              have : 2 ^ (d' + 2) = 2 ^ (d' + 1) + 2 ^ (d' + 1) := by ring
              omega)
            rw [DyadicVec.get_pair_right (d' + 1) l r hm] at this
            rwa [show base + (m + 2 ^ (d' + 1)) = base + 2 ^ (d' + 1) + m by omega] at this)
          have hRt_norm : ‖Rt‖ ≤ ∑ m ∈ Finset.range (2 ^ (d' + 1)), |b (base + 2 ^ (d' + 1) + m)| := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg u) hu)
          have hp_norm : ‖toC (px, py)‖ ≤ 1 + sqErr e0 (d' + 1) := by
            have := norm_add_le (toC (px, py) - u ^ (2 ^ (d' + 1))) (u ^ (2 ^ (d' + 1)))
            rw [sub_add_cancel, norm_pow] at this
            linarith [hp_err, pow_le_one₀ (norm_nonneg u) hu (n := 2 ^ (d' + 1))]
          have hcmul := norm_toC_fpComplexMul_sub R.1 R.2 px py
          have htri_eq : toC (L.1 + (fpComplexMul R.1 R.2 px py).1, L.2 + (fpComplexMul R.1 R.2 px py).2) - (Lt + Rt * u ^ (2 ^ (d' + 1))) =
              (toC L - Lt) + (toC (fpComplexMul R.1 R.2 px py) - toC R * toC (px, py)) +
              (toC R - Rt) * toC (px, py) + Rt * (toC (px, py) - u ^ (2 ^ (d' + 1))) := by
            rw [toC_add L (fpComplexMul R.1 R.2 px py)]; ring
          rw [htri_eq]
          have h3 : ‖(toC R - Rt) * toC (px, py)‖ ≤ (1 + sqErr e0 (d' + 1)) * ‖toC R - Rt‖ := by
            rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _)
          have h4 : ‖Rt * (toC (px, py) - u ^ (2 ^ (d' + 1)))‖ ≤ (∑ m ∈ Finset.range (2 ^ (d' + 1)), |b (base + 2 ^ (d' + 1) + m)|) * sqErr e0 (d' + 1) := by
            rw [norm_mul]; exact mul_le_mul hRt_norm hp_err (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          have ha := norm_add_le
            ((toC L - Lt) + (toC (fpComplexMul R.1 R.2 px py) - toC R * toC (px, py)) + (toC R - Rt) * toC (px, py))
            (Rt * (toC (px, py) - u ^ (2 ^ (d' + 1))))
          have hb := norm_add_le
            ((toC L - Lt) + (toC (fpComplexMul R.1 R.2 px py) - toC R * toC (px, py)))
            ((toC R - Rt) * toC (px, py))
          have hc := norm_add_le (toC L - Lt) (toC (fpComplexMul R.1 R.2 px py) - toC R * toC (px, py))
          set Pd := ∏ j ∈ Finset.range (d' + 1), (1 + sqErr e0 j)
          set Sd := ∑ j ∈ Finset.range (d' + 1), sqErr e0 j
          set L1L := ∑ m ∈ Finset.range (2 ^ (d' + 1)), |b (base + m)|
          set L1R := ∑ m ∈ Finset.range (2 ^ (d' + 1)), |b (base + 2 ^ (d' + 1) + m)|
          have hPd_ge1 : 1 ≤ Pd := h_prod_ge1
          have hSd_nn : 0 ≤ Sd := Finset.sum_nonneg fun j _ => sqErr_nonneg he0 j
          have hL1L_nn : 0 ≤ L1L := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hL1R_nn : 0 ≤ L1R := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d' + 1) := one_le_pow₀ (by norm_num)
          have htermL : Pd * ((3 * (2 : ℝ) ^ (d' + 1) - 2) / S_REAL + L1L * Sd) ≤
              (1 + sqErr e0 (d' + 1)) * Pd * ((3 * (2 : ℝ) ^ (d' + 1) - 2) / S_REAL + L1L * Sd) := by
            have hnn : 0 ≤ Pd * ((3 * (2 : ℝ) ^ (d' + 1) - 2) / S_REAL + L1L * Sd) :=
              mul_nonneg (by linarith) (add_nonneg (div_nonneg (by linarith) hS.le) (mul_nonneg hL1L_nn hSd_nn))
            nlinarith
          have h2S : 2 / S_REAL ≤ (1 + sqErr e0 (d' + 1)) * Pd * (2 / S_REAL) := by
            have h1 : 1 ≤ (1 + sqErr e0 (d' + 1)) * Pd := by nlinarith
            have hpos : 0 ≤ 2 / S_REAL := by positivity
            nlinarith
          have hR_ed : L1R * sqErr e0 (d' + 1) ≤ (1 + sqErr e0 (d' + 1)) * Pd * (L1R * sqErr e0 (d' + 1)) := by
            have h1 : 1 ≤ (1 + sqErr e0 (d' + 1)) * Pd := by nlinarith
            have hnn : 0 ≤ L1R * sqErr e0 (d' + 1) := mul_nonneg hL1R_nn hed_nn
            nlinarith
          have hprod_succ : ∏ j ∈ Finset.range (d' + 2), (1 + sqErr e0 j) = (1 + sqErr e0 (d' + 1)) * Pd := by
            rw [Finset.prod_range_succ, mul_comm]
          have hsum_succ : ∑ j ∈ Finset.range (d' + 2), sqErr e0 j = Sd + sqErr e0 (d' + 1) :=
            Finset.sum_range_succ _ (d' + 1)
          rw [hprod_succ, hsum_succ, hL1_split]
          have h2succ : (3 * (2 : ℝ) ^ (d' + 2) - 2) / S_REAL =
              (3 * (2 : ℝ) ^ (d' + 1) - 2) / S_REAL + (3 * (2 : ℝ) ^ (d' + 1) - 2) / S_REAL + 2 / S_REAL := by
            rw [pow_succ]; ring
          rw [h2succ]
          have hL_ed_nn : 0 ≤ (1 + sqErr e0 (d' + 1)) * Pd * (L1L * sqErr e0 (d' + 1)) := by positivity
          have hR_mul : (1 + sqErr e0 (d' + 1)) * ‖toC R - Rt‖ ≤
              (1 + sqErr e0 (d' + 1)) * Pd * ((3 * (2 : ℝ) ^ (d' + 1) - 2) / S_REAL + L1R * Sd) := by
            have := mul_le_mul_of_nonneg_left hR_err (show 0 ≤ 1 + sqErr e0 (d' + 1) by linarith)
            linarith
          nlinarith


private theorem powHi52Aux_sound :
    ∀ (fuel n b acc : Nat) (r a : ℝ),
      n < 2 ^ fuel → 0 ≤ r → r ≤ (b : ℝ) / S_REAL → 0 ≤ a → a ≤ (acc : ℝ) / S_REAL →
      a * r ^ n ≤ (powHi52Aux fuel n b acc : ℝ) / S_REAL
  | 0, n, _, _, _, a, hn, _, _, _, ha => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simpa [powHi52Aux] using ha
  | fuel + 1, n, b, acc, r, a, hn, hr0, hrb, ha0, ha => by
    have hS := S_REAL_pos
    simp only [powHi52Aux]
    by_cases hn0 : n = 0
    · subst hn0; simpa using ha
    · have hnf : (n == 0) = false := beq_false_of_ne hn0
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      have hhalf : n >>> 1 = n / 2 := by simp [Nat.shiftRight_eq_div_pow]
      have hn_lt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      have hb2_le : r * r ≤ (((b * b) / SCALE_NAT + 1 : Nat) : ℝ) / S_REAL := by
        have h1 : r * r ≤ ((b : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) := mul_le_mul hrb hrb hr0 (by positivity)
        have hdiv : (b * b : ℝ) < (((b * b) / SCALE_NAT + 1 : Nat) : ℝ) * S_REAL := by
          have hnat : b * b < ((b * b) / SCALE_NAT + 1) * SCALE_NAT := by
            have := Nat.div_add_mod (b * b) SCALE_NAT
            have := Nat.mod_lt (b * b) (show 0 < SCALE_NAT by unfold SCALE_NAT; positivity)
            nlinarith
          have hR : ((b * b : Nat) : ℝ) < ((((b * b) / SCALE_NAT + 1) * SCALE_NAT : Nat) : ℝ) := by exact_mod_cast hnat
          simpa [S_REAL] using hR
        have h2 : ((b : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) ≤ (((b * b) / SCALE_NAT + 1 : Nat) : ℝ) / S_REAL := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]; nlinarith
        exact le_trans h1 h2
      rw [hhalf]
      by_cases hodd : (n &&& 1 == 1) = true
      · simp only [hodd, ↓reduceIte]
        have hmod : n % 2 = 1 := by simp only [beq_iff_eq, Nat.and_one_is_mod] at hodd; exact hodd
        have hne : n = 2 * (n / 2) + 1 := by omega
        have hacc' : a * r ≤ (((acc * b) / SCALE_NAT + 1 : Nat) : ℝ) / S_REAL := by
          have h1 : a * r ≤ ((acc : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) := mul_le_mul ha hrb hr0 (by positivity)
          have hdiv : (acc : ℝ) * (b : ℝ) < (((acc * b) / SCALE_NAT + 1 : Nat) : ℝ) * S_REAL := by
            have hnat : acc * b < ((acc * b) / SCALE_NAT + 1) * SCALE_NAT := by
              have := Nat.div_add_mod (acc * b) SCALE_NAT
              have := Nat.mod_lt (acc * b) (show 0 < SCALE_NAT by unfold SCALE_NAT; positivity)
              nlinarith
            have hR : ((acc * b : Nat) : ℝ) < ((((acc * b) / SCALE_NAT + 1) * SCALE_NAT : Nat) : ℝ) := by exact_mod_cast hnat
            simpa [S_REAL] using hR
          have h2 : ((acc : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) ≤ (((acc * b) / SCALE_NAT + 1 : Nat) : ℝ) / S_REAL := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]; nlinarith
          exact le_trans h1 h2
        have ih := powHi52Aux_sound fuel (n / 2) ((b * b) / SCALE_NAT + 1) ((acc * b) / SCALE_NAT + 1) (r * r) (a * r)
          hn_lt (mul_nonneg hr0 hr0) hb2_le (mul_nonneg ha0 hr0) hacc'
        have hpow : a * r ^ n = (a * r) * (r * r) ^ (n / 2) := by
          conv_lhs => rw [hne]
          rw [pow_succ, pow_mul, sq]; ring
        rwa [hpow]
      · have hof : (n &&& 1 == 1) = false := Bool.eq_false_iff.mpr hodd
        simp only [hof, Bool.false_eq_true, ↓reduceIte]
        have hmod : n % 2 = 0 := by
          simp only [beq_eq_false_iff_ne, ne_eq, Nat.and_one_is_mod] at hof; omega
        have hne : n = 2 * (n / 2) := by omega
        have ih := powHi52Aux_sound fuel (n / 2) ((b * b) / SCALE_NAT + 1) acc (r * r) a
          hn_lt (mul_nonneg hr0 hr0) hb2_le ha0 ha
        have hpow : a * r ^ n = a * (r * r) ^ (n / 2) := by
          conv_lhs => rw [hne]
          rw [pow_mul, sq]
        rwa [hpow]

theorem powHi52_sound {base n : Nat} {r : ℝ} (hn : n < 2 ^ 16) (hr0 : 0 ≤ r) (hr : r ≤ (base : ℝ) / S_REAL) :
    r ^ n ≤ (powHi52 base n : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have h := powHi52Aux_sound 16 n base SCALE_NAT r 1 hn hr0 hr zero_le_one (by
    have h1 : (SCALE_NAT : ℝ) = S_REAL := rfl
    rw [h1, div_self hS.ne'])
  simpa [powHi52] using h

end ZhangZagierC82a
