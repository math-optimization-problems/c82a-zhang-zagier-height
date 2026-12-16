module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import ZhangZagierLB.DyadicVec
public import ZhangZagierLB.FixedPointSound
import ZhangZagierLB.ResultantBounds


@[expose] public section

namespace ZhangZagierC82a

open Real Complex

noncomputable def exactDFT (d : Nat) (ζ : ℂ) (v : DyadicVec (Int × Int) d) (m : Nat) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ d), toC (DyadicVec.get d v k) * ζ ^ (k * m)

def TwiddleTowerApprox : (d : Nat) → ℂ → DyadicTower (Int × Int) d → ℝ → Prop
  | 0, _, (), _ => True
  | d + 1, ζ, (tw, rest), ε_tw =>
      (∀ k < 2 ^ d, ‖toC (DyadicVec.get d tw k) - ζ ^ k‖ ≤ ε_tw) ∧
      TwiddleTowerApprox d (ζ ^ 2) rest ε_tw

theorem DyadicVec.get_pair_left {α : Type} (d : Nat) (l r : DyadicVec α d) {k : Nat} (hk : k < 2 ^ d) :
    DyadicVec.get (d + 1) (l, r) k = DyadicVec.get d l k := by
  simp only [DyadicVec.get]
  have hbit : (k >>> d) &&& 1 = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hk]; rfl
  simp [hbit]

theorem DyadicVec.get_mod {α : Type} : ∀ (d : Nat) (v : DyadicVec α d) (idx : Nat),
    DyadicVec.get d v (idx % 2 ^ d) = DyadicVec.get d v idx
  | 0, _, _ => rfl
  | d + 1, (l, r), idx => by
    simp only [DyadicVec.get]
    have hbit : ((idx % 2 ^ (d + 1)) >>> d) &&& 1 = (idx >>> d) &&& 1 := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, show 2 ^ (d + 1) = 2 ^ d * 2 by ring,
        Nat.mod_mul_right_div_self]
      omega
    have hmod : (idx % 2 ^ (d + 1)) % 2 ^ d = idx % 2 ^ d := by
      rw [show 2 ^ (d + 1) = 2 ^ d * 2 by ring]; exact Nat.mod_mul_right_mod idx (2 ^ d) 2
    rw [hbit]
    split_ifs
    · rw [← DyadicVec.get_mod d l (idx % 2 ^ (d + 1)), hmod, DyadicVec.get_mod d l idx]
    · rw [← DyadicVec.get_mod d r (idx % 2 ^ (d + 1)), hmod, DyadicVec.get_mod d r idx]

theorem DyadicVec.get_pair_right {α : Type} (d : Nat) (l r : DyadicVec α d) {k : Nat} (hk : k < 2 ^ d) :
    DyadicVec.get (d + 1) (l, r) (k + 2 ^ d) = DyadicVec.get d r k := by
  simp only [DyadicVec.get]
  have hbit : ((k + 2 ^ d) >>> d) &&& 1 = 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hk, zero_add]; rfl
  have hbf : (((k + 2 ^ d) >>> d) &&& 1 == 0) = false := by rw [hbit]; rfl
  simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  rw [← DyadicVec.get_mod d r (k + 2 ^ d), Nat.add_mod_right, Nat.mod_eq_of_lt hk]

theorem radix2Butterfly_spec : ∀ (d : Nat) (l r tw : DyadicVec (Int × Int) d) (k : Nat), k < 2 ^ d →
    DyadicVec.get d (radix2Butterfly d l r tw).1 k =
      ((DyadicVec.get d l k).1 + (DyadicVec.get d r k).1,
       (DyadicVec.get d l k).2 + (DyadicVec.get d r k).2) ∧
    DyadicVec.get d (radix2Butterfly d l r tw).2 k =
      fpComplexMul ((DyadicVec.get d l k).1 - (DyadicVec.get d r k).1)
                   ((DyadicVec.get d l k).2 - (DyadicVec.get d r k).2)
                   (DyadicVec.get d tw k).1 (DyadicVec.get d tw k).2
  | 0, (ax, ay), (bx, by_), (wx, wy), _, _ => by
    simp [radix2Butterfly, evalStrictInt_eq, evalStrictPair_eq, DyadicVec.get]
  | d + 1, (l1, r1), (l2, r2), (lw, rw_), k, hk => by
    simp only [radix2Butterfly]
    by_cases hk1 : k < 2 ^ d
    · simp only [DyadicVec.get_pair_left d _ _ hk1]
      exact radix2Butterfly_spec d l1 l2 lw k hk1
    · have hk2 : k - 2 ^ d < 2 ^ d := by omega
      have hkeq : k = (k - 2 ^ d) + 2 ^ d := by omega
      rw [hkeq]
      simp only [DyadicVec.get_pair_right d _ _ hk2]
      exact radix2Butterfly_spec d r1 r2 rw_ (k - 2 ^ d) hk2

theorem radix2FftDIF_sound :
    ∀ (d : Nat) (ζ : ℂ) (tws : DyadicTower (Int × Int) d) (v : DyadicVec (Int × Int) d) (ε_tw : ℝ),
      0 ≤ ε_tw → ‖ζ‖ = 1 → (d = 0 ∨ ζ ^ (2 ^ (d - 1)) = -1) →
      TwiddleTowerApprox d ζ tws ε_tw →
      ∀ m : Nat,
        ‖toC (DyadicVec.getRev d (radix2FftDIF d tws v) m) - exactDFT d ζ v m‖ ≤
          (1 + ε_tw) ^ d * (d : ℝ) *
            (2 ^ d * (2 / S_REAL) + ε_tw * ∑ k ∈ Finset.range (2 ^ d), ‖toC (DyadicVec.get d v k)‖)
  | 0, _, (), _, _, _, _, _, _, _ => by
    simp [radix2FftDIF, DyadicVec.getRev, exactDFT, DyadicVec.get]
  | d + 1, ζ, (tw, rest), (l, r), ε_tw, hε, hζNorm, hζPrim, ⟨htw0, htwRest⟩, m => by
    have hζHalf : ζ ^ (2 ^ d) = -1 := by
      rcases hζPrim with h0 | h1
      · omega
      · simpa using h1
    have hζ2Norm : ‖ζ ^ 2‖ = 1 := by rw [norm_pow, hζNorm, one_pow]
    have hζ2Prim : d = 0 ∨ (ζ ^ 2) ^ (2 ^ (d - 1)) = -1 := by
      cases d with
      | zero => exact Or.inl rfl
      | succ d' =>
        right
        rw [← pow_mul, show 2 * 2 ^ (d' + 1 - 1) = 2 ^ (d' + 1) by simp [pow_succ']]
        exact hζHalf
    let ev := (radix2Butterfly d l r tw).1
    let od := (radix2Butterfly d l r tw).2
    have hBsplit : ∑ k ∈ Finset.range (2 ^ (d + 1)), ‖toC (DyadicVec.get (d + 1) (l, r) k)‖ =
        (∑ k ∈ Finset.range (2 ^ d), ‖toC (DyadicVec.get d l k)‖) +
        (∑ k ∈ Finset.range (2 ^ d), ‖toC (DyadicVec.get d r k)‖) := by
      rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add]
      congr 1
      · exact Finset.sum_congr rfl fun k hk => by rw [DyadicVec.get_pair_left d l r (Finset.mem_range.mp hk)]
      · exact Finset.sum_congr rfl fun k hk => by
          rw [add_comm (2 ^ d) k, DyadicVec.get_pair_right d l r (Finset.mem_range.mp hk)]
    let Bin : ℝ := ∑ k ∈ Finset.range (2 ^ (d + 1)), ‖toC (DyadicVec.get (d + 1) (l, r) k)‖
    have hBinNn : 0 ≤ Bin := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hdftSplit : exactDFT (d + 1) ζ (l, r) m =
        ∑ k ∈ Finset.range (2 ^ d),
          (toC (DyadicVec.get d l k) + (-1 : ℂ) ^ m * toC (DyadicVec.get d r k)) * ζ ^ (k * m) := by
      unfold exactDFT
      rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      rw [DyadicVec.get_pair_left d l r hk', add_comm (2 ^ d) k, DyadicVec.get_pair_right d l r hk',
        add_mul, pow_add, pow_mul ζ (2 ^ d) m, hζHalf]; ring
    have hS := S_REAL_pos
    have h1pe : 1 ≤ 1 + ε_tw := by linarith
    have hshift : m >>> 1 = m / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    simp only [radix2FftDIF, DyadicVec.getRev]
    by_cases hmEv : (m &&& 1 == 0) = true
    · simp only [hmEv, ↓reduceIte, hshift]
      have hmEq : m = 2 * (m / 2) := by
        simp only [beq_iff_eq, Nat.and_one_is_mod] at hmEv; omega
      have hdftEv : exactDFT (d + 1) ζ (l, r) m = exactDFT d (ζ ^ 2) ev (m / 2) := by
        rw [hdftSplit, show (-1 : ℂ) ^ m = 1 by rw [hmEq, pow_mul]; norm_num]
        unfold exactDFT
        refine Finset.sum_congr rfl fun k hk => ?_
        have hexp : k * m = 2 * (k * (m / 2)) := by
          conv_lhs => rw [hmEq]
          ring
        rw [(radix2Butterfly_spec d l r tw k (Finset.mem_range.mp hk)).1, toC_add, one_mul,
          ← pow_mul, hexp]
      rw [hdftEv]
      have hrec := radix2FftDIF_sound d (ζ ^ 2) rest ev ε_tw hε hζ2Norm hζ2Prim htwRest (m / 2)
      have hBev : ∑ k ∈ Finset.range (2 ^ d), ‖toC (DyadicVec.get d ev k)‖ ≤ Bin := by
        dsimp only [Bin]; rw [hBsplit, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [(radix2Butterfly_spec d l r tw k (Finset.mem_range.mp hk)).1, toC_add]
        exact norm_add_le _ _
      have hA : (1 + ε_tw) ^ d ≤ (1 + ε_tw) ^ (d + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (show 0 ≤ 1 + ε_tw by linarith) d]
      have hB : (d : ℝ) ≤ ((d + 1 : Nat) : ℝ) := by push_cast; linarith
      have hC : 2 ^ d * (2 / S_REAL) + ε_tw * ∑ k ∈ Finset.range (2 ^ d), ‖toC (DyadicVec.get d ev k)‖ ≤
          2 ^ (d + 1) * (2 / S_REAL) + ε_tw * Bin := by
        have h2p : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (d + 1) := by rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
        nlinarith [mul_le_mul_of_nonneg_left hBev hε,
                   mul_le_mul_of_nonneg_right h2p (show (0 : ℝ) ≤ 2 / S_REAL by positivity)]
      exact le_trans hrec (mul_le_mul (mul_le_mul hA hB (Nat.cast_nonneg d) (by positivity)) hC
        (add_nonneg (by positivity) (mul_nonneg hε (Finset.sum_nonneg fun _ _ => norm_nonneg _))) (by positivity))
    · have hmF : (m &&& 1 == 0) = false := Bool.eq_false_iff.mpr hmEv
      simp only [hmF, Bool.false_eq_true, ↓reduceIte, hshift]
      have hmEq : m = 2 * (m / 2) + 1 := by
        simp only [beq_eq_false_iff_ne, ne_eq, Nat.and_one_is_mod] at hmF; omega
      have hneg1 : (-1 : ℂ) ^ m = -1 := by rw [hmEq, pow_succ, pow_mul]; norm_num
      have hrec := radix2FftDIF_sound d (ζ ^ 2) rest od ε_tw hε hζ2Norm hζ2Prim htwRest (m / 2)
      have hodErr : ∀ k < 2 ^ d,
          ‖toC (DyadicVec.get d od k) - (toC (DyadicVec.get d l k) - toC (DyadicVec.get d r k)) * ζ ^ k‖ ≤
            2 / S_REAL + ε_tw * (‖toC (DyadicVec.get d l k)‖ + ‖toC (DyadicVec.get d r k)‖) := fun k hk => by
        rw [(radix2Butterfly_spec d l r tw k hk).2]
        let diffC := toC ((DyadicVec.get d l k).1 - (DyadicVec.get d r k).1,
                          (DyadicVec.get d l k).2 - (DyadicVec.get d r k).2)
        have hdeq : diffC = toC (DyadicVec.get d l k) - toC (DyadicVec.get d r k) := toC_sub _ _
        have h1 := norm_toC_fpComplexMul_sub ((DyadicVec.get d l k).1 - (DyadicVec.get d r k).1)
          ((DyadicVec.get d l k).2 - (DyadicVec.get d r k).2)
          (DyadicVec.get d tw k).1 (DyadicVec.get d tw k).2
        have h2 : ‖diffC * (toC (DyadicVec.get d tw k) - ζ ^ k)‖ ≤
            ε_tw * (‖toC (DyadicVec.get d l k)‖ + ‖toC (DyadicVec.get d r k)‖) := by
          rw [norm_mul, hdeq, mul_comm]
          exact mul_le_mul (htw0 k hk) (norm_sub_le _ _) (norm_nonneg _) hε
        have hsplit : toC (fpComplexMul ((DyadicVec.get d l k).1 - (DyadicVec.get d r k).1)
              ((DyadicVec.get d l k).2 - (DyadicVec.get d r k).2)
              (DyadicVec.get d tw k).1 (DyadicVec.get d tw k).2) -
            (toC (DyadicVec.get d l k) - toC (DyadicVec.get d r k)) * ζ ^ k =
          (toC (fpComplexMul ((DyadicVec.get d l k).1 - (DyadicVec.get d r k).1)
              ((DyadicVec.get d l k).2 - (DyadicVec.get d r k).2)
              (DyadicVec.get d tw k).1 (DyadicVec.get d tw k).2) - diffC * toC (DyadicVec.get d tw k)) +
          diffC * (toC (DyadicVec.get d tw k) - ζ ^ k) := by rw [hdeq]; ring
        rw [hsplit]
        exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
      have hstage : ‖exactDFT d (ζ ^ 2) od (m / 2) - exactDFT (d + 1) ζ (l, r) m‖ ≤
          2 ^ d * (2 / S_REAL) + ε_tw * Bin := by
        rw [hdftSplit, hneg1]; unfold exactDFT; rw [← Finset.sum_sub_distrib]
        calc ‖∑ k ∈ Finset.range (2 ^ d),
                (toC (DyadicVec.get d od k) * (ζ ^ 2) ^ (k * (m / 2)) -
                  (toC (DyadicVec.get d l k) + (-1 : ℂ) * toC (DyadicVec.get d r k)) * ζ ^ (k * m))‖
            ≤ ∑ k ∈ Finset.range (2 ^ d),
                ‖toC (DyadicVec.get d od k) * (ζ ^ 2) ^ (k * (m / 2)) -
                  (toC (DyadicVec.get d l k) + (-1 : ℂ) * toC (DyadicVec.get d r k)) * ζ ^ (k * m)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range (2 ^ d),
                (2 / S_REAL + ε_tw * (‖toC (DyadicVec.get d l k)‖ + ‖toC (DyadicVec.get d r k)‖)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hpow : ζ ^ (k * m) = ζ ^ k * (ζ ^ 2) ^ (k * (m / 2)) := by
                have hexp : k * m = k + 2 * (k * (m / 2)) := by
                  conv_lhs => rw [hmEq]
                  ring
                rw [← pow_mul, ← pow_add, hexp]
              rw [hpow, show toC (DyadicVec.get d od k) * (ζ ^ 2) ^ (k * (m / 2)) -
                  (toC (DyadicVec.get d l k) + (-1 : ℂ) * toC (DyadicVec.get d r k)) *
                    (ζ ^ k * (ζ ^ 2) ^ (k * (m / 2))) =
                  (toC (DyadicVec.get d od k) - (toC (DyadicVec.get d l k) - toC (DyadicVec.get d r k)) * ζ ^ k) *
                    (ζ ^ 2) ^ (k * (m / 2)) by ring,
                norm_mul, norm_pow, hζ2Norm, one_pow, mul_one]
              exact hodErr k (Finset.mem_range.mp hk)
          _ = 2 ^ d * (2 / S_REAL) + ε_tw * Bin := by
              dsimp only [Bin]
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← Finset.mul_sum, Finset.sum_add_distrib, ← hBsplit]; push_cast; ring
      have hBod : ∑ k ∈ Finset.range (2 ^ d), ‖toC (DyadicVec.get d od k)‖ ≤
          (1 + ε_tw) * Bin + 2 ^ d * (2 / S_REAL) := by
        calc ∑ k ∈ Finset.range (2 ^ d), ‖toC (DyadicVec.get d od k)‖
            ≤ ∑ k ∈ Finset.range (2 ^ d),
                ((1 + ε_tw) * (‖toC (DyadicVec.get d l k)‖ + ‖toC (DyadicVec.get d r k)‖) + 2 / S_REAL) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have h1 := hodErr k (Finset.mem_range.mp hk)
              have h2 : ‖(toC (DyadicVec.get d l k) - toC (DyadicVec.get d r k)) * ζ ^ k‖ ≤
                  ‖toC (DyadicVec.get d l k)‖ + ‖toC (DyadicVec.get d r k)‖ := by
                rw [norm_mul, norm_pow, hζNorm, one_pow, mul_one]; exact norm_sub_le _ _
              have htri := norm_add_le
                (toC (DyadicVec.get d od k) - (toC (DyadicVec.get d l k) - toC (DyadicVec.get d r k)) * ζ ^ k)
                ((toC (DyadicVec.get d l k) - toC (DyadicVec.get d r k)) * ζ ^ k)
              rw [sub_add_cancel] at htri; linarith
          _ = (1 + ε_tw) * Bin + 2 ^ d * (2 / S_REAL) := by
              dsimp only [Bin]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← hBsplit,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      have htriTot : ‖toC (DyadicVec.getRev d (radix2FftDIF d rest od) (m / 2)) - exactDFT (d + 1) ζ (l, r) m‖ ≤
          ‖toC (DyadicVec.getRev d (radix2FftDIF d rest od) (m / 2)) - exactDFT d (ζ ^ 2) od (m / 2)‖ +
          ‖exactDFT d (ζ ^ 2) od (m / 2) - exactDFT (d + 1) ζ (l, r) m‖ := by
        have h := norm_add_le
          (toC (DyadicVec.getRev d (radix2FftDIF d rest od) (m / 2)) - exactDFT d (ζ ^ 2) od (m / 2))
          (exactDFT d (ζ ^ 2) od (m / 2) - exactDFT (d + 1) ζ (l, r) m)
        rwa [sub_add_sub_cancel] at h
      have hinner : 2 ^ d * (2 / S_REAL) + ε_tw * ∑ k ∈ Finset.range (2 ^ d), ‖toC (DyadicVec.get d od k)‖ ≤
          (1 + ε_tw) * (2 ^ d * (2 / S_REAL) + ε_tw * Bin) := by
        linarith [mul_le_mul_of_nonneg_left hBod hε]
      have h2d : (2 : ℝ) ^ d * (2 / S_REAL) ≤ (2 : ℝ) ^ (d + 1) * (2 / S_REAL) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d, show (0 : ℝ) ≤ 2 / S_REAL by positivity]
      have hrecLe : (1 + ε_tw) ^ d * (d : ℝ) *
            (2 ^ d * (2 / S_REAL) + ε_tw * ∑ k ∈ Finset.range (2 ^ d), ‖toC (DyadicVec.get d od k)‖) ≤
          (1 + ε_tw) ^ (d + 1) * (d : ℝ) * (2 ^ (d + 1) * (2 / S_REAL) + ε_tw * Bin) := by
        have h1 := mul_le_mul_of_nonneg_left hinner (show (0 : ℝ) ≤ (1 + ε_tw) ^ d * (d : ℝ) by positivity)
        rw [show (1 + ε_tw) ^ d * (d : ℝ) * ((1 + ε_tw) * (2 ^ d * (2 / S_REAL) + ε_tw * Bin)) =
            (1 + ε_tw) ^ (d + 1) * (d : ℝ) * (2 ^ d * (2 / S_REAL) + ε_tw * Bin) by rw [pow_succ]; ring] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hstLe : 2 ^ d * (2 / S_REAL) + ε_tw * Bin ≤
          (1 + ε_tw) ^ (d + 1) * 1 * (2 ^ (d + 1) * (2 / S_REAL) + ε_tw * Bin) := by
        have hpow1 : (1 : ℝ) ≤ (1 + ε_tw) ^ (d + 1) := one_le_pow₀ h1pe
        nlinarith [show 0 ≤ 2 ^ d * (2 / S_REAL) + ε_tw * Bin by positivity]
      have hcomb : (1 + ε_tw) ^ (d + 1) * (d : ℝ) * (2 ^ (d + 1) * (2 / S_REAL) + ε_tw * Bin) +
          (1 + ε_tw) ^ (d + 1) * 1 * (2 ^ (d + 1) * (2 / S_REAL) + ε_tw * Bin) =
          (1 + ε_tw) ^ (d + 1) * ((d + 1 : Nat) : ℝ) * (2 ^ (d + 1) * (2 / S_REAL) + ε_tw * Bin) := by
        push_cast; ring
      linarith

end ZhangZagierC82a
