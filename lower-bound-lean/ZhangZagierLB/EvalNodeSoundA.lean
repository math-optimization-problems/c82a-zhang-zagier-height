module

public import ZhangZagierLB.FftNodeSound2B
public import ZhangZagierLB.EstrinCoreSoundB

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


private theorem ceilDivNat_mul_ge' (a : Nat) {b : Nat} (hb : 0 < b) :
    a ≤ ceilDivNat a b * b := by
  unfold ceilDivNat
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hcomm : (a + b - 1) / b * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
  omega

theorem tailSums_bounds (d : Nat) (hd1 : 4 ≤ d) (hd2 : d ≤ 12) :
    (∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, |certA k / (k : ℝ)| ≤ (tailVal52 d : ℝ) / S_REAL) ∧
    (∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, |certA k| ≤ (tailDer52 d : ℝ) / S_REAL) := by
  have hS := S_REAL_pos
  have hall := List.all_eq_true.mp (of_decide_eq_true tailSums_ok)
  have hmem : d ∈ ([4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat) := by
    interval_cases d <;> simp
  have hpair := Bool.and_eq_true_iff.mp (hall d hmem)
  have hval := of_decide_eq_true hpair.1
  have hder := of_decide_eq_true hpair.2
  rw [DyadicVec.sumIdxNat_eq _ 12 0 aShiftVec] at hval hder
  simp only [zero_add] at hval hder
  have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
  rw [hsh] at hval hder
  have hdenR : (0 : ℝ) < (certDenom : ℝ) := by unfold certDenom; norm_num
  constructor
  · have hchkR : (∑ m ∈ Finset.range (2 ^ 12),
        ((if m + 1 > 2 ^ d then ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * SCALE_NAT) (certDenom * (m + 1)) else 0 : Nat) : ℝ)) ≤
        (tailVal52 d : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hval
      simpa only [Nat.cast_sum] using h
    rw [le_div_iff₀ hS, Finset.sum_mul]
    refine le_trans ?_ hchkR
    have hbij : ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, |certA k / (k : ℝ)| * S_REAL =
        ∑ m ∈ Finset.Icc (2 ^ d) 4094, |certA (m + 1) / ((m + 1 : Nat) : ℝ)| * S_REAL := by
      refine Finset.sum_bij (fun k _ => k - 1)
        (fun k hk => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k1 hk1 k2 hk2 h => by
          have h1 : 1 ≤ k1 := Nat.le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hk1).1
          have h2 : 1 ≤ k2 := Nat.le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hk2).1
          omega)
        (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega), by omega⟩)
        (fun k hk => by
          have h1 : 1 ≤ k := Nat.le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hk).1
          rw [show k - 1 + 1 = k by omega])
    rw [hbij]
    refine le_trans (Finset.sum_le_sum fun m hm => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun _ _ _ => Nat.cast_nonneg _))
    have hm' := Finset.mem_Icc.mp hm
    have hgt : m + 1 > 2 ^ d := by omega
    simp only [hgt, ↓reduceIte]
    rw [certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega]
    have hden_pos : 0 < certDenom * (m + 1) := by unfold certDenom; positivity
    have hceil := ceilDivNat_mul_ge' ((DyadicVec.get 12 aShiftVec m).natAbs * SCALE_NAT) hden_pos
    have hceilR : ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * S_REAL ≤
        ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * SCALE_NAT) (certDenom * (m + 1)) : Nat) : ℝ) *
        ((certDenom : ℝ) * ((m + 1 : Nat) : ℝ)) := by
      have h := Nat.cast_le (α := ℝ).mpr hceil
      simpa only [Nat.cast_mul, S_REAL] using h
    have habs : |((DyadicVec.get 12 aShiftVec m : Int) : ℝ) / (certDenom : ℝ) / ((m + 1 : Nat) : ℝ)| * S_REAL =
        (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * S_REAL) / ((certDenom : ℝ) * ((m + 1 : Nat) : ℝ)) := by
      rw [abs_div, abs_div, abs_of_pos hdenR,
          abs_of_pos (show (0 : ℝ) < ((m + 1 : Nat) : ℝ) by positivity), Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [habs, div_le_iff₀ (mul_pos hdenR (by positivity))]
    exact hceilR
  · have hchkR : (∑ m ∈ Finset.range (2 ^ 12),
        ((if m + 1 > 2 ^ d then ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * SCALE_NAT) certDenom else 0 : Nat) : ℝ)) ≤
        (tailDer52 d : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hder
      simpa only [Nat.cast_sum] using h
    rw [le_div_iff₀ hS, Finset.sum_mul]
    refine le_trans ?_ hchkR
    have hbij : ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, |certA k| * S_REAL =
        ∑ m ∈ Finset.Icc (2 ^ d) 4094, |certA (m + 1)| * S_REAL := by
      refine Finset.sum_bij (fun k _ => k - 1)
        (fun k hk => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k1 hk1 k2 hk2 h => by
          have h1 : 1 ≤ k1 := Nat.le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hk1).1
          have h2 : 1 ≤ k2 := Nat.le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hk2).1
          omega)
        (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega), by omega⟩)
        (fun k hk => by
          have h1 : 1 ≤ k := Nat.le_trans (Nat.le_add_left 1 _) (Finset.mem_Icc.mp hk).1
          rw [show k - 1 + 1 = k by omega])
    rw [hbij]
    refine le_trans (Finset.sum_le_sum fun m hm => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun _ _ _ => Nat.cast_nonneg _))
    have hm' := Finset.mem_Icc.mp hm
    have hgt : m + 1 > 2 ^ d := by omega
    simp only [hgt, ↓reduceIte]
    rw [certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega]
    have hden_pos : 0 < certDenom := by unfold certDenom; positivity
    have hceil := ceilDivNat_mul_ge' ((DyadicVec.get 12 aShiftVec m).natAbs * SCALE_NAT) hden_pos
    have hceilR : ((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * S_REAL ≤
        ((ceilDivNat ((DyadicVec.get 12 aShiftVec m).natAbs * SCALE_NAT) certDenom : Nat) : ℝ) * (certDenom : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hceil
      simpa only [Nat.cast_mul, S_REAL] using h
    have habs : |((DyadicVec.get 12 aShiftVec m : Int) : ℝ) / (certDenom : ℝ)| * S_REAL =
        (((DyadicVec.get 12 aShiftVec m).natAbs : ℝ) * S_REAL) / (certDenom : ℝ) := by
      rw [abs_div, abs_of_pos hdenR, Nat.cast_natAbs, Int.cast_abs]; ring
    rw [habs, div_le_iff₀ hdenR]
    exact hceilR

theorem chooseDepthAux_sound :
    ∀ (fuel d rHi : Nat) {u : ℂ},
      4 ≤ d → d ≤ 12 → ‖u‖ ≤ 1 → ‖u‖ ≤ (rHi : ℝ) / S_REAL →
      let d' := chooseDepthAux fuel d rHi
      4 ≤ d' ∧ d' ≤ 12 ∧
      (∑ k ∈ Finset.Icc (2 ^ d' + 1) 4095, |certA k / (k : ℝ)| * ‖u‖ ^ k ≤ 4000 / S_REAL) ∧
      (∑ k ∈ Finset.Icc (2 ^ d' + 1) 4095, |certA k| * ‖u‖ ^ (k - 1) ≤ 2000000 / S_REAL)
  | 0, _, _, _, _, _, _, _ => by
      have hS := S_REAL_pos
      simp only [chooseDepthAux]
      have hemp : Finset.Icc (2 ^ 12 + 1) 4095 = ∅ := by ext k; simp
      rw [hemp, Finset.sum_empty]
      exact ⟨by omega, by omega, by positivity, by positivity⟩
  | fuel + 1, d, rHi, u, hd1, hd2, hu1, hur => by
      have hS := S_REAL_pos
      simp only [chooseDepthAux]
      by_cases h12 : d ≥ 12
      · simp only [h12, ↓reduceIte]
        have hemp : Finset.Icc (2 ^ 12 + 1) 4095 = ∅ := by ext k; simp
        rw [hemp, Finset.sum_empty]
        exact ⟨by omega, by omega, by positivity, by positivity⟩
      · simp only [h12, ↓reduceIte]
        by_cases hr : rHi < SCALE_NAT - 10000
        · simp only [hr, ↓reduceIte]
          split_ifs with hok
          · have hok2 := Bool.and_eq_true_iff.mp hok
            let rp := powHi52 rHi (1 <<< d)
            let tv := (tailVal52 d * rp) / SCALE_NAT + 1
            let td := (tailDer52 d * rp) / SCALE_NAT + 1
            have htv : tv ≤ 4000 := of_decide_eq_true hok2.1
            have htd : td ≤ 2000000 := of_decide_eq_true hok2.2
            have hsh : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
            have hpow_lt : 1 <<< d < 2 ^ 16 := by rw [hsh]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
            have hrp : ‖u‖ ^ (2 ^ d) ≤ (rp : ℝ) / S_REAL := by
              have h := powHi52_sound hpow_lt (norm_nonneg u) hur
              dsimp only [rp]; rw [hsh] at h ⊢; exact h
            have htb := tailSums_bounds d hd1 hd2
            have hprod_le : ∀ (T N : Nat), (T * rp) / SCALE_NAT + 1 ≤ N →
                ((T : ℝ) / S_REAL) * ((rp : ℝ) / S_REAL) ≤ (N : ℝ) / S_REAL := fun T N hle => by
              have hnat : T * rp < ((T * rp) / SCALE_NAT + 1) * SCALE_NAT := by
                have := Nat.div_add_mod (T * rp) SCALE_NAT
                have := Nat.mod_lt (T * rp) (show 0 < SCALE_NAT by unfold SCALE_NAT; positivity)
                nlinarith
              have hR : (T : ℝ) * (rp : ℝ) ≤ (N : ℝ) * S_REAL := by
                have h1 : T * rp ≤ N * SCALE_NAT := le_trans hnat.le (Nat.mul_le_mul_right SCALE_NAT hle)
                have h2 := Nat.cast_le (α := ℝ).mpr h1
                simpa only [Nat.cast_mul, S_REAL] using h2
              rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]; nlinarith
            refine ⟨hd1, hd2, ?_, ?_⟩
            · calc
                ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, |certA k / (k : ℝ)| * ‖u‖ ^ k
                  ≤ ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, |certA k / (k : ℝ)| * ‖u‖ ^ (2 ^ d) := by
                      refine Finset.sum_le_sum fun k hk => ?_
                      have hkm := Finset.mem_Icc.mp hk
                      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg u) hu1 (by omega)) (abs_nonneg _)
                _ = (∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, |certA k / (k : ℝ)|) * ‖u‖ ^ (2 ^ d) := (Finset.sum_mul _ _ _).symm
                _ ≤ ((tailVal52 d : ℝ) / S_REAL) * ((rp : ℝ) / S_REAL) :=
                      mul_le_mul htb.1 hrp (pow_nonneg (norm_nonneg u) _) (by positivity)
                _ ≤ 4000 / S_REAL := by simpa using hprod_le (tailVal52 d) 4000 htv
            · calc
                ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, |certA k| * ‖u‖ ^ (k - 1)
                  ≤ ∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, |certA k| * ‖u‖ ^ (2 ^ d) := by
                      refine Finset.sum_le_sum fun k hk => ?_
                      have hkm := Finset.mem_Icc.mp hk
                      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg u) hu1 (by omega)) (abs_nonneg _)
                _ = (∑ k ∈ Finset.Icc (2 ^ d + 1) 4095, |certA k|) * ‖u‖ ^ (2 ^ d) := (Finset.sum_mul _ _ _).symm
                _ ≤ ((tailDer52 d : ℝ) / S_REAL) * ((rp : ℝ) / S_REAL) :=
                      mul_le_mul htb.2 hrp (pow_nonneg (norm_nonneg u) _) (by positivity)
                _ ≤ 2000000 / S_REAL := by simpa using hprod_le (tailDer52 d) 2000000 htd
          · exact chooseDepthAux_sound fuel (d + 1) rHi (by omega) (by omega) hu1 hur
        · simp only [hr, ↓reduceIte]
          have hemp : Finset.Icc (2 ^ 12 + 1) 4095 = ∅ := by ext k; simp
          rw [hemp, Finset.sum_empty]
          exact ⟨by omega, by omega, by positivity, by positivity⟩

theorem sqErr_le_pow {e0 : ℝ} (he0 : 0 ≤ e0) (he_hi : e0 ≤ 3200 / S_REAL) :
    ∀ m ≤ 12, sqErr e0 m ≤ (2 : ℝ) ^ m * (e0 + 3 / S_REAL) - 3 / S_REAL
  | 0, _ => by simp [sqErr]
  | m + 1, hm => by
      have hS := S_REAL_pos
      have ih := sqErr_le_pow he0 he_hi m (by omega)
      have hnn := sqErr_nonneg he0 m
      have h2m : (2 : ℝ) ^ m ≤ 2048 := by
        have : 2 ^ m ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hR := Nat.cast_le (α := ℝ).mpr this
        norm_num at hR; exact hR
      have hsq_le : sqErr e0 m ≤ 2048 * (3203 / S_REAL) := by
        have h1 : (2 : ℝ) ^ m * (e0 + 3 / S_REAL) ≤ 2048 * (3203 / S_REAL) := by
          have : e0 + 3 / S_REAL ≤ 3203 / S_REAL := by
            linarith [show 3200 / S_REAL + 3 / S_REAL = 3203 / S_REAL by ring]
          exact mul_le_mul h2m this (by positivity) (by norm_num)
        linarith [show (0 : ℝ) < 3 / S_REAL by positivity]
      have hsq2 : (sqErr e0 m) ^ 2 ≤ 1 / S_REAL := by
        have h1 : (sqErr e0 m) ^ 2 ≤ (2048 * (3203 / S_REAL)) ^ 2 :=
          pow_le_pow_left₀ hnn hsq_le 2
        have h2 : (2048 * (3203 / S_REAL)) ^ 2 ≤ 1 / S_REAL := by rw [S_REAL_eq]; norm_num
        exact le_trans h1 h2
      unfold sqErr
      have hpow : (2 : ℝ) ^ (m + 1) * (e0 + 3 / S_REAL) = 2 * ((2 : ℝ) ^ m * (e0 + 3 / S_REAL)) := by
        rw [pow_succ]; ring
      have h3S : 2 * (3 / S_REAL) - 2 / S_REAL - 1 / S_REAL = 3 / S_REAL := by ring
      linarith

theorem prefixFrom12_fst {α : Type} {d : Nat} (hd1 : 4 ≤ d) (hd2 : d ≤ 12) (v : DyadicVec α 12) :
    (prefixFrom12 d v).1 = d := by
  interval_cases d <;> rfl

private theorem get_fst {α : Type} (d : Nat) (p : DyadicVec α (d + 1)) {m : Nat} (hm : m < 2 ^ d) :
    DyadicVec.get (d + 1) p m = DyadicVec.get d p.1 m := by
  rcases p with ⟨l, r⟩; exact DyadicVec.get_pair_left d l r hm

theorem prefixFrom12_get {α : Type} {d : Nat} (hd1 : 4 ≤ d) (hd2 : d ≤ 12) (v : DyadicVec α 12) :
    ∀ m < 2 ^ (prefixFrom12 d v).1,
      DyadicVec.get (prefixFrom12 d v).1 (prefixFrom12 d v).2 m = DyadicVec.get 12 v m := by
  interval_cases d <;> intro m hm
  · change m < 2 ^ 4 at hm; change DyadicVec.get 4 v.1.1.1.1.1.1.1.1 m = DyadicVec.get 12 v m
    rw [get_fst 11 _ (by omega), get_fst 10 _ (by omega), get_fst 9 _ (by omega), get_fst 8 _ (by omega),
        get_fst 7 _ (by omega), get_fst 6 _ (by omega), get_fst 5 _ (by omega), get_fst 4 _ (by omega)]
  · change m < 2 ^ 5 at hm; change DyadicVec.get 5 v.1.1.1.1.1.1.1 m = DyadicVec.get 12 v m
    rw [get_fst 11 _ (by omega), get_fst 10 _ (by omega), get_fst 9 _ (by omega), get_fst 8 _ (by omega),
        get_fst 7 _ (by omega), get_fst 6 _ (by omega), get_fst 5 _ (by omega)]
  · change m < 2 ^ 6 at hm; change DyadicVec.get 6 v.1.1.1.1.1.1 m = DyadicVec.get 12 v m
    rw [get_fst 11 _ (by omega), get_fst 10 _ (by omega), get_fst 9 _ (by omega), get_fst 8 _ (by omega),
        get_fst 7 _ (by omega), get_fst 6 _ (by omega)]
  · change m < 2 ^ 7 at hm; change DyadicVec.get 7 v.1.1.1.1.1 m = DyadicVec.get 12 v m
    rw [get_fst 11 _ (by omega), get_fst 10 _ (by omega), get_fst 9 _ (by omega), get_fst 8 _ (by omega),
        get_fst 7 _ (by omega)]
  · change m < 2 ^ 8 at hm; change DyadicVec.get 8 v.1.1.1.1 m = DyadicVec.get 12 v m
    rw [get_fst 11 _ (by omega), get_fst 10 _ (by omega), get_fst 9 _ (by omega), get_fst 8 _ (by omega)]
  · change m < 2 ^ 9 at hm; change DyadicVec.get 9 v.1.1.1 m = DyadicVec.get 12 v m
    rw [get_fst 11 _ (by omega), get_fst 10 _ (by omega), get_fst 9 _ (by omega)]
  · change m < 2 ^ 10 at hm; change DyadicVec.get 10 v.1.1 m = DyadicVec.get 12 v m
    rw [get_fst 11 _ (by omega), get_fst 10 _ (by omega)]
  · change m < 2 ^ 11 at hm; change DyadicVec.get 11 v.1 m = DyadicVec.get 12 v m
    rw [get_fst 11 _ (by omega)]
  · rfl

end ZhangZagierC82a
