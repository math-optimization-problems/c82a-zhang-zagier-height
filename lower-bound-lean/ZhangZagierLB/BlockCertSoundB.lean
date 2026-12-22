module

public import ZhangZagierLB.BlockCertSound

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


private noncomputable def blkValL1 (b : Nat) : ℝ :=
  ∑ j ∈ Finset.range 32, |((DyadicVec.get 12 aVal52Lit (32 * b + j) : Int) : ℝ)| / S_REAL

private noncomputable def blkDerL1 (b : Nat) : ℝ :=
  ∑ j ∈ Finset.range 32, |((DyadicVec.get 12 aDer52Lit (32 * b + j) : Int) : ℝ)| / S_REAL

private noncomputable def blkValPoly (u : ℂ) (b k : Nat) : ℂ :=
  ∑ m ∈ Finset.range (32 * k),
    (((DyadicVec.get 12 aVal52Lit (32 * b + m) : Int) : ℂ) / S_REAL) * u ^ m

private noncomputable def blkDerPoly (u : ℂ) (b k : Nat) : ℂ :=
  ∑ m ∈ Finset.range (32 * k),
    (((DyadicVec.get 12 aDer52Lit (32 * b + m) : Int) : ℂ) / S_REAL) * u ^ m

private theorem blkPoly_succ (f : Nat → Int) (u : ℂ) (b k : Nat) :
    ∑ m ∈ Finset.range (32 * (k + 1)), (((f (32 * b + m) : Int) : ℂ) / S_REAL) * u ^ m =
    (∑ j ∈ Finset.range 32, (((f (32 * b + j) : Int) : ℂ) / S_REAL) * u ^ j) +
    (∑ m ∈ Finset.range (32 * k), (((f (32 * (b + 1) + m) : Int) : ℂ) / S_REAL) * u ^ m) * u ^ 32 := by
  rw [show 32 * (k + 1) = 32 + 32 * k by omega, Finset.sum_range_add, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show 32 * b + (32 + m) = 32 * (b + 1) + m by omega, pow_add]; ring

private theorem blkL1_sum_foldl (b : Nat) (ch : List (Nat × Nat)) (sv sd : Nat)
    (hch : checkEntriesRev b 32 ch sv sd = true) :
    ((ch.foldl (fun acc p => acc + (Int.ofNat p.1 - Int.ofNat C_OFF).natAbs) 0 : Nat) : ℝ) / S_REAL = blkValL1 b ∧
    ((ch.foldl (fun acc p => acc + (Int.ofNat p.2 - Int.ofNat C_OFF).natAbs) 0 : Nat) : ℝ) / S_REAL = blkDerL1 b := by
  rcases checkEntriesRev_spec b 32 ch sv sd hch with ⟨hclen, _, _, hcget⟩
  have hfold : ∀ (g : Nat × Nat → Nat) (l : List (Nat × Nat)) (init : Nat),
      l.foldl (fun acc p => acc + g p) init = init + (l.map g).sum := by
    intro g l
    induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  have hlist_fin : ∀ (g : Nat × Nat → Nat),
      (ch.map g).sum = ∑ i ∈ Finset.range 32, g (ch.getD i (0, 0)) := by
    intro g
    have hof : List.ofFn (fun i : Fin 32 => g (ch.getD i.1 (0, 0))) = ch.map g := by
      apply List.ext_getElem (by simp [hclen])
      intro i hi1 hi2
      simp only [List.length_map] at hi2
      simp only [List.getElem_ofFn, List.getElem_map]
      simp [List.getD_eq_getElem?_getD, hi2]
    rw [← hof, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun i => g (ch.getD i (0, 0))) 32]
  have hrev : ∀ (F : Nat → ℝ),
      ∑ i ∈ Finset.range 32, F (31 - i) = ∑ j ∈ Finset.range 32, F j := fun F => by
    refine Finset.sum_bij (fun i _ => 31 - i)
      (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i1 h1 i2 h2 h => by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
      (fun j hj => ⟨31 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ => rfl)
  constructor
  · rw [hfold, zero_add, hlist_fin, Nat.cast_sum, Finset.sum_div]
    unfold blkValL1; rw [← hrev]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi32 := Finset.mem_range.mp hi
    have hgi := (hcget (31 - i) (by omega)).1
    rw [show 32 - 1 - (31 - i) = i by omega] at hgi
    rw [hgi, Nat.cast_natAbs, Int.cast_abs]
  · rw [hfold, zero_add, hlist_fin, Nat.cast_sum, Finset.sum_div]
    unfold blkDerL1; rw [← hrev]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi32 := Finset.mem_range.mp hi
    have hgi := (hcget (31 - i) (by omega)).2
    rw [show 32 - 1 - (31 - i) = i by omega] at hgi
    rw [hgi, Nat.cast_natAbs, Int.cast_abs]

private theorem checkBlocksAsc_weighted :
    ∀ (b : Nat) (bs : List (Nat × Nat × List (Nat × Nat))),
      checkBlocksAsc b bs = true →
      bs.length + b = 128 ∧
      (((blockWeightedL1 b bs).1 : ℝ) / S_REAL = ∑ j ∈ Finset.range bs.length, ((b + j + 1 : Nat) : ℝ) * blkValL1 (b + j)) ∧
      (((blockWeightedL1 b bs).2 : ℝ) / S_REAL = ∑ j ∈ Finset.range bs.length, ((b + j + 1 : Nat) : ℝ) * blkDerL1 (b + j))
  | b, [], h => by
      simp only [checkBlocksAsc, beq_iff_eq] at h
      simp [blockWeightedL1, h]
  | b, (sv, sd, ch) :: rest, h => by
      simp only [checkBlocksAsc, Bool.and_eq_true] at h
      rcases checkBlocksAsc_weighted (b + 1) rest h.2 with ⟨hlen, hrv, hrd⟩
      have hbl := blkL1_sum_foldl b ch sv sd h.1
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
      · have hsum_eq : ∑ j ∈ Finset.range (rest.length + 1), ((b + j + 1 : Nat) : ℝ) * blkValL1 (b + j) =
            ((b + 1 : Nat) : ℝ) * blkValL1 b +
            ∑ j ∈ Finset.range rest.length, ((b + 1 + j + 1 : Nat) : ℝ) * blkValL1 (b + 1 + j) := by
          rw [Finset.sum_range_succ', add_comm]
          simp only [Nat.add_zero]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          rw [show b + (j + 1) = b + 1 + j by omega]
        simp only [List.length_cons]
        rw [hsum_eq, ← hrv, ← hbl.1]
        simp only [blockWeightedL1, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
        push_cast; ring
      · have hsum_eq : ∑ j ∈ Finset.range (rest.length + 1), ((b + j + 1 : Nat) : ℝ) * blkDerL1 (b + j) =
            ((b + 1 : Nat) : ℝ) * blkDerL1 b +
            ∑ j ∈ Finset.range rest.length, ((b + 1 + j + 1 : Nat) : ℝ) * blkDerL1 (b + 1 + j) := by
          rw [Finset.sum_range_succ', add_comm]
          simp only [Nat.add_zero]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          rw [show b + (j + 1) = b + 1 + j by omega]
        simp only [List.length_cons]
        rw [hsum_eq, ← hrd, ← hbl.2]
        simp only [blockWeightedL1, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
        push_cast; ring

private theorem blkL1_global_bounds :
    (∑ b ∈ Finset.range 128, ((b + 1 : Nat) : ℝ) * blkValL1 b) ≤ 1 / 10 ∧
    (∑ b ∈ Finset.range 128, ((b + 1 : Nat) : ℝ) * blkDerL1 b) ≤ 11 ∧
    (∑ b ∈ Finset.range 128, blkValL1 b) ≤ 106 / 100 ∧
    (∑ b ∈ Finset.range 128, blkDerL1 b) ≤ 106 / 100 := by
  have hS := S_REAL_pos
  rcases checkBlocksAsc_weighted 0 blocksAsc blocksAsc_ok with ⟨hlen, hwv, hwd⟩
  have hlen64 : blocksAsc.length = 128 := by omega
  rw [hlen64] at hwv hwd
  simp only [Nat.zero_add] at hwv hwd
  have hok := blockWeightedL1_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hv_w : (∑ b ∈ Finset.range 128, ((b + 1 : Nat) : ℝ) * blkValL1 b) ≤ 1 / 10 := by
    have h1 : ((blockWeightedL1 0 blocksAsc).1 : ℝ) ≤ ((SCALE_NAT / 10 : Nat) : ℝ) := by exact_mod_cast hok.1
    have h2 : ((SCALE_NAT / 10 : Nat) : ℝ) / S_REAL ≤ 1 / 10 := by
      rw [S_REAL_eq]; unfold SCALE_NAT; norm_num
    have h3 : ((blockWeightedL1 0 blocksAsc).1 : ℝ) / S_REAL ≤ 1 / 10 :=
      le_trans (div_le_div_of_nonneg_right h1 hS.le) h2
    rwa [hwv] at h3
  have hd_w : (∑ b ∈ Finset.range 128, ((b + 1 : Nat) : ℝ) * blkDerL1 b) ≤ 11 := by
    have h1 : ((blockWeightedL1 0 blocksAsc).2 : ℝ) ≤ ((11 * SCALE_NAT : Nat) : ℝ) := by exact_mod_cast hok.2
    have h2 : ((11 * SCALE_NAT : Nat) : ℝ) / S_REAL = 11 := by
      push_cast; have hSn : (SCALE_NAT : ℝ) = S_REAL := rfl; rw [hSn, mul_div_cancel_right₀ _ hS.ne']
    have h3 : ((blockWeightedL1 0 blocksAsc).2 : ℝ) / S_REAL ≤ 11 :=
      h2 ▸ div_le_div_of_nonneg_right h1 hS.le
    rwa [hwd] at h3
  have hv_sum : (∑ b ∈ Finset.range 128, blkValL1 b) ≤ 106 / 100 := by
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) (le_trans hv_w (by norm_num))
    have hb1 : (1 : ℝ) ≤ ((b + 1 : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ b + 1 by omega)
    have hnn : 0 ≤ blkValL1 b := by unfold blkValL1; positivity
    exact le_mul_of_one_le_left hnn hb1
  have hd_sum : (∑ b ∈ Finset.range 128, blkDerL1 b) ≤ 106 / 100 := by
    have hsplit : ∑ b ∈ Finset.range 128, blkDerL1 b =
        ∑ m ∈ Finset.range 4096, |((DyadicVec.get 12 aDer52Lit m : Int) : ℝ)| / S_REAL := by
      have hpart : ∀ n : Nat, ∑ b ∈ Finset.range n, blkDerL1 b =
          ∑ m ∈ Finset.range (32 * n), |((DyadicVec.get 12 aDer52Lit m : Int) : ℝ)| / S_REAL := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, show 32 * (n + 1) = 32 * n + 32 by omega, Finset.sum_range_add]
          rfl
      simpa using hpart 128
    rw [hsplit]
    have h4095 : ∑ m ∈ Finset.range 4096, |((DyadicVec.get 12 aDer52Lit m : Int) : ℝ)| / S_REAL ≤
        (∑ k ∈ Finset.Icc 1 4095, |certA k|) + 4096 / S_REAL := by
      have hterm : ∀ m ∈ Finset.range 4096,
          |((DyadicVec.get 12 aDer52Lit m : Int) : ℝ)| / S_REAL ≤
            (if m < 4095 then |certA (m + 1)| else 0) + 1 / S_REAL := by
        intro m hm
        have hm4096 := Finset.mem_range.mp hm
        rw [aDer52Lit_eq]; unfold aDer52Vec
        rw [DyadicVec.mapIdx_get _ 12 0 aShiftVec m hm4096]
        by_cases hm4095 : m < 4095
        · simp only [hm4095, ↓reduceIte]
          rw [certA_eq_shift (by omega) (by omega), show m + 1 - 1 = m by omega]
          have h := intDivFloor_approx_real (DyadicVec.get 12 aShiftVec m * SCALE_INT) (b := certDenom) (by unfold certDenom; positivity)
          have hrew : ((DyadicVec.get 12 aShiftVec m * SCALE_INT : Int) : ℝ) / (((certDenom : Nat) : ℝ) * S_REAL) =
              ((DyadicVec.get 12 aShiftVec m : Int) : ℝ) / (certDenom : ℝ) := by
            push_cast; rw [SCALE_INT_cast]; field_simp [hS.ne', show (certDenom : ℝ) ≠ 0 by unfold certDenom; norm_num]
          rw [hrew] at h
          have hab := abs_sub_abs_le_abs_sub
            ((intDivFloor (DyadicVec.get 12 aShiftVec m * SCALE_INT) certDenom : ℝ) / S_REAL)
            (((DyadicVec.get 12 aShiftVec m : Int) : ℝ) / (certDenom : ℝ))
          rw [abs_div, abs_of_pos hS] at hab; linarith
        · simp only [hm4095, ↓reduceIte, zero_add]
          rw [aShiftVec_tail_zero m (by omega) hm4096]
          simp [intDivFloor]; positivity
      have hs := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hbij : ∑ m ∈ Finset.range 4096, (if m < 4095 then |certA (m + 1)| else 0) =
          ∑ k ∈ Finset.Icc 1 4095, |certA k| := by
        have hsub : ∑ m ∈ Finset.range 4095, (if m < 4095 then |certA (m + 1)| else 0) =
            ∑ m ∈ Finset.range 4096, (if m < 4095 then |certA (m + 1)| else 0) := by
          refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
            (fun m hm hnot => by
              have : ¬(m < 4095) := fun h => hnot (Finset.mem_range.mpr h)
              simp [this])
        rw [← hsub]
        refine Finset.sum_bij (fun m _ => m + 1)
          (fun m hm => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega))
          (fun _ _ _ _ h => by omega)
          (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega), by have := Finset.mem_Icc.mp hk; omega⟩)
          (fun m hm => by have hm' := Finset.mem_range.mp hm; simp [hm'])
      rw [hbij] at hs; linarith [show (4096 : ℝ) * (1 / S_REAL) = 4096 / S_REAL by ring]
    have hnum : (4096 : ℝ) / S_REAL ≤ 1 / 100 := by rw [S_REAL_eq]; norm_num
    linarith [l1_d1_bound]
  exact ⟨hv_w, hd_w, hv_sum, hd_sum⟩

private theorem blkSum_le_global (f : Nat → ℝ) (hf_nn : ∀ b, 0 ≤ f b) {M : ℝ}
    (hM : (∑ b ∈ Finset.range 128, f b) ≤ M) {b k : Nat} (hbk : b + k ≤ 128) :
    (∑ j ∈ Finset.range k, f (b + j)) ≤ M := by
  have h1 : ∑ j ∈ Finset.range k, f (b + j) = ∑ x ∈ Finset.Ico b (b + k), f x := by
    refine Finset.sum_bij (fun j _ => b + j)
      (fun j hj => Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun _ _ _ _ h => by omega)
      (fun x hx => ⟨x - b, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hx; omega), by have := Finset.mem_Ico.mp hx; omega⟩)
      (fun _ _ => rfl)
  rw [h1]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => hf_nn x)) hM
  have := Finset.mem_Ico.mp hx; exact Finset.mem_range.mpr (by omega)

private theorem toCU_add_sub_U {a b c d : Nat}
    (h1 : ‖toCU a b + toCU c d‖ ≤ 11 / 10) :
    toCU (a + c - U_OFF) (b + d - U_OFF) = toCU a b + toCU c d := by
  have hS := S_REAL_pos
  have hU : (U_OFF : ℝ) = 2 * S_REAL := by unfold U_OFF S_REAL SCALE_NAT; norm_num
  have hre_ge : U_OFF ≤ a + c := by
    have hre := le_trans (Complex.abs_re_le_norm _) h1
    rw [Complex.add_re, toCU_re, toCU_re] at hre
    have hR : (U_OFF : ℝ) ≤ (a : ℝ) + (c : ℝ) := by
      have hlo := (abs_le.mp hre).1
      have hmul := mul_le_mul_of_nonneg_right hlo hS.le
      rw [add_mul, div_mul_cancel₀ _ hS.ne', div_mul_cancel₀ _ hS.ne'] at hmul
      linarith
    exact_mod_cast hR
  have him_ge : U_OFF ≤ b + d := by
    have him := le_trans (Complex.abs_im_le_norm _) h1
    rw [Complex.add_im, toCU_im, toCU_im] at him
    have hR : (U_OFF : ℝ) ≤ (b : ℝ) + (d : ℝ) := by
      have hlo := (abs_le.mp him).1
      have hmul := mul_le_mul_of_nonneg_right hlo hS.le
      rw [add_mul, div_mul_cancel₀ _ hS.ne', div_mul_cancel₀ _ hS.ne'] at hmul
      linarith
    exact_mod_cast hR
  apply Complex.ext
  · rw [Complex.add_re, toCU_re, toCU_re, toCU_re, Nat.cast_sub hre_ge, Nat.cast_add]; ring
  · rw [Complex.add_im, toCU_im, toCU_im, toCU_im, Nat.cast_sub him_ge, Nat.cast_add]; ring

private theorem evalBlocksRec_zero (p32x p32y spx spy : Nat) (pows : List (Nat × Nat))
    (bs : List (Nat × Nat × List (Nat × Nat))) :
    evalBlocksRec p32x p32y spx spy pows 0 bs = (U_OFF, U_OFF, U_OFF, U_OFF) := rfl

private theorem evalBlocksRec_succ (p32x p32y spx spy : Nat) (pows : List (Nat × Nat))
    (k sv sd : Nat) (ch : List (Nat × Nat)) (rest : List (Nat × Nat × List (Nat × Nat)))
    {tail : Nat × Nat × Nat × Nat} (htail : evalBlocksRec p32x p32y spx spy pows k rest = tail)
    {mv md : Nat × Nat} (hmv : cmulShift tail.1 tail.2.1 p32x p32y = mv)
    (hmd : cmulShift tail.2.2.1 tail.2.2.2 p32x p32y = md)
    {dot : Nat × Nat × Nat × Nat} (hdot : dotBlock32 ch pows 0 0 0 0 = dot) :
    evalBlocksRec p32x p32y spx spy pows (k + 1) ((sv, sd, ch) :: rest) =
      (mv.1 + (dot.1 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spx - U_OFF * sv) / SCALE_NAT - U_OFF,
       mv.2 + (dot.2.1 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spy - U_OFF * sv) / SCALE_NAT - U_OFF,
       md.1 + (dot.2.2.1 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spx - U_OFF * sd) / SCALE_NAT - U_OFF,
       md.2 + (dot.2.2.2 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spy - U_OFF * sd) / SCALE_NAT - U_OFF) := by
  rw [evalBlocksRec.eq_3, htail]
  simp only [bQuad4_eq]
  rw [hmv, hmd]
  simp only [bPair2_eq]
  rw [hdot]
  simp only [bNat_eq]

private theorem one_add_pow128_le {δ : ℝ} (h0 : 0 ≤ δ) (hcap : δ ≤ 32 * (3203 / S_REAL)) :
    (1 + δ) ^ 128 ≤ 1001 / 1000 := by
  have hsmall : δ ≤ 1 / 10000000 := by
    have : 32 * (3203 / S_REAL) ≤ 1 / 10000000 := by rw [S_REAL_eq]; norm_num
    linarith
  have hsq : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 1000 → (1 + x) ^ 2 ≤ 1 + 3 * x := fun hx1 hx2 => by nlinarith
  have h2 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := hsq h0 (by linarith)
  have h4 : (1 + δ) ^ 4 ≤ 1 + 9 * δ := by
    calc (1 + δ) ^ 4 = ((1 + δ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ ≤ (1 + 3 * δ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ ≤ 1 + 3 * (3 * δ) := hsq (by linarith) (by linarith)
      _ = 1 + 9 * δ := by ring
  have h8 : (1 + δ) ^ 8 ≤ 1 + 27 * δ := by
    calc (1 + δ) ^ 8 = ((1 + δ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ ≤ (1 + 9 * δ) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ ≤ 1 + 3 * (9 * δ) := hsq (by linarith) (by linarith)
      _ = 1 + 27 * δ := by ring
  have h16 : (1 + δ) ^ 16 ≤ 1 + 81 * δ := by
    calc (1 + δ) ^ 16 = ((1 + δ) ^ 8) ^ 2 := by rw [← pow_mul]
      _ ≤ (1 + 27 * δ) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
      _ ≤ 1 + 3 * (27 * δ) := hsq (by linarith) (by linarith)
      _ = 1 + 81 * δ := by ring
  have h32 : (1 + δ) ^ 32 ≤ 1 + 243 * δ := by
    calc (1 + δ) ^ 32 = ((1 + δ) ^ 16) ^ 2 := by rw [← pow_mul]
      _ ≤ (1 + 81 * δ) ^ 2 := pow_le_pow_left₀ (by positivity) h16 2
      _ ≤ 1 + 3 * (81 * δ) := hsq (by linarith) (by linarith)
      _ = 1 + 243 * δ := by ring
  have h64 : (1 + δ) ^ 64 ≤ 1 + 729 * δ := by
    calc (1 + δ) ^ 64 = ((1 + δ) ^ 32) ^ 2 := by rw [← pow_mul]
      _ ≤ (1 + 243 * δ) ^ 2 := pow_le_pow_left₀ (by positivity) h32 2
      _ ≤ 1 + 3 * (243 * δ) := hsq (by linarith) (by linarith)
      _ = 1 + 729 * δ := by ring
  have h128 : (1 + δ) ^ 128 ≤ 1 + 2187 * δ := by
    calc (1 + δ) ^ 128 = ((1 + δ) ^ 64) ^ 2 := by rw [← pow_mul]
      _ ≤ (1 + 729 * δ) ^ 2 := pow_le_pow_left₀ (by positivity) h64 2
      _ ≤ 1 + 3 * (729 * δ) := hsq (by linarith) (by linarith)
      _ = 1 + 2187 * δ := by ring
  linarith

private theorem evalBlocksRec_sound {p32x p32y spx spy : Nat} {pows : List (Nat × Nat)}
    {u : ℂ} (hu1 : ‖u‖ ≤ 1) {e0 : ℝ} (he0 : 0 ≤ e0) (he_hi : e0 ≤ 3200 / S_REAL)
    (hplen : pows.length = 32) (hspx : (pows.map Prod.fst).sum = spx) (hspy : (pows.map Prod.snd).sum = spy)
    (hpows : ∀ i < 32, ‖toCU (pows.getD i (0, 0)).1 (pows.getD i (0, 0)).2 - u ^ (31 - i)‖ ≤
      ((31 - i : Nat) : ℝ) * (e0 + 3 / S_REAL))
    (hp32 : ‖toCU p32x p32y - u ^ 32‖ ≤ 32 * (e0 + 3 / S_REAL)) :
    let δ : ℝ := 32 * (e0 + 3 / S_REAL)
    ∀ (k b : Nat) (bs : List (Nat × Nat × List (Nat × Nat))),
      checkBlocksAsc b bs = true → k ≤ bs.length →
      let r := evalBlocksRec p32x p32y spx spy pows k bs
      ‖toCU r.1 r.2.1 - blkValPoly u b k‖ ≤
        (1 + δ) ^ k * ((k : ℝ) * (4 / S_REAL) + (∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * blkValL1 (b + j)) * δ) ∧
      ‖toCU r.2.2.1 r.2.2.2 - blkDerPoly u b k‖ ≤
        (1 + δ) ^ k * ((k : ℝ) * (4 / S_REAL) + (∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * blkDerL1 (b + j)) * δ) := by
  intro δ k
  have hS := S_REAL_pos
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
  have hδ_cap : δ ≤ 32 * (3203 / S_REAL) := by
    dsimp only [δ]; linarith [show 3200 / S_REAL + 3 / S_REAL = 3203 / S_REAL by ring]
  have hp32_norm : ‖toCU p32x p32y‖ ≤ 1 + δ := by
    have htri := norm_add_le (toCU p32x p32y - u ^ 32) (u ^ 32)
    rw [sub_add_cancel, norm_pow] at htri
    have hu32 : ‖u‖ ^ 32 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu1
    linarith
  have hp32_11 : ‖toCU p32x p32y‖ ≤ 11 / 10 := by
    have : 32 * (3203 / S_REAL) ≤ 1 / 10 := by rw [S_REAL_eq]; norm_num
    linarith
  have h1pd128 : (1 + δ) ^ 128 ≤ 1001 / 1000 := one_add_pow128_le hδ_nn hδ_cap
  rcases blkL1_global_bounds with ⟨hg_vw, hg_dw, hg_vs, hg_ds⟩
  induction k with
  | zero =>
    intro b bs _ _
    dsimp only
    rw [evalBlocksRec_zero]
    simp only [blkValPoly, blkDerPoly, mul_zero, Finset.range_zero, Finset.sum_empty,
      sub_zero, pow_zero, Nat.cast_zero, zero_mul, add_zero]
    have h0 : toCU U_OFF U_OFF = 0 := by apply Complex.ext <;> simp [toCU_re, toCU_im]
    simp [h0]
  | succ k ih =>
    intro b bs hchk hklen
    cases bs with
    | nil => simp at hklen
    | cons hd rest =>
      rcases hd with ⟨sv, sd, ch⟩
      simp only [checkBlocksAsc, Bool.and_eq_true] at hchk
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hklen
      have hlen_tot := (checkBlocksAsc_weighted b ((sv, sd, ch) :: rest) (by simp [checkBlocksAsc, hchk.1, hchk.2])).1
      simp only [List.length_cons] at hlen_tot
      have hbk128 : b + (k + 1) ≤ 128 := by omega
      have hih := ih (b + 1) rest hchk.2 hklen
      dsimp only at hih
      have hLv1 : blkValL1 b ≤ 106 / 100 := by
        simpa using blkSum_le_global blkValL1 (fun _ => by unfold blkValL1; positivity) hg_vs (b := b) (k := 1) (by omega)
      have hLd1 : blkDerL1 b ≤ 106 / 100 := by
        simpa using blkSum_le_global blkDerL1 (fun _ => by unfold blkDerL1; positivity) hg_ds (b := b) (k := 1) (by omega)
      have hdot := dotBlock32_block_sound hu1 he0 he_hi hchk.1 hplen hspx hspy hpows hLv1 hLd1
      dsimp only at hdot
      obtain ⟨tail, htail⟩ : ∃ t, evalBlocksRec p32x p32y spx spy pows k rest = t := ⟨_, rfl⟩
      rw [htail] at hih
      obtain ⟨mv, hmv⟩ : ∃ m, cmulShift tail.1 tail.2.1 p32x p32y = m := ⟨_, rfl⟩
      obtain ⟨md, hmd⟩ : ∃ m, cmulShift tail.2.2.1 tail.2.2.2 p32x p32y = m := ⟨_, rfl⟩
      obtain ⟨dot, hdot_eq⟩ : ∃ d, dotBlock32 ch pows 0 0 0 0 = d := ⟨_, rfl⟩
      rw [hdot_eq] at hdot
      obtain ⟨bvx, hbvx⟩ : ∃ x, (dot.1 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spx - U_OFF * sv) / SCALE_NAT = x := ⟨_, rfl⟩
      obtain ⟨bvy, hbvy⟩ : ∃ x, (dot.2.1 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spy - U_OFF * sv) / SCALE_NAT = x := ⟨_, rfl⟩
      obtain ⟨bdx, hbdx⟩ : ∃ x, (dot.2.2.1 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spx - U_OFF * sd) / SCALE_NAT = x := ⟨_, rfl⟩
      obtain ⟨bdy, hbdy⟩ : ∃ x, (dot.2.2.2 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spy - U_OFF * sd) / SCALE_NAT = x := ⟨_, rfl⟩
      rw [hbvx, hbvy, hbdx, hbdy] at hdot
      have hstep_eq := evalBlocksRec_succ p32x p32y spx spy pows k sv sd ch rest htail hmv hmd hdot_eq
      rw [hbvx, hbvy, hbdx, hbdy] at hstep_eq
      rw [hstep_eq]
      have hstep_chan : ∀ (f : Nat → Int) (L : Nat → ℝ) (tx ty bx by_ : Nat) (mc' : Nat × Nat),
          cmulShift tx ty p32x p32y = mc' →
          (∀ n, L n = ∑ j ∈ Finset.range 32, |((f (32 * n + j) : Int) : ℝ)| / S_REAL) →
          (∑ n ∈ Finset.range 128, ((n + 1 : Nat) : ℝ) * L n) ≤ 11 →
          (∑ n ∈ Finset.range 128, L n) ≤ 106 / 100 →
          ‖toCU tx ty - ∑ m ∈ Finset.range (32 * k), (((f (32 * (b + 1) + m) : Int) : ℂ) / S_REAL) * u ^ m‖ ≤
            (1 + δ) ^ k * ((k : ℝ) * (4 / S_REAL) + (∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * L (b + 1 + j)) * δ) →
          ‖toCU bx by_ - ∑ j ∈ Finset.range 32, (((f (32 * b + j) : Int) : ℂ) / S_REAL) * u ^ j‖ ≤
            2 / S_REAL + L b * δ →
          ‖toCU (mc'.1 + bx - U_OFF) (mc'.2 + by_ - U_OFF) -
              ∑ m ∈ Finset.range (32 * (k + 1)), (((f (32 * b + m) : Int) : ℂ) / S_REAL) * u ^ m‖ ≤
            (1 + δ) ^ (k + 1) * (((k + 1 : Nat) : ℝ) * (4 / S_REAL) +
              (∑ j ∈ Finset.range (k + 1), ((j + 1 : Nat) : ℝ) * L (b + j)) * δ) := by
        intro f L tx ty bx by_ mc' hmc' hLdef hLw hLs htx hbx
        have hLnn : ∀ n, 0 ≤ L n := fun n => by rw [hLdef]; positivity
        set Ptail : ℂ := ∑ m ∈ Finset.range (32 * k), (((f (32 * (b + 1) + m) : Int) : ℂ) / S_REAL) * u ^ m
        set Pblk : ℂ := ∑ j ∈ Finset.range 32, (((f (32 * b + j) : Int) : ℂ) / S_REAL) * u ^ j
        set Pfull : ℂ := ∑ m ∈ Finset.range (32 * (k + 1)), (((f (32 * b + m) : Int) : ℂ) / S_REAL) * u ^ m
        have hPfull_eq : Pfull = Pblk + Ptail * u ^ 32 := blkPoly_succ f u b k
        have hPtail_L : ‖Ptail‖ ≤ ∑ j ∈ Finset.range k, L (b + 1 + j) := by
          have hpart : ∀ n : Nat,
              ‖∑ m ∈ Finset.range (32 * n), (((f (32 * (b + 1) + m) : Int) : ℂ) / S_REAL) * u ^ m‖ ≤
              ∑ j ∈ Finset.range n, L (b + 1 + j) := by
            intro n; induction n with
            | zero => simp
            | succ n ihn =>
              rw [show 32 * (n + 1) = 32 * n + 32 by omega, Finset.sum_range_add,
                Finset.sum_range_succ (f := fun j => L (b + 1 + j))]
              refine le_trans (norm_add_le _ _) (add_le_add ihn ?_)
              rw [hLdef]; refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
              rw [show 32 * (b + 1) + (32 * n + j) = 32 * (b + 1 + n) + j by omega,
                norm_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS, norm_pow]
              exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg u) hu1)
          exact hpart k
        have hPtail_101 : ‖Ptail‖ ≤ 106 / 100 :=
          le_trans hPtail_L (blkSum_le_global L hLnn hLs (b := b + 1) (k := k) (by omega))
        have hPfull_101 : ‖Pfull‖ ≤ 106 / 100 := by
          have hpart : ∀ n : Nat,
              ‖∑ m ∈ Finset.range (32 * n), (((f (32 * b + m) : Int) : ℂ) / S_REAL) * u ^ m‖ ≤
              ∑ j ∈ Finset.range n, L (b + j) := by
            intro n; induction n with
            | zero => simp
            | succ n ihn =>
              rw [show 32 * (n + 1) = 32 * n + 32 by omega, Finset.sum_range_add,
                Finset.sum_range_succ (f := fun j => L (b + j))]
              refine le_trans (norm_add_le _ _) (add_le_add ihn ?_)
              rw [hLdef]; refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
              rw [show 32 * b + (32 * n + j) = 32 * (b + n) + j by omega,
                norm_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS, norm_pow]
              exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg u) hu1)
          exact le_trans (hpart (k + 1)) (blkSum_le_global L hLnn hLs hbk128)
        have hsum_w_le : ∑ j ∈ Finset.range (k + 1), ((j + 1 : Nat) : ℝ) * L (b + j) ≤ 11 := by
          have h1 : ∑ j ∈ Finset.range (k + 1), ((j + 1 : Nat) : ℝ) * L (b + j) ≤
              ∑ j ∈ Finset.range (k + 1), ((b + j + 1 : Nat) : ℝ) * L (b + j) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hLnn _)
            exact_mod_cast (show j + 1 ≤ b + j + 1 by omega)
          exact le_trans h1 (blkSum_le_global (fun n => ((n + 1 : Nat) : ℝ) * L n)
            (fun n => mul_nonneg (Nat.cast_nonneg _) (hLnn n)) hLw hbk128)
        have hsum_prev_le : ∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * L (b + 1 + j) ≤ 11 := by
          have h1 : ∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * L (b + 1 + j) ≤
              ∑ j ∈ Finset.range k, ((b + 1 + j + 1 : Nat) : ℝ) * L (b + 1 + j) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hLnn _)
            exact_mod_cast (show j + 1 ≤ b + 1 + j + 1 by omega)
          exact le_trans h1 (blkSum_le_global (fun n => ((n + 1 : Nat) : ℝ) * L n)
            (fun n => mul_nonneg (Nat.cast_nonneg _) (hLnn n)) hLw (b := b + 1) (k := k) (by omega))
        have hpow_k : (1 + δ) ^ k ≤ 1001 / 1000 :=
          le_trans (pow_le_pow_right₀ (le_add_of_nonneg_right hδ_nn) (show k ≤ 128 by omega)) h1pd128
        have hpow_k1 : (1 + δ) ^ (k + 1) ≤ 1001 / 1000 :=
          le_trans (pow_le_pow_right₀ (le_add_of_nonneg_right hδ_nn) (show k + 1 ≤ 128 by omega)) h1pd128
        have htx_tiny : ‖toCU tx ty - Ptail‖ ≤ 1 / 100 := by
          have hkR : (k : ℝ) ≤ 128 := by exact_mod_cast (show k ≤ 128 by omega)
          have hinner : (k : ℝ) * (4 / S_REAL) + (∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * L (b + 1 + j)) * δ ≤
              128 * (4 / S_REAL) + 11 * (32 * (3203 / S_REAL)) := by
            have h1 : (k : ℝ) * (4 / S_REAL) ≤ 128 * (4 / S_REAL) := mul_le_mul_of_nonneg_right hkR (by positivity)
            have h2 := mul_le_mul hsum_prev_le hδ_cap hδ_nn (by norm_num)
            linarith only [h1, h2]
          have hnum : (1001 / 1000 : ℝ) * (128 * (4 / S_REAL) + 11 * (32 * (3203 / S_REAL))) ≤ 1 / 100 := by
            rw [S_REAL_eq]; norm_num
          have hnn_in : 0 ≤ (k : ℝ) * (4 / S_REAL) + (∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * L (b + 1 + j)) * δ :=
            add_nonneg (by positivity) (mul_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hLnn _)) hδ_nn)
          exact le_trans htx (le_trans (mul_le_mul hpow_k hinner hnn_in (by norm_num)) hnum)
        have htx_11 : ‖toCU tx ty‖ ≤ 11 / 10 := by
          have htri := norm_add_le (toCU tx ty - Ptail) Ptail
          rw [sub_add_cancel] at htri; linarith only [htri, htx_tiny, hPtail_101]
        have hcm0 : (fun m : Nat × Nat => ‖toCU m.1 m.2 - toCU tx ty * toCU p32x p32y‖ ≤ 2 / S_REAL) (cmulShift tx ty p32x p32y) :=
          cmulShift_sound htx_11 hp32_11
        have hcm : ‖toCU mc'.1 mc'.2 - toCU tx ty * toCU p32x p32y‖ ≤ 2 / S_REAL := hmc' ▸ hcm0
        have hmc_err : ‖toCU mc'.1 mc'.2 - Ptail * u ^ 32‖ ≤
            2 / S_REAL + (1 + δ) * ‖toCU tx ty - Ptail‖ + ‖Ptail‖ * δ := by
          have hdec : toCU mc'.1 mc'.2 - Ptail * u ^ 32 =
              (toCU mc'.1 mc'.2 - toCU tx ty * toCU p32x p32y) +
              (toCU tx ty - Ptail) * toCU p32x p32y + Ptail * (toCU p32x p32y - u ^ 32) := by ring
          have ha := norm_add_le ((toCU mc'.1 mc'.2 - toCU tx ty * toCU p32x p32y) + (toCU tx ty - Ptail) * toCU p32x p32y)
            (Ptail * (toCU p32x p32y - u ^ 32))
          have hb := norm_add_le (toCU mc'.1 mc'.2 - toCU tx ty * toCU p32x p32y) ((toCU tx ty - Ptail) * toCU p32x p32y)
          have ht2 : ‖(toCU tx ty - Ptail) * toCU p32x p32y‖ ≤ (1 + δ) * ‖toCU tx ty - Ptail‖ := by
            rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hp32_norm (norm_nonneg _)
          have ht3 : ‖Ptail * (toCU p32x p32y - u ^ 32)‖ ≤ ‖Ptail‖ * δ := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left hp32 (norm_nonneg _)
          rw [hdec]; linarith only [ha, hb, hcm, ht2, ht3]
        have hsum_w_id : (∑ j ∈ Finset.range (k + 1), ((j + 1 : Nat) : ℝ) * L (b + j)) =
            L b + (∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * L (b + 1 + j)) + ∑ j ∈ Finset.range k, L (b + 1 + j) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.add_zero]
          have hshift : ∑ j ∈ Finset.range k, ((j + 1 + 1 : Nat) : ℝ) * L (b + (j + 1)) =
              (∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * L (b + 1 + j)) + ∑ j ∈ Finset.range k, L (b + 1 + j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [show b + (j + 1) = b + 1 + j by omega]; push_cast; ring
          rw [hshift]; ring
        have hadd_err : ‖(toCU mc'.1 mc'.2 + toCU bx by_) - Pfull‖ ≤
            (1 + δ) ^ (k + 1) * (((k + 1 : Nat) : ℝ) * (4 / S_REAL) +
              (∑ j ∈ Finset.range (k + 1), ((j + 1 : Nat) : ℝ) * L (b + j)) * δ) := by
          have hdec : (toCU mc'.1 mc'.2 + toCU bx by_) - Pfull =
              (toCU mc'.1 mc'.2 - Ptail * u ^ 32) + (toCU bx by_ - Pblk) := by rw [hPfull_eq]; ring
          rw [hdec]
          have htri := norm_add_le (toCU mc'.1 mc'.2 - Ptail * u ^ 32) (toCU bx by_ - Pblk)
          have h1p_ge1 : (1 : ℝ) ≤ (1 + δ) ^ (k + 1) := one_le_pow₀ (le_add_of_nonneg_right hδ_nn)
          have hmul_ih : (1 + δ) * ‖toCU tx ty - Ptail‖ ≤
              (1 + δ) ^ (k + 1) * ((k : ℝ) * (4 / S_REAL) + (∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * L (b + 1 + j)) * δ) := by
            rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left htx (by linarith only [hδ_nn])
          have htail_d : ‖Ptail‖ * δ ≤ (∑ j ∈ Finset.range k, L (b + 1 + j)) * δ :=
            mul_le_mul_of_nonneg_right hPtail_L hδ_nn
          have hfresh_nn : 0 ≤ 4 / S_REAL + (L b + ∑ j ∈ Finset.range k, L (b + 1 + j)) * δ :=
            add_nonneg (by positivity) (mul_nonneg (add_nonneg (hLnn b) (Finset.sum_nonneg fun _ _ => hLnn _)) hδ_nn)
          have hfresh_scale : 4 / S_REAL + (L b + ∑ j ∈ Finset.range k, L (b + 1 + j)) * δ ≤
              (1 + δ) ^ (k + 1) * (4 / S_REAL + (L b + ∑ j ∈ Finset.range k, L (b + 1 + j)) * δ) :=
            le_mul_of_one_le_left hfresh_nn h1p_ge1
          have hbx' : ‖toCU bx by_ - Pblk‖ ≤ 2 / S_REAL + L b * δ := hbx
          rw [hsum_w_id, show ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
          linarith only [htri, hmc_err, hbx', hmul_ih, htail_d, hfresh_scale,
            show 2 / S_REAL + 2 / S_REAL = 4 / S_REAL by ring,
            show (L b + ∑ j ∈ Finset.range k, L (b + 1 + j)) * δ = L b * δ + (∑ j ∈ Finset.range k, L (b + 1 + j)) * δ by ring,
            show (1 + δ) ^ (k + 1) * (((k : ℝ) + 1) * (4 / S_REAL) +
              (L b + (∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * L (b + 1 + j)) + ∑ j ∈ Finset.range k, L (b + 1 + j)) * δ) =
              (1 + δ) ^ (k + 1) * ((k : ℝ) * (4 / S_REAL) + (∑ j ∈ Finset.range k, ((j + 1 : Nat) : ℝ) * L (b + 1 + j)) * δ) +
              (1 + δ) ^ (k + 1) * (4 / S_REAL + (L b + ∑ j ∈ Finset.range k, L (b + 1 + j)) * δ) by ring]
        have hadd_11 : ‖toCU mc'.1 mc'.2 + toCU bx by_‖ ≤ 11 / 10 := by
          have htri := norm_add_le ((toCU mc'.1 mc'.2 + toCU bx by_) - Pfull) Pfull
          rw [sub_add_cancel] at htri
          have hk1R : ((k + 1 : Nat) : ℝ) ≤ 128 := by exact_mod_cast (show k + 1 ≤ 128 by omega)
          have hinner : ((k + 1 : Nat) : ℝ) * (4 / S_REAL) + (∑ j ∈ Finset.range (k + 1), ((j + 1 : Nat) : ℝ) * L (b + j)) * δ ≤
              128 * (4 / S_REAL) + 11 * (32 * (3203 / S_REAL)) := by
            have h1 : ((k + 1 : Nat) : ℝ) * (4 / S_REAL) ≤ 128 * (4 / S_REAL) := mul_le_mul_of_nonneg_right hk1R (by positivity)
            have h2 := mul_le_mul hsum_w_le hδ_cap hδ_nn (by norm_num)
            linarith only [h1, h2]
          have hnum : (1001 / 1000 : ℝ) * (128 * (4 / S_REAL) + 11 * (32 * (3203 / S_REAL))) ≤ 1 / 100 := by
            rw [S_REAL_eq]; norm_num
          have hnn_in : 0 ≤ ((k + 1 : Nat) : ℝ) * (4 / S_REAL) + (∑ j ∈ Finset.range (k + 1), ((j + 1 : Nat) : ℝ) * L (b + j)) * δ :=
            add_nonneg (by positivity) (mul_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hLnn _)) hδ_nn)
          have herr_small := le_trans hadd_err (le_trans (mul_le_mul hpow_k1 hinner hnn_in (by norm_num)) hnum)
          linarith only [htri, herr_small, hPfull_101]
        rw [toCU_add_sub_U hadd_11]; exact hadd_err
      exact ⟨hstep_chan (DyadicVec.get 12 aVal52Lit) blkValL1 tail.1 tail.2.1 bvx bvy mv hmv
          (fun _ => rfl) (le_trans hg_vw (by norm_num)) hg_vs hih.1 hdot.1,
        hstep_chan (DyadicVec.get 12 aDer52Lit) blkDerL1 tail.2.2.1 tail.2.2.2 bdx bdy md hmd
          (fun _ => rfl) hg_dw hg_ds hih.2 hdot.2⟩

theorem evalBlock32Pair_sound {d : Nat} (hd5 : 5 ≤ d) (hd12 : d ≤ 12)
    {u : ℂ} (hu1 : ‖u‖ ≤ 1) {ux uy : Int} {e0 : ℝ}
    (he0 : 0 ≤ e0) (he_hi : e0 ≤ 3200 / S_REAL) (hu_err : ‖toC (ux, uy) - u‖ ≤ e0) :
    let res := evalBlock32Pair d ux uy
    ‖toC res.1 - ∑ m ∈ Finset.range (2 ^ d), (((DyadicVec.get 12 aVal52Lit m : Int) : ℂ) / S_REAL) * u ^ m‖ ≤
      10 * e0 + 4000 / S_REAL ∧
    ‖toC res.2 - ∑ m ∈ Finset.range (2 ^ d), (((DyadicVec.get 12 aDer52Lit m : Int) : ℂ) / S_REAL) * u ^ m‖ ≤
      360 * e0 + 4000 / S_REAL := by
  intro res
  have hS := S_REAL_pos
  have hpow_k : 1 <<< (d - 5) = 2 ^ (d - 5) := by simp [Nat.shiftLeft_eq]
  have hk32 : 32 * 2 ^ (d - 5) = 2 ^ d := by
    rw [show (32 : Nat) = 2 ^ 5 by norm_num, ← pow_add, show 5 + (d - 5) = d by omega]
  have hk128 : 2 ^ (d - 5) ≤ 128 := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show d - 5 ≤ 7 by omega)
    norm_num at this; exact this
  have hblen : blocksAsc.length = 128 := by
    have h := (checkBlocksAsc_weighted 0 blocksAsc blocksAsc_ok).1; omega
  obtain ⟨r, hr_eq⟩ : ∃ r, buildPows32Aux (ux + Int.ofNat U_OFF).toNat (uy + Int.ofNat U_OFF).toNat 32 (3 * SCALE_NAT) U_OFF 0 0 [] = r := ⟨_, rfl⟩
  have hpows0 : (fun (r : List (Nat × Nat) × Nat × Nat × Nat × Nat) =>
      r.1.length = 32 ∧
      (r.1.map Prod.fst).sum = r.2.2.2.1 ∧
      (r.1.map Prod.snd).sum = r.2.2.2.2 ∧
      (∀ i < 32, ‖toCU (r.1.getD i (0, 0)).1 (r.1.getD i (0, 0)).2 - u ^ (31 - i)‖ ≤ ((31 - i : Nat) : ℝ) * (e0 + 3 / S_REAL)) ∧
      ‖toCU r.2.1 r.2.2.1 - u ^ 32‖ ≤ 32 * (e0 + 3 / S_REAL))
      (buildPows32Aux (ux + Int.ofNat U_OFF).toNat (uy + Int.ofNat U_OFF).toNat 32 (3 * SCALE_NAT) U_OFF 0 0 []) :=
    buildPows32Aux_sound hu1 he0 he_hi hu_err
  have hpows := hr_eq ▸ hpows0
  obtain ⟨rec_, hrec_eq⟩ : ∃ rec_, evalBlocksRec r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 r.1 (2 ^ (d - 5)) blocksAsc = rec_ := ⟨_, rfl⟩
  have hrec0 : (fun (rec_ : Nat × Nat × Nat × Nat) =>
      ‖toCU rec_.1 rec_.2.1 - blkValPoly u 0 (2 ^ (d - 5))‖ ≤
        (1 + 32 * (e0 + 3 / S_REAL)) ^ (2 ^ (d - 5)) *
          (((2 ^ (d - 5) : Nat) : ℝ) * (4 / S_REAL) +
            (∑ j ∈ Finset.range (2 ^ (d - 5)), ((j + 1 : Nat) : ℝ) * blkValL1 (0 + j)) * (32 * (e0 + 3 / S_REAL))) ∧
      ‖toCU rec_.2.2.1 rec_.2.2.2 - blkDerPoly u 0 (2 ^ (d - 5))‖ ≤
        (1 + 32 * (e0 + 3 / S_REAL)) ^ (2 ^ (d - 5)) *
          (((2 ^ (d - 5) : Nat) : ℝ) * (4 / S_REAL) +
            (∑ j ∈ Finset.range (2 ^ (d - 5)), ((j + 1 : Nat) : ℝ) * blkDerL1 (0 + j)) * (32 * (e0 + 3 / S_REAL))))
      (evalBlocksRec r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 r.1 (2 ^ (d - 5)) blocksAsc) :=
    evalBlocksRec_sound hu1 he0 he_hi hpows.1 hpows.2.1 hpows.2.2.1 hpows.2.2.2.1 hpows.2.2.2.2
      (2 ^ (d - 5)) 0 blocksAsc blocksAsc_ok (by omega)
  have hrec := hrec_eq ▸ hrec0
  have hres_eq : res =
      ((Int.ofNat rec_.1 - Int.ofNat U_OFF, Int.ofNat rec_.2.1 - Int.ofNat U_OFF),
       (Int.ofNat rec_.2.2.1 - Int.ofNat U_OFF, Int.ofNat rec_.2.2.2 - Int.ofNat U_OFF)) := by
    change evalBlock32Pair d ux uy = _
    unfold evalBlock32Pair
    simp only [bNat_eq]
    rw [hr_eq]
    simp only [bPows5_eq]
    rw [hpow_k, hrec_eq]
    simp only [bQuad4_eq]
  rcases blkL1_global_bounds with ⟨hg_vw, hg_dw, _, _⟩
  set δ : ℝ := 32 * (e0 + 3 / S_REAL)
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
  have hpow_ub : (1 + δ) ^ (2 ^ (d - 5)) ≤ 1001 / 1000 := by
    have hδ_cap : δ ≤ 32 * (3203 / S_REAL) := by
      dsimp only [δ]; linarith only [he_hi, show 3200 / S_REAL + 3 / S_REAL = 3203 / S_REAL by ring]
    exact le_trans (pow_le_pow_right₀ (le_add_of_nonneg_right hδ_nn) hk128) (one_add_pow128_le hδ_nn hδ_cap)
  have hkR : ((2 ^ (d - 5) : Nat) : ℝ) ≤ 128 := by exact_mod_cast hk128
  have hvw_le : ∑ j ∈ Finset.range (2 ^ (d - 5)), ((j + 1 : Nat) : ℝ) * blkValL1 (0 + j) ≤ 1 / 10 := by
    simpa using blkSum_le_global (fun n => ((n + 1 : Nat) : ℝ) * blkValL1 n)
      (fun n => mul_nonneg (Nat.cast_nonneg _) (by unfold blkValL1; positivity)) hg_vw (b := 0) (k := 2 ^ (d - 5)) (by omega)
  have hdw_le : ∑ j ∈ Finset.range (2 ^ (d - 5)), ((j + 1 : Nat) : ℝ) * blkDerL1 (0 + j) ≤ 11 := by
    simpa using blkSum_le_global (fun n => ((n + 1 : Nat) : ℝ) * blkDerL1 n)
      (fun n => mul_nonneg (Nat.cast_nonneg _) (by unfold blkDerL1; positivity)) hg_dw (b := 0) (k := 2 ^ (d - 5)) (by omega)
  rw [hres_eq]
  constructor
  · have h1 : toC (Int.ofNat rec_.1 - Int.ofNat U_OFF, Int.ofNat rec_.2.1 - Int.ofNat U_OFF) = toCU rec_.1 rec_.2.1 := rfl
    rw [h1]
    have hpoly : blkValPoly u 0 (2 ^ (d - 5)) =
        ∑ m ∈ Finset.range (2 ^ d), (((DyadicVec.get 12 aVal52Lit m : Int) : ℂ) / S_REAL) * u ^ m := by
      unfold blkValPoly; rw [hk32]; simp
    rw [← hpoly]
    have hnn_in : 0 ≤ ((2 ^ (d - 5) : Nat) : ℝ) * (4 / S_REAL) +
        (∑ j ∈ Finset.range (2 ^ (d - 5)), ((j + 1 : Nat) : ℝ) * blkValL1 (0 + j)) * δ :=
      add_nonneg (by positivity) (mul_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by unfold blkValL1; positivity)) hδ_nn)
    have hinner : ((2 ^ (d - 5) : Nat) : ℝ) * (4 / S_REAL) +
        (∑ j ∈ Finset.range (2 ^ (d - 5)), ((j + 1 : Nat) : ℝ) * blkValL1 (0 + j)) * δ ≤
        128 * (4 / S_REAL) + (1 / 10) * δ :=
      add_le_add (mul_le_mul_of_nonneg_right hkR (by positivity)) (mul_le_mul_of_nonneg_right hvw_le hδ_nn)
    have hmul := le_trans hrec.1 (mul_le_mul hpow_ub hinner hnn_in (by norm_num))
    dsimp only [δ] at hmul
    linarith only [hmul, he0, show (1001 / 1000 : ℝ) * (128 * (4 / S_REAL) + (1 / 10) * (32 * (e0 + 3 / S_REAL))) =
      (32032 / 10000) * e0 + (5221216 / 10000) / S_REAL by ring,
      div_le_div_of_nonneg_right (show (5221216 / 10000 : ℝ) ≤ 4000 by norm_num) hS.le]
  · have h1 : toC (Int.ofNat rec_.2.2.1 - Int.ofNat U_OFF, Int.ofNat rec_.2.2.2 - Int.ofNat U_OFF) = toCU rec_.2.2.1 rec_.2.2.2 := rfl
    rw [h1]
    have hpoly : blkDerPoly u 0 (2 ^ (d - 5)) =
        ∑ m ∈ Finset.range (2 ^ d), (((DyadicVec.get 12 aDer52Lit m : Int) : ℂ) / S_REAL) * u ^ m := by
      unfold blkDerPoly; rw [hk32]; simp
    rw [← hpoly]
    have hnn_in : 0 ≤ ((2 ^ (d - 5) : Nat) : ℝ) * (4 / S_REAL) +
        (∑ j ∈ Finset.range (2 ^ (d - 5)), ((j + 1 : Nat) : ℝ) * blkDerL1 (0 + j)) * δ :=
      add_nonneg (by positivity) (mul_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (by unfold blkDerL1; positivity)) hδ_nn)
    have hinner : ((2 ^ (d - 5) : Nat) : ℝ) * (4 / S_REAL) +
        (∑ j ∈ Finset.range (2 ^ (d - 5)), ((j + 1 : Nat) : ℝ) * blkDerL1 (0 + j)) * δ ≤
        128 * (4 / S_REAL) + 11 * δ :=
      add_le_add (mul_le_mul_of_nonneg_right hkR (by positivity)) (mul_le_mul_of_nonneg_right hdw_le hδ_nn)
    have hmul := le_trans hrec.2 (mul_le_mul hpow_ub hinner hnn_in (by norm_num))
    dsimp only [δ] at hmul
    linarith only [hmul, he0, show (1001 / 1000 : ℝ) * (128 * (4 / S_REAL) + 11 * (32 * (e0 + 3 / S_REAL))) =
      (352352 / 1000) * e0 + (1569568 / 1000) / S_REAL by ring,
      div_le_div_of_nonneg_right (show (1569568 / 1000 : ℝ) ≤ 4000 by norm_num) hS.le]

end ZhangZagierC82a
