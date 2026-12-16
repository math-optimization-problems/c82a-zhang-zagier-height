module

public import ZhangZagierLB.EvalNodeSoundA
public import ZhangZagierLB.BlockCertLit

@[expose] public section

namespace ZhangZagierC82a

open Real Complex


noncomputable def toCU (x y : Nat) : ℂ :=
  toC (Int.ofNat x - Int.ofNat U_OFF, Int.ofNat y - Int.ofNat U_OFF)

theorem toCU_re (x y : Nat) :
    (toCU x y).re = ((x : ℝ) - (U_OFF : ℝ)) / S_REAL := by
  unfold toCU; rw [toC_re]; simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]

theorem toCU_im (x y : Nat) :
    (toCU x y).im = ((y : ℝ) - (U_OFF : ℝ)) / S_REAL := by
  unfold toCU; rw [toC_im]; simp only [Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast]

private theorem nat_div_scale_err (n : Nat) :
    |((n / SCALE_NAT : Nat) : ℝ) / S_REAL - (n : ℝ) / (S_REAL * S_REAL)| ≤ 1 / S_REAL := by
  have hS := S_REAL_pos
  have hSnat : 0 < SCALE_NAT := by unfold SCALE_NAT; omega
  have h1 : ((n / SCALE_NAT) * SCALE_NAT : Nat) ≤ n := Nat.div_mul_le_self n SCALE_NAT
  have h2 : n < ((n / SCALE_NAT + 1) * SCALE_NAT : Nat) := by
    have hdm := Nat.div_add_mod n SCALE_NAT
    have hmd := Nat.mod_lt n hSnat
    have hcomm : (n / SCALE_NAT) * SCALE_NAT = SCALE_NAT * (n / SCALE_NAT) := Nat.mul_comm _ _
    rw [Nat.add_mul, one_mul]; omega
  have h1R : ((n / SCALE_NAT : Nat) : ℝ) * S_REAL ≤ (n : ℝ) := by unfold S_REAL; exact_mod_cast h1
  have h2R : (n : ℝ) < (((n / SCALE_NAT : Nat) : ℝ) + 1) * S_REAL := by unfold S_REAL; exact_mod_cast h2
  have hlo : (n : ℝ) / (S_REAL * S_REAL) - 1 / S_REAL < ((n / SCALE_NAT : Nat) : ℝ) / S_REAL := by
    rw [← div_div, ← sub_div, div_lt_div_iff_of_pos_right hS, sub_lt_iff_lt_add, div_lt_iff₀ hS]
    linarith
  have hhi : ((n / SCALE_NAT : Nat) : ℝ) / S_REAL ≤ (n : ℝ) / (S_REAL * S_REAL) := by
    rw [← div_div, div_le_div_iff_of_pos_right hS, le_div_iff₀ hS]; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cmulShift_sound {ax ay bx by_ : Nat}
    (ha : ‖toCU ax ay‖ ≤ 11 / 10) (hb : ‖toCU bx by_‖ ≤ 11 / 10) :
    let r := cmulShift ax ay bx by_
    ‖toCU r.1 r.2 - toCU ax ay * toCU bx by_‖ ≤ 2 / S_REAL := by
  intro r
  have hS := S_REAL_pos
  have hU_eq : (U_OFF : ℝ) = 2 * S_REAL := by unfold U_OFF S_REAL SCALE_NAT; norm_num
  let za := toCU ax ay
  let zb := toCU bx by_
  have hprod_norm : ‖za * zb‖ ≤ 121 / 100 := by
    rw [norm_mul]
    have h1 := mul_le_mul ha hb (norm_nonneg _) (by norm_num)
    linarith [show (11 / 10 : ℝ) * (11 / 10) = 121 / 100 by norm_num]
  have hre_bd : |(za * zb).re| ≤ 121 / 100 := le_trans (Complex.abs_re_le_norm _) hprod_norm
  have him_bd : |(za * zb).im| ≤ 121 / 100 := le_trans (Complex.abs_im_le_norm _) hprod_norm
  let rp := ax * bx + 2 * SCALE_NAT * (ay + by_) + 2 * SCALE_NAT * SCALE_NAT
  let rn := ay * by_ + 2 * SCALE_NAT * (ax + bx)
  let ip := ax * by_ + ay * bx + 10 * SCALE_NAT * SCALE_NAT
  let in_ := 2 * SCALE_NAT * (ax + ay + bx + by_)
  have hrp_rn : (rp : ℝ) - (rn : ℝ) = ((za * zb).re + 2) * (S_REAL * S_REAL) := by
    rw [Complex.mul_re, toCU_re, toCU_im, toCU_re, toCU_im]
    dsimp only [rp, rn]; push_cast
    have hSn : (SCALE_NAT : ℝ) = S_REAL := rfl
    rw [hSn, hU_eq]; field_simp [hS.ne']; ring
  have hip_in : (ip : ℝ) - (in_ : ℝ) = ((za * zb).im + 2) * (S_REAL * S_REAL) := by
    rw [Complex.mul_im, toCU_re, toCU_im, toCU_re, toCU_im]
    dsimp only [ip, in_]; push_cast
    have hSn : (SCALE_NAT : ℝ) = S_REAL := rfl
    rw [hSn, hU_eq]; field_simp [hS.ne']; ring
  have hrn_le : rn ≤ rp := by
    have hR : (0 : ℝ) ≤ (rp : ℝ) - (rn : ℝ) := by
      rw [hrp_rn]; nlinarith [(abs_le.mp hre_bd).1, sq_nonneg S_REAL]
    exact_mod_cast (show (rn : ℝ) ≤ (rp : ℝ) by linarith)
  have hin_le : in_ ≤ ip := by
    have hR : (0 : ℝ) ≤ (ip : ℝ) - (in_ : ℝ) := by
      rw [hip_in]; nlinarith [(abs_le.mp him_bd).1, sq_nonneg S_REAL]
    exact_mod_cast (show (in_ : ℝ) ≤ (ip : ℝ) by linarith)
  have hr_eq : r = ((rp - rn) / SCALE_NAT, (ip - in_) / SCALE_NAT) := by
    dsimp only [r]; unfold cmulShift
    rw [bNat_eq, bNat_eq, bNat_eq, bNat_eq, bNat_eq, bNat_eq]
  rw [hr_eq]
  have hre_err : |(toCU ((rp - rn) / SCALE_NAT) ((ip - in_) / SCALE_NAT) - za * zb).re| ≤ 1 / S_REAL := by
    rw [Complex.sub_re, toCU_re]
    have heq : (((rp - rn) / SCALE_NAT : Nat) : ℝ) / S_REAL - (U_OFF : ℝ) / S_REAL - (za * zb).re =
        (((rp - rn) / SCALE_NAT : Nat) : ℝ) / S_REAL - ((rp - rn : Nat) : ℝ) / (S_REAL * S_REAL) := by
      rw [Nat.cast_sub hrn_le, hrp_rn, hU_eq]; field_simp [hS.ne']; ring
    rw [sub_div, heq]; exact nat_div_scale_err (rp - rn)
  have him_err : |(toCU ((rp - rn) / SCALE_NAT) ((ip - in_) / SCALE_NAT) - za * zb).im| ≤ 1 / S_REAL := by
    rw [Complex.sub_im, toCU_im]
    have heq : (((ip - in_) / SCALE_NAT : Nat) : ℝ) / S_REAL - (U_OFF : ℝ) / S_REAL - (za * zb).im =
        (((ip - in_) / SCALE_NAT : Nat) : ℝ) / S_REAL - ((ip - in_ : Nat) : ℝ) / (S_REAL * S_REAL) := by
      rw [Nat.cast_sub hin_le, hip_in, hU_eq]; field_simp [hS.ne']; ring
    rw [sub_div, heq]; exact nat_div_scale_err (ip - in_)
  exact le_trans (Complex.norm_le_abs_re_add_abs_im _) (by linarith [show 1 / S_REAL + 1 / S_REAL = 2 / S_REAL by ring])

theorem bPair2_eq {α : Type} (p : Nat × Nat) (k : Nat → Nat → α) :
    bPair2 p k = k p.1 p.2 := by
  rcases p with ⟨a, b⟩; rfl

theorem bQuad4_eq {α : Type} (p : Nat × Nat × Nat × Nat) (k : Nat → Nat → Nat → Nat → α) :
    bQuad4 p k = k p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  rcases p with ⟨a, b, c, d⟩; rfl

theorem bPows5_eq {α : Type} (p : List (Nat × Nat) × Nat × Nat × Nat × Nat)
    (k : List (Nat × Nat) → Nat → Nat → Nat → Nat → α) :
    bPows5 p k = k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  rcases p with ⟨a, b, c, d, e⟩; rfl

private theorem buildPows32Aux_zero (ux uy px py spx spy : Nat) (acc : List (Nat × Nat)) :
    buildPows32Aux ux uy 0 px py spx spy acc = (acc, px, py, spx, spy) := rfl

private theorem buildPows32Aux_succ (ux uy k px py spx spy : Nat) (acc : List (Nat × Nat)) :
    buildPows32Aux ux uy (k + 1) px py spx spy acc =
      let np := cmulShift px py ux uy
      buildPows32Aux ux uy k np.1 np.2 (spx + px) (spy + py) ((px, py) :: acc) := by
  change bPair2 (cmulShift px py ux uy) (fun nx ny =>
    bNat nx fun nx => bNat ny fun ny =>
      bNat (spx + px) fun spx' => bNat (spy + py) fun spy' =>
      buildPows32Aux ux uy k nx ny spx' spy' ((px, py) :: acc)) = _
  rw [bPair2_eq, bNat_eq, bNat_eq, bNat_eq, bNat_eq]

private theorem buildPows32Aux_ind {u : ℂ} (hu1 : ‖u‖ ≤ 1) {uxN uyN : Nat} {e0 : ℝ}
    (he0 : 0 ≤ e0) (he_hi : e0 ≤ 3200 / S_REAL) (hu_err : ‖toCU uxN uyN - u‖ ≤ e0) :
    ∀ (k m : Nat) (px py spx spy : Nat) (acc : List (Nat × Nat)),
      k + m = 32 →
      acc.length = m →
      (acc.map Prod.fst).sum = spx →
      (acc.map Prod.snd).sum = spy →
      (∀ i < m, ‖toCU (acc.getD i (0, 0)).1 (acc.getD i (0, 0)).2 - u ^ (m - 1 - i)‖ ≤
        ((m - 1 - i : Nat) : ℝ) * (e0 + 3 / S_REAL)) →
      ‖toCU px py - u ^ m‖ ≤ (m : ℝ) * (e0 + 3 / S_REAL) →
      let r := buildPows32Aux uxN uyN k px py spx spy acc
      r.1.length = 32 ∧
      (r.1.map Prod.fst).sum = r.2.2.2.1 ∧
      (r.1.map Prod.snd).sum = r.2.2.2.2 ∧
      (∀ i < 32, ‖toCU (r.1.getD i (0, 0)).1 (r.1.getD i (0, 0)).2 - u ^ (31 - i)‖ ≤
        ((31 - i : Nat) : ℝ) * (e0 + 3 / S_REAL)) ∧
      ‖toCU r.2.1 r.2.2.1 - u ^ 32‖ ≤ 32 * (e0 + 3 / S_REAL) := by
  intro k
  induction k with
  | zero =>
      intro m px py spx spy acc hkm hlen hsx hsy hacc hp
      have hm32 : m = 32 := by omega
      subst hm32
      dsimp only
      rw [buildPows32Aux_zero]
      exact ⟨hlen, hsx, hsy, hacc, by simpa using hp⟩
  | succ k ih =>
      intro m px py spx spy acc hkm hlen hsx hsy hacc hp
      have hS := S_REAL_pos
      have hm31 : m ≤ 31 := by omega
      have hu_norm : ‖toCU uxN uyN‖ ≤ 11 / 10 := by
        have htri := norm_add_le (toCU uxN uyN - u) u
        rw [sub_add_cancel] at htri
        have h1 : 3200 / S_REAL ≤ 1 / 10 := by rw [S_REAL_eq]; norm_num
        linarith
      have hpm_norm : ‖toCU px py‖ ≤ 1 + 32 * (3203 / S_REAL) := by
        have htri := norm_add_le (toCU px py - u ^ m) (u ^ m)
        rw [sub_add_cancel, norm_pow] at htri
        have hum : ‖u‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg u) hu1
        have hmR : (m : ℝ) ≤ 32 := by exact_mod_cast (show m ≤ 32 by omega)
        have hmul := mul_le_mul hmR (show e0 + 3 / S_REAL ≤ 3203 / S_REAL by linarith [show 3200 / S_REAL + 3 / S_REAL = 3203 / S_REAL by ring])
          (by positivity) (by norm_num)
        linarith
      have hpm_11 : ‖toCU px py‖ ≤ 11 / 10 := by
        have : 32 * (3203 / S_REAL) ≤ 1 / 10 := by rw [S_REAL_eq]; norm_num
        linarith
      have hcm := cmulShift_sound hpm_11 hu_norm
      dsimp only at hcm ⊢
      rw [buildPows32Aux_succ]
      dsimp only
      generalize cmulShift px py uxN uyN = np at hcm ⊢
      have hnp_err : ‖toCU np.1 np.2 - u ^ (m + 1)‖ ≤ ((m + 1 : Nat) : ℝ) * (e0 + 3 / S_REAL) := by
        have hdecomp : toCU np.1 np.2 - u ^ (m + 1) =
            (toCU np.1 np.2 - toCU px py * toCU uxN uyN) +
            toCU px py * (toCU uxN uyN - u) + (toCU px py - u ^ m) * u := by rw [pow_succ]; ring
        have ha := norm_add_le ((toCU np.1 np.2 - toCU px py * toCU uxN uyN) + toCU px py * (toCU uxN uyN - u))
          ((toCU px py - u ^ m) * u)
        have hb := norm_add_le (toCU np.1 np.2 - toCU px py * toCU uxN uyN) (toCU px py * (toCU uxN uyN - u))
        have ht2 : ‖toCU px py * (toCU uxN uyN - u)‖ ≤ e0 + 1 / S_REAL := by
          rw [norm_mul]
          have h1 := mul_le_mul hpm_norm hu_err (norm_nonneg _) (by positivity)
          have h2 : 32 * (3203 / S_REAL) * e0 ≤ 1 / S_REAL := by
            have := mul_le_mul_of_nonneg_left he_hi (show (0 : ℝ) ≤ 32 * (3203 / S_REAL) by positivity)
            have hnum : 32 * (3203 / S_REAL) * (3200 / S_REAL) ≤ 1 / S_REAL := by rw [S_REAL_eq]; norm_num
            linarith
          linarith
        have ht3 : ‖(toCU px py - u ^ m) * u‖ ≤ (m : ℝ) * (e0 + 3 / S_REAL) := by
          rw [norm_mul]; exact le_trans (mul_le_mul_of_nonneg_left hu1 (norm_nonneg _)) (by linarith)
        rw [hdecomp]; push_cast
        linarith [show 2 / S_REAL + (e0 + 1 / S_REAL) + (m : ℝ) * (e0 + 3 / S_REAL) =
          ((m : ℝ) + 1) * (e0 + 3 / S_REAL) by ring]
      have hacc' : ∀ i < m + 1, ‖toCU (((px, py) :: acc).getD i (0, 0)).1
            (((px, py) :: acc).getD i (0, 0)).2 - u ^ (m - i)‖ ≤ ((m - i : Nat) : ℝ) * (e0 + 3 / S_REAL) := by
        intro i hi
        cases i with
        | zero => simpa using hp
        | succ j =>
          have hj : j < m := by omega
          simpa [show m - (j + 1) = m - 1 - j by omega] using hacc j hj
      exact ih (m + 1) np.1 np.2 (spx + px) (spy + py) ((px, py) :: acc)
        (by omega) (by simp [hlen]) (by simp [hsx, Nat.add_comm]) (by simp [hsy, Nat.add_comm])
        (by intro i hi; simpa [show m + 1 - 1 - i = m - i by omega] using hacc' i hi) hnp_err

theorem buildPows32Aux_sound {u : ℂ} (hu1 : ‖u‖ ≤ 1) {ux uy : Int} {e0 : ℝ}
    (he0 : 0 ≤ e0) (he_hi : e0 ≤ 3200 / S_REAL) (hu_err : ‖toC (ux, uy) - u‖ ≤ e0) :
    let uxN := (ux + Int.ofNat U_OFF).toNat
    let uyN := (uy + Int.ofNat U_OFF).toNat
    let r := buildPows32Aux uxN uyN 32 (3 * SCALE_NAT) U_OFF 0 0 []
    r.1.length = 32 ∧
    (r.1.map Prod.fst).sum = r.2.2.2.1 ∧
    (r.1.map Prod.snd).sum = r.2.2.2.2 ∧
    (∀ i < 32, ‖toCU (r.1.getD i (0, 0)).1 (r.1.getD i (0, 0)).2 - u ^ (31 - i)‖ ≤
      ((31 - i : Nat) : ℝ) * (e0 + 3 / S_REAL)) ∧
    ‖toCU r.2.1 r.2.2.1 - u ^ 32‖ ≤ 32 * (e0 + 3 / S_REAL) := by
  intro uxN uyN r
  have hS := S_REAL_pos
  have hu_norm : ‖toC (ux, uy)‖ ≤ 11 / 10 := by
    have htri := norm_add_le (toC (ux, uy) - u) u
    rw [sub_add_cancel] at htri
    have h1 : 3200 / S_REAL ≤ 1 / 10 := by rw [S_REAL_eq]; norm_num
    linarith
  have hux_nn : 0 ≤ ux + Int.ofNat U_OFF := by
    have hre := le_trans (Complex.abs_re_le_norm _) hu_norm
    rw [toC_re, abs_div, abs_of_pos hS] at hre
    have h1 : |(ux : ℝ)| ≤ (11 / 10) * S_REAL := by rwa [div_le_iff₀ hS] at hre
    have hU : (U_OFF : ℝ) = 2 * S_REAL := by unfold U_OFF S_REAL SCALE_NAT; norm_num
    have hR : (0 : ℝ) ≤ (ux : ℝ) + (U_OFF : ℝ) := by linarith [(abs_le.mp h1).1]
    exact_mod_cast hR
  have huy_nn : 0 ≤ uy + Int.ofNat U_OFF := by
    have him := le_trans (Complex.abs_im_le_norm _) hu_norm
    rw [toC_im, abs_div, abs_of_pos hS] at him
    have h1 : |(uy : ℝ)| ≤ (11 / 10) * S_REAL := by rwa [div_le_iff₀ hS] at him
    have hU : (U_OFF : ℝ) = 2 * S_REAL := by unfold U_OFF S_REAL SCALE_NAT; norm_num
    have hR : (0 : ℝ) ≤ (uy : ℝ) + (U_OFF : ℝ) := by linarith [(abs_le.mp h1).1]
    exact_mod_cast hR
  have htoCU_u : toCU uxN uyN = toC (ux, uy) := by
    unfold toCU; dsimp only [uxN, uyN]
    have hx0 : ((ux + (U_OFF : Int)).toNat : Int) = ux + (U_OFF : Int) := Int.toNat_of_nonneg (by simpa using hux_nn)
    have hy0 : ((uy + (U_OFF : Int)).toNat : Int) = uy + (U_OFF : Int) := Int.toNat_of_nonneg (by simpa using huy_nn)
    have hx : Int.ofNat (ux + Int.ofNat U_OFF).toNat - Int.ofNat U_OFF = ux := by
      simp only [Int.ofNat_eq_natCast]; rw [hx0]; ring
    have hy : Int.ofNat (uy + Int.ofNat U_OFF).toNat - Int.ofNat U_OFF = uy := by
      simp only [Int.ofNat_eq_natCast]; rw [hy0]; ring
    rw [hx, hy]
  have h1_eq : toCU (3 * SCALE_NAT) U_OFF = 1 := by
    apply Complex.ext
    · rw [toCU_re]; unfold U_OFF S_REAL SCALE_NAT; norm_num
    · rw [toCU_im]; unfold U_OFF S_REAL SCALE_NAT; norm_num
  exact buildPows32Aux_ind hu1 he0 he_hi (by rwa [htoCU_u]) 32 0 (3 * SCALE_NAT) U_OFF 0 0 []
    rfl rfl rfl rfl (fun i hi => by omega) (by simp [h1_eq])

private theorem dotBlock32_nil (ps : List (Nat × Nat)) (vx vy dx dy : Nat) :
    dotBlock32 [] ps vx vy dx dy = (vx, vy, dx, dy) := rfl

private theorem dotBlock32_cons (cv cd px py : Nat) (cs ps : List (Nat × Nat)) (vx vy dx dy : Nat) :
    dotBlock32 ((cv, cd) :: cs) ((px, py) :: ps) vx vy dx dy =
      dotBlock32 cs ps (vx + cv * px) (vy + cv * py) (dx + cd * px) (dy + cd * py) := by
  change bNat (vx + cv * px) (fun vx' => bNat (vy + cv * py) (fun vy' =>
    bNat (dx + cd * px) (fun dx' => bNat (dy + cd * py) (fun dy' =>
      dotBlock32 cs ps vx' vy' dx' dy')))) = _
  rw [bNat_eq, bNat_eq, bNat_eq, bNat_eq]

private theorem dotBlock32_exact :
    ∀ (cs ps : List (Nat × Nat)) (vx vy dx dy : Nat),
      cs.length = ps.length →
      let d := dotBlock32 cs ps vx vy dx dy
      (d.1 : Int) - (vx : Int) = (List.zipWith (fun c p => (c.1 : Int) * (p.1 : Int)) cs ps).sum ∧
      (d.2.1 : Int) - (vy : Int) = (List.zipWith (fun c p => (c.1 : Int) * (p.2 : Int)) cs ps).sum ∧
      (d.2.2.1 : Int) - (dx : Int) = (List.zipWith (fun c p => (c.2 : Int) * (p.1 : Int)) cs ps).sum ∧
      (d.2.2.2 : Int) - (dy : Int) = (List.zipWith (fun c p => (c.2 : Int) * (p.2 : Int)) cs ps).sum
  | [], [], vx, vy, dx, dy, _ => by dsimp only; rw [dotBlock32_nil]; simp
  | (cv, cd) :: cs, (px, py) :: ps, vx, vy, dx, dy, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp only
      rw [dotBlock32_cons]
      have ih := dotBlock32_exact cs ps (vx + cv * px) (vy + cv * py) (dx + cd * px) (dy + cd * py) hlen
      dsimp only at ih
      simp only [List.zipWith_cons_cons, List.sum_cons]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast at ih ⊢ <;> linarith
  | [], _ :: _, _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen => by simp at hlen

private theorem zipWith_shift_sum :
    ∀ (cs ps : List Nat),
      cs.length = ps.length →
      (List.zipWith (fun (c p : Nat) => ((c : Int) - (C_OFF : Int)) * ((p : Int) - (U_OFF : Int))) cs ps).sum =
      (List.zipWith (fun (c p : Nat) => (c : Int) * (p : Int)) cs ps).sum +
        (cs.length : Int) * (C_OFF : Int) * (U_OFF : Int) -
        (C_OFF : Int) * ((ps.sum : Nat) : Int) - (U_OFF : Int) * ((cs.sum : Nat) : Int)
  | [], [], _ => by simp
  | c :: cs, p :: ps, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ih := zipWith_shift_sum cs ps hlen
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ih]; ring
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

theorem checkEntriesRev_spec (b : Nat) :
    ∀ (m : Nat) (ch : List (Nat × Nat)) (sv sd : Nat),
      checkEntriesRev b m ch sv sd = true →
      ch.length = m ∧
      (ch.map Prod.fst).sum = sv ∧
      (ch.map Prod.snd).sum = sd ∧
      ∀ i < m,
        Int.ofNat (ch.getD i (0, 0)).1 - Int.ofNat C_OFF = DyadicVec.get 12 aVal52Lit (32 * b + (m - 1 - i)) ∧
        Int.ofNat (ch.getD i (0, 0)).2 - Int.ofNat C_OFF = DyadicVec.get 12 aDer52Lit (32 * b + (m - 1 - i))
  | 0, [], sv, sd, h => by
      simp only [checkEntriesRev, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨rfl, by simp [h.1], by simp [h.2], fun _ hi => by omega⟩
  | r + 1, (cv, cd) :: rest, sv, sd, h => by
      simp only [checkEntriesRev, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hv, hd⟩, _⟩, _⟩, hsv⟩, hsd⟩, hrest⟩
      rcases checkEntriesRev_spec b r rest (sv - cv) (sd - cd) hrest with ⟨hlen, hrv, hrd, hget⟩
      refine ⟨by simp [hlen], by simp [hrv]; omega, by simp [hrd]; omega, fun i hi => ?_⟩
      cases i with
      | zero => simp only [List.getD_cons_zero, Nat.add_sub_cancel, Nat.sub_zero]; omega
      | succ j =>
        have hj : j < r := by omega
        simp only [List.getD_cons_succ]
        rw [show r + 1 - 1 - (j + 1) = r - 1 - j by omega]
        exact hget j hj
  | 0, _ :: _, _, _, h => by simp [checkEntriesRev] at h
  | _ + 1, [], _, _, h => by simp [checkEntriesRev] at h

theorem dotBlock32_block_sound {b : Nat} {sv sd spx spy : Nat}
    {ch pows : List (Nat × Nat)} {u : ℂ} (hu1 : ‖u‖ ≤ 1) {e0 : ℝ}
    (he0 : 0 ≤ e0) (he_hi : e0 ≤ 3200 / S_REAL)
    (hch : checkEntriesRev b 32 ch sv sd = true)
    (hplen : pows.length = 32) (hspx : (pows.map Prod.fst).sum = spx) (hspy : (pows.map Prod.snd).sum = spy)
    (hpows : ∀ i < 32, ‖toCU (pows.getD i (0, 0)).1 (pows.getD i (0, 0)).2 - u ^ (31 - i)‖ ≤
      ((31 - i : Nat) : ℝ) * (e0 + 3 / S_REAL))
    (hLv_le : (∑ j ∈ Finset.range 32, |((DyadicVec.get 12 aVal52Lit (32 * b + j) : Int) : ℝ)| / S_REAL) ≤ 106 / 100)
    (hLd_le : (∑ j ∈ Finset.range 32, |((DyadicVec.get 12 aDer52Lit (32 * b + j) : Int) : ℝ)| / S_REAL) ≤ 106 / 100) :
    let dot := dotBlock32 ch pows 0 0 0 0
    let bvx := (dot.1 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spx - U_OFF * sv) / SCALE_NAT
    let bvy := (dot.2.1 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spy - U_OFF * sv) / SCALE_NAT
    let bdx := (dot.2.2.1 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spx - U_OFF * sd) / SCALE_NAT
    let bdy := (dot.2.2.2 + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spy - U_OFF * sd) / SCALE_NAT
    let Lv : ℝ := ∑ j ∈ Finset.range 32, |((DyadicVec.get 12 aVal52Lit (32 * b + j) : Int) : ℝ)| / S_REAL
    let Ld : ℝ := ∑ j ∈ Finset.range 32, |((DyadicVec.get 12 aDer52Lit (32 * b + j) : Int) : ℝ)| / S_REAL
    let Bv : ℂ := ∑ j ∈ Finset.range 32, (((DyadicVec.get 12 aVal52Lit (32 * b + j) : Int) : ℂ) / S_REAL) * u ^ j
    let Bd : ℂ := ∑ j ∈ Finset.range 32, (((DyadicVec.get 12 aDer52Lit (32 * b + j) : Int) : ℂ) / S_REAL) * u ^ j
    ‖toCU bvx bvy - Bv‖ ≤ 2 / S_REAL + Lv * (32 * (e0 + 3 / S_REAL)) ∧
    ‖toCU bdx bdy - Bd‖ ≤ 2 / S_REAL + Ld * (32 * (e0 + 3 / S_REAL)) := by
  intro dot bvx bvy bdx bdy Lv Ld Bv Bd
  have hS := S_REAL_pos
  have hU_eq : (U_OFF : ℝ) = 2 * S_REAL := by unfold U_OFF S_REAL SCALE_NAT; norm_num
  rcases checkEntriesRev_spec b 32 ch sv sd hch with ⟨hclen, hcsv, hcsd, hcget⟩
  have hdot := dotBlock32_exact ch pows 0 0 0 0 (by omega)
  dsimp only at hdot
  have hchan : ∀ (cProj : Nat × Nat → Nat) (cLit : Nat → Int) (sc : Nat)
      (dx dy : Nat),
      (ch.map cProj).sum = sc →
      (∀ i < 32, Int.ofNat (cProj (ch.getD i (0, 0))) - Int.ofNat C_OFF = cLit (31 - i)) →
      (dx : Int) = (List.zipWith (fun c p => (cProj c : Int) * (p.1 : Int)) ch pows).sum →
      (dy : Int) = (List.zipWith (fun c p => (cProj c : Int) * (p.2 : Int)) ch pows).sum →
      (∑ j ∈ Finset.range 32, |((cLit j : Int) : ℝ)| / S_REAL) ≤ 106 / 100 →
      let rx := (dx + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spx - U_OFF * sc) / SCALE_NAT
      let ry := (dy + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spy - U_OFF * sc) / SCALE_NAT
      let L : ℝ := ∑ j ∈ Finset.range 32, |((cLit j : Int) : ℝ)| / S_REAL
      let B : ℂ := ∑ j ∈ Finset.range 32, (((cLit j : Int) : ℂ) / S_REAL) * u ^ j
      ‖toCU rx ry - B‖ ≤ 2 / S_REAL + L * (32 * (e0 + 3 / S_REAL)) := by
    intro cProj cLit sc dx dy hsc hcMatch hdx hdy hL1 rx ry L B
    set Bapprox : ℂ := ∑ i ∈ Finset.range 32,
      (((cLit (31 - i) : Int) : ℂ) / S_REAL) * toCU (pows.getD i (0, 0)).1 (pows.getD i (0, 0)).2
    have hB_rev : B = ∑ i ∈ Finset.range 32, (((cLit (31 - i) : Int) : ℂ) / S_REAL) * u ^ (31 - i) := by
      dsimp only [B]
      refine Finset.sum_bij (fun j _ => 31 - j)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j1 hj1 j2 hj2 h => by have := Finset.mem_range.mp hj1; have := Finset.mem_range.mp hj2; omega)
        (fun i hi => ⟨31 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), by have := Finset.mem_range.mp hi; omega⟩)
        (fun j hj => by have := Finset.mem_range.mp hj; rw [show 31 - (31 - j) = j by omega])
    have hL_rev : L = ∑ i ∈ Finset.range 32, |((cLit (31 - i) : Int) : ℝ)| / S_REAL := by
      dsimp only [L]
      refine Finset.sum_bij (fun j _ => 31 - j)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j1 hj1 j2 hj2 h => by have := Finset.mem_range.mp hj1; have := Finset.mem_range.mp hj2; omega)
        (fun i hi => ⟨31 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), by have := Finset.mem_range.mp hi; omega⟩)
        (fun j hj => by have := Finset.mem_range.mp hj; rw [show 31 - (31 - j) = j by omega])
    have hBapp_err : ‖Bapprox - B‖ ≤ L * (32 * (e0 + 3 / S_REAL)) := by
      rw [hB_rev, hL_rev, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i hi => ?_)
      have hi32 := Finset.mem_range.mp hi
      rw [← mul_sub, norm_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS]
      have h1 := hpows i hi32
      have h31 : ((31 - i : Nat) : ℝ) ≤ 32 := by exact_mod_cast (show 31 - i ≤ 32 by omega)
      have h2 : ((31 - i : Nat) : ℝ) * (e0 + 3 / S_REAL) ≤ 32 * (e0 + 3 / S_REAL) :=
        mul_le_mul_of_nonneg_right h31 (by positivity)
      exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)
    have hB_norm : ‖B‖ ≤ 106 / 100 := by
      refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun j _ => ?_) hL1)
      rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg u) hu1)
    have hBapp_norm : ‖Bapprox‖ ≤ 11 / 10 := by
      have htri := norm_add_le (Bapprox - B) B
      rw [sub_add_cancel] at htri
      have h1 : L * (32 * (e0 + 3 / S_REAL)) ≤ 1 / 100 := by
        have h2 : 32 * (e0 + 3 / S_REAL) ≤ 32 * (3203 / S_REAL) := by linarith [show 3200 / S_REAL + 3 / S_REAL = 3203 / S_REAL by ring]
        have h3 : 32 * (3203 / S_REAL) ≤ 1 / 200 := by rw [S_REAL_eq]; norm_num
        nlinarith [show 0 ≤ L by dsimp only [L]; positivity]
      linarith
    have hsum_zip : ∀ (pProj : Nat × Nat → Nat) (sp : Nat) (dz : Nat),
        (pows.map pProj).sum = sp →
        (dz : Int) = (List.zipWith (fun c p => (cProj c : Int) * (pProj p : Int)) ch pows).sum →
        (List.zipWith (fun c p => ((cProj c : Int) - (C_OFF : Int)) * ((pProj p : Int) - (U_OFF : Int))) ch pows).sum =
          (dz : Int) + 32 * (C_OFF : Int) * (U_OFF : Int) - (C_OFF : Int) * (sp : Int) - (U_OFF : Int) * (sc : Int) := by
      intro pProj sp dz hsp hdz
      have hzw := zipWith_shift_sum (ch.map cProj) (pows.map pProj) (by simp [hclen, hplen])
      have hmap1 : List.zipWith (fun (c p : Nat) => ((c : Int) - (C_OFF : Int)) * ((p : Int) - (U_OFF : Int)))
          (ch.map cProj) (pows.map pProj) =
          List.zipWith (fun c p => ((cProj c : Int) - (C_OFF : Int)) * ((pProj p : Int) - (U_OFF : Int))) ch pows := by
        rw [List.zipWith_map_left, List.zipWith_map_right]
      have hmap2 : List.zipWith (fun (c p : Nat) => (c : Int) * (p : Int)) (ch.map cProj) (pows.map pProj) =
          List.zipWith (fun c p => (cProj c : Int) * (pProj p : Int)) ch pows := by
        rw [List.zipWith_map_left, List.zipWith_map_right]
      rw [hmap1, hmap2, List.length_map, hclen, hsc, hsp, ← hdz] at hzw; exact hzw
    have hzip_fin : ∀ (f : Nat × Nat → Nat × Nat → Int),
        (List.zipWith f ch pows).sum = ∑ i ∈ Finset.range 32, f (ch.getD i (0, 0)) (pows.getD i (0, 0)) := by
      intro f
      have hlen_z : (List.zipWith f ch pows).length = 32 := by simp [hclen, hplen]
      have hof : List.ofFn (fun i : Fin 32 => f (ch.getD i.1 (0, 0)) (pows.getD i.1 (0, 0))) = List.zipWith f ch pows := by
        apply List.ext_getElem (by simp [hlen_z])
        intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_zipWith]
        have hi_ch : i < ch.length := by omega
        have hi_pw : i < pows.length := by omega
        simp [List.getD_eq_getElem?_getD, hi_ch, hi_pw]
      rw [← hof, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun i => f (ch.getD i (0, 0)) (pows.getD i (0, 0))) 32]
    have hre_id : ((dx : ℝ) + 32 * (C_OFF : ℝ) * (U_OFF : ℝ) + 2 * (S_REAL * S_REAL) -
        (C_OFF : ℝ) * (spx : ℝ) - (U_OFF : ℝ) * (sc : ℝ)) = (Bapprox.re + 2) * (S_REAL * S_REAL) := by
      have hz := hsum_zip Prod.fst spx dx hspx hdx
      rw [hzip_fin] at hz
      have hzR : ((∑ i ∈ Finset.range 32,
          ((cProj (ch.getD i (0, 0)) : Int) - (C_OFF : Int)) * (((pows.getD i (0, 0)).1 : Int) - (U_OFF : Int)) : Int) : ℝ) =
          (dx : ℝ) + 32 * (C_OFF : ℝ) * (U_OFF : ℝ) - (C_OFF : ℝ) * (spx : ℝ) - (U_OFF : ℝ) * (sc : ℝ) := by
        have h := congrArg (Int.cast (R := ℝ)) hz
        simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h
      have hBre : Bapprox.re * (S_REAL * S_REAL) =
          ((∑ i ∈ Finset.range 32,
            ((cProj (ch.getD i (0, 0)) : Int) - (C_OFF : Int)) * (((pows.getD i (0, 0)).1 : Int) - (U_OFF : Int)) : Int) : ℝ) := by
        dsimp only [Bapprox]
        rw [Complex.re_sum, Finset.sum_mul, Int.cast_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi32 := Finset.mem_range.mp hi
        have hm := hcMatch i hi32
        simp only [Int.ofNat_eq_natCast] at hm
        have hre_c : ((((cLit (31 - i) : Int) : ℂ) / S_REAL) * toCU (pows.getD i (0, 0)).1 (pows.getD i (0, 0)).2).re =
            ((cLit (31 - i) : ℝ) / S_REAL) * ((((pows.getD i (0, 0)).1 : ℝ) - (U_OFF : ℝ)) / S_REAL) := by
          rw [Complex.mul_re, toCU_re, toCU_im]
          have : ((((cLit (31 - i) : Int) : ℂ) / S_REAL)).re = (cLit (31 - i) : ℝ) / S_REAL ∧
                 ((((cLit (31 - i) : Int) : ℂ) / S_REAL)).im = 0 := by
            have hof : (((cLit (31 - i) : Int) : ℂ) / S_REAL) = (((cLit (31 - i) : ℝ) / S_REAL : ℝ) : ℂ) := by push_cast; rfl
            rw [hof]; exact ⟨rfl, rfl⟩
          rw [this.1, this.2]; ring
        rw [hre_c, ← hm]; push_cast; field_simp [hS.ne']
      linarith
    have him_id : ((dy : ℝ) + 32 * (C_OFF : ℝ) * (U_OFF : ℝ) + 2 * (S_REAL * S_REAL) -
        (C_OFF : ℝ) * (spy : ℝ) - (U_OFF : ℝ) * (sc : ℝ)) = (Bapprox.im + 2) * (S_REAL * S_REAL) := by
      have hz := hsum_zip Prod.snd spy dy hspy hdy
      rw [hzip_fin] at hz
      have hzR : ((∑ i ∈ Finset.range 32,
          ((cProj (ch.getD i (0, 0)) : Int) - (C_OFF : Int)) * (((pows.getD i (0, 0)).2 : Int) - (U_OFF : Int)) : Int) : ℝ) =
          (dy : ℝ) + 32 * (C_OFF : ℝ) * (U_OFF : ℝ) - (C_OFF : ℝ) * (spy : ℝ) - (U_OFF : ℝ) * (sc : ℝ) := by
        have h := congrArg (Int.cast (R := ℝ)) hz
        simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h
      have hBim : Bapprox.im * (S_REAL * S_REAL) =
          ((∑ i ∈ Finset.range 32,
            ((cProj (ch.getD i (0, 0)) : Int) - (C_OFF : Int)) * (((pows.getD i (0, 0)).2 : Int) - (U_OFF : Int)) : Int) : ℝ) := by
        dsimp only [Bapprox]
        rw [Complex.im_sum, Finset.sum_mul, Int.cast_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi32 := Finset.mem_range.mp hi
        have hm := hcMatch i hi32
        simp only [Int.ofNat_eq_natCast] at hm
        have him_c : ((((cLit (31 - i) : Int) : ℂ) / S_REAL) * toCU (pows.getD i (0, 0)).1 (pows.getD i (0, 0)).2).im =
            ((cLit (31 - i) : ℝ) / S_REAL) * ((((pows.getD i (0, 0)).2 : ℝ) - (U_OFF : ℝ)) / S_REAL) := by
          rw [Complex.mul_im, toCU_re, toCU_im]
          have : ((((cLit (31 - i) : Int) : ℂ) / S_REAL)).re = (cLit (31 - i) : ℝ) / S_REAL ∧
                 ((((cLit (31 - i) : Int) : ℂ) / S_REAL)).im = 0 := by
            have hof : (((cLit (31 - i) : Int) : ℂ) / S_REAL) = (((cLit (31 - i) : ℝ) / S_REAL : ℝ) : ℂ) := by push_cast; rfl
            rw [hof]; exact ⟨rfl, rfl⟩
          rw [this.1, this.2]; ring
        rw [him_c, ← hm]; push_cast; field_simp [hS.ne']
      linarith
    have hnx_ge : C_OFF * spx + U_OFF * sc ≤ dx + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT := by
      have hre := le_trans (Complex.abs_re_le_norm _) hBapp_norm
      have hR : (0 : ℝ) ≤ (dx : ℝ) + 32 * (C_OFF : ℝ) * (U_OFF : ℝ) + 2 * (S_REAL * S_REAL) -
          (C_OFF : ℝ) * (spx : ℝ) - (U_OFF : ℝ) * (sc : ℝ) := by
        rw [hre_id]; nlinarith [(abs_le.mp hre).1, sq_nonneg S_REAL]
      have hSn : (SCALE_NAT : ℝ) = S_REAL := rfl
      exact_mod_cast (show (C_OFF : ℝ) * (spx : ℝ) + (U_OFF : ℝ) * (sc : ℝ) ≤
        (dx : ℝ) + 32 * (C_OFF : ℝ) * (U_OFF : ℝ) + 2 * (SCALE_NAT : ℝ) * (SCALE_NAT : ℝ) by rw [hSn]; linarith)
    have hny_ge : C_OFF * spy + U_OFF * sc ≤ dy + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT := by
      have him := le_trans (Complex.abs_im_le_norm _) hBapp_norm
      have hR : (0 : ℝ) ≤ (dy : ℝ) + 32 * (C_OFF : ℝ) * (U_OFF : ℝ) + 2 * (S_REAL * S_REAL) -
          (C_OFF : ℝ) * (spy : ℝ) - (U_OFF : ℝ) * (sc : ℝ) := by
        rw [him_id]; nlinarith [(abs_le.mp him).1, sq_nonneg S_REAL]
      have hSn : (SCALE_NAT : ℝ) = S_REAL := rfl
      exact_mod_cast (show (C_OFF : ℝ) * (spy : ℝ) + (U_OFF : ℝ) * (sc : ℝ) ≤
        (dy : ℝ) + 32 * (C_OFF : ℝ) * (U_OFF : ℝ) + 2 * (SCALE_NAT : ℝ) * (SCALE_NAT : ℝ) by rw [hSn]; linarith)
    have hsub_x : dx + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spx - U_OFF * sc =
        dx + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - (C_OFF * spx + U_OFF * sc) := by omega
    have hsub_y : dy + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - C_OFF * spy - U_OFF * sc =
        dy + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - (C_OFF * spy + U_OFF * sc) := by omega
    have hdiv_err : ‖toCU rx ry - Bapprox‖ ≤ 2 / S_REAL := by
      have hre_e : |(toCU rx ry - Bapprox).re| ≤ 1 / S_REAL := by
        rw [Complex.sub_re, toCU_re, sub_div]
        let nx := dx + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - (C_OFF * spx + U_OFF * sc)
        have hrx_eq : rx = nx / SCALE_NAT := by dsimp only [rx, nx]; rw [hsub_x]
        have hnxR : (nx : ℝ) = (Bapprox.re + 2) * (S_REAL * S_REAL) := by
          dsimp only [nx]; rw [Nat.cast_sub hnx_ge]; push_cast
          have hSn : (SCALE_NAT : ℝ) = S_REAL := rfl
          rw [hSn, ← hre_id]; ring
        have heq : ((rx : ℝ) / S_REAL - (U_OFF : ℝ) / S_REAL) - Bapprox.re =
            ((nx / SCALE_NAT : Nat) : ℝ) / S_REAL - (nx : ℝ) / (S_REAL * S_REAL) := by
          rw [hrx_eq, hnxR, hU_eq]; field_simp [hS.ne']; ring
        rw [heq]; exact nat_div_scale_err nx
      have him_e : |(toCU rx ry - Bapprox).im| ≤ 1 / S_REAL := by
        rw [Complex.sub_im, toCU_im, sub_div]
        let ny := dy + 32 * C_OFF * U_OFF + 2 * SCALE_NAT * SCALE_NAT - (C_OFF * spy + U_OFF * sc)
        have hry_eq : ry = ny / SCALE_NAT := by dsimp only [ry, ny]; rw [hsub_y]
        have hnyR : (ny : ℝ) = (Bapprox.im + 2) * (S_REAL * S_REAL) := by
          dsimp only [ny]; rw [Nat.cast_sub hny_ge]; push_cast
          have hSn : (SCALE_NAT : ℝ) = S_REAL := rfl
          rw [hSn, ← him_id]; ring
        have heq : ((ry : ℝ) / S_REAL - (U_OFF : ℝ) / S_REAL) - Bapprox.im =
            ((ny / SCALE_NAT : Nat) : ℝ) / S_REAL - (ny : ℝ) / (S_REAL * S_REAL) := by
          rw [hry_eq, hnyR, hU_eq]; field_simp [hS.ne']; ring
        rw [heq]; exact nat_div_scale_err ny
      exact le_trans (Complex.norm_le_abs_re_add_abs_im _) (by linarith [show 1 / S_REAL + 1 / S_REAL = 2 / S_REAL by ring])
    have htri := norm_add_le (toCU rx ry - Bapprox) (Bapprox - B)
    rw [sub_add_sub_cancel] at htri; linarith
  constructor
  · exact hchan Prod.fst (fun j => DyadicVec.get 12 aVal52Lit (32 * b + j)) sv dot.1 dot.2.1
      hcsv (fun i hi => (hcget i hi).1) (by simpa using hdot.1) (by simpa using hdot.2.1) hLv_le
  · exact hchan Prod.snd (fun j => DyadicVec.get 12 aDer52Lit (32 * b + j)) sd dot.2.2.1 dot.2.2.2
      hcsd (fun i hi => (hcget i hi).2) (by simpa using hdot.2.2.1) (by simpa using hdot.2.2.2) hLd_le

end ZhangZagierC82a
