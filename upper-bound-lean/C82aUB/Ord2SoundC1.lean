module

public import C82aUB.Ord2SoundB2


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex


theorem pos_neg_mag_natAbs {p n d : Nat} (hd : 0 < d) :
    (if p ≥ n then ((p - n) * S_NAT) / d else ((n - p) * S_NAT + d - 1) / d) =
    (divFloorInt (((p : Int) - (n : Int)) * S_INT) d).natAbs := by
  have heq := pos_neg_divFloor_eq (p := p) (n := n) hd
  split_ifs with hge
  · simp only [hge, ↓reduceIte] at heq; rw [← heq]; rfl
  · simp only [hge, ↓reduceIte] at heq; rw [← heq, Int.natAbs_neg]; rfl

theorem pos_neg_div2Floor_eq (p n : Nat) :
    (if p ≥ n then Int.ofNat ((p - n) / 2) else -Int.ofNat ((n - p + 1) / 2)) =
    divFloorInt ((p : Int) - (n : Int)) 2 := by
  unfold divFloorInt
  split_ifs with hge
  · have hsub : (p : Int) - (n : Int) = Int.ofNat (p - n) := by simp only [Int.ofNat_eq_natCast]; omega
    rw [hsub]
  · set m := n - p - 1
    have hsub : (p : Int) - (n : Int) = Int.negSucc m := by rw [Int.negSucc_eq]; omega
    rw [hsub]; dsimp only; rw [Int.negSucc_eq]
    have hdiv : m / 2 + 1 = (n - p + 1) / 2 := by omega
    simp only [Int.ofNat_eq_natCast]; omega

theorem pos_neg_div2Ceil_eq (p n : Nat) :
    (if p ≥ n then Int.ofNat ((p - n + 1) / 2) else -Int.ofNat ((n - p) / 2)) =
    divCeilInt ((p : Int) - (n : Int)) 2 := by
  unfold divCeilInt
  have hneg : -((p : Int) - (n : Int)) = (n : Int) - (p : Int) := by ring
  rw [hneg, ← pos_neg_div2Floor_eq n p]
  by_cases hgt : p > n
  · have h1 : p ≥ n := by omega
    have h2 : ¬ (n ≥ p) := by omega
    simp only [h1, h2, ↓reduceIte, neg_neg]
  · by_cases heq : p = n
    · subst heq; simp
    · have h1 : ¬ (p ≥ n) := by omega
      have h2 : n ≥ p := by omega
      simp only [h1, h2, ↓reduceIte]

theorem absDiff_eq_natAbs_of_sub {a c : Nat} {x : Int} (h : (a : Int) - (c : Int) = x) :
    (if a ≥ c then a - c else c - a) = x.natAbs := by
  rw [← h]; exact natAbs_sub_eq_absDiff a c

theorem absDiff_eq_natAbs_of_sub_rev {a c : Nat} {x : Int} (h : (c : Int) - (a : Int) = x) :
    (if a ≥ c then a - c else c - a) = x.natAbs := by
  have h1 : (a : Int) - (c : Int) = -x := by omega
  rw [absDiff_eq_natAbs_of_sub h1, Int.natAbs_neg]

theorem factor_ptMin_bound {fval : ℂ} {f0x f0y : Int} {ef0 drop : Nat}
    (happrox : ‖fval - toC (f0x, f0y)‖ ≤ ((ef0 + drop : Nat) : ℝ) / S_REAL)
    (hlt :
      let ax := f0x.natAbs; let ay := f0y.natAbs
      let a0Norm := (12 * (if ax ≥ ay then ax else ay) + 5 * (if ax ≥ ay then ay else ax)) / 13
      drop < a0Norm - ef0) :
    let ax := f0x.natAbs; let ay := f0y.natAbs
    let a0Norm := (12 * (if ax ≥ ay then ax else ay) + 5 * (if ax ≥ ay then ay else ax)) / 13
    let ptMin := (a0Norm - ef0) - drop
    0 < ptMin * ptMin ∧ fval ≠ 0 ∧ (((ptMin * ptMin : Nat) : ℝ) / S_REAL ^ 2) ≤ ‖fval‖ ^ 2 := by
  intro ax ay a0Norm ptMin
  dsimp only [ax, ay, a0Norm] at hlt ⊢
  have hSpos := S_REAL_pos
  have ha0 := a0Norm_div_S_le_norm_toC f0x f0y
  have htri : ‖toC (f0x, f0y)‖ - ‖fval - toC (f0x, f0y)‖ ≤ ‖fval‖ := by
    have := norm_sub_norm_le (toC (f0x, f0y)) (toC (f0x, f0y) - fval)
    rw [sub_sub_cancel, norm_sub_rev] at this; exact this
  have hsub : (ptMin : ℝ) = (a0Norm : ℝ) - (ef0 : ℝ) - (drop : ℝ) := by
    have h1 : ef0 + drop ≤ a0Norm := by dsimp only [ax, ay, a0Norm]; omega
    have h2 : ptMin = a0Norm - (ef0 + drop) := by dsimp only [ptMin, ax, ay, a0Norm]; omega
    rw [h2, Nat.cast_sub h1, Nat.cast_add]; ring
  have hpt_nat_pos : 0 < ptMin := by dsimp only [ptMin, ax, ay, a0Norm]; omega
  have hpt_pos : (0 : ℝ) < (ptMin : ℝ) / S_REAL := div_pos (Nat.cast_pos.mpr hpt_nat_pos) hSpos
  have hle : (ptMin : ℝ) / S_REAL ≤ ‖fval‖ := by
    rw [hsub]; push_cast at happrox
    have : ((a0Norm : ℝ) - (ef0 : ℝ) - (drop : ℝ)) / S_REAL =
        (a0Norm : ℝ) / S_REAL - ((ef0 : ℝ) + (drop : ℝ)) / S_REAL := by ring
    linarith
  have hf_ne : fval ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hpt_pos hle)
  refine ⟨Nat.mul_pos hpt_nat_pos hpt_nat_pos, hf_ne, ?_⟩
  have hsq : ((ptMin : ℝ) / S_REAL) ^ 2 ≤ ‖fval‖ ^ 2 := pow_le_pow_left₀ hpt_pos.le hle 2
  push_cast; rw [div_pow, sq] at hsq; exact hsq

theorem factor_ptMax_bound {fval : ℂ} {f0x f0y : Int} {ef0 drop : Nat}
    (happrox : ‖fval - toC (f0x, f0y)‖ ≤ ((ef0 + drop : Nat) : ℝ) / S_REAL) :
    let ax := f0x.natAbs; let ay := f0y.natAbs
    let a0Hi := if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2
    let ptMax := a0Hi + ef0 + drop + 1
    0 < ptMax * ptMax ∧ ‖fval‖ ^ 2 ≤ (((ptMax * ptMax : Nat) : ℝ) / S_REAL ^ 2) := by
  intro ax ay a0Hi ptMax
  have hSpos := S_REAL_pos
  have ha0 := norm_toC_le_alpha_max_beta_min f0x f0y
  have htri : ‖fval‖ ≤ ‖toC (f0x, f0y)‖ + ‖fval - toC (f0x, f0y)‖ := by
    have := norm_add_le (toC (f0x, f0y)) (fval - toC (f0x, f0y))
    simpa [add_sub_cancel] using this
  have hle : ‖fval‖ ≤ (ptMax : ℝ) / S_REAL := by
    dsimp only [ptMax]; push_cast at happrox ⊢
    have h1 : ((a0Hi : ℝ) + (ef0 : ℝ) + (drop : ℝ) + 1) / S_REAL =
        (a0Hi : ℝ) / S_REAL + ((ef0 : ℝ) + (drop : ℝ)) / S_REAL + 1 / S_REAL := by ring
    linarith [show (0 : ℝ) < 1 / S_REAL by positivity]
  have hpt_pos : 0 < ptMax := by dsimp only [ptMax]; omega
  refine ⟨Nat.mul_pos hpt_pos hpt_pos, ?_⟩
  have hsq : ‖fval‖ ^ 2 ≤ ((ptMax : ℝ) / S_REAL) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [div_pow, show (ptMax : ℝ) ^ 2 = (ptMax : ℝ) * (ptMax : ℝ) by ring] at hsq
  push_cast; exact hsq

theorem log_le_to_sq_exp {nsq : Nat} (hnsq : 0 < nsq) {x E : ℝ} (hx : 0 < x)
    (h : (1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2) + E ≤ Real.log x) :
    ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * E) ≤ x ^ 2 := by
  have hnsqR : (0 : ℝ) < (nsq : ℝ) / S_REAL ^ 2 := div_pos (Nat.cast_pos.mpr hnsq) (sq_pos_of_pos S_REAL_pos)
  rw [← Real.exp_log hnsqR, ← Real.exp_add, ← Real.exp_log (sq_pos_of_pos hx), Real.log_pow]
  apply Real.exp_le_exp.mpr; push_cast; linarith

theorem sq_le_of_log_le {nsq : Nat} (hnsq : 0 < nsq) {x E : ℝ} (hx : 0 < x)
    (h : Real.log x ≤ (1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2) + E) :
    x ^ 2 ≤ ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * E) := by
  have hnsqR : (0 : ℝ) < (nsq : ℝ) / S_REAL ^ 2 := div_pos (Nat.cast_pos.mpr hnsq) (sq_pos_of_pos S_REAL_pos)
  rw [← Real.exp_log hnsqR, ← Real.exp_add, ← Real.exp_log (sq_pos_of_pos hx), Real.log_pow]
  apply Real.exp_le_exp.mpr; push_cast; linarith

theorem prod_step_scale (prod kVal cnt : Nat) :
    (((prod * kVal : Nat) : ℝ) / S_REAL ^ (2 * (cnt + 1))) =
      ((prod : ℝ) / S_REAL ^ (2 * cnt)) * ((kVal : ℝ) / S_REAL ^ 2) := by
  have hS := S_REAL_pos.ne'
  rw [Nat.cast_mul, show 2 * (cnt + 1) = 2 * cnt + 2 by ring, pow_add]; field_simp [hS]

theorem a0Norm_pos_of_gt_64 {ax ay ef0 : Nat} (h : ¬ (if ax ≥ ay then ax else ay) ≤ ef0 + 64) :
    0 < (12 * (if ax ≥ ay then ax else ay) + 5 * (if ax ≥ ay then ay else ax)) / 13 ∧
    0 < ax * ax + ay * ay := by
  split_ifs at h ⊢ with hge
  · exact ⟨by omega, by nlinarith⟩
  · exact ⟨by omega, by nlinarith⟩

theorem chain_lower_exp {L1 A C B D E1 E2 : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hrec : L1 ≤ (A * C) * Real.exp (2 * (E1 + E2)) * D)
    (hstep : C * Real.exp (2 * E2) ≤ B) :
    L1 ≤ A * Real.exp (2 * E1) * (B * D) := by
  have h1 : (A * C) * Real.exp (2 * (E1 + E2)) ≤ A * Real.exp (2 * E1) * B := by
    rw [show 2 * (E1 + E2) = 2 * E1 + 2 * E2 by ring, Real.exp_add]
    have hm := mul_le_mul_of_nonneg_left hstep (mul_nonneg hA (Real.exp_pos (2 * E1)).le)
    linarith [show A * Real.exp (2 * E1) * (C * Real.exp (2 * E2)) = (A * C) * (Real.exp (2 * E1) * Real.exp (2 * E2)) by ring]
  have h2 := mul_le_mul_of_nonneg_right h1 hD
  linarith [show (A * Real.exp (2 * E1) * B) * D = A * Real.exp (2 * E1) * (B * D) by ring]

theorem chain_upper_prod {R1 A B C D E1 E2 : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hstep : B ≤ C * Real.exp (2 * E2))
    (hrec : D * (A * C * Real.exp (2 * (E1 + E2))) ≤ R1) :
    (B * D) * (A * Real.exp (2 * E1)) ≤ R1 := by
  have h1 : B * (A * Real.exp (2 * E1)) ≤ A * C * Real.exp (2 * (E1 + E2)) := by
    rw [show 2 * (E1 + E2) = 2 * E1 + 2 * E2 by ring, Real.exp_add]
    have hm := mul_le_mul_of_nonneg_right hstep (mul_nonneg hA (Real.exp_pos (2 * E1)).le)
    linarith [show (C * Real.exp (2 * E2)) * (A * Real.exp (2 * E1)) = A * C * (Real.exp (2 * E1) * Real.exp (2 * E2)) by ring]
  have h2 := mul_le_mul_of_nonneg_left h1 hD
  linarith [show D * (B * (A * Real.exp (2 * E1))) = (B * D) * (A * Real.exp (2 * E1)) by ring]

theorem list_sq_prod_nonneg {α : Type*} (l : List α) (f : α → ℂ) :
    0 ≤ (l.map (fun x => ‖f x‖ ^ 2)).prod :=
  List.prod_nonneg (fun _ hy => by rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; positivity)

theorem sq_norm_list_prod {α : Type*} (l : List α) (f : α → ℂ) :
    ‖(l.map f).prod‖ ^ 2 = (l.map (fun x => ‖f x‖ ^ 2)).prod := by
  induction l with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.prod_cons, norm_mul, mul_pow, ih]


theorem evalDenChunkO1Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hrHi_lt : rHi < S_NAT)
    (qs : List (Int × Int)) (alphas : List (Int × Int))
    (halign : checkDenAlign52 alphas qs = true)
    (hbounds : qs.all (fun uv => uv.1.natAbs ≤ 6 * S_NAT && uv.2.natAbs ≤ 8 * S_NAT) = true)
    (prod cnt dSum q1p q1n ptS : Nat) (hprod0 : 0 < prod)
    {prod' cnt' dSum' q1p' q1n' ptS' : Nat}
    (heval :
      let zp := buildZPowers52 k d
      let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
      let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
      let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
      let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
      evalDenChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S
        (qs.map mkQFactorNat) prod cnt dSum q1p q1n ptS =
        some (prod', cnt', dSum', q1p', q1n', ptS')) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < prod' ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ p ∈ alphas, denQuadExact p w ≠ 0) ∧
      ((prod' : ℝ) / S_REAL ^ (2 * cnt')) *
        Real.exp (2 * (-(dSum' : ℝ) / S_REAL + (((q1p' : Int) - (q1n' : Int) : Int) : ℝ) / S_REAL * s)) ≤
      ((prod : ℝ) / S_REAL ^ (2 * cnt)) *
        Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)) *
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod ∧
      ((prod' : ℝ) / S_REAL ^ (2 * cnt')) * Real.exp (2 * (-(ptS' : ℝ) / S_REAL)) ≤
      ((prod : ℝ) / S_REAL ^ (2 * cnt)) * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod := by
  intro tm
  have hzp := zpowers_abs_le hk
  induction qs generalizing alphas prod cnt dSum q1p q1n ptS with
  | nil =>
    cases alphas with
    | cons _ _ => simp [checkDenAlign52] at halign
    | nil =>
      simp only [List.map_nil, evalDenChunkO1Nat, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hprod0, fun _ _ => ⟨fun _ h => (List.not_mem_nil h).elim, by simp, by simp⟩⟩
  | cons uv rest ih =>
    cases alphas with
    | nil => simp [checkDenAlign52] at halign
    | cons al arest =>
      rcases uv with ⟨u, v⟩; rcases al with ⟨ar, ai⟩
      have halign_pair : alphaToUV52 ar ai = some (u, v) ∧ checkDenAlign52 arest rest = true := by
        cases h : alphaToUV52 ar ai with
        | none => simp [checkDenAlign52, h] at halign
        | some p =>
          rcases p with ⟨u', v'⟩
          simp only [checkDenAlign52, h, Bool.and_eq_true, beq_iff_eq] at halign
          rcases halign with ⟨⟨rfl, rfl⟩, hr'⟩; exact ⟨rfl, hr'⟩
      rcases halign_pair with ⟨halign_eq, halign_rest⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbounds
      rcases hbounds with ⟨⟨huB, hvB⟩, hbounds_rest⟩
      rcases alphaToUV52_err halign_eq with ⟨huR, hvR⟩
      rcases quad_shifted_eq huB hvB hzp.1 hzp.2.1 hzp.2.2.1 hzp.2.2.2.1
        hzp.2.2.2.2.1 hzp.2.2.2.2.2.1 hzp.2.2.2.2.2.2.1 hzp.2.2.2.2.2.2.2 with
        ⟨hf0x, hf0y, hf1x, hf1y, _, _, hdot1, _, _⟩
      set zp := buildZPowers52 k d; set q := mkQFactorNat (u, v); set omU := S_INT - u
      set z1x := (zp.z1x + TWO_S_INT).toNat; set z1y := (zp.z1y + TWO_S_INT).toNat
      set z2x := (zp.z2x + TWO_S_INT).toNat; set z2y := (zp.z2y + TWO_S_INT).toNat
      set z3x := (zp.z3x + TWO_S_INT).toNat; set z3y := (zp.z3y + TWO_S_INT).toNat
      set z4x := (zp.z4x + TWO_S_INT).toNat; set z4y := (zp.z4y + TWO_S_INT).toNat
      set ux := (q.uOff * z1x) / S_NAT + MUL_BASE - 2 * q.uOff - U_MULT * z1x
      set uy := (q.uOff * z1y) / S_NAT + MUL_BASE - 2 * q.uOff - U_MULT * z1y
      set ox := (q.omOff * z2x) / S_NAT + MUL_BASE - 2 * q.omOff - U_MULT * z2x
      set oy := (q.omOff * z2y) / S_NAT + MUL_BASE - 2 * q.omOff - U_MULT * z2y
      set f0x := q.vOff + ux + ox + z4x + FOUR_S_NAT - 2 * z3x
      set f0y := V_OFF + uy + oy + z4y + FOUR_S_NAT - 2 * z3y
      set g1x := uy + 2 * oy + 4 * z4y + 24 * S_NAT - 6 * z3y
      set g1y := ux + 2 * ox + 4 * z4x + 24 * S_NAT - 6 * z3x
      set f0xi := v + mulF u zp.z1x + mulF omU zp.z2x - 2 * zp.z3x + zp.z4x
      set f0yi := mulF u zp.z1y + mulF omU zp.z2y - 2 * zp.z3y + zp.z4y
      set f1xi := -(mulF u zp.z1y + 2 * mulF omU zp.z2y - 6 * zp.z3y + 4 * zp.z4y)
      set f1yi := mulF u zp.z1x + 2 * mulF omU zp.z2x - 6 * zp.z3x + 4 * zp.z4x
      have hax := absDiff_eq_natAbs_of_sub hf0x
      have hay := absDiff_eq_natAbs_of_sub hf0y
      have haf1x := absDiff_eq_natAbs_of_sub_rev hf1x
      have haf1y := absDiff_eq_natAbs_of_sub hf1y
      simp only [List.map_cons, evalDenChunkO1Nat, bNat_eq] at heval
      rw [hax, hay] at heval
      set ax := f0xi.natAbs; set ay := f0yi.natAbs
      set a0Linf := if ax ≥ ay then ax else ay
      have hq_fold : mkQFactorNat (u, v) = q := rfl
      simp only [hq_fold] at heval
      by_cases hlow : a0Linf ≤ q.ef0 + 64
      · simp only [hlow, ↓reduceIte] at heval; cases heval
      simp only [hlow, ↓reduceIte] at heval
      rcases a0Norm_pos_of_gt_64 hlow with ⟨ha0_pos, hnsq_pos⟩
      rw [haf1x, haf1y] at heval
      set nsq := ax * ax + ay * ay
      set a0Norm := (12 * a0Linf + 5 * (if ax ≥ ay then ay else ax)) / 13
      set f1N := if f1xi.natAbs ≥ f1yi.natAbs then f1xi.natAbs + (f1yi.natAbs + 1) / 2
                 else f1yi.natAbs + (f1xi.natAbs + 1) / 2
      set errNum := q.ef0 + (2 * q.ef1 * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT
      set eU := (errNum * S_NAT + a0Norm - 1) / a0Norm
      set rho := (f1N * rHi + a0Norm - 1) / a0Norm + eU + 4
      have hqa := quad_approx_err_o1 hk hr0 hr hr2 huR hvR
      by_cases hrho : rho < RHO_MAX
      · simp only [hrho, ↓reduceIte] at heval
        set dl := (rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho)) + eU + 4
        set q1x := divFloorInt ((f1xi * f0xi + f1yi * f0yi) * S_INT) nsq
        have hstep : ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
            denQuadExact (ar, ai) w ≠ 0 ∧
            ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * (-(dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s)) ≤
              ‖denQuadExact (ar, ai) w‖ ^ 2 ∧
            ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * (-((dl + rho : Nat) : ℝ) / S_REAL)) ≤
              ‖denQuadExact (ar, ai) w‖ ^ 2 := by
          intro s hs w
          have h1 := (hqa s hs).1; rw [← denQuadExact_eq_quad (ar, ai) w] at h1
          rcases factor_o1_step hs hr hrHi_lt h1 ha0_pos hrho with ⟨hne, hlin, hpt⟩
          have hpos := norm_pos_iff.mpr hne
          exact ⟨hne,
            log_le_to_sq_exp hnsq_pos hpos (by have := (abs_le.mp hlin).1; rw [neg_div]; linarith),
            log_le_to_sq_exp hnsq_pos hpos (by have := (abs_le.mp hpt).1; rw [neg_div]; linarith)⟩
        set p1x := g1y * f0y + g1x * F0_OFF + f0x * F1_OFF
        set n1x := g1x * f0x + g1y * F0_OFF + f0y * F1_OFF
        by_cases hge : p1x ≥ n1x
        · simp only [hge, ↓reduceIte] at heval
          set q1m := ((p1x - n1x) * S_NAT) / nsq
          have hq1_eq : (q1m : Int) = q1x := by
            have := pos_neg_divFloor_eq (p := p1x) (n := n1x) hnsq_pos
            simp only [hge, ↓reduceIte, Int.ofNat_eq_natCast] at this; rw [hdot1] at this; exact this
          rcases ih arest halign_rest hbounds_rest (prod * nsq) (cnt + 1) (dSum + dl) (q1p + q1m) q1n (ptS + dl + rho)
            (Nat.mul_pos hprod0 hnsq_pos) heval with ⟨hpr', hrec⟩
          refine ⟨hpr', fun s hs => ?_⟩
          rcases hstep s hs with ⟨hneA, hlinA, hptA⟩
          rcases hrec s hs with ⟨hneR, hlinR, hptR⟩
          refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hneA) (hneR p), ?_, ?_⟩
          · simp only [List.map_cons, List.prod_cons]
            rw [prod_step_scale] at hlinR
            have hE : -((dSum + dl : Nat) : ℝ) / S_REAL + (((q1p + q1m : Nat) - (q1n : Int) : Int) : ℝ) / S_REAL * s =
                (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s) +
                (-(dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s) := by
              have hqR : ((q1m : Nat) : ℝ) = (q1x : ℝ) := by exact_mod_cast hq1_eq
              push_cast; rw [hqR]; ring
            rw [hE] at hlinR
            exact chain_lower_exp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg arest _) hlinR hlinA
          · simp only [List.map_cons, List.prod_cons]
            rw [prod_step_scale] at hptR
            have hE : -((ptS + dl + rho : Nat) : ℝ) / S_REAL = -(ptS : ℝ) / S_REAL + -((dl + rho : Nat) : ℝ) / S_REAL := by
              push_cast; ring
            rw [hE] at hptR
            exact chain_lower_exp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg arest _) hptR hptA
        · simp only [hge, ↓reduceIte] at heval
          set q1m := ((n1x - p1x) * S_NAT + nsq - 1) / nsq
          have hq1_eq : -(q1m : Int) = q1x := by
            have := pos_neg_divFloor_eq (p := p1x) (n := n1x) hnsq_pos
            simp only [hge, ↓reduceIte, Int.ofNat_eq_natCast] at this; rw [hdot1] at this; exact this
          rcases ih arest halign_rest hbounds_rest (prod * nsq) (cnt + 1) (dSum + dl) q1p (q1n + q1m) (ptS + dl + rho)
            (Nat.mul_pos hprod0 hnsq_pos) heval with ⟨hpr', hrec⟩
          refine ⟨hpr', fun s hs => ?_⟩
          rcases hstep s hs with ⟨hneA, hlinA, hptA⟩
          rcases hrec s hs with ⟨hneR, hlinR, hptR⟩
          refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hneA) (hneR p), ?_, ?_⟩
          · simp only [List.map_cons, List.prod_cons]
            rw [prod_step_scale] at hlinR
            have hE : -((dSum + dl : Nat) : ℝ) / S_REAL + (((q1p : Int) - ((q1n + q1m : Nat) : Int) : Int) : ℝ) / S_REAL * s =
                (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s) +
                (-(dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s) := by
              have hqR : -((q1m : Nat) : ℝ) = (q1x : ℝ) := by exact_mod_cast hq1_eq
              push_cast; rw [← hqR]; ring
            rw [hE] at hlinR
            exact chain_lower_exp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg arest _) hlinR hlinA
          · simp only [List.map_cons, List.prod_cons]
            rw [prod_step_scale] at hptR
            have hE : -((ptS + dl + rho : Nat) : ℝ) / S_REAL = -(ptS : ℝ) / S_REAL + -((dl + rho : Nat) : ℝ) / S_REAL := by
              push_cast; ring
            rw [hE] at hptR
            exact chain_lower_exp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg arest _) hptR hptA
      · simp only [hrho, ↓reduceIte] at heval
        set a0Min := a0Norm - q.ef0
        set drop := (2 * (f1N + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT
        by_cases hdrop : a0Min ≤ drop
        · simp only [hdrop, ↓reduceIte] at heval; cases heval
        simp only [hdrop, ↓reduceIte] at heval
        have hlt : drop < a0Norm - q.ef0 := Nat.lt_of_not_ge hdrop
        set ptMin := a0Min - drop
        have hpt0 : 0 < ptMin * ptMin := Nat.mul_pos (by omega) (by omega)
        rcases ih arest halign_rest hbounds_rest (prod * (ptMin * ptMin)) (cnt + 1) dSum q1p q1n ptS
          (Nat.mul_pos hprod0 hpt0) heval with ⟨hpr', hrec⟩
        refine ⟨hpr', fun s hs => ?_⟩
        have h2 := (hqa s hs).2
        set w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
        rw [← denQuadExact_eq_quad (ar, ai) w] at h2
        rcases factor_ptMin_bound h2 hlt with ⟨_, hneA, hsqA⟩
        rcases hrec s hs with ⟨hneR, hlinR, hptR⟩
        have hsqA' : (((ptMin * ptMin : Nat) : ℝ) / S_REAL ^ 2) * Real.exp (2 * 0) ≤ ‖denQuadExact (ar, ai) w‖ ^ 2 := by
          rw [mul_zero, Real.exp_zero, mul_one]; exact hsqA
        refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hneA) (hneR p), ?_, ?_⟩
        · simp only [List.map_cons, List.prod_cons]
          rw [prod_step_scale] at hlinR
          rw [← add_zero (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)] at hlinR
          exact chain_lower_exp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg arest _) hlinR hsqA'
        · simp only [List.map_cons, List.prod_cons]
          rw [prod_step_scale] at hptR
          rw [← add_zero (-(ptS : ℝ) / S_REAL)] at hptR
          exact chain_lower_exp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg arest _) hptR hsqA'

theorem evalDenQuadsO1Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hrHi_lt : rHi < S_NAT)
    (chunks : List (List (Int × Int))) (alphas : List (Int × Int))
    (halign : checkDenAlign52 alphas chunks.flatten = true)
    (hbounds : chunks.all (·.all fun uv => uv.1.natAbs ≤ 6 * S_NAT && uv.2.natAbs ≤ 8 * S_NAT) = true)
    (m : Nat) (e : Int) (dSum q1p q1n ptS : Nat)
    {m' : Nat} {e' : Int} {dSum' q1p' q1n' ptS' : Nat}
    (heval :
      let zp := buildZPowers52 k d
      let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
      let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
      let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
      let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
      evalDenQuadsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S
        (chunks.map (·.map mkQFactorNat)) m e dSum q1p q1n ptS =
        some (m', e', dSum', q1p', q1n', ptS')) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ p ∈ alphas, denQuadExact p w ≠ 0) ∧
      ((m' : ℝ) / S_REAL) * (2 : ℝ) ^ e' *
        Real.exp (2 * (-(dSum' : ℝ) / S_REAL + (((q1p' : Int) - (q1n' : Int) : Int) : ℝ) / S_REAL * s)) ≤
      ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
        Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)) *
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod ∧
      ((m' : ℝ) / S_REAL) * (2 : ℝ) ^ e' * Real.exp (2 * (-(ptS' : ℝ) / S_REAL)) ≤
      ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod := by
  intro tm
  induction chunks generalizing alphas m e dSum q1p q1n ptS with
  | nil =>
    cases alphas with
    | cons _ _ => simp [checkDenAlign52] at halign
    | nil =>
      simp only [List.map_nil, evalDenQuadsO1Nat, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact fun _ _ => ⟨fun _ h => (List.not_mem_nil h).elim, by simp, by simp⟩
  | cons c cs ih =>
    simp only [List.flatten_cons] at halign
    set klen := c.length
    have htd := checkDenAlign52_take_drop halign klen
    rw [show (c ++ cs.flatten).take klen = c by simp [klen],
        show (c ++ cs.flatten).drop klen = cs.flatten by simp [klen]] at htd
    simp only [List.all_cons, Bool.and_eq_true] at hbounds
    set zp := buildZPowers52 k d
    set z1x := (zp.z1x + TWO_S_INT).toNat; set z1y := (zp.z1y + TWO_S_INT).toNat
    set z2x := (zp.z2x + TWO_S_INT).toNat; set z2y := (zp.z2y + TWO_S_INT).toNat
    set z3x := (zp.z3x + TWO_S_INT).toNat; set z3y := (zp.z3y + TWO_S_INT).toNat
    set z4x := (zp.z4x + TWO_S_INT).toNat; set z4y := (zp.z4y + TWO_S_INT).toNat
    simp only [List.map_cons, evalDenQuadsO1Nat] at heval
    cases hc : evalDenChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S (c.map mkQFactorNat) 1 0 dSum q1p q1n ptS with
    | none => rw [hc] at heval; cases heval
    | some v =>
      rcases v with ⟨prod1, cnt1, dSum1, q1p1, q1n1, ptS1⟩
      rw [hc] at heval; simp only [bNat_eq, bInt_eq] at heval
      rcases evalDenChunkO1Nat_sound hk hr0 hr hr2 hrHi_lt c (alphas.take klen) htd.1 hbounds.1
        1 0 dSum q1p q1n ptS (by norm_num) hc with ⟨_, hL⟩
      have hR := ih (alphas.drop klen) htd.2 hbounds.2 _ _ dSum1 q1p1 q1n1 ptS1 heval
      have hne := normWideLo52_sound prod1 cnt1
      have hmp := mulNormPairLo52_sound m e (normWideLo52 prod1 cnt1).1 (normWideLo52 prod1 cnt1).2
      rw [← mulNormPairLoS_eq] at hmp
      intro s hs
      rcases hL s hs with ⟨hneL, hlinL, hptL⟩
      rcases hR s hs with ⟨hneR, hlinR, hptR⟩
      have hprod_eq : (alphas.map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod =
          ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod *
          ((alphas.drop klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod := by
        conv_lhs => rw [← List.take_append_drop klen alphas]; rw [List.map_append, List.prod_append]
      refine ⟨fun p hp => by rw [← List.take_append_drop klen alphas, List.mem_append] at hp; exact hp.elim (hneL p) (hneR p), ?_, ?_⟩
      · rw [hprod_eq]
        have h1 : (((mulNormPairLoS m e (normWideLo52 prod1 cnt1).1 (normWideLo52 prod1 cnt1).2).1 : ℝ) / S_REAL) *
            (2 : ℝ) ^ (mulNormPairLoS m e (normWideLo52 prod1 cnt1).1 (normWideLo52 prod1 cnt1).2).2 *
            Real.exp (2 * (-(dSum1 : ℝ) / S_REAL + (((q1p1 : Int) - (q1n1 : Int) : Int) : ℝ) / S_REAL * s)) ≤
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
            Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod := by
          have hm0_nn : 0 ≤ ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e :=
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)
          have hm1 := mul_le_mul_of_nonneg_right hmp (Real.exp_pos (2 * (-(dSum1 : ℝ) / S_REAL + (((q1p1 : Int) - (q1n1 : Int) : Int) : ℝ) / S_REAL * s))).le
          have hm2 := mul_le_mul_of_nonneg_left hne hm0_nn
          have hm3 := mul_le_mul_of_nonneg_right hm2 (Real.exp_pos (2 * (-(dSum1 : ℝ) / S_REAL + (((q1p1 : Int) - (q1n1 : Int) : Int) : ℝ) / S_REAL * s))).le
          simp only [Nat.cast_one, mul_zero, pow_zero, div_one, one_mul] at hlinL
          have hm4 := mul_le_mul_of_nonneg_left hlinL hm0_nn
          linarith [show ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * (((prod1 : ℝ) / S_REAL ^ (2 * cnt1)) *
            Real.exp (2 * (-(dSum1 : ℝ) / S_REAL + (((q1p1 : Int) - (q1n1 : Int) : Int) : ℝ) / S_REAL * s))) =
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * ((prod1 : ℝ) / S_REAL ^ (2 * cnt1)) *
            Real.exp (2 * (-(dSum1 : ℝ) / S_REAL + (((q1p1 : Int) - (q1n1 : Int) : Int) : ℝ) / S_REAL * s)) by ring,
            show ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * (Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) =
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod by ring]
        have h2 := mul_le_mul_of_nonneg_right h1 (list_sq_prod_nonneg (alphas.drop klen) (fun p => denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)))
        linarith [show (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
          Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)) *
          ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) *
          ((alphas.drop klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod =
          ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
          Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)) *
          (((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod *
          ((alphas.drop klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) by ring]
      · rw [hprod_eq]
        have h1 : (((mulNormPairLoS m e (normWideLo52 prod1 cnt1).1 (normWideLo52 prod1 cnt1).2).1 : ℝ) / S_REAL) *
            (2 : ℝ) ^ (mulNormPairLoS m e (normWideLo52 prod1 cnt1).1 (normWideLo52 prod1 cnt1).2).2 *
            Real.exp (2 * (-(ptS1 : ℝ) / S_REAL)) ≤
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod := by
          have hm0_nn : 0 ≤ ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e :=
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)
          have hm1 := mul_le_mul_of_nonneg_right hmp (Real.exp_pos (2 * (-(ptS1 : ℝ) / S_REAL))).le
          have hm2 := mul_le_mul_of_nonneg_left hne hm0_nn
          have hm3 := mul_le_mul_of_nonneg_right hm2 (Real.exp_pos (2 * (-(ptS1 : ℝ) / S_REAL))).le
          simp only [Nat.cast_one, mul_zero, pow_zero, div_one, one_mul] at hptL
          have hm4 := mul_le_mul_of_nonneg_left hptL hm0_nn
          linarith [show ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * (((prod1 : ℝ) / S_REAL ^ (2 * cnt1)) * Real.exp (2 * (-(ptS1 : ℝ) / S_REAL))) =
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * ((prod1 : ℝ) / S_REAL ^ (2 * cnt1)) * Real.exp (2 * (-(ptS1 : ℝ) / S_REAL)) by ring,
            show ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * (Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) =
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod by ring]
        have h2 := mul_le_mul_of_nonneg_right h1 (list_sq_prod_nonneg (alphas.drop klen) (fun p => denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)))
        linarith [show (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
          ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) *
          ((alphas.drop klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod =
          ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
          (((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod *
          ((alphas.drop klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) by ring]


theorem evalNumChunkO1Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hrHi_lt : rHi < S_NAT)
    (qs : List (Int × Int)) (q320 : List (Int × Int))
    (halign : checkNumQuadsAlign52 q320 qs = true)
    (hbounds : qs.all (fun uv => uv.1.natAbs ≤ 6 * S_NAT && uv.2.natAbs ≤ 8 * S_NAT) = true)
    (prod cnt dSum q1p q1n : Nat) (hprod0 : 0 < prod) :
    let zp := buildZPowers52 k d
    let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
    let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
    let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
    let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
    let res := evalNumChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y
      (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S
      (qs.map mkQFactorNat) prod cnt dSum q1p q1n
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < res.1 ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
        (((prod : ℝ) / S_REAL ^ (2 * cnt)) *
          Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s))) ≤
      ((res.1 : ℝ) / S_REAL ^ (2 * res.2.1)) *
        Real.exp (2 * ((res.2.2.1 : ℝ) / S_REAL + (((res.2.2.2.1 : Int) - (res.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) := by
  have hzp := zpowers_abs_le hk
  induction qs generalizing q320 prod cnt dSum q1p q1n with
  | nil =>
    cases q320 with
    | cons _ _ => simp [checkNumQuadsAlign52] at halign
    | nil =>
      intro zp z1x z1y z2x z2y z3x z3y z4x z4y res tm
      simp only [res, List.map_nil, evalNumChunkO1Nat]
      exact ⟨hprod0, fun _ _ => by simp⟩
  | cons uv rest ih =>
    cases q320 with
    | nil => simp [checkNumQuadsAlign52] at halign
    | cons uv3 qrest =>
      intro zp z1x z1y z2x z2y z3x z3y z4x z4y res tm
      rcases uv with ⟨u, v⟩; rcases uv3 with ⟨u320, v320⟩
      simp only [checkNumQuadsAlign52, Bool.and_eq_true, beq_iff_eq, uv320To52] at halign
      rcases halign with ⟨⟨hu_eq, hv_eq⟩, halign_rest⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbounds
      rcases hbounds with ⟨⟨huB, hvB⟩, hbounds_rest⟩
      have huR : |(u320 : ℝ) / F_REAL - (u : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL) := by
        rw [← hu_eq]; exact le_trans (shift268_err u320)
          (by rw [div_le_div_iff₀ S_REAL_pos (mul_pos (by norm_num) S_REAL_pos)]; linarith [S_REAL_pos])
      have hvR : |(v320 : ℝ) / F_REAL - (v : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL) := by
        rw [← hv_eq]; exact le_trans (shift268_err v320)
          (by rw [div_le_div_iff₀ S_REAL_pos (mul_pos (by norm_num) S_REAL_pos)]; linarith [S_REAL_pos])
      rcases quad_shifted_eq huB hvB hzp.1 hzp.2.1 hzp.2.2.1 hzp.2.2.2.1
        hzp.2.2.2.2.1 hzp.2.2.2.2.2.1 hzp.2.2.2.2.2.2.1 hzp.2.2.2.2.2.2.2 with
        ⟨hf0x, hf0y, hf1x, hf1y, _, _, hdot1, _, _⟩
      set q := mkQFactorNat (u, v); set omU := S_INT - u
      set f0xi := v + mulF u zp.z1x + mulF omU zp.z2x - 2 * zp.z3x + zp.z4x
      set f0yi := mulF u zp.z1y + mulF omU zp.z2y - 2 * zp.z3y + zp.z4y
      set f1xi := -(mulF u zp.z1y + 2 * mulF omU zp.z2y - 6 * zp.z3y + 4 * zp.z4y)
      set f1yi := mulF u zp.z1x + 2 * mulF omU zp.z2x - 6 * zp.z3x + 4 * zp.z4x
      have hax := absDiff_eq_natAbs_of_sub hf0x; have hay := absDiff_eq_natAbs_of_sub hf0y
      have haf1x := absDiff_eq_natAbs_of_sub_rev hf1x; have haf1y := absDiff_eq_natAbs_of_sub hf1y
      simp only [res, z1x, z1y, z2x, z2y, z3x, z3y, z4x, z4y, List.map_cons, evalNumChunkO1Nat, bNat_eq]
      rw [hax, hay, haf1x, haf1y]
      set ax := f0xi.natAbs; set ay := f0yi.natAbs
      set a0Linf := if ax ≥ ay then ax else ay
      set f1N := if f1xi.natAbs ≥ f1yi.natAbs then f1xi.natAbs + (f1yi.natAbs + 1) / 2
                 else f1yi.natAbs + (f1xi.natAbs + 1) / 2
      have hqa := quad_approx_err_o1 hk hr0 hr hr2 huR hvR
      have hnq_eq : ∀ w : ℂ, numQuad320 (u320, v320) w =
          w ^ 2 + (((u320 : ℝ) / F_REAL : ℝ) : ℂ) * w + (((v320 : ℝ) / F_REAL : ℝ) : ℂ) := by
        intro w; unfold numQuad320; simp only [Complex.ofReal_div]
      have hpt_case : ∀ (h_pt : True),
          let a0Hi := if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2
          let ptMax := a0Hi + q.ef0 + (2 * (f1N + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1
          let res := evalNumChunkO1Nat (zp.z1x + TWO_S_INT).toNat (zp.z1y + TWO_S_INT).toNat
            (zp.z2x + TWO_S_INT).toNat (zp.z2y + TWO_S_INT).toNat
            (zp.z3x + TWO_S_INT).toNat (zp.z3y + TWO_S_INT).toNat
            (zp.z4x + TWO_S_INT).toNat (zp.z4y + TWO_S_INT).toNat
            (U_MULT * (zp.z1x + TWO_S_INT).toNat) (U_MULT * (zp.z1y + TWO_S_INT).toNat)
            (U_MULT * (zp.z2x + TWO_S_INT).toNat) (U_MULT * (zp.z2y + TWO_S_INT).toNat)
            rHi r2S (rest.map mkQFactorNat) (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n
          0 < res.1 ∧
          ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s) -
              (circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s)) ^ 2
            ((u320, v320) :: qrest |>.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
              (((prod : ℝ) / S_REAL ^ (2 * cnt)) *
                Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s))) ≤
            ((res.1 : ℝ) / S_REAL ^ (2 * res.2.1)) *
              Real.exp (2 * ((res.2.2.1 : ℝ) / S_REAL + (((res.2.2.2.1 : Int) - (res.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) := by
        intro _ a0Hi ptMax
        have hpt0 : 0 < ptMax * ptMax := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        rcases ih qrest halign_rest hbounds_rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n (Nat.mul_pos hprod0 hpt0) with ⟨hpr', hrec⟩
        refine ⟨hpr', fun s hs => ?_⟩
        set w : ℂ := circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s) -
          (circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s)) ^ 2
        have h2 := (hqa s hs).2; rw [← hnq_eq w] at h2
        rcases factor_ptMax_bound h2 with ⟨_, hsqA⟩
        have hsqA' : ‖numQuad320 (u320, v320) w‖ ^ 2 ≤ (((ptMax * ptMax : Nat) : ℝ) / S_REAL ^ 2) * Real.exp (2 * 0) := by rw [mul_zero, Real.exp_zero, mul_one]; exact hsqA
        have hR := hrec s hs; rw [prod_step_scale] at hR
        rw [← add_zero ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)] at hR
        exact chain_upper_prod (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg qrest _) hsqA' hR
      have hq_fold : mkQFactorNat (u, v) = q := rfl
      simp only [hq_fold]
      by_cases hlow : a0Linf ≤ q.ef0 + 64
      · simp only [hlow, ↓reduceIte]; exact hpt_case trivial
      simp only [hlow, ↓reduceIte]
      rcases a0Norm_pos_of_gt_64 hlow with ⟨ha0_pos, hnsq_pos⟩
      set ux := (q.uOff * z1x) / S_NAT + MUL_BASE - 2 * q.uOff - U_MULT * z1x
      set uy := (q.uOff * z1y) / S_NAT + MUL_BASE - 2 * q.uOff - U_MULT * z1y
      set ox := (q.omOff * z2x) / S_NAT + MUL_BASE - 2 * q.omOff - U_MULT * z2x
      set oy := (q.omOff * z2y) / S_NAT + MUL_BASE - 2 * q.omOff - U_MULT * z2y
      set f0x := q.vOff + ux + ox + z4x + FOUR_S_NAT - 2 * z3x
      set f0y := V_OFF + uy + oy + z4y + FOUR_S_NAT - 2 * z3y
      set g1x := uy + 2 * oy + 4 * z4y + 24 * S_NAT - 6 * z3y
      set g1y := ux + 2 * ox + 4 * z4x + 24 * S_NAT - 6 * z3x
      set nsq := ax * ax + ay * ay
      set a0Norm := (12 * a0Linf + 5 * (if ax ≥ ay then ay else ax)) / 13
      set errNum := q.ef0 + (2 * q.ef1 * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT
      set eU := (errNum * S_NAT + a0Norm - 1) / a0Norm
      set rho := (f1N * rHi + a0Norm - 1) / a0Norm + eU + 4
      by_cases hrho : rho < RHO_MAX
      · simp only [hrho, ↓reduceIte]
        set dl := (rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho)) + eU + 4
        set q1x := divFloorInt ((f1xi * f0xi + f1yi * f0yi) * S_INT) nsq
        have hstep : ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s) -
              (circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s)) ^ 2
            ‖numQuad320 (u320, v320) w‖ ^ 2 ≤
              ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * ((dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s)) := by
          intro s hs w
          have h1 := (hqa s hs).1; rw [← hnq_eq w] at h1
          rcases factor_o1_step hs hr hrHi_lt h1 ha0_pos hrho with ⟨hne, hlin, _⟩
          exact sq_le_of_log_le hnsq_pos (norm_pos_iff.mpr hne) (by have := (abs_le.mp hlin).2; linarith)
        set p1x := g1y * f0y + g1x * F0_OFF + f0x * F1_OFF
        set n1x := g1x * f0x + g1y * F0_OFF + f0y * F1_OFF
        by_cases hge : p1x ≥ n1x
        · simp only [hge, ↓reduceIte]
          set q1m := ((p1x - n1x) * S_NAT) / nsq
          have hq1_eq : (q1m : Int) = q1x := by
            have := pos_neg_divFloor_eq (p := p1x) (n := n1x) hnsq_pos
            simp only [hge, ↓reduceIte, Int.ofNat_eq_natCast] at this; rw [hdot1] at this; exact this
          rcases ih qrest halign_rest hbounds_rest (prod * nsq) (cnt + 1) (dSum + dl) (q1p + q1m) q1n
            (Nat.mul_pos hprod0 hnsq_pos) with ⟨hpr', hrec⟩
          refine ⟨hpr', fun s hs => ?_⟩
          have hR := hrec s hs; rw [prod_step_scale] at hR
          have hE : ((dSum + dl : Nat) : ℝ) / S_REAL + (((q1p + q1m : Nat) - (q1n : Int) : Int) : ℝ) / S_REAL * s =
              ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s) +
              ((dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s) := by
            have hqR : ((q1m : Nat) : ℝ) = (q1x : ℝ) := by exact_mod_cast hq1_eq
            push_cast; rw [hqR]; ring
          rw [hE] at hR; simp only [List.prod_cons]
          exact chain_upper_prod (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg qrest _) (hstep s hs) hR
        · simp only [hge, ↓reduceIte]
          set q1m := ((n1x - p1x) * S_NAT + nsq - 1) / nsq
          have hq1_eq : -(q1m : Int) = q1x := by
            have := pos_neg_divFloor_eq (p := p1x) (n := n1x) hnsq_pos
            simp only [hge, ↓reduceIte, Int.ofNat_eq_natCast] at this; rw [hdot1] at this; exact this
          rcases ih qrest halign_rest hbounds_rest (prod * nsq) (cnt + 1) (dSum + dl) q1p (q1n + q1m)
            (Nat.mul_pos hprod0 hnsq_pos) with ⟨hpr', hrec⟩
          refine ⟨hpr', fun s hs => ?_⟩
          have hR := hrec s hs; rw [prod_step_scale] at hR
          have hE : ((dSum + dl : Nat) : ℝ) / S_REAL + (((q1p : Int) - ((q1n + q1m : Nat) : Int) : Int) : ℝ) / S_REAL * s =
              ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s) +
              ((dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s) := by
            have hqR : -((q1m : Nat) : ℝ) = (q1x : ℝ) := by exact_mod_cast hq1_eq
            push_cast; rw [← hqR]; ring
          rw [hE] at hR; simp only [List.prod_cons]
          exact chain_upper_prod (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg qrest _) (hstep s hs) hR
      · simp only [hrho, ↓reduceIte]; exact hpt_case trivial

theorem evalNumQuadsO1Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hrHi_lt : rHi < S_NAT)
    (chunks : List (List (Int × Int))) (q320 : List (Int × Int))
    (halign : checkNumQuadsAlign52 q320 chunks.flatten = true)
    (hbounds : chunks.all (·.all fun uv => uv.1.natAbs ≤ 6 * S_NAT && uv.2.natAbs ≤ 8 * S_NAT) = true)
    (m : Nat) (hm0 : 0 < m) (e : Int) (dSum q1p q1n : Nat) :
    let zp := buildZPowers52 k d
    let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
    let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
    let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
    let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
    let res := evalNumQuadsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y
      (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S
      (chunks.map (·.map mkQFactorNat)) m e dSum q1p q1n
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < res.1 ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
        (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
          Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s))) ≤
      ((res.1 : ℝ) / S_REAL) * (2 : ℝ) ^ res.2.1 *
        Real.exp (2 * ((res.2.2.1 : ℝ) / S_REAL + (((res.2.2.2.1 : Int) - (res.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) := by
  induction chunks generalizing q320 m e dSum q1p q1n with
  | nil =>
    cases q320 with
    | cons _ _ => simp [checkNumQuadsAlign52] at halign
    | nil =>
      intro zp z1x z1y z2x z2y z3x z3y z4x z4y res tm
      simp only [res, List.map_nil, evalNumQuadsO1Nat]; exact ⟨hm0, fun _ _ => by simp⟩
  | cons c cs ih =>
    intro zp z1x z1y z2x z2y z3x z3y z4x z4y res tm
    simp only [List.flatten_cons] at halign
    set klen := c.length
    have htd := checkNumQuadsAlign52_take_drop halign klen
    rw [show (c ++ cs.flatten).take klen = c by simp [klen],
        show (c ++ cs.flatten).drop klen = cs.flatten by simp [klen]] at htd
    simp only [List.all_cons, Bool.and_eq_true] at hbounds
    simp only [res, List.map_cons, evalNumQuadsO1Nat, bNat_eq, bInt_eq]
    rcases evalNumChunkO1Nat_sound hk hr0 hr hr2 hrHi_lt c (q320.take klen) htd.1 hbounds.1 1 0 dSum q1p q1n (by norm_num) with ⟨hpr1, hL⟩
    set r1 := evalNumChunkO1Nat z1x z1y z2x z2y z3x z3y z4x z4y (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S (c.map mkQFactorNat) 1 0 dSum q1p q1n
    have hne := normWideHi52_sound r1.1 r1.2.1
    have hmp := mulNormPairHi52_sound m e (normWideHi52 r1.1 r1.2.1).1 (normWideHi52 r1.1 r1.2.1).2
    dsimp only at hmp; rw [← mulNormPairHiS_eq] at hmp
    have hm1_pos : 0 < (mulNormPairHiS m e (normWideHi52 r1.1 r1.2.1).1 (normWideHi52 r1.1 r1.2.1).2).1 := by
      by_contra h0; push Not at h0
      have h0' := Nat.eq_zero_of_le_zero h0
      rw [h0', Nat.cast_zero, zero_div, zero_mul] at hmp
      have hne_pos : (0 : ℝ) < ((normWideHi52 r1.1 r1.2.1).1 : ℝ) / S_REAL * (2 : ℝ) ^ (normWideHi52 r1.1 r1.2.1).2 :=
        lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hpr1) (pow_pos S_REAL_pos _)) hne
      have : (0 : ℝ) < (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e) * (((normWideHi52 r1.1 r1.2.1).1 : ℝ) / S_REAL * (2 : ℝ) ^ (normWideHi52 r1.1 r1.2.1).2) :=
        mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr hm0) S_REAL_pos) (by positivity)) hne_pos
      linarith
    rcases ih (q320.drop klen) htd.2 hbounds.2 _ hm1_pos _ r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2 with ⟨hm', hR⟩
    refine ⟨hm', fun s hs => ?_⟩
    set w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
    have hprod_eq : (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod =
        ((q320.take klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
        ((q320.drop klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod := by
      conv_lhs => rw [← List.take_append_drop klen q320]; rw [List.map_append, List.prod_append]
    rw [hprod_eq]
    have hL' := hL s hs; simp only [Nat.cast_one, mul_zero, pow_zero, div_one, one_mul] at hL'
    have hm0_nn : 0 ≤ ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)
    have hmL := mul_le_mul_of_nonneg_left hL' hm0_nn
    have hne' := mul_le_mul_of_nonneg_left hne hm0_nn
    have hstep1 : ((q320.take klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
        (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s))) ≤
        (((mulNormPairHiS m e (normWideHi52 r1.1 r1.2.1).1 (normWideHi52 r1.1 r1.2.1).2).1 : ℝ) / S_REAL) *
        (2 : ℝ) ^ (mulNormPairHiS m e (normWideHi52 r1.1 r1.2.1).1 (normWideHi52 r1.1 r1.2.1).2).2 *
        Real.exp (2 * ((r1.2.2.1 : ℝ) / S_REAL + (((r1.2.2.2.1 : Int) - (r1.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) := by
      have h1 := mul_le_mul_of_nonneg_right (le_trans hne' hmp)
        (Real.exp_pos (2 * ((r1.2.2.1 : ℝ) / S_REAL + (((r1.2.2.2.1 : Int) - (r1.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s))).le
      linarith [show ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * (((q320.take klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
        Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s))) =
        ((q320.take klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
        (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s))) by ring,
        show ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * ((r1.1 : ℝ) / S_REAL ^ (2 * r1.2.1) * Real.exp (2 * ((r1.2.2.1 : ℝ) / S_REAL + (((r1.2.2.2.1 : Int) - (r1.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s))) =
        (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * ((r1.1 : ℝ) / S_REAL ^ (2 * r1.2.1))) * Real.exp (2 * ((r1.2.2.1 : ℝ) / S_REAL + (((r1.2.2.2.1 : Int) - (r1.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) by ring]
    have h2 := mul_le_mul_of_nonneg_left hstep1 (list_sq_prod_nonneg (q320.drop klen) (fun q => numQuad320 q w))
    have hR' := hR s hs
    linarith [show ((q320.drop klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
      (((q320.take klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
        (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)))) =
      ((q320.take klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
      ((q320.drop klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
      (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s))) by ring]

theorem evalNumLinsO1Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hrHi_lt : rHi < S_NAT)
    (ls : List Int) (l320 : List Int)
    (halign : checkNumLinsAlign52 l320 ls = true)
    (hbounds : ls.all (fun a => a.natAbs ≤ 6 * S_NAT) = true)
    (prod cnt dSum q1p q1n : Nat) (hprod0 : 0 < prod) :
    let zp := buildZPowers52 k d
    let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
    let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
    let res := evalNumLinsO1Nat z1x z1y z2x z2y rHi r2S
      (ls.map (fun a => (a + Int.ofNat A_OFF).toNat)) prod cnt dSum q1p q1n
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < res.1 ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (l320.map (fun a => ‖numLin320 a w‖ ^ 2)).prod *
        (((prod : ℝ) / S_REAL ^ (2 * cnt)) *
          Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s))) ≤
      ((res.1 : ℝ) / S_REAL ^ (2 * res.2.1)) *
        Real.exp (2 * ((res.2.2.1 : ℝ) / S_REAL + (((res.2.2.2.1 : Int) - (res.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) := by
  have hzp := zpowers_abs_le hk
  induction ls generalizing l320 prod cnt dSum q1p q1n with
  | nil =>
    cases l320 with
    | cons _ _ => simp [checkNumLinsAlign52] at halign
    | nil =>
      intro zp z1x z1y z2x z2y res tm
      simp only [res, List.map_nil, evalNumLinsO1Nat]; exact ⟨hprod0, fun _ _ => by simp⟩
  | cons a rest ih =>
    cases l320 with
    | nil => simp [checkNumLinsAlign52] at halign
    | cons a320 lrest =>
      intro zp z1x z1y z2x z2y res tm
      simp only [checkNumLinsAlign52, Bool.and_eq_true, beq_iff_eq] at halign
      rcases halign with ⟨ha_eq, halign_rest⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbounds
      rcases hbounds with ⟨haB, hbounds_rest⟩
      have haR : |(a320 : ℝ) / F_REAL - (a : ℝ) / S_REAL| ≤ 1 / S_REAL := by rw [← ha_eq]; exact shift268_err a320
      rcases lin_shifted_eq haB hzp.1 hzp.2.1 hzp.2.2.1 hzp.2.2.2.1 with
        ⟨hf0x, hf0y, hf1x, hf1y, _, _, hdot1, _, _⟩
      set f0xi := a + zp.z1x - zp.z2x; set f0yi := zp.z1y - zp.z2y
      set f1xi := -(zp.z1y - 2 * zp.z2y); set f1yi := zp.z1x - 2 * zp.z2x
      have hax := absDiff_eq_natAbs_of_sub hf0x; have hay := absDiff_eq_natAbs_of_sub hf0y
      have haf1x := absDiff_eq_natAbs_of_sub_rev hf1x; have haf1y := absDiff_eq_natAbs_of_sub hf1y
      simp only [res, z1x, z1y, z2x, z2y, List.map_cons, evalNumLinsO1Nat, bNat_eq]
      rw [hax, hay, haf1x, haf1y]
      set ax := f0xi.natAbs; set ay := f0yi.natAbs
      set a0Linf := if ax ≥ ay then ax else ay
      set f1N := if f1xi.natAbs ≥ f1yi.natAbs then f1xi.natAbs + (f1yi.natAbs + 1) / 2
                 else f1yi.natAbs + (f1xi.natAbs + 1) / 2
      have hla := lin_approx_err_o1 hk hr0 hr hr2 haR
      have hnl_eq : ∀ w : ℂ, numLin320 a320 w = w + (((a320 : ℝ) / F_REAL : ℝ) : ℂ) := by
        intro w; unfold numLin320; simp only [Complex.ofReal_div]
      have hpt_case : ∀ (_ : True),
          let a0Hi := if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2
          let ptMax := a0Hi + 200 + (2 * (f1N + 332) * rHi + 5 * S_NAT * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1
          let res := evalNumLinsO1Nat (zp.z1x + TWO_S_INT).toNat (zp.z1y + TWO_S_INT).toNat
            (zp.z2x + TWO_S_INT).toNat (zp.z2y + TWO_S_INT).toNat rHi r2S
            (rest.map (fun a => (a + Int.ofNat A_OFF).toNat)) (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n
          0 < res.1 ∧
          ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s) -
              (circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s)) ^ 2
            ((a320 :: lrest).map (fun a => ‖numLin320 a w‖ ^ 2)).prod *
              (((prod : ℝ) / S_REAL ^ (2 * cnt)) *
                Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s))) ≤
            ((res.1 : ℝ) / S_REAL ^ (2 * res.2.1)) *
              Real.exp (2 * ((res.2.2.1 : ℝ) / S_REAL + (((res.2.2.2.1 : Int) - (res.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s)) := by
        intro _ a0Hi ptMax
        have hpt0 : 0 < ptMax * ptMax := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        rcases ih lrest halign_rest hbounds_rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n (Nat.mul_pos hprod0 hpt0) with ⟨hpr', hrec⟩
        refine ⟨hpr', fun s hs => ?_⟩
        set w : ℂ := circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s) -
          (circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s)) ^ 2
        have h2 := (hla s hs).2; rw [← hnl_eq w] at h2
        rcases factor_ptMax_bound h2 with ⟨_, hsqA⟩
        have hsqA' : ‖numLin320 a320 w‖ ^ 2 ≤ (((ptMax * ptMax : Nat) : ℝ) / S_REAL ^ 2) * Real.exp (2 * 0) := by rw [mul_zero, Real.exp_zero, mul_one]; exact hsqA
        have hR := hrec s hs; rw [prod_step_scale] at hR
        rw [← add_zero ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s)] at hR
        exact chain_upper_prod (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg lrest _) hsqA' hR
      by_cases hlow : a0Linf ≤ 264
      · simp only [hlow, ↓reduceIte]; exact hpt_case trivial
      simp only [hlow, ↓reduceIte]
      rcases a0Norm_pos_of_gt_64 (ef0 := 200) hlow with ⟨ha0_pos, hnsq_pos⟩
      set aOff := (a + Int.ofNat A_OFF).toNat
      set f0x := aOff + z1x + FOUR_S_NAT - z2x
      set f0y := A_OFF + z1y + FOUR_S_NAT - z2y
      set g1x := z1y + 8 * S_NAT - 2 * z2y
      set g1y := z1x + 8 * S_NAT - 2 * z2x
      set nsq := ax * ax + ay * ay
      set a0Norm := (12 * a0Linf + 5 * (if ax ≥ ay then ay else ax)) / 13
      set errNum := 200 + (664 * rHi + 5 * S_NAT * r2S + TWO_S_NAT - 1) / TWO_S_NAT
      set eU := (errNum * S_NAT + a0Norm - 1) / a0Norm
      set rho := (f1N * rHi + a0Norm - 1) / a0Norm + eU + 4
      by_cases hrho : rho < RHO_MAX
      · simp only [hrho, ↓reduceIte]
        set dl := (rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho)) + eU + 4
        set q1x := divFloorInt ((f1xi * f0xi + f1yi * f0yi) * S_INT) nsq
        have hstep : ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s) -
              (circleMap 0 1 (((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1) + s)) ^ 2
            ‖numLin320 a320 w‖ ^ 2 ≤
              ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * ((dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s)) := by
          intro s hs w
          have h1 := (hla s hs).1; rw [← hnl_eq w] at h1
          rcases factor_o1_step hs hr hrHi_lt h1 ha0_pos hrho with ⟨hne, hlin, _⟩
          exact sq_le_of_log_le hnsq_pos (norm_pos_iff.mpr hne) (by have := (abs_le.mp hlin).2; linarith)
        set p1x := g1y * f0y + g1x * LIN_F0_OFF + f0x * LIN_F1_OFF
        set n1x := g1x * f0x + g1y * LIN_F0_OFF + f0y * LIN_F1_OFF
        by_cases hge : p1x ≥ n1x
        · simp only [hge, ↓reduceIte]
          set q1m := ((p1x - n1x) * S_NAT) / nsq
          have hq1_eq : (q1m : Int) = q1x := by
            have := pos_neg_divFloor_eq (p := p1x) (n := n1x) hnsq_pos
            simp only [hge, ↓reduceIte, Int.ofNat_eq_natCast] at this; rw [hdot1] at this; exact this
          rcases ih lrest halign_rest hbounds_rest (prod * nsq) (cnt + 1) (dSum + dl) (q1p + q1m) q1n
            (Nat.mul_pos hprod0 hnsq_pos) with ⟨hpr', hrec⟩
          refine ⟨hpr', fun s hs => ?_⟩
          have hR := hrec s hs; rw [prod_step_scale] at hR
          have hE : ((dSum + dl : Nat) : ℝ) / S_REAL + (((q1p + q1m : Nat) - (q1n : Int) : Int) : ℝ) / S_REAL * s =
              ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s) +
              ((dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s) := by
            have hqR : ((q1m : Nat) : ℝ) = (q1x : ℝ) := by exact_mod_cast hq1_eq
            push_cast; rw [hqR]; ring
          rw [hE] at hR; simp only [List.prod_cons]
          exact chain_upper_prod (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg lrest _) (hstep s hs) hR
        · simp only [hge, ↓reduceIte]
          set q1m := ((n1x - p1x) * S_NAT + nsq - 1) / nsq
          have hq1_eq : -(q1m : Int) = q1x := by
            have := pos_neg_divFloor_eq (p := p1x) (n := n1x) hnsq_pos
            simp only [hge, ↓reduceIte, Int.ofNat_eq_natCast] at this; rw [hdot1] at this; exact this
          rcases ih lrest halign_rest hbounds_rest (prod * nsq) (cnt + 1) (dSum + dl) q1p (q1n + q1m)
            (Nat.mul_pos hprod0 hnsq_pos) with ⟨hpr', hrec⟩
          refine ⟨hpr', fun s hs => ?_⟩
          have hR := hrec s hs; rw [prod_step_scale] at hR
          have hE : ((dSum + dl : Nat) : ℝ) / S_REAL + (((q1p : Int) - ((q1n + q1m : Nat) : Int) : Int) : ℝ) / S_REAL * s =
              ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s) +
              ((dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s) := by
            have hqR : -((q1m : Nat) : ℝ) = (q1x : ℝ) := by exact_mod_cast hq1_eq
            push_cast; rw [← hqR]; ring
          rw [hE] at hR; simp only [List.prod_cons]
          exact chain_upper_prod (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg lrest _) (hstep s hs) hR
      · simp only [hrho, ↓reduceIte]; exact hpt_case trivial

end ZhangZagierC82aUB
