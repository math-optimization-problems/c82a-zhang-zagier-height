module

public import C82aUB.Ord2SoundC1b


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex

private theorem bNat_elim {α : Type} {v : Nat} {f : Nat → α} {y : α}
    (h : bNat v f = y) {P : Prop} (k : ∀ x : Nat, x = v → f x = y → P) : P := by
  rw [bNat_eq] at h; exact k v rfl h

theorem evalNumChunkO2Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S r3S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hr3 : r ^ 3 ≤ (r3S : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    (qs : List (Int × Int)) (q320 : List (Int × Int))
    (halign : checkNumQuadsAlign52 q320 qs = true)
    (hbounds : qs.all (fun uv => uv.1.natAbs ≤ 6 * S_NAT && uv.2.natAbs ≤ 8 * S_NAT) = true)
    (prod cnt dSum q1p q1n c2p c2n : Nat) (hprod0 : 0 < prod) :
    let zp := buildZPowers52 k d
    let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
    let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
    let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
    let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
    let res := evalNumChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y
      (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
      (qs.map mkQFactorNat) prod cnt dSum q1p q1n c2p c2n
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < res.1 ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
        (((prod : ℝ) / S_REAL ^ (2 * cnt)) *
          Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
            (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2))) ≤
      ((res.1 : ℝ) / S_REAL ^ (2 * res.2.1)) *
        Real.exp (2 * ((res.2.2.1 : ℝ) / S_REAL +
          (((res.2.2.2.1 : Int) - (res.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
          (((res.2.2.2.2.2.1 : Int) - (res.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) := by
  have hzp := zpowers_abs_le hk
  induction qs generalizing q320 prod cnt dSum q1p q1n c2p c2n with
  | nil =>
    cases q320 with
    | cons _ _ => simp [checkNumQuadsAlign52] at halign
    | nil =>
      intro zp z1x z1y z2x z2y z3x z3y z4x z4y res tm
      simp only [res, List.map_nil, evalNumChunkO2Nat]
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
        ⟨hf0x, hf0y, hf1x, hf1y, hf2x, hf2y, hdot1, hcross1, hdot2⟩
      set q := mkQFactorNat (u, v); set omU := S_INT - u
      set f0xi := v + mulF u zp.z1x + mulF omU zp.z2x - 2 * zp.z3x + zp.z4x
      set f0yi := mulF u zp.z1y + mulF omU zp.z2y - 2 * zp.z3y + zp.z4y
      set f1xi := -(mulF u zp.z1y + 2 * mulF omU zp.z2y - 6 * zp.z3y + 4 * zp.z4y)
      set f1yi := mulF u zp.z1x + 2 * mulF omU zp.z2x - 6 * zp.z3x + 4 * zp.z4x
      set f2xi := -(mulF u zp.z1x + 4 * mulF omU zp.z2x - 18 * zp.z3x + 16 * zp.z4x)
      set f2yi := -(mulF u zp.z1y + 4 * mulF omU zp.z2y - 18 * zp.z3y + 16 * zp.z4y)
      have hax0 := absDiff_eq_natAbs_of_sub hf0x; have hay0 := absDiff_eq_natAbs_of_sub hf0y
      have haf1x0 := absDiff_eq_natAbs_of_sub_rev hf1x; have haf1y0 := absDiff_eq_natAbs_of_sub hf1y
      have haf2x0 := absDiff_eq_natAbs_of_sub_rev hf2x; have haf2y0 := absDiff_eq_natAbs_of_sub_rev hf2y
      suffices hmain : ∀ r' : Nat × Nat × Nat × Nat × Nat × Nat × Nat,
          evalNumChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y
            (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
            (((u, v) :: rest).map mkQFactorNat) prod cnt dSum q1p q1n c2p c2n = r' →
          0 < r'.1 ∧
          ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
            (((u320, v320) :: qrest).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
              (((prod : ℝ) / S_REAL ^ (2 * cnt)) *
                Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
                  (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2))) ≤
            ((r'.1 : ℝ) / S_REAL ^ (2 * r'.2.1)) *
              Real.exp (2 * ((r'.2.2.1 : ℝ) / S_REAL +
                (((r'.2.2.2.1 : Int) - (r'.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
                (((r'.2.2.2.2.2.1 : Int) - (r'.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) by
        exact hmain res rfl
      intro r' heval
      simp only [List.map_cons, evalNumChunkO2Nat] at heval
      refine bNat_elim heval fun ux hux heval => bNat_elim heval fun uy huy heval =>
        bNat_elim heval fun ox hox heval => bNat_elim heval fun oy hoy heval =>
        bNat_elim heval fun f0x hf0x_e heval => bNat_elim heval fun f0y hf0y_e heval =>
        bNat_elim heval fun ax hax_e heval => bNat_elim heval fun ay hay_e heval =>
        bNat_elim heval fun a0Linf ha0Linf_e heval =>
        bNat_elim heval fun g1x hg1x_e heval => bNat_elim heval fun g1y hg1y_e heval => ?_
      have hq_fold : mkQFactorNat (u, v) = q := rfl
      have hax : ax = f0xi.natAbs := by rw [hax_e, hf0x_e, hux, hox, hq_fold]; exact hax0
      have hay : ay = f0yi.natAbs := by rw [hay_e, hf0y_e, huy, hoy, hq_fold]; exact hay0
      have ha0Linf : a0Linf = if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs := by rw [ha0Linf_e, hax, hay]
      have haf1x : (if g1x ≥ F1_OFF then g1x - F1_OFF else F1_OFF - g1x) = f1xi.natAbs := by rw [hg1x_e, huy, hoy, hq_fold]; exact haf1x0
      have haf1y : (if g1y ≥ F1_OFF then g1y - F1_OFF else F1_OFF - g1y) = f1yi.natAbs := by rw [hg1y_e, hux, hox, hq_fold]; exact haf1y0
      let f1N := if f1xi.natAbs ≥ f1yi.natAbs then f1xi.natAbs + (f1yi.natAbs + 1) / 2
                 else f1yi.natAbs + (f1xi.natAbs + 1) / 2
      have hnq_eq : ∀ w : ℂ, numQuad320 (u320, v320) w =
          w ^ 2 + (((u320 : ℝ) / F_REAL : ℝ) : ℂ) * w + (((v320 : ℝ) / F_REAL : ℝ) : ℂ) := by
        intro w; unfold numQuad320; simp only [Complex.ofReal_div]
      have hpt_case : ∀ (ptMax : Nat),
          ptMax = (if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs + (f0yi.natAbs + 1) / 2 else f0yi.natAbs + (f0xi.natAbs + 1) / 2) +
            q.ef0 + (2 * (f1N + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1 →
          evalNumChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y
            (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
            (rest.map mkQFactorNat) (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n c2p c2n = r' →
          0 < r'.1 ∧
          ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
            (((u320, v320) :: qrest).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
              (((prod : ℝ) / S_REAL ^ (2 * cnt)) *
                Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
                  (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2))) ≤
            ((r'.1 : ℝ) / S_REAL ^ (2 * r'.2.1)) *
              Real.exp (2 * ((r'.2.2.1 : ℝ) / S_REAL +
                (((r'.2.2.2.1 : Int) - (r'.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
                (((r'.2.2.2.2.2.1 : Int) - (r'.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) := by
        intro ptMax hpt_e hrec_e
        subst hrec_e
        have hpt0 : 0 < ptMax * ptMax := by rw [hpt_e]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        rcases ih qrest halign_rest hbounds_rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n c2p c2n
          (Nat.mul_pos hprod0 hpt0) with ⟨hpr', hrec⟩
        refine ⟨hpr', fun s hs => ?_⟩
        set w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
        have h2 := (quad_approx_err_o1 hk hr0 hr hr2 huR hvR s hs).2; rw [← hnq_eq w] at h2
        rcases factor_ptMax_bound h2 with ⟨_, hsqA⟩
        rw [← hpt_e] at hsqA
        have hsqA' : ‖numQuad320 (u320, v320) w‖ ^ 2 ≤ (((ptMax * ptMax : Nat) : ℝ) / S_REAL ^ 2) * Real.exp (2 * 0) := by
          rw [mul_zero, Real.exp_zero, mul_one]; exact hsqA
        have hR := hrec s hs; rw [prod_step_scale] at hR
        rw [← add_zero ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s + (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2)] at hR
        simp only [List.map_cons, List.prod_cons]
        exact chain_upper_prod (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg qrest _) hsqA' hR
      by_cases hlow : a0Linf ≤ (mkQFactorNat (u, v)).ef0 + 64
      · simp only [hlow, ↓reduceIte] at heval
        refine bNat_elim heval fun ptMax hpt_e heval => ?_
        exact hpt_case ptMax (by rw [hpt_e, hax, hay, haf1x, haf1y, hq_fold]) heval
      simp only [hlow, ↓reduceIte] at heval
      have hlow' : ¬ ((if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs) ≤ q.ef0 + 64) := by rwa [← ha0Linf]
      rcases a0Norm_pos_of_gt_64 hlow' with ⟨ha0_pos, hnsq_pos⟩
      refine bNat_elim heval fun g2x hg2x_e heval => bNat_elim heval fun g2y hg2y_e heval =>
        bNat_elim heval fun nsq hnsq_e heval => bNat_elim heval fun a0Norm ha0Norm_e heval =>
        bNat_elim heval fun rho hrho_e heval => ?_
      have hnsq_eq : nsq = f0xi.natAbs * f0xi.natAbs + f0yi.natAbs * f0yi.natAbs := by rw [hnsq_e, hax, hay]
      have ha0Norm_eq : a0Norm = (12 * (if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs) +
          5 * (if f0xi.natAbs ≥ f0yi.natAbs then f0yi.natAbs else f0xi.natAbs)) / 13 := by rw [ha0Norm_e, ha0Linf, hax, hay]
      have haf2x : (if g2x ≥ F2_OFF then g2x - F2_OFF else F2_OFF - g2x) = f2xi.natAbs := by rw [hg2x_e, hux, hox, hq_fold]; exact haf2x0
      have haf2y : (if g2y ≥ F2_OFF then g2y - F2_OFF else F2_OFF - g2y) = f2yi.natAbs := by rw [hg2y_e, huy, hoy, hq_fold]; exact haf2y0
      let f2N := if f2xi.natAbs ≥ f2yi.natAbs then f2xi.natAbs + (f2yi.natAbs + 1) / 2
                 else f2yi.natAbs + (f2xi.natAbs + 1) / 2
      let errNum := q.ef0 + (6 * q.ef1 * rHi + 3 * q.ef2 * r2S + q.m3S * r3S + SIX_S_NAT - 1) / SIX_S_NAT
      have hrho_eq : rho = (2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT + 2 * a0Norm - 1) / (2 * a0Norm) + 8 := by
        rw [hrho_e]; dsimp only [f1N, f2N, errNum]; rw [haf1x, haf1y, haf2x, haf2y, hq_fold]
      by_cases hrho : rho < RHO_MAX
      · simp only [hrho, ↓reduceIte] at heval
        refine bNat_elim heval fun q1xMag hq1xMag_e heval => bNat_elim heval fun c2Mag hc2Mag_e heval => ?_
        have hrho_f : (2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT +
            2 * ((12 * (if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs) +
              5 * (if f0xi.natAbs ≥ f0yi.natAbs then f0yi.natAbs else f0xi.natAbs)) / 13) - 1) /
            (2 * ((12 * (if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs) +
              5 * (if f0xi.natAbs ≥ f0yi.natAbs then f0yi.natAbs else f0xi.natAbs)) / 13)) + 8 < RHO_MAX := by
          rw [← ha0Norm_eq, ← hrho_eq]; exact hrho
        have hnsq_pos' : 0 < nsq := by rw [hnsq_eq]; exact hnsq_pos
        have hdot1' : ((g1y * f0y + g1x * F0_OFF + f0x * F1_OFF : Nat) : Int) - ((g1x * f0x + g1y * F0_OFF + f0y * F1_OFF : Nat) : Int) =
            f1xi * f0xi + f1yi * f0yi := by rw [hg1x_e, hg1y_e, hf0x_e, hf0y_e, hux, huy, hox, hoy, hq_fold]; exact hdot1
        have hcross1' : ((g1y * f0x + g1x * f0y + F01_C2 : Nat) : Int) - (((g1y + g1x) * F0_OFF + (f0x + f0y) * F1_OFF : Nat) : Int) =
            f1yi * f0xi - f1xi * f0yi := by rw [hg1x_e, hg1y_e, hf0x_e, hf0y_e, hux, huy, hox, hoy, hq_fold]; exact hcross1
        have hdot2' : (((g2x + g2y) * F0_OFF + (f0x + f0y) * F2_OFF : Nat) : Int) - ((g2x * f0x + g2y * f0y + F02_C2 : Nat) : Int) =
            f2xi * f0xi + f2yi * f0yi := by rw [hg2x_e, hg2y_e, hf0x_e, hf0y_e, hux, huy, hox, hoy, hq_fold]; exact hdot2
        let p1x := g1y * f0y + g1x * F0_OFF + f0x * F1_OFF
        let n1x := g1x * f0x + g1y * F0_OFF + f0y * F1_OFF
        let p1y := g1y * f0x + g1x * f0y + F01_C2
        let n1y := (g1y + g1x) * F0_OFF + (f0x + f0y) * F1_OFF
        let p2x := (g2x + g2y) * F0_OFF + (f0x + f0y) * F2_OFF
        let n2x := g2x * f0x + g2y * f0y + F02_C2
        let q1x := divFloorInt ((f1xi * f0xi + f1yi * f0yi) * S_INT) nsq
        let q1y := divFloorInt ((f1yi * f0xi - f1xi * f0yi) * S_INT) nsq
        let q2x := divFloorInt ((f2xi * f0xi + f2yi * f0yi) * S_INT) nsq
        let c2Hi := divCeilInt (q2x + Int.ofNat ((q1y.natAbs * q1y.natAbs) / S_NAT) - Int.ofNat ((q1x.natAbs * q1x.natAbs) / S_NAT) + 2) 2
        let q1yMag := if p1y ≥ n1y then ((p1y - n1y) * S_NAT) / nsq else ((n1y - p1y) * S_NAT + nsq - 1) / nsq
        let q2xMag := if p2x ≥ n2x then ((p2x - n2x) * S_NAT) / nsq else ((n2x - p2x) * S_NAT + nsq - 1) / nsq
        let c2PosNum := (if p2x ≥ n2x then q2xMag else 0) + (q1yMag * q1yMag) / S_NAT + 2
        let c2NegNum := (if p2x ≥ n2x then 0 else q2xMag) + (q1xMag * q1xMag) / S_NAT
        have hq1m_abs : q1xMag = q1x.natAbs := by rw [hq1xMag_e, pos_neg_mag_natAbs hnsq_pos', hdot1']
        have hq1y_abs : q1yMag = q1y.natAbs := by dsimp only [q1yMag]; rw [pos_neg_mag_natAbs hnsq_pos', hcross1']
        have hq1_int : (if p1x ≥ n1x then Int.ofNat q1xMag else -Int.ofNat q1xMag) = q1x := by
          rw [hq1xMag_e]; split_ifs with h <;> (have := pos_neg_divFloor_eq (p := p1x) (n := n1x) hnsq_pos'; simp only [h, ↓reduceIte] at this; rw [hdot1'] at this; exact this)
        have hc2_int : (if c2PosNum ≥ c2NegNum then Int.ofNat c2Mag else -Int.ofNat c2Mag) = c2Hi := by
          have h := c2_num_sign_mag_eq (p2 := p2x) (n2 := n2x) (q1x2 := (q1xMag * q1xMag) / S_NAT)
            (q1y2 := (q1yMag * q1yMag) / S_NAT) hnsq_pos'
          dsimp only at h; rw [hdot2'] at h
          rw [hc2Mag_e]; change (if c2PosNum ≥ c2NegNum then Int.ofNat (if c2PosNum ≥ c2NegNum then (c2PosNum - c2NegNum + 1) / 2 else (c2NegNum - c2PosNum) / 2) else -Int.ofNat (if c2PosNum ≥ c2NegNum then (c2PosNum - c2NegNum + 1) / 2 else (c2NegNum - c2PosNum) / 2)) = _
          rw [h]; dsimp only [c2Hi]; rw [hq1m_abs, hq1y_abs]
        let eU := (errNum * S_NAT + a0Norm - 1) / a0Norm + 8
        let q2r2 := (f2N * r2S + 2 * a0Norm - 1) / (2 * a0Norm) + 4
        let logTail := (rho * rho * rho + THREE_S_NAT * (S_NAT - rho) - 1) / (THREE_S_NAT * (S_NAT - rho))
        let polyTail := (eU * (S_NAT + rho) + rho * q2r2 + S_NAT - 1) / S_NAT + 16
        let dl := logTail + polyTail
        have hqa3 := quad_approx_err3 hk hr0 hr hr2 hr3 huR hvR
        have hstep : ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
            ‖numQuad320 (u320, v320) w‖ ^ 2 ≤
              ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * ((dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s + ((c2Hi : ℝ) / S_REAL) * s ^ 2)) := by
          intro s hs w
          have h1 := hqa3 s hs; dsimp only at h1; rw [← hnq_eq w] at h1
          rcases factor_o2_step hs hr hr2 hrHi_lt h1 ha0_pos hrho_f with ⟨hne, _, hhi, _⟩
          rw [← hnsq_eq, ← ha0Norm_eq, ← hrho_eq] at hhi
          exact sq_le_of_log_le hnsq_pos' (norm_pos_iff.mpr hne) (by linarith)
        rw [hq_fold, haf2x, haf2y] at heval; subst heval
        rcases ih qrest halign_rest hbounds_rest (prod * nsq) (cnt + 1) (dSum + dl)
          (if p1x ≥ n1x then q1p + q1xMag else q1p) (if p1x ≥ n1x then q1n else q1n + q1xMag)
          (if c2PosNum ≥ c2NegNum then c2p + c2Mag else c2p) (if c2PosNum ≥ c2NegNum then c2n else c2n + c2Mag)
          (Nat.mul_pos hprod0 hnsq_pos') with ⟨hpr', hrec⟩
        refine ⟨hpr', fun s hs => ?_⟩
        have hR := hrec s hs; rw [prod_step_scale] at hR
        have hq1s : (((if p1x ≥ n1x then q1p + q1xMag else q1p : Nat) : Int) - ((if p1x ≥ n1x then q1n else q1n + q1xMag : Nat) : Int)) =
            ((q1p : Int) - (q1n : Int)) + q1x := by
          have := sign_mag_acc_add (decide (p1x ≥ n1x)) q1p q1n q1xMag; simp only [decide_eq_true_eq] at this; rw [this, hq1_int]
        have hc2s : (((if c2PosNum ≥ c2NegNum then c2p + c2Mag else c2p : Nat) : Int) - ((if c2PosNum ≥ c2NegNum then c2n else c2n + c2Mag : Nat) : Int)) =
            ((c2p : Int) - (c2n : Int)) + c2Hi := by
          have := sign_mag_acc_add (decide (c2PosNum ≥ c2NegNum)) c2p c2n c2Mag; simp only [decide_eq_true_eq] at this
          rw [this, hc2_int]
        rw [hq1s, hc2s] at hR
        have hE : ((dSum + dl : Nat) : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) + q1x : Int) : ℝ) / S_REAL * s +
            (((c2p : Int) - (c2n : Int) + c2Hi : Int) : ℝ) / S_REAL * s ^ 2 =
            ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
              (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2) +
            ((dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s + ((c2Hi : ℝ) / S_REAL) * s ^ 2) := by
          push_cast; ring
        rw [hE] at hR; simp only [List.map_cons, List.prod_cons]
        exact chain_upper_prod (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg qrest _) (hstep s hs) hR
      · simp only [hrho, ↓reduceIte] at heval
        refine bNat_elim heval fun ptMax hpt_e heval => ?_
        exact hpt_case ptMax (by rw [hpt_e, hax, hay, haf1x, haf1y, hq_fold]) heval

theorem evalNumQuadsO2Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S r3S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hr3 : r ^ 3 ≤ (r3S : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    (chunks : List (List (Int × Int))) (q320 : List (Int × Int))
    (halign : checkNumQuadsAlign52 q320 chunks.flatten = true)
    (hbounds : chunks.all (·.all fun uv => uv.1.natAbs ≤ 6 * S_NAT && uv.2.natAbs ≤ 8 * S_NAT) = true)
    (m : Nat) (hm0 : 0 < m) (e : Int) (dSum q1p q1n c2p c2n : Nat) :
    let zp := buildZPowers52 k d
    let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
    let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
    let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
    let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
    let res := evalNumQuadsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y
      (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
      (chunks.map (·.map mkQFactorNat)) m e dSum q1p q1n c2p c2n
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < res.1 ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
        (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
          Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
            (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2))) ≤
      ((res.1 : ℝ) / S_REAL) * (2 : ℝ) ^ res.2.1 *
        Real.exp (2 * ((res.2.2.1 : ℝ) / S_REAL +
          (((res.2.2.2.1 : Int) - (res.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
          (((res.2.2.2.2.2.1 : Int) - (res.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) := by
  induction chunks generalizing q320 m e dSum q1p q1n c2p c2n with
  | nil =>
    cases q320 with
    | cons _ _ => simp [checkNumQuadsAlign52] at halign
    | nil =>
      intro zp z1x z1y z2x z2y z3x z3y z4x z4y res tm
      simp only [res, List.map_nil, evalNumQuadsO2Nat]; exact ⟨hm0, fun _ _ => by simp⟩
  | cons c cs ih =>
    intro zp z1x z1y z2x z2y z3x z3y z4x z4y res tm
    simp only [List.flatten_cons] at halign
    set klen := c.length
    have htd := checkNumQuadsAlign52_take_drop halign klen
    rw [show (c ++ cs.flatten).take klen = c by simp [klen],
        show (c ++ cs.flatten).drop klen = cs.flatten by simp [klen]] at htd
    simp only [List.all_cons, Bool.and_eq_true] at hbounds
    simp only [res, List.map_cons, evalNumQuadsO2Nat, bNat_eq, bInt_eq]
    rcases evalNumChunkO2Nat_sound hk hr0 hr hr2 hr3 hrHi_lt c (q320.take klen) htd.1 hbounds.1 1 0 dSum q1p q1n c2p c2n (by norm_num) with ⟨hpr1, hL⟩
    set r1 := evalNumChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S (c.map mkQFactorNat) 1 0 dSum q1p q1n c2p c2n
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
    rcases ih (q320.drop klen) htd.2 hbounds.2 _ hm1_pos _ r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2.1 r1.2.2.2.2.2.1 r1.2.2.2.2.2.2 with ⟨hm', hR⟩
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
    set E0 := 2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
      (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2)
    set E1 := 2 * ((r1.2.2.1 : ℝ) / S_REAL + (((r1.2.2.2.1 : Int) - (r1.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
      (((r1.2.2.2.2.2.1 : Int) - (r1.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)
    have h1 := mul_le_mul_of_nonneg_right (le_trans hne' hmp) (Real.exp_pos E1).le
    have hstep1 : ((q320.take klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
        (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp E0) ≤
        (((mulNormPairHiS m e (normWideHi52 r1.1 r1.2.1).1 (normWideHi52 r1.1 r1.2.1).2).1 : ℝ) / S_REAL) *
        (2 : ℝ) ^ (mulNormPairHiS m e (normWideHi52 r1.1 r1.2.1).1 (normWideHi52 r1.1 r1.2.1).2).2 * Real.exp E1 := by
      have ha : ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * (((q320.take klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod * Real.exp E0) =
        ((q320.take klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod * (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp E0) := by ring
      have hb : ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * ((r1.1 : ℝ) / S_REAL ^ (2 * r1.2.1) * Real.exp E1) =
        (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * ((r1.1 : ℝ) / S_REAL ^ (2 * r1.2.1))) * Real.exp E1 := by ring
      linarith only [hmL, h1, ha, hb]
    have h2 := mul_le_mul_of_nonneg_left hstep1 (list_sq_prod_nonneg (q320.drop klen) (fun q => numQuad320 q w))
    have hR' := hR s hs
    linarith only [h2, hR', show ((q320.drop klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
      (((q320.take klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod * (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp E0)) =
      ((q320.take klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
      ((q320.drop klen).map (fun q => ‖numQuad320 q w‖ ^ 2)).prod *
      (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp E0) by ring]

theorem evalNumLinsO2Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S r3S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hr3 : r ^ 3 ≤ (r3S : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    (ls : List Int) (l320 : List Int)
    (halign : checkNumLinsAlign52 l320 ls = true)
    (hbounds : ls.all (fun a => a.natAbs ≤ 6 * S_NAT) = true)
    (prod cnt dSum q1p q1n c2p c2n : Nat) (hprod0 : 0 < prod) :
    let zp := buildZPowers52 k d
    let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
    let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
    let res := evalNumLinsO2Nat z1x z1y z2x z2y rHi r2S r3S
      (ls.map (fun a => (a + Int.ofNat A_OFF).toNat)) prod cnt dSum q1p q1n c2p c2n
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < res.1 ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (l320.map (fun a => ‖numLin320 a w‖ ^ 2)).prod *
        (((prod : ℝ) / S_REAL ^ (2 * cnt)) *
          Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
            (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2))) ≤
      ((res.1 : ℝ) / S_REAL ^ (2 * res.2.1)) *
        Real.exp (2 * ((res.2.2.1 : ℝ) / S_REAL +
          (((res.2.2.2.1 : Int) - (res.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
          (((res.2.2.2.2.2.1 : Int) - (res.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) := by
  have hzp := zpowers_abs_le hk
  induction ls generalizing l320 prod cnt dSum q1p q1n c2p c2n with
  | nil =>
    cases l320 with
    | cons _ _ => simp [checkNumLinsAlign52] at halign
    | nil =>
      intro zp z1x z1y z2x z2y res tm
      simp only [res, List.map_nil, evalNumLinsO2Nat]; exact ⟨hprod0, fun _ _ => by simp⟩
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
        ⟨hf0x, hf0y, hf1x, hf1y, hf2x, hf2y, hdot1, hcross1, hdot2⟩
      set f0xi := a + zp.z1x - zp.z2x; set f0yi := zp.z1y - zp.z2y
      set f1xi := -(zp.z1y - 2 * zp.z2y); set f1yi := zp.z1x - 2 * zp.z2x
      set f2xi := -(zp.z1x - 4 * zp.z2x); set f2yi := -(zp.z1y - 4 * zp.z2y)
      have hax0 := absDiff_eq_natAbs_of_sub hf0x; have hay0 := absDiff_eq_natAbs_of_sub hf0y
      have haf1x0 := absDiff_eq_natAbs_of_sub_rev hf1x; have haf1y0 := absDiff_eq_natAbs_of_sub hf1y
      have haf2x0 := absDiff_eq_natAbs_of_sub_rev hf2x; have haf2y0 := absDiff_eq_natAbs_of_sub_rev hf2y
      suffices hmain : ∀ r' : Nat × Nat × Nat × Nat × Nat × Nat × Nat,
          evalNumLinsO2Nat z1x z1y z2x z2y rHi r2S r3S
            ((a :: rest).map (fun x => (x + Int.ofNat A_OFF).toNat)) prod cnt dSum q1p q1n c2p c2n = r' →
          0 < r'.1 ∧
          ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
            ((a320 :: lrest).map (fun a => ‖numLin320 a w‖ ^ 2)).prod *
              (((prod : ℝ) / S_REAL ^ (2 * cnt)) *
                Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
                  (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2))) ≤
            ((r'.1 : ℝ) / S_REAL ^ (2 * r'.2.1)) *
              Real.exp (2 * ((r'.2.2.1 : ℝ) / S_REAL +
                (((r'.2.2.2.1 : Int) - (r'.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
                (((r'.2.2.2.2.2.1 : Int) - (r'.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) by
        exact hmain res rfl
      intro r' heval
      simp only [List.map_cons, evalNumLinsO2Nat] at heval
      refine bNat_elim heval fun f0x hf0x_e heval => bNat_elim heval fun f0y hf0y_e heval =>
        bNat_elim heval fun ax hax_e heval => bNat_elim heval fun ay hay_e heval =>
        bNat_elim heval fun a0Linf ha0Linf_e heval =>
        bNat_elim heval fun g1x hg1x_e heval => bNat_elim heval fun g1y hg1y_e heval => ?_
      have hax : ax = f0xi.natAbs := by rw [hax_e, hf0x_e]; exact hax0
      have hay : ay = f0yi.natAbs := by rw [hay_e, hf0y_e]; exact hay0
      have ha0Linf : a0Linf = if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs := by rw [ha0Linf_e, hax, hay]
      have haf1x : (if g1x ≥ LIN_F1_OFF then g1x - LIN_F1_OFF else LIN_F1_OFF - g1x) = f1xi.natAbs := by rw [hg1x_e]; exact haf1x0
      have haf1y : (if g1y ≥ LIN_F1_OFF then g1y - LIN_F1_OFF else LIN_F1_OFF - g1y) = f1yi.natAbs := by rw [hg1y_e]; exact haf1y0
      let f1N := if f1xi.natAbs ≥ f1yi.natAbs then f1xi.natAbs + (f1yi.natAbs + 1) / 2
                 else f1yi.natAbs + (f1xi.natAbs + 1) / 2
      have hnl_eq : ∀ w : ℂ, numLin320 a320 w = w + (((a320 : ℝ) / F_REAL : ℝ) : ℂ) := by
        intro w; unfold numLin320; simp only [Complex.ofReal_div]
      have hpt_case : ∀ (ptMax : Nat),
          ptMax = (if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs + (f0yi.natAbs + 1) / 2 else f0yi.natAbs + (f0xi.natAbs + 1) / 2) +
            200 + (2 * (f1N + 332) * rHi + 5 * S_NAT * r2S + TWO_S_NAT - 1) / TWO_S_NAT + 1 →
          evalNumLinsO2Nat z1x z1y z2x z2y rHi r2S r3S
            (rest.map (fun x => (x + Int.ofNat A_OFF).toNat)) (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n c2p c2n = r' →
          0 < r'.1 ∧
          ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
            ((a320 :: lrest).map (fun a => ‖numLin320 a w‖ ^ 2)).prod *
              (((prod : ℝ) / S_REAL ^ (2 * cnt)) *
                Real.exp (2 * ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
                  (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2))) ≤
            ((r'.1 : ℝ) / S_REAL ^ (2 * r'.2.1)) *
              Real.exp (2 * ((r'.2.2.1 : ℝ) / S_REAL +
                (((r'.2.2.2.1 : Int) - (r'.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
                (((r'.2.2.2.2.2.1 : Int) - (r'.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) := by
        intro ptMax hpt_e hrec_e
        subst hrec_e
        have hpt0 : 0 < ptMax * ptMax := by rw [hpt_e]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        rcases ih lrest halign_rest hbounds_rest (prod * (ptMax * ptMax)) (cnt + 1) dSum q1p q1n c2p c2n
          (Nat.mul_pos hprod0 hpt0) with ⟨hpr', hrec⟩
        refine ⟨hpr', fun s hs => ?_⟩
        set w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
        have h2 := (lin_approx_err_o1 hk hr0 hr hr2 haR s hs).2; rw [← hnl_eq w] at h2
        rcases factor_ptMax_bound h2 with ⟨_, hsqA⟩
        rw [← hpt_e] at hsqA
        have hsqA' : ‖numLin320 a320 w‖ ^ 2 ≤ (((ptMax * ptMax : Nat) : ℝ) / S_REAL ^ 2) * Real.exp (2 * 0) := by
          rw [mul_zero, Real.exp_zero, mul_one]; exact hsqA
        have hR := hrec s hs; rw [prod_step_scale] at hR
        rw [← add_zero ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s + (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2)] at hR
        simp only [List.map_cons, List.prod_cons]
        exact chain_upper_prod (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg lrest _) hsqA' hR
      by_cases hlow : a0Linf ≤ 264
      · simp only [hlow, ↓reduceIte] at heval
        refine bNat_elim heval fun ptMax hpt_e heval => ?_
        exact hpt_case ptMax (by rw [hpt_e, hax, hay, haf1x, haf1y]) heval
      simp only [hlow, ↓reduceIte] at heval
      have hlow' : ¬ ((if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs) ≤ 200 + 64) := by rwa [← ha0Linf]
      rcases a0Norm_pos_of_gt_64 (ef0 := 200) hlow' with ⟨ha0_pos, hnsq_pos⟩
      refine bNat_elim heval fun g2x hg2x_e heval => bNat_elim heval fun g2y hg2y_e heval =>
        bNat_elim heval fun nsq hnsq_e heval => bNat_elim heval fun a0Norm ha0Norm_e heval =>
        bNat_elim heval fun rho hrho_e heval => ?_
      have hnsq_eq : nsq = f0xi.natAbs * f0xi.natAbs + f0yi.natAbs * f0yi.natAbs := by rw [hnsq_e, hax, hay]
      have ha0Norm_eq : a0Norm = (12 * (if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs) +
          5 * (if f0xi.natAbs ≥ f0yi.natAbs then f0yi.natAbs else f0xi.natAbs)) / 13 := by rw [ha0Norm_e, ha0Linf, hax, hay]
      have haf2x : (if g2x ≥ LIN_F2_OFF then g2x - LIN_F2_OFF else LIN_F2_OFF - g2x) = f2xi.natAbs := by rw [hg2x_e]; exact haf2x0
      have haf2y : (if g2y ≥ LIN_F2_OFF then g2y - LIN_F2_OFF else LIN_F2_OFF - g2y) = f2yi.natAbs := by rw [hg2y_e]; exact haf2y0
      let f2N := if f2xi.natAbs ≥ f2yi.natAbs then f2xi.natAbs + (f2yi.natAbs + 1) / 2
                 else f2yi.natAbs + (f2xi.natAbs + 1) / 2
      let errNum := 200 + (1992 * rHi + 1800 * r2S + 9 * S_NAT * r3S + SIX_S_NAT - 1) / SIX_S_NAT
      have hrho_eq : rho = (2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT + 2 * a0Norm - 1) / (2 * a0Norm) + 8 := by
        rw [hrho_e]; dsimp only [f1N, f2N, errNum]; rw [haf1x, haf1y, haf2x, haf2y]
      by_cases hrho : rho < RHO_MAX
      · simp only [hrho, ↓reduceIte] at heval
        refine bNat_elim heval fun q1xMag hq1xMag_e heval => bNat_elim heval fun c2Mag hc2Mag_e heval => ?_
        have hrho_f : (2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT +
            2 * ((12 * (if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs) +
              5 * (if f0xi.natAbs ≥ f0yi.natAbs then f0yi.natAbs else f0xi.natAbs)) / 13) - 1) /
            (2 * ((12 * (if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs) +
              5 * (if f0xi.natAbs ≥ f0yi.natAbs then f0yi.natAbs else f0xi.natAbs)) / 13)) + 8 < RHO_MAX := by
          rw [← ha0Norm_eq, ← hrho_eq]; exact hrho
        have hnsq_pos' : 0 < nsq := by rw [hnsq_eq]; exact hnsq_pos
        have hdot1' : ((g1y * f0y + g1x * LIN_F0_OFF + f0x * LIN_F1_OFF : Nat) : Int) - ((g1x * f0x + g1y * LIN_F0_OFF + f0y * LIN_F1_OFF : Nat) : Int) =
            f1xi * f0xi + f1yi * f0yi := by rw [hg1x_e, hg1y_e, hf0x_e, hf0y_e]; exact hdot1
        have hcross1' : ((g1y * f0x + g1x * f0y + LIN_F01_C2 : Nat) : Int) - (((g1y + g1x) * LIN_F0_OFF + (f0x + f0y) * LIN_F1_OFF : Nat) : Int) =
            f1yi * f0xi - f1xi * f0yi := by rw [hg1x_e, hg1y_e, hf0x_e, hf0y_e]; exact hcross1
        have hdot2' : (((g2x + g2y) * LIN_F0_OFF + (f0x + f0y) * LIN_F2_OFF : Nat) : Int) - ((g2x * f0x + g2y * f0y + LIN_F02_C2 : Nat) : Int) =
            f2xi * f0xi + f2yi * f0yi := by rw [hg2x_e, hg2y_e, hf0x_e, hf0y_e]; exact hdot2
        let p1x := g1y * f0y + g1x * LIN_F0_OFF + f0x * LIN_F1_OFF
        let n1x := g1x * f0x + g1y * LIN_F0_OFF + f0y * LIN_F1_OFF
        let p1y := g1y * f0x + g1x * f0y + LIN_F01_C2
        let n1y := (g1y + g1x) * LIN_F0_OFF + (f0x + f0y) * LIN_F1_OFF
        let p2x := (g2x + g2y) * LIN_F0_OFF + (f0x + f0y) * LIN_F2_OFF
        let n2x := g2x * f0x + g2y * f0y + LIN_F02_C2
        let q1x := divFloorInt ((f1xi * f0xi + f1yi * f0yi) * S_INT) nsq
        let q1y := divFloorInt ((f1yi * f0xi - f1xi * f0yi) * S_INT) nsq
        let q2x := divFloorInt ((f2xi * f0xi + f2yi * f0yi) * S_INT) nsq
        let c2Hi := divCeilInt (q2x + Int.ofNat ((q1y.natAbs * q1y.natAbs) / S_NAT) - Int.ofNat ((q1x.natAbs * q1x.natAbs) / S_NAT) + 2) 2
        let q1yMag := if p1y ≥ n1y then ((p1y - n1y) * S_NAT) / nsq else ((n1y - p1y) * S_NAT + nsq - 1) / nsq
        let q2xMag := if p2x ≥ n2x then ((p2x - n2x) * S_NAT) / nsq else ((n2x - p2x) * S_NAT + nsq - 1) / nsq
        let c2PosNum := (if p2x ≥ n2x then q2xMag else 0) + (q1yMag * q1yMag) / S_NAT + 2
        let c2NegNum := (if p2x ≥ n2x then 0 else q2xMag) + (q1xMag * q1xMag) / S_NAT
        have hq1m_abs : q1xMag = q1x.natAbs := by rw [hq1xMag_e, pos_neg_mag_natAbs hnsq_pos', hdot1']
        have hq1y_abs : q1yMag = q1y.natAbs := by dsimp only [q1yMag]; rw [pos_neg_mag_natAbs hnsq_pos', hcross1']
        have hq1_int : (if p1x ≥ n1x then Int.ofNat q1xMag else -Int.ofNat q1xMag) = q1x := by
          rw [hq1xMag_e]; split_ifs with h <;> (have := pos_neg_divFloor_eq (p := p1x) (n := n1x) hnsq_pos'; simp only [h, ↓reduceIte] at this; rw [hdot1'] at this; exact this)
        have hc2_int : (if c2PosNum ≥ c2NegNum then Int.ofNat c2Mag else -Int.ofNat c2Mag) = c2Hi := by
          have h := c2_num_sign_mag_eq (p2 := p2x) (n2 := n2x) (q1x2 := (q1xMag * q1xMag) / S_NAT)
            (q1y2 := (q1yMag * q1yMag) / S_NAT) hnsq_pos'
          dsimp only at h; rw [hdot2'] at h
          rw [hc2Mag_e]; change (if c2PosNum ≥ c2NegNum then Int.ofNat (if c2PosNum ≥ c2NegNum then (c2PosNum - c2NegNum + 1) / 2 else (c2NegNum - c2PosNum) / 2) else -Int.ofNat (if c2PosNum ≥ c2NegNum then (c2PosNum - c2NegNum + 1) / 2 else (c2NegNum - c2PosNum) / 2)) = _
          rw [h]; dsimp only [c2Hi]; rw [hq1m_abs, hq1y_abs]
        let eU := (errNum * S_NAT + a0Norm - 1) / a0Norm + 8
        let q2r2 := (f2N * r2S + 2 * a0Norm - 1) / (2 * a0Norm) + 4
        let logTail := (rho * rho * rho + THREE_S_NAT * (S_NAT - rho) - 1) / (THREE_S_NAT * (S_NAT - rho))
        let polyTail := (eU * (S_NAT + rho) + rho * q2r2 + S_NAT - 1) / S_NAT + 16
        let dl := logTail + polyTail
        have hla3 := lin_approx_err3 hk hr0 hr hr2 hr3 haR
        have hstep : ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
            ‖numLin320 a320 w‖ ^ 2 ≤
              ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * ((dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s + ((c2Hi : ℝ) / S_REAL) * s ^ 2)) := by
          intro s hs w
          have h1 := hla3 s hs; dsimp only at h1; rw [← hnl_eq w] at h1
          rcases factor_o2_step hs hr hr2 hrHi_lt h1 ha0_pos hrho_f with ⟨hne, _, hhi, _⟩
          rw [← hnsq_eq, ← ha0Norm_eq, ← hrho_eq] at hhi
          exact sq_le_of_log_le hnsq_pos' (norm_pos_iff.mpr hne) (by linarith)
        rw [haf2x, haf2y] at heval; subst heval
        rcases ih lrest halign_rest hbounds_rest (prod * nsq) (cnt + 1) (dSum + dl)
          (if p1x ≥ n1x then q1p + q1xMag else q1p) (if p1x ≥ n1x then q1n else q1n + q1xMag)
          (if c2PosNum ≥ c2NegNum then c2p + c2Mag else c2p) (if c2PosNum ≥ c2NegNum then c2n else c2n + c2Mag)
          (Nat.mul_pos hprod0 hnsq_pos') with ⟨hpr', hrec⟩
        refine ⟨hpr', fun s hs => ?_⟩
        have hR := hrec s hs; rw [prod_step_scale] at hR
        have hq1s : (((if p1x ≥ n1x then q1p + q1xMag else q1p : Nat) : Int) - ((if p1x ≥ n1x then q1n else q1n + q1xMag : Nat) : Int)) =
            ((q1p : Int) - (q1n : Int)) + q1x := by
          have := sign_mag_acc_add (decide (p1x ≥ n1x)) q1p q1n q1xMag; simp only [decide_eq_true_eq] at this; rw [this, hq1_int]
        have hc2s : (((if c2PosNum ≥ c2NegNum then c2p + c2Mag else c2p : Nat) : Int) - ((if c2PosNum ≥ c2NegNum then c2n else c2n + c2Mag : Nat) : Int)) =
            ((c2p : Int) - (c2n : Int)) + c2Hi := by
          have := sign_mag_acc_add (decide (c2PosNum ≥ c2NegNum)) c2p c2n c2Mag; simp only [decide_eq_true_eq] at this
          rw [this, hc2_int]
        rw [hq1s, hc2s] at hR
        have hE : ((dSum + dl : Nat) : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) + q1x : Int) : ℝ) / S_REAL * s +
            (((c2p : Int) - (c2n : Int) + c2Hi : Int) : ℝ) / S_REAL * s ^ 2 =
            ((dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
              (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2) +
            ((dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s + ((c2Hi : ℝ) / S_REAL) * s ^ 2) := by
          push_cast; ring
        rw [hE] at hR; simp only [List.map_cons, List.prod_cons]
        exact chain_upper_prod (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg lrest _) (hstep s hs) hR
      · simp only [hrho, ↓reduceIte] at heval
        refine bNat_elim heval fun ptMax hpt_e heval => ?_
        exact hpt_case ptMax (by rw [hpt_e, hax, hay, haf1x, haf1y]) heval

end ZhangZagierC82aUB
