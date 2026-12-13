module

public import C82aUB.Ord2SoundC1


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex


theorem c2_den_sign_mag_eq {p2 n2 d q1x2 q1y2 : Nat} (hd : 0 < d) :
    let q2xPos := p2 ≥ n2
    let q2xMag := if q2xPos then ((p2 - n2) * S_NAT) / d else ((n2 - p2) * S_NAT + d - 1) / d
    let q2x := divFloorInt (((p2 : Int) - (n2 : Int)) * S_INT) d
    let c2PosNum := (if q2xPos then q2xMag else 0) + q1y2
    let c2NegNum := (if q2xPos then 0 else q2xMag) + q1x2 + 2
    let c2IsPos := c2PosNum ≥ c2NegNum
    let c2Mag := if c2IsPos then (c2PosNum - c2NegNum) / 2 else (c2NegNum - c2PosNum + 1) / 2
    (if c2IsPos then Int.ofNat c2Mag else -Int.ofNat c2Mag) =
      divFloorInt (q2x + Int.ofNat q1y2 - Int.ofNat q1x2 - 2) 2 := by
  intro q2xPos q2xMag q2x c2PosNum c2NegNum c2IsPos c2Mag
  have hq2 := pos_neg_divFloor_eq (p := p2) (n := n2) hd
  have hsub : (c2PosNum : Int) - (c2NegNum : Int) = q2x + Int.ofNat q1y2 - Int.ofNat q1x2 - 2 := by
    dsimp only [c2PosNum, c2NegNum, q2x]
    rw [← hq2]
    by_cases h : p2 ≥ n2
    · simp only [q2xPos, h, ↓reduceIte, q2xMag, Int.ofNat_eq_natCast]; push_cast; ring
    · simp only [q2xPos, h, ↓reduceIte, q2xMag, Int.ofNat_eq_natCast]; push_cast; ring
  rw [← hsub, ← pos_neg_div2Floor_eq c2PosNum c2NegNum]
  by_cases hc : c2PosNum ≥ c2NegNum <;> simp only [c2IsPos, c2Mag, hc, ↓reduceIte]

theorem c2_num_sign_mag_eq {p2 n2 d q1x2 q1y2 : Nat} (hd : 0 < d) :
    let q2xPos := p2 ≥ n2
    let q2xMag := if q2xPos then ((p2 - n2) * S_NAT) / d else ((n2 - p2) * S_NAT + d - 1) / d
    let q2x := divFloorInt (((p2 : Int) - (n2 : Int)) * S_INT) d
    let c2PosNum := (if q2xPos then q2xMag else 0) + q1y2 + 2
    let c2NegNum := (if q2xPos then 0 else q2xMag) + q1x2
    let c2IsPos := c2PosNum ≥ c2NegNum
    let c2Mag := if c2IsPos then (c2PosNum - c2NegNum + 1) / 2 else (c2NegNum - c2PosNum) / 2
    (if c2IsPos then Int.ofNat c2Mag else -Int.ofNat c2Mag) =
      divCeilInt (q2x + Int.ofNat q1y2 - Int.ofNat q1x2 + 2) 2 := by
  intro q2xPos q2xMag q2x c2PosNum c2NegNum c2IsPos c2Mag
  have hq2 := pos_neg_divFloor_eq (p := p2) (n := n2) hd
  have hsub : (c2PosNum : Int) - (c2NegNum : Int) = q2x + Int.ofNat q1y2 - Int.ofNat q1x2 + 2 := by
    dsimp only [c2PosNum, c2NegNum, q2x]
    rw [← hq2]
    by_cases h : p2 ≥ n2
    · simp only [q2xPos, h, ↓reduceIte, q2xMag, Int.ofNat_eq_natCast]; push_cast; ring
    · simp only [q2xPos, h, ↓reduceIte, q2xMag, Int.ofNat_eq_natCast]; push_cast; ring
  rw [← hsub, ← pos_neg_div2Ceil_eq c2PosNum c2NegNum]
  by_cases hc : c2PosNum ≥ c2NegNum <;> simp only [c2IsPos, c2Mag, hc, ↓reduceIte]

theorem sign_mag_acc_add (b : Bool) (p n m : Nat) :
    (((if b then p + m else p : Nat) : Int) - ((if b then n else n + m : Nat) : Int)) =
      ((p : Int) - (n : Int)) + (if b then Int.ofNat m else -Int.ofNat m) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] <;> push_cast <;> ring


private theorem bNat_elim {α : Type} {v : Nat} {f : Nat → α} {y : α}
    (h : bNat v f = y) {P : Prop} (k : ∀ x : Nat, x = v → f x = y → P) : P := by
  rw [bNat_eq] at h; exact k v rfl h

theorem bNat_goal {α : Type} (v : Nat) (f : Nat → α) {P : α → Prop}
    (k : ∀ x : Nat, x = v → P (f x)) : P (bNat v f) := by
  rw [bNat_eq]; exact k v rfl

theorem evalDenChunkO2Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S r3S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hr3 : r ^ 3 ≤ (r3S : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    (qs : List (Int × Int)) (alphas : List (Int × Int))
    (halign : checkDenAlign52 alphas qs = true)
    (hbounds : qs.all (fun uv => uv.1.natAbs ≤ 6 * S_NAT && uv.2.natAbs ≤ 8 * S_NAT) = true)
    (prod cnt dSum q1p q1n c2p c2n ptS : Nat) (hprod0 : 0 < prod)
    {prod' cnt' dSum' q1p' q1n' c2p' c2n' ptS' : Nat}
    (heval :
      let zp := buildZPowers52 k d
      let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
      let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
      let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
      let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
      evalDenChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
        (qs.map mkQFactorNat) prod cnt dSum q1p q1n c2p c2n ptS =
        some (prod', cnt', dSum', q1p', q1n', c2p', c2n', ptS')) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    0 < prod' ∧
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ p ∈ alphas, denQuadExact p w ≠ 0) ∧
      ((prod' : ℝ) / S_REAL ^ (2 * cnt')) *
        Real.exp (2 * (-(dSum' : ℝ) / S_REAL + (((q1p' : Int) - (q1n' : Int) : Int) : ℝ) / S_REAL * s +
          (((c2p' : Int) - (c2n' : Int) : Int) : ℝ) / S_REAL * s ^ 2)) ≤
      ((prod : ℝ) / S_REAL ^ (2 * cnt)) *
        Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
          (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2)) *
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod ∧
      ((prod' : ℝ) / S_REAL ^ (2 * cnt')) * Real.exp (2 * (-(ptS' : ℝ) / S_REAL)) ≤
      ((prod : ℝ) / S_REAL ^ (2 * cnt)) * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod := by
  intro tm
  have hzp := zpowers_abs_le hk
  induction qs generalizing alphas prod cnt dSum q1p q1n c2p c2n ptS with
  | nil =>
    cases alphas with
    | cons _ _ => simp [checkDenAlign52] at halign
    | nil =>
      simp only [List.map_nil, evalDenChunkO2Nat, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
        ⟨hf0x, hf0y, hf1x, hf1y, hf2x, hf2y, hdot1, hcross1, hdot2⟩
      set zp := buildZPowers52 k d; set q := mkQFactorNat (u, v); set omU := S_INT - u
      set f0xi := v + mulF u zp.z1x + mulF omU zp.z2x - 2 * zp.z3x + zp.z4x
      set f0yi := mulF u zp.z1y + mulF omU zp.z2y - 2 * zp.z3y + zp.z4y
      set f1xi := -(mulF u zp.z1y + 2 * mulF omU zp.z2y - 6 * zp.z3y + 4 * zp.z4y)
      set f1yi := mulF u zp.z1x + 2 * mulF omU zp.z2x - 6 * zp.z3x + 4 * zp.z4x
      set f2xi := -(mulF u zp.z1x + 4 * mulF omU zp.z2x - 18 * zp.z3x + 16 * zp.z4x)
      set f2yi := -(mulF u zp.z1y + 4 * mulF omU zp.z2y - 18 * zp.z3y + 16 * zp.z4y)
      have hax0 := absDiff_eq_natAbs_of_sub hf0x; have hay0 := absDiff_eq_natAbs_of_sub hf0y
      have haf1x0 := absDiff_eq_natAbs_of_sub_rev hf1x; have haf1y0 := absDiff_eq_natAbs_of_sub hf1y
      have haf2x0 := absDiff_eq_natAbs_of_sub_rev hf2x; have haf2y0 := absDiff_eq_natAbs_of_sub_rev hf2y
      simp only [List.map_cons, evalDenChunkO2Nat] at heval
      refine bNat_elim heval fun ux hux heval => bNat_elim heval fun uy huy heval =>
        bNat_elim heval fun ox hox heval => bNat_elim heval fun oy hoy heval =>
        bNat_elim heval fun f0x hf0x_e heval => bNat_elim heval fun f0y hf0y_e heval =>
        bNat_elim heval fun ax hax_e heval => bNat_elim heval fun ay hay_e heval =>
        bNat_elim heval fun a0Linf ha0Linf_e heval => ?_
      have hq_fold : mkQFactorNat (u, v) = q := rfl
      have hax : ax = f0xi.natAbs := by rw [hax_e, hf0x_e, hux, hox, hq_fold]; exact hax0
      have hay : ay = f0yi.natAbs := by rw [hay_e, hf0y_e, huy, hoy, hq_fold]; exact hay0
      have ha0Linf : a0Linf = if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs := by rw [ha0Linf_e, hax, hay]
      by_cases hlow : a0Linf ≤ (mkQFactorNat (u, v)).ef0 + 64
      · simp only [hlow, ↓reduceIte] at heval; cases heval
      simp only [hlow, ↓reduceIte] at heval
      have hlow' : ¬ ((if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs) ≤ q.ef0 + 64) := by rwa [← ha0Linf]
      rcases a0Norm_pos_of_gt_64 hlow' with ⟨ha0_pos, hnsq_pos⟩
      refine bNat_elim heval fun g1x hg1x_e heval => bNat_elim heval fun g1y hg1y_e heval =>
        bNat_elim heval fun g2x hg2x_e heval => bNat_elim heval fun g2y hg2y_e heval =>
        bNat_elim heval fun nsq hnsq_e heval => bNat_elim heval fun a0Norm ha0Norm_e heval =>
        bNat_elim heval fun rho hrho_e heval => ?_
      have hnsq_eq : nsq = f0xi.natAbs * f0xi.natAbs + f0yi.natAbs * f0yi.natAbs := by rw [hnsq_e, hax, hay]
      have ha0Norm_eq : a0Norm = (12 * (if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs) +
          5 * (if f0xi.natAbs ≥ f0yi.natAbs then f0yi.natAbs else f0xi.natAbs)) / 13 := by rw [ha0Norm_e, ha0Linf, hax, hay]
      have haf1x : (if g1x ≥ F1_OFF then g1x - F1_OFF else F1_OFF - g1x) = f1xi.natAbs := by rw [hg1x_e, huy, hoy, hq_fold]; exact haf1x0
      have haf1y : (if g1y ≥ F1_OFF then g1y - F1_OFF else F1_OFF - g1y) = f1yi.natAbs := by rw [hg1y_e, hux, hox, hq_fold]; exact haf1y0
      have haf2x : (if g2x ≥ F2_OFF then g2x - F2_OFF else F2_OFF - g2x) = f2xi.natAbs := by rw [hg2x_e, hux, hox, hq_fold]; exact haf2x0
      have haf2y : (if g2y ≥ F2_OFF then g2y - F2_OFF else F2_OFF - g2y) = f2yi.natAbs := by rw [hg2y_e, huy, hoy, hq_fold]; exact haf2y0
      let f1N := if f1xi.natAbs ≥ f1yi.natAbs then f1xi.natAbs + (f1yi.natAbs + 1) / 2
                 else f1yi.natAbs + (f1xi.natAbs + 1) / 2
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
        let c2Lo := divFloorInt (q2x + Int.ofNat ((q1y.natAbs * q1y.natAbs) / S_NAT) - Int.ofNat ((q1x.natAbs * q1x.natAbs) / S_NAT) - 2) 2
        let q1yMag := if p1y ≥ n1y then ((p1y - n1y) * S_NAT) / nsq else ((n1y - p1y) * S_NAT + nsq - 1) / nsq
        let q2xMag := if p2x ≥ n2x then ((p2x - n2x) * S_NAT) / nsq else ((n2x - p2x) * S_NAT + nsq - 1) / nsq
        let c2PosNum := (if p2x ≥ n2x then q2xMag else 0) + (q1yMag * q1yMag) / S_NAT
        let c2NegNum := (if p2x ≥ n2x then 0 else q2xMag) + (q1xMag * q1xMag) / S_NAT + 2
        have hq1m_abs : q1xMag = q1x.natAbs := by rw [hq1xMag_e, pos_neg_mag_natAbs hnsq_pos', hdot1']
        have hq1y_abs : q1yMag = q1y.natAbs := by dsimp only [q1yMag]; rw [pos_neg_mag_natAbs hnsq_pos', hcross1']
        have hq1_int : (if p1x ≥ n1x then Int.ofNat q1xMag else -Int.ofNat q1xMag) = q1x := by
          rw [hq1xMag_e]; split_ifs with h <;> (have := pos_neg_divFloor_eq (p := p1x) (n := n1x) hnsq_pos'; simp only [h, ↓reduceIte] at this; rw [hdot1'] at this; exact this)
        have hc2_int : (if c2PosNum ≥ c2NegNum then Int.ofNat c2Mag else -Int.ofNat c2Mag) = c2Lo := by
          have h := c2_den_sign_mag_eq (p2 := p2x) (n2 := n2x) (q1x2 := (q1xMag * q1xMag) / S_NAT)
            (q1y2 := (q1yMag * q1yMag) / S_NAT) hnsq_pos'
          dsimp only at h; rw [hdot2'] at h
          rw [hc2Mag_e]; change (if c2PosNum ≥ c2NegNum then Int.ofNat (if c2PosNum ≥ c2NegNum then (c2PosNum - c2NegNum) / 2 else (c2NegNum - c2PosNum + 1) / 2) else -Int.ofNat (if c2PosNum ≥ c2NegNum then (c2PosNum - c2NegNum) / 2 else (c2NegNum - c2PosNum + 1) / 2)) = _
          rw [h]; dsimp only [c2Lo]; rw [hq1m_abs, hq1y_abs]
        let eU := (errNum * S_NAT + a0Norm - 1) / a0Norm + 8
        let q2r2 := (f2N * r2S + 2 * a0Norm - 1) / (2 * a0Norm) + 4
        let logTail := (rho * rho * rho + THREE_S_NAT * (S_NAT - rho) - 1) / (THREE_S_NAT * (S_NAT - rho))
        let polyTail := (eU * (S_NAT + rho) + rho * q2r2 + S_NAT - 1) / S_NAT + 16
        let dl := logTail + polyTail
        have hqa3 := quad_approx_err3 hk hr0 hr hr2 hr3 huR hvR
        have hstep : ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
            denQuadExact (ar, ai) w ≠ 0 ∧
            ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * (-(dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s + ((c2Lo : ℝ) / S_REAL) * s ^ 2)) ≤
              ‖denQuadExact (ar, ai) w‖ ^ 2 ∧
            ((nsq : ℝ) / S_REAL ^ 2) * Real.exp (2 * (-((dl + rho + (rho * rho + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL)) ≤
              ‖denQuadExact (ar, ai) w‖ ^ 2 := by
          intro s hs w
          have h1 := hqa3 s hs; dsimp only at h1; rw [← denQuadExact_eq_quad (ar, ai) w] at h1
          rcases factor_o2_step hs hr hr2 hrHi_lt h1 ha0_pos hrho_f with ⟨hne, hlo, _, hpt⟩
          have hpos := norm_pos_iff.mpr hne
          rw [← hnsq_eq, ← ha0Norm_eq, ← hrho_eq] at hlo hpt
          exact ⟨hne,
            log_le_to_sq_exp hnsq_pos' hpos (by rw [neg_div]; linarith),
            log_le_to_sq_exp hnsq_pos' hpos (by rw [neg_div]; linarith)⟩
        rw [hq_fold, haf2x, haf2y] at heval
        rcases ih arest halign_rest hbounds_rest (prod * nsq) (cnt + 1) (dSum + dl)
          (if p1x ≥ n1x then q1p + q1xMag else q1p) (if p1x ≥ n1x then q1n else q1n + q1xMag)
          (if c2PosNum ≥ c2NegNum then c2p + c2Mag else c2p) (if c2PosNum ≥ c2NegNum then c2n else c2n + c2Mag)
          (ptS + dl + rho + (rho * rho + S_NAT - 1) / S_NAT) (Nat.mul_pos hprod0 hnsq_pos') heval with ⟨hpr', hrec⟩
        refine ⟨hpr', fun s hs => ?_⟩
        rcases hstep s hs with ⟨hneA, hlinA, hptA⟩
        rcases hrec s hs with ⟨hneR, hlinR, hptR⟩
        refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hneA) (hneR p), ?_, ?_⟩
        · simp only [List.map_cons, List.prod_cons]
          rw [prod_step_scale] at hlinR
          have hq1s : (((if p1x ≥ n1x then q1p + q1xMag else q1p : Nat) : Int) - ((if p1x ≥ n1x then q1n else q1n + q1xMag : Nat) : Int)) =
              ((q1p : Int) - (q1n : Int)) + q1x := by
            have := sign_mag_acc_add (decide (p1x ≥ n1x)) q1p q1n q1xMag; simp only [decide_eq_true_eq] at this
            rw [this, hq1_int]
          have hc2s : (((if c2PosNum ≥ c2NegNum then c2p + c2Mag else c2p : Nat) : Int) - ((if c2PosNum ≥ c2NegNum then c2n else c2n + c2Mag : Nat) : Int)) =
              ((c2p : Int) - (c2n : Int)) + c2Lo := by
            have := sign_mag_acc_add (decide (c2PosNum ≥ c2NegNum)) c2p c2n c2Mag; simp only [decide_eq_true_eq] at this
            rw [this, hc2_int]
          rw [hq1s, hc2s] at hlinR
          have hE : -((dSum + dl : Nat) : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) + q1x : Int) : ℝ) / S_REAL * s +
              (((c2p : Int) - (c2n : Int) + c2Lo : Int) : ℝ) / S_REAL * s ^ 2 =
              (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
                (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2) +
              (-(dl : ℝ) / S_REAL + ((q1x : ℝ) / S_REAL) * s + ((c2Lo : ℝ) / S_REAL) * s ^ 2) := by
            push_cast; ring
          rw [hE] at hlinR
          exact chain_lower_exp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg arest _) hlinR hlinA
        · simp only [List.map_cons, List.prod_cons]
          rw [prod_step_scale] at hptR
          have hE : -((ptS + dl + rho + (rho * rho + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL =
              -(ptS : ℝ) / S_REAL + -((dl + rho + (rho * rho + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL := by
            push_cast; ring
          rw [hE] at hptR
          exact chain_lower_exp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg arest _) hptR hptA
      · simp only [hrho, ↓reduceIte] at heval
        rw [hq_fold, haf1x, haf1y] at heval
        let a0Min := a0Norm - q.ef0
        let drop := (2 * (f1N + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT
        by_cases hdrop : a0Min ≤ drop
        · simp only [a0Min, drop, f1N] at hdrop
          simp only [hdrop, ↓reduceIte] at heval; cases heval
        have hdrop' : ¬ (a0Norm - q.ef0 ≤ (2 * ((if f1xi.natAbs ≥ f1yi.natAbs then f1xi.natAbs + (f1yi.natAbs + 1) / 2 else f1yi.natAbs + (f1xi.natAbs + 1) / 2) + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT) := hdrop
        simp only [hdrop', ↓reduceIte] at heval
        refine bNat_elim heval fun ptMin hptMin_e heval => ?_
        have hlt : drop < (12 * (if f0xi.natAbs ≥ f0yi.natAbs then f0xi.natAbs else f0yi.natAbs) +
            5 * (if f0xi.natAbs ≥ f0yi.natAbs then f0yi.natAbs else f0xi.natAbs)) / 13 - q.ef0 := by
          rw [← ha0Norm_eq]; exact Nat.lt_of_not_ge hdrop
        have hpt_pos : 0 < ptMin := by rw [hptMin_e]; exact Nat.sub_pos_of_lt (Nat.lt_of_not_ge hdrop)
        have hpt0 : 0 < ptMin * ptMin := Nat.mul_pos hpt_pos hpt_pos
        rcases ih arest halign_rest hbounds_rest (prod * (ptMin * ptMin)) (cnt + 1) dSum q1p q1n c2p c2n ptS
          (Nat.mul_pos hprod0 hpt0) heval with ⟨hpr', hrec⟩
        refine ⟨hpr', fun s hs => ?_⟩
        have h2 := (quad_approx_err_o1 hk hr0 hr hr2 huR hvR s hs).2
        set w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
        rw [← denQuadExact_eq_quad (ar, ai) w] at h2
        rcases factor_ptMin_bound h2 hlt with ⟨_, hneA, hsqA⟩
        rw [← ha0Norm_eq, ← hptMin_e] at hsqA
        rcases hrec s hs with ⟨hneR, hlinR, hptR⟩
        have hsqA' : (((ptMin * ptMin : Nat) : ℝ) / S_REAL ^ 2) * Real.exp (2 * 0) ≤ ‖denQuadExact (ar, ai) w‖ ^ 2 := by
          rw [mul_zero, Real.exp_zero, mul_one]; exact hsqA
        refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hneA) (hneR p), ?_, ?_⟩
        · simp only [List.map_cons, List.prod_cons]
          rw [prod_step_scale] at hlinR
          rw [← add_zero (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s + (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2)] at hlinR
          exact chain_lower_exp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg arest _) hlinR hsqA'
        · simp only [List.map_cons, List.prod_cons]
          rw [prod_step_scale] at hptR
          rw [← add_zero (-(ptS : ℝ) / S_REAL)] at hptR
          exact chain_lower_exp (div_nonneg (Nat.cast_nonneg _) (pow_nonneg S_REAL_pos.le _)) (list_sq_prod_nonneg arest _) hptR hsqA'

theorem evalDenQuadsO2Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S r3S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hr3 : r ^ 3 ≤ (r3S : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    (chunks : List (List (Int × Int))) (alphas : List (Int × Int))
    (halign : checkDenAlign52 alphas chunks.flatten = true)
    (hbounds : chunks.all (·.all fun uv => uv.1.natAbs ≤ 6 * S_NAT && uv.2.natAbs ≤ 8 * S_NAT) = true)
    (m : Nat) (e : Int) (dSum q1p q1n c2p c2n ptS : Nat)
    {m' : Nat} {e' : Int} {dSum' q1p' q1n' c2p' c2n' ptS' : Nat}
    (heval :
      let zp := buildZPowers52 k d
      let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
      let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
      let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
      let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
      evalDenQuadsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
        (chunks.map (·.map mkQFactorNat)) m e dSum q1p q1n c2p c2n ptS =
        some (m', e', dSum', q1p', q1n', c2p', c2n', ptS')) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ p ∈ alphas, denQuadExact p w ≠ 0) ∧
      ((m' : ℝ) / S_REAL) * (2 : ℝ) ^ e' *
        Real.exp (2 * (-(dSum' : ℝ) / S_REAL + (((q1p' : Int) - (q1n' : Int) : Int) : ℝ) / S_REAL * s +
          (((c2p' : Int) - (c2n' : Int) : Int) : ℝ) / S_REAL * s ^ 2)) ≤
      ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
        Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
          (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2)) *
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod ∧
      ((m' : ℝ) / S_REAL) * (2 : ℝ) ^ e' * Real.exp (2 * (-(ptS' : ℝ) / S_REAL)) ≤
      ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
        (alphas.map (fun p => ‖denQuadExact p w‖ ^ 2)).prod := by
  intro tm
  induction chunks generalizing alphas m e dSum q1p q1n c2p c2n ptS with
  | nil =>
    cases alphas with
    | cons _ _ => simp [checkDenAlign52] at halign
    | nil =>
      simp only [List.map_nil, evalDenQuadsO2Nat, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    simp only [List.map_cons, evalDenQuadsO2Nat] at heval
    cases hc : evalDenChunkO2Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
        (c.map mkQFactorNat) 1 0 dSum q1p q1n c2p c2n ptS with
    | none => rw [hc] at heval; cases heval
    | some v =>
      rcases v with ⟨prod1, cnt1, dSum1, q1p1, q1n1, c2p1, c2n1, ptS1⟩
      rw [hc] at heval; simp only [bNat_eq, bInt_eq] at heval
      rcases evalDenChunkO2Nat_sound hk hr0 hr hr2 hr3 hrHi_lt c (alphas.take klen) htd.1 hbounds.1
        1 0 dSum q1p q1n c2p c2n ptS (by norm_num) hc with ⟨_, hL⟩
      have hR := ih (alphas.drop klen) htd.2 hbounds.2 _ _ dSum1 q1p1 q1n1 c2p1 c2n1 ptS1 heval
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
        have hm0_nn : 0 ≤ ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)
        have hm1 := mul_le_mul_of_nonneg_right hmp (Real.exp_pos (2 * (-(dSum1 : ℝ) / S_REAL + (((q1p1 : Int) - (q1n1 : Int) : Int) : ℝ) / S_REAL * s + (((c2p1 : Int) - (c2n1 : Int) : Int) : ℝ) / S_REAL * s ^ 2))).le
        have hm2 := mul_le_mul_of_nonneg_left hne hm0_nn
        have hm3 := mul_le_mul_of_nonneg_right hm2 (Real.exp_pos (2 * (-(dSum1 : ℝ) / S_REAL + (((q1p1 : Int) - (q1n1 : Int) : Int) : ℝ) / S_REAL * s + (((c2p1 : Int) - (c2n1 : Int) : Int) : ℝ) / S_REAL * s ^ 2))).le
        simp only [Nat.cast_one, mul_zero, pow_zero, div_one, one_mul] at hlinL
        have hm4 := mul_le_mul_of_nonneg_left hlinL hm0_nn
        have hstep1 : (((mulNormPairLoS m e (normWideLo52 prod1 cnt1).1 (normWideLo52 prod1 cnt1).2).1 : ℝ) / S_REAL) *
            (2 : ℝ) ^ (mulNormPairLoS m e (normWideLo52 prod1 cnt1).1 (normWideLo52 prod1 cnt1).2).2 *
            Real.exp (2 * (-(dSum1 : ℝ) / S_REAL + (((q1p1 : Int) - (q1n1 : Int) : Int) : ℝ) / S_REAL * s + (((c2p1 : Int) - (c2n1 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) ≤
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
            Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s + (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod := by
          have ha : ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * (((prod1 : ℝ) / S_REAL ^ (2 * cnt1)) *
            Real.exp (2 * (-(dSum1 : ℝ) / S_REAL + (((q1p1 : Int) - (q1n1 : Int) : Int) : ℝ) / S_REAL * s + (((c2p1 : Int) - (c2n1 : Int) : Int) : ℝ) / S_REAL * s ^ 2))) =
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * ((prod1 : ℝ) / S_REAL ^ (2 * cnt1)) *
            Real.exp (2 * (-(dSum1 : ℝ) / S_REAL + (((q1p1 : Int) - (q1n1 : Int) : Int) : ℝ) / S_REAL * s + (((c2p1 : Int) - (c2n1 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) := by ring
          have hb : ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * (Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s + (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) =
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s + (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod := by ring
          linarith only [hm1, hm3, hm4, ha, hb]
        have h2 := mul_le_mul_of_nonneg_right hstep1 (list_sq_prod_nonneg (alphas.drop klen) (fun p => denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)))
        linarith only [hlinR, h2, show (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
          Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s + (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2)) *
          ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) *
          ((alphas.drop klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod =
          ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e *
          Real.exp (2 * (-(dSum : ℝ) / S_REAL + (((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s + (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2)) *
          (((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod *
          ((alphas.drop klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) by ring]
      · rw [hprod_eq]
        have hm0_nn : 0 ≤ ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)
        have hm1 := mul_le_mul_of_nonneg_right hmp (Real.exp_pos (2 * (-(ptS1 : ℝ) / S_REAL))).le
        have hm2 := mul_le_mul_of_nonneg_left hne hm0_nn
        have hm3 := mul_le_mul_of_nonneg_right hm2 (Real.exp_pos (2 * (-(ptS1 : ℝ) / S_REAL))).le
        simp only [Nat.cast_one, mul_zero, pow_zero, div_one, one_mul] at hptL
        have hm4 := mul_le_mul_of_nonneg_left hptL hm0_nn
        have hstep1 : (((mulNormPairLoS m e (normWideLo52 prod1 cnt1).1 (normWideLo52 prod1 cnt1).2).1 : ℝ) / S_REAL) *
            (2 : ℝ) ^ (mulNormPairLoS m e (normWideLo52 prod1 cnt1).1 (normWideLo52 prod1 cnt1).2).2 *
            Real.exp (2 * (-(ptS1 : ℝ) / S_REAL)) ≤
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod := by
          have ha : ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * (((prod1 : ℝ) / S_REAL ^ (2 * cnt1)) * Real.exp (2 * (-(ptS1 : ℝ) / S_REAL))) =
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * ((prod1 : ℝ) / S_REAL ^ (2 * cnt1)) * Real.exp (2 * (-(ptS1 : ℝ) / S_REAL)) := by ring
          have hb : ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * (Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) =
            ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
            ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod := by ring
          linarith only [hm1, hm3, hm4, ha, hb]
        have h2 := mul_le_mul_of_nonneg_right hstep1 (list_sq_prod_nonneg (alphas.drop klen) (fun p => denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)))
        linarith only [hptR, h2, show (((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
          ((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) *
          ((alphas.drop klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod =
          ((m : ℝ) / S_REAL) * (2 : ℝ) ^ e * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) *
          (((alphas.take klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod *
          ((alphas.drop klen).map (fun p => ‖denQuadExact p (circleMap 0 1 (tm + s) - circleMap 0 1 (tm + s) ^ 2)‖ ^ 2)).prod) by ring]

end ZhangZagierC82aUB
