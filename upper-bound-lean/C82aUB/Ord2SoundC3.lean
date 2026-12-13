module

public import C82aUB.Ord2SoundC2


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex MeasureTheory Filter


theorem sumDensO2Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S r3S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hr3 : r ^ 3 ≤ (r3S : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    {ds : List FactorPoly52} {specs : List (ℕ × List Int × List (Int × Int))}
    (hm : DensMatch ds specs) (hbd : ds.all factorPolyBoundsOk = true)
    (b0 b1 b2 : Int) {b0' b1' b2' : Int}
    (hsum :
      let zp := buildZPowers52 k d
      let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
      let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
      let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
      let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
      sumDensO2Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
        (ds.map toFactorPolyNat52) b0 b1 b2 = some (b0', b1', b2')) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ x ∈ specs, (∀ a ∈ x.2.2, denQuadExact a w ≠ 0) ∧
        -(60 : ℝ) ≤ (x.2.2.map (fun a => Real.log ‖denQuadExact a w‖)).sum) ∧
      ((b0' - b0 : Int) : ℝ) / S_REAL + (((b1' - b1 : Int) : ℝ) / S_REAL) * s +
        (((b2' - b2 : Int) : ℝ) / S_REAL) * s ^ 2 ≤
        (specs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2.1 w‖)).sum := by
  intro tm
  dsimp only at hsum
  set zp := buildZPowers52 k d
  set z1x := (zp.z1x + TWO_S_INT).toNat; set z1y := (zp.z1y + TWO_S_INT).toNat
  set z2x := (zp.z2x + TWO_S_INT).toNat; set z2y := (zp.z2y + TWO_S_INT).toNat
  set z3x := (zp.z3x + TWO_S_INT).toNat; set z3y := (zp.z3y + TWO_S_INT).toNat
  set z4x := (zp.z4x + TWO_S_INT).toNat; set z4y := (zp.z4y + TWO_S_INT).toNat
  induction hm generalizing b0 b1 b2 with
  | nil =>
    simp only [List.map_nil, sumDensO2Nat, Option.some.injEq, Prod.mk.injEq] at hsum
    rcases hsum with ⟨rfl, rfl, rfl⟩; intro s _; simp
  | @cons p x ds_rest sp_rest hp hrest ih =>
    rcases hp with ⟨hw_eq, hlog0, halign, hfac⟩
    simp only [List.all_cons, Bool.and_eq_true, factorPolyBoundsOk] at hbd
    rcases hbd with ⟨⟨hqb, _⟩, hbd_rest⟩
    simp only [List.map_cons, sumDensO2Nat, toFactorPolyNat52] at hsum
    cases hqt : evalDenQuadsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
        (p.quads.map (·.map mkQFactorNat)) S_NAT 0 0 0 0 0 0 0 with
    | none => simp only [hqt] at hsum; cases hsum
    | some v =>
      rcases v with ⟨mant, exp, dSum, q1p, q1n, c2p, c2n, ptS⟩
      simp only [hqt] at hsum
      cases hhl : halfLogNormLo52 mant exp with
      | none => simp only [hhl] at hsum; cases hsum
      | some baseLog =>
        simp only [hhl, bInt_eq, hlog0, zero_add] at hsum
        by_cases hlt : baseLog - Int.ofNat ptS < -60 * S_INT
        · simp only [hlt, ↓reduceIte] at hsum; cases hsum
        simp only [hlt, ↓reduceIte] at hsum
        rcases halfLogNormLo52_sound hhl with ⟨hm_pos, hbase_le⟩
        have hqt_s := evalDenQuadsO2Nat_sound hk hr0 hr hr2 hr3 hrHi_lt p.quads x.2.2 halign hqb S_NAT 0 0 0 0 0 0 0 hqt
        have hqt' : ∀ s : ℝ, |s| ≤ r →
            let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
            (∀ a ∈ x.2.2, denQuadExact a w ≠ 0) ∧
            ((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp *
              Real.exp (2 * (-(dSum : ℝ) / S_REAL +
                ((((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
                 (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2))) ≤
              (x.2.2.map (fun a => ‖denQuadExact a w‖ ^ 2)).prod ∧
            ((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp * Real.exp (2 * (-(ptS : ℝ) / S_REAL)) ≤
              (x.2.2.map (fun a => ‖denQuadExact a w‖ ^ 2)).prod := by
          intro s hs; rcases hqt_s s hs with ⟨h1, h2, h3⟩
          have hs1 : (S_NAT : ℝ) / S_REAL = 1 := div_self S_REAL_pos.ne'
          simp only [hs1, zpow_zero, mul_one, Nat.cast_zero, neg_zero, zero_div, Int.cast_zero,
            sub_self, zero_mul, mul_zero, add_zero, Real.exp_zero, one_mul] at h2 h3
          refine ⟨h1, ?_, h3⟩
          convert h2 using 2; ring
        have hpt := den_poly_perturb_step hfac hm_pos hbase_le hlt hqt'
        have hrec := ih hbd_rest _ _ _ hsum
        intro s hs
        rcases hpt s hs with ⟨hne, hm60, hlin⟩
        rcases hrec s hs with ⟨hR1, hR2⟩
        refine ⟨fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ ⟨hne, hm60⟩) (hR1 y), ?_⟩
        simp only [List.map_cons, List.sum_cons]
        have hmul := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg p.weight)
        rw [hw_eq] at hmul
        have hsplit : ((b0' - b0 : Int) : ℝ) / S_REAL + (((b1' - b1 : Int) : ℝ) / S_REAL) * s +
            (((b2' - b2 : Int) : ℝ) / S_REAL) * s ^ 2 =
            ((x.1 : ℝ) * (((baseLog - Int.ofNat dSum - 100000 : Int) : ℝ) / S_REAL +
              ((((q1p : Int) - (q1n : Int) : Int) : ℝ) / S_REAL * s +
               (((c2p : Int) - (c2n : Int) : Int) : ℝ) / S_REAL * s ^ 2))) +
            (((b0' - (b0 + Int.ofNat p.weight * (baseLog - Int.ofNat dSum - 100000)) : Int) : ℝ) / S_REAL +
              (((b1' - (b1 + Int.ofNat p.weight * (Int.ofNat q1p - Int.ofNat q1n)) : Int) : ℝ) / S_REAL) * s +
              (((b2' - (b2 + Int.ofNat p.weight * (Int.ofNat c2p - Int.ofNat c2n)) : Int) : ℝ) / S_REAL) * s ^ 2) := by
          rw [hw_eq]; simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
        linarith only [hmul, hR2, hsplit]

private theorem bNat_elim3 {α : Type} {v : Nat} {f : Nat → α} {y : α}
    (h : bNat v f = y) {P : Prop} (k : ∀ x : Nat, x = v → f x = y → P) : P := by
  rw [bNat_eq] at h; exact k v rfl h

private theorem bInt_elim3 {α : Type} {v : Int} {f : Int → α} {y : α}
    (h : bInt v f = y) {P : Prop} (k : ∀ x : Int, x = v → f x = y → P) : P := by
  rw [bInt_eq] at h; exact k v rfl h

private theorem sumNumO2WithRL_sound {rHi r2S weight : Nat} {logLcHi a0 a1 a2 a0m a1m a2m : Int}
    {r tm : ℝ} {coeffs : List Int} {lc : Int} {q320 : List (Int × Int)} {l320 : List Int}
    {rq : Nat × Int × Nat × Nat × Nat × Nat × Nat} {rl : Nat × Nat × Nat × Nat × Nat × Nat × Nat}
    (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hlc : 0 < lc) (hlog : Real.log (lc : ℝ) ≤ (logLcHi : ℝ) / S_REAL)
    (hfac : ∀ w : ℂ, ‖w‖ ≤ 2 → ‖evalListC coeffs w - (lc : ℂ) * (q320.map (fun q => numQuad320 q w)).prod * (l320.map (fun a => numLin320 a w)).prod‖ ≤ (TOL_320 : ℝ) / F_REAL)
    (hQs : ∀ s : ℝ, |s| ≤ r → let w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod ≤ ((rq.1 : ℝ) / S_REAL) * (2 : ℝ) ^ rq.2.1 *
        Real.exp (2 * ((rq.2.2.1 : ℝ) / S_REAL + (((rq.2.2.2.1 : Int) - (rq.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
          (((rq.2.2.2.2.2.1 : Int) - (rq.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)))
    (hLs : ∀ s : ℝ, |s| ≤ r → let w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (l320.map (fun a => ‖numLin320 a w‖ ^ 2)).prod *
        Real.exp (2 * ((rq.2.2.1 : ℝ) / S_REAL + (((rq.2.2.2.1 : Int) - (rq.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
          (((rq.2.2.2.2.2.1 : Int) - (rq.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) ≤
        ((rl.1 : ℝ) / S_REAL ^ (2 * rl.2.1)) *
          Real.exp (2 * ((rl.2.2.1 : ℝ) / S_REAL + (((rl.2.2.2.1 : Int) - (rl.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
            (((rl.2.2.2.2.2.1 : Int) - (rl.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)))
    (hst : sumNumO2WithRL rHi r2S weight logLcHi a0 a1 a2 rq rl = some (a0m, a1m, a2m)) :
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      evalListC coeffs w ≠ 0 →
      (weight : ℝ) * Real.log ‖evalListC coeffs w‖ ≤
        ((a0m - a0 : Int) : ℝ) / S_REAL + (((a1m - a1 : Int) : ℝ) / S_REAL) * s +
        (((a2m - a2 : Int) : ℝ) / S_REAL) * s ^ 2 := by
  rcases Option.map_eq_some_iff.mp hst with ⟨baseLog, hhl, hst⟩
  have hne := normWideHi52_sound rl.1 rl.2.1; dsimp only at hne
  have hmp := mulNormPairHi52_sound rq.1 rq.2.1 (normWideHi52 rl.1 rl.2.1).1 (normWideHi52 rl.1 rl.2.1).2
  dsimp only at hmp; rw [← mulNormPairHiS_eq] at hmp
  generalize normWideHi52 rl.1 rl.2.1 = npl at hne hmp hhl
  generalize mulNormPairHiS rq.1 rq.2.1 npl.1 npl.2 = mp at hmp hhl
  rcases halfLogNormHi52_sound hhl with ⟨hmc_pos, hbase_ge⟩
  unfold sumNumO2Finalize at hst
  refine bInt_elim3 hst fun q1s hq1s hst => ?_
  refine bInt_elim3 hst fun c2s hc2s hst => ?_
  refine bInt_elim3 hst fun a0p ha0p hst => ?_
  refine bNat_elim3 hst fun span hspan_def hst => ?_
  have ha0 : (0 : ℝ) ≤ ((rq.1 : ℝ) / S_REAL) * (2 : ℝ) ^ rq.2.1 :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg rq.1) S_REAL_pos.le) (by positivity)
  have hbc : ((rq.1 : ℝ) / S_REAL) * (2 : ℝ) ^ rq.2.1 * ((rl.1 : ℝ) / S_REAL ^ (2 * rl.2.1)) ≤
      ((mp.1 : ℝ) / S_REAL) * (2 : ℝ) ^ mp.2 :=
    le_trans (mul_le_mul_of_nonneg_left hne ha0) hmp
  have hQL : ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod * (l320.map (fun a => ‖numLin320 a w‖ ^ 2)).prod ≤
        ((mp.1 : ℝ) / S_REAL) * (2 : ℝ) ^ mp.2 *
          Real.exp (2 * ((rl.2.2.1 : ℝ) / S_REAL + (((q1s : ℝ) / S_REAL) * s + ((c2s : ℝ) / S_REAL) * s ^ 2))) := by
    intro s hs
    have h1 := quad_lin_combine (list_sq_prod_nonneg l320 _) ha0 (Real.exp_pos _).le (hQs s hs) (hLs s hs) hbc
    have hE_eq : 2 * ((rl.2.2.1 : ℝ) / S_REAL +
        (((rl.2.2.2.1 : Int) - (rl.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
        (((rl.2.2.2.2.2.1 : Int) - (rl.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2) =
      2 * ((rl.2.2.1 : ℝ) / S_REAL + (((q1s : ℝ) / S_REAL) * s + ((c2s : ℝ) / S_REAL) * s ^ 2)) := by
      rw [hq1s, hc2s]; simp only [Int.ofNat_eq_natCast]; ring
    simpa only [hE_eq] using h1
  have hspan : ∀ s : ℝ, |s| ≤ r → |((q1s : ℝ) / S_REAL) * s + ((c2s : ℝ) / S_REAL) * s ^ 2| ≤ (span : ℝ) / S_REAL := by
    intro s hs
    have h1 := ceil_mul_div_S_bound q1s rHi hs hr
    have h2 := ceil_mul_div_S_sq_bound c2s r2S hs hr2
    have htri := abs_add_le (((q1s : ℝ) / S_REAL) * s) (((c2s : ℝ) / S_REAL) * s ^ 2)
    have hadd : (span : ℝ) / S_REAL = (((q1s.natAbs * rHi + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL +
        (((c2s.natAbs * r2S + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL := by
      rw [hspan_def, Nat.cast_add, add_div]
    linarith only [h1, h2, htri, hadd]
  have hpt := num_poly_perturb_step hlc hlog hfac hmc_pos hbase_ge hspan hQL
  by_cases hge : a0p - Int.ofNat span ≥ -59 * S_INT
  · simp only [hge, ↓reduceIte] at hst
    refine bInt_elim3 hst fun a0' ha0' hst => bInt_elim3 hst fun a1' ha1' hst => bInt_elim3 hst fun a2' ha2' hst => ?_
    rcases Prod.mk.inj hst with ⟨rfl, h12⟩; rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
    intro s hs w hne
    have hge' : logLcHi + baseLog + Int.ofNat rl.2.2.1 - Int.ofNat span ≥ -59 * S_INT := by rwa [← ha0p]
    have h1 := (hpt s hs hne).1 hge'
    have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg weight)
    have hrew : ((a0' - a0 : Int) : ℝ) / S_REAL + (((a1' - a1 : Int) : ℝ) / S_REAL) * s +
        (((a2' - a2 : Int) : ℝ) / S_REAL) * s ^ 2 =
        (weight : ℝ) * (((logLcHi + baseLog + Int.ofNat rl.2.2.1 + 100000 : Int) : ℝ) / S_REAL +
          (((q1s : ℝ) / S_REAL) * s + ((c2s : ℝ) / S_REAL) * s ^ 2)) := by
      rw [ha0', ha1', ha2', ha0p]; simp only [add_sub_cancel_left, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    linarith only [hmul, hrew]
  · simp only [hge, ↓reduceIte] at hst
    refine bInt_elim3 hst fun c1 hc1 hst => bInt_elim3 hst fun hiC hhiC hst => bInt_elim3 hst fun a0' ha0' hst => ?_
    rcases Prod.mk.inj hst with ⟨rfl, h12⟩; rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
    intro s hs w hne
    have h2 := (hpt s hs hne).2
    have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg weight)
    have hhiC_eq : hiC = if logLcHi + baseLog + Int.ofNat rl.2.2.1 + Int.ofNat span + 100000 ≥ -59 * S_INT
        then logLcHi + baseLog + Int.ofNat rl.2.2.1 + Int.ofNat span + 100000 else -59 * S_INT := by
      rw [hhiC, hc1, ha0p]
    have hrew : ((a0' - a0 : Int) : ℝ) / S_REAL +
        (((a1 - a1 : Int) : ℝ) / S_REAL) * s + (((a2 - a2 : Int) : ℝ) / S_REAL) * s ^ 2 =
        (weight : ℝ) * ((hiC : ℝ) / S_REAL) := by
      rw [ha0']; simp only [add_sub_cancel_left, sub_self, Int.cast_zero, zero_div, zero_mul, add_zero, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    rw [← hhiC_eq] at hmul
    linarith only [hmul, hrew]

theorem sumNumsO2NatChunk_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S r3S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hr3 : r ^ 3 ≤ (r3S : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    {ns : List FactorPoly52} {specs : List (ℕ × List Int)}
    (hm : List.Forall₂ NumPolyMatch ns specs) (hbd : ns.all factorPolyBoundsOk = true)
    (a0 a1 a2 : Int) {a0' a1' a2' : Int}
    (hsum :
      let zp := buildZPowers52 k d
      let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
      let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
      let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
      let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
      sumNumsO2NatChunk z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
        (ns.map toFactorPolyNat52) a0 a1 a2 = some (a0', a1', a2')) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ x ∈ specs, evalListC x.2 w ≠ 0) →
      (specs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 w‖)).sum ≤
        ((a0' - a0 : Int) : ℝ) / S_REAL + (((a1' - a1 : Int) : ℝ) / S_REAL) * s +
        (((a2' - a2 : Int) : ℝ) / S_REAL) * s ^ 2 := by
  intro tm
  dsimp only at hsum
  set zp := buildZPowers52 k d
  set z1x := (zp.z1x + TWO_S_INT).toNat; set z1y := (zp.z1y + TWO_S_INT).toNat
  set z2x := (zp.z2x + TWO_S_INT).toNat; set z2y := (zp.z2y + TWO_S_INT).toNat
  set z3x := (zp.z3x + TWO_S_INT).toNat; set z3y := (zp.z3y + TWO_S_INT).toNat
  set z4x := (zp.z4x + TWO_S_INT).toNat; set z4y := (zp.z4y + TWO_S_INT).toNat
  induction hm generalizing a0 a1 a2 with
  | nil =>
    simp only [List.map_nil, sumNumsO2NatChunk, Option.some.injEq, Prod.mk.injEq] at hsum
    rcases hsum with ⟨rfl, rfl, rfl⟩; intro s _ _; simp
  | @cons p x ns_rest sp_rest hp hrest ih =>
    rcases hp with ⟨hw_eq, lc, q320, l320, hlc, hlog, hqa, hla, hfac⟩
    simp only [List.all_cons, Bool.and_eq_true, factorPolyBoundsOk] at hbd
    rcases hbd with ⟨⟨hqb, hlb⟩, hbd_rest⟩
    simp only [List.map_cons, sumNumsO2NatChunk] at hsum
    cases hst : sumNumO2Step z1x z1y z2x z2y z3x z3y z4x z4y (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S (toFactorPolyNat52 p) a0 a1 a2 with
    | none => simp only [hst, Option.bind_none] at hsum; cases hsum
    | some am =>
      rcases am with ⟨a0m, a1m, a2m⟩; simp only [hst, Option.bind_some] at hsum
      have hrec := ih hbd_rest a0m a1m a2m hsum
      set rq := evalNumQuadsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S (p.quads.map (·.map mkQFactorNat)) S_NAT 0 0 0 0 0 0
      set rl := evalNumLinsO2Nat z1x z1y z2x z2y rHi r2S r3S (p.lins.map (fun a => (a + Int.ofNat A_OFF).toNat)) 1 0 rq.2.2.1 rq.2.2.2.1 rq.2.2.2.2.1 rq.2.2.2.2.2.1 rq.2.2.2.2.2.2
      have hQs0 := (evalNumQuadsO2Nat_sound hk hr0 hr hr2 hr3 hrHi_lt p.quads q320 hqa hqb S_NAT (by decide) 0 0 0 0 0 0).2
      have hLs0 := (evalNumLinsO2Nat_sound hk hr0 hr hr2 hr3 hrHi_lt p.lins l320 hla hlb 1 0 rq.2.2.1 rq.2.2.2.1 rq.2.2.2.2.1 rq.2.2.2.2.2.1 rq.2.2.2.2.2.2 (by norm_num)).2
      have hQs' : ∀ s : ℝ, |s| ≤ r → let w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
          (q320.map (fun q => ‖numQuad320 q w‖ ^ 2)).prod ≤ ((rq.1 : ℝ) / S_REAL) * (2 : ℝ) ^ rq.2.1 *
            Real.exp (2 * ((rq.2.2.1 : ℝ) / S_REAL + (((rq.2.2.2.1 : Int) - (rq.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
              (((rq.2.2.2.2.2.1 : Int) - (rq.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) := by
        intro s hs; have h1 := hQs0 s hs; have hs1 : (S_NAT : ℝ) / S_REAL = 1 := div_self S_REAL_pos.ne'
        simpa only [hs1, zpow_zero, mul_one, Nat.cast_zero, zero_div, Int.cast_zero, sub_self, zero_mul, add_zero, mul_zero, Real.exp_zero] using h1
      have hLs' : ∀ s : ℝ, |s| ≤ r → let w := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
          (l320.map (fun a => ‖numLin320 a w‖ ^ 2)).prod *
            Real.exp (2 * ((rq.2.2.1 : ℝ) / S_REAL + (((rq.2.2.2.1 : Int) - (rq.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
              (((rq.2.2.2.2.2.1 : Int) - (rq.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) ≤
          ((rl.1 : ℝ) / S_REAL ^ (2 * rl.2.1)) *
            Real.exp (2 * ((rl.2.2.1 : ℝ) / S_REAL + (((rl.2.2.2.1 : Int) - (rl.2.2.2.2.1 : Int) : Int) : ℝ) / S_REAL * s +
              (((rl.2.2.2.2.2.1 : Int) - (rl.2.2.2.2.2.2 : Int) : Int) : ℝ) / S_REAL * s ^ 2)) := by
        intro s hs; have h1 := hLs0 s hs
        simpa only [Nat.cast_one, mul_zero, pow_zero, div_one, one_mul] using h1
      have hhd := sumNumO2WithRL_sound hr hr2 hlc hlog hfac hQs' hLs' hst
      intro s hs w hne
      have h1 := hhd s hs (hne x (List.mem_cons_self ..))
      dsimp only [toFactorPolyNat52] at h1
      have hR := hrec s hs (fun y hy => hne y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons]; rw [← hw_eq]
      have hcomb : ((a0' - a0 : Int) : ℝ) / S_REAL + (((a1' - a1 : Int) : ℝ) / S_REAL) * s +
          (((a2' - a2 : Int) : ℝ) / S_REAL) * s ^ 2 =
          (((a0m - a0 : Int) : ℝ) / S_REAL + (((a1m - a1 : Int) : ℝ) / S_REAL) * s +
            (((a2m - a2 : Int) : ℝ) / S_REAL) * s ^ 2) +
          (((a0' - a0m : Int) : ℝ) / S_REAL + (((a1' - a1m : Int) : ℝ) / S_REAL) * s +
            (((a2' - a2m : Int) : ℝ) / S_REAL) * s ^ 2) := by
        simp only [Int.cast_sub]; ring
      linarith only [h1, hR, hcomb]

theorem sumNumsO2Nat_sound {k d : Nat} (hk : k < 2 ^ d) {rHi r2S r3S : Nat} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hr3 : r ^ 3 ≤ (r3S : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    {ns : List (List FactorPoly52)} {specs : List (ℕ × List Int)}
    (hm : NumsMatch ns specs) (hbd : ns.all (·.all factorPolyBoundsOk) = true)
    (a0 a1 a2 : Int) {a0' a1' a2' : Int}
    (hsum :
      let zp := buildZPowers52 k d
      let z1x := (zp.z1x + TWO_S_INT).toNat; let z1y := (zp.z1y + TWO_S_INT).toNat
      let z2x := (zp.z2x + TWO_S_INT).toNat; let z2y := (zp.z2y + TWO_S_INT).toNat
      let z3x := (zp.z3x + TWO_S_INT).toNat; let z3y := (zp.z3y + TWO_S_INT).toNat
      let z4x := (zp.z4x + TWO_S_INT).toNat; let z4y := (zp.z4y + TWO_S_INT).toNat
      sumNumsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
        (ns.map (·.map toFactorPolyNat52)) a0 a1 a2 = some (a0', a1', a2')) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      (∀ x ∈ specs, evalListC x.2 w ≠ 0) →
      (specs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 w‖)).sum ≤
        ((a0' - a0 : Int) : ℝ) / S_REAL + (((a1' - a1 : Int) : ℝ) / S_REAL) * s +
        (((a2' - a2 : Int) : ℝ) / S_REAL) * s ^ 2 := by
  intro tm
  dsimp only at hsum
  set zp := buildZPowers52 k d
  set z1x := (zp.z1x + TWO_S_INT).toNat; set z1y := (zp.z1y + TWO_S_INT).toNat
  set z2x := (zp.z2x + TWO_S_INT).toNat; set z2y := (zp.z2y + TWO_S_INT).toNat
  set z3x := (zp.z3x + TWO_S_INT).toNat; set z3y := (zp.z3y + TWO_S_INT).toNat
  set z4x := (zp.z4x + TWO_S_INT).toNat; set z4y := (zp.z4y + TWO_S_INT).toNat
  induction ns generalizing specs a0 a1 a2 with
  | nil =>
    cases specs with
    | cons _ _ => cases hm
    | nil =>
      simp only [List.map_nil, sumNumsO2Nat, Option.some.injEq, Prod.mk.injEq] at hsum
      rcases hsum with ⟨rfl, rfl, rfl⟩; intro s _ _; simp
  | cons c cs ih =>
    unfold NumsMatch at hm; rw [List.flatten_cons] at hm
    rcases forall₂_append_left_split hm with ⟨l1, l2, rfl, hsp1, hsp2⟩
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    simp only [List.map_cons, sumNumsO2Nat] at hsum
    cases hc : sumNumsO2NatChunk z1x z1y z2x z2y z3x z3y z4x z4y
        (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S
        (c.map toFactorPolyNat52) a0 a1 a2 with
    | none => simp only [hc] at hsum; cases hsum
    | some v =>
      rcases v with ⟨a0m, a1m, a2m⟩; simp only [hc] at hsum
      have hL := sumNumsO2NatChunk_sound hk hr0 hr hr2 hr3 hrHi_lt hsp1 hbd.1 a0 a1 a2 hc
      have hR := ih hsp2 hbd.2 a0m a1m a2m hsum
      intro s hs w hne
      have hL' := hL s hs (fun x hx => hne x (List.mem_append_left l2 hx))
      have hR' := hR s hs (fun x hx => hne x (List.mem_append_right l1 hx))
      rw [List.map_append, List.sum_append]
      have hcomb : ((a0' - a0 : Int) : ℝ) / S_REAL + (((a1' - a1 : Int) : ℝ) / S_REAL) * s +
          (((a2' - a2 : Int) : ℝ) / S_REAL) * s ^ 2 =
          (((a0m - a0 : Int) : ℝ) / S_REAL + (((a1m - a1 : Int) : ℝ) / S_REAL) * s +
            (((a2m - a2 : Int) : ℝ) / S_REAL) * s ^ 2) +
          (((a0' - a0m : Int) : ℝ) / S_REAL + (((a1' - a1m : Int) : ℝ) / S_REAL) * s +
            (((a2' - a2m : Int) : ℝ) / S_REAL) * s ^ 2) := by
        simp only [Int.cast_sub]; ring
      linarith only [hL', hR', hcomb]


private theorem radius_bounds_of_d_ge2 {d : Nat} (hd2 : 2 ≤ d) :
    let den2 := 2 ^ (d + 1)
    let rHi := (piHi52.toNat + den2 - 1) / den2
    let r2S := (rHi * rHi + S_NAT - 1) / S_NAT
    let rLo := piLo52.toNat / den2
    let r2Lo := (rLo * rLo) / S_NAT
    let r3S := (r2S * rHi + S_NAT - 1) / S_NAT
    let r : ℝ := π / (2 : ℝ) ^ (d + 1)
    0 < r ∧ r ≤ (rHi : ℝ) / S_REAL ∧ r ^ 2 ≤ (r2S : ℝ) / S_REAL ∧ r ^ 3 ≤ (r3S : ℝ) / S_REAL ∧
      (r2Lo : ℝ) / S_REAL ≤ r ^ 2 ∧ rHi < S_NAT := by
  intro den2 rHi r2S rLo r2Lo r3S r
  have hpi := pi_mem_52
  have hSpos := S_REAL_pos; have hSnat_pos : 0 < S_NAT := by decide
  have hden2_pos : 0 < den2 := by positivity
  have hden2R : (den2 : ℝ) = (2 : ℝ) ^ (d + 1) := by dsimp only [den2]; push_cast; rfl
  have hden2_ge8 : 8 ≤ den2 := by
    have : 2 ^ 3 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa [den2] using this
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hpiHi_toNat : (piHi52.toNat : ℝ) = (piHi52 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by unfold piHi52; norm_num)
  have hpiLo_toNat : (piLo52.toNat : ℝ) = (piLo52 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by unfold piLo52; norm_num)
  have hr_le : r ≤ (rHi : ℝ) / S_REAL := by
    have hc := nat_le_ceil_mul (a := piHi52.toNat) hden2_pos
    have hcR : (piHi52 : ℝ) / (den2 : ℝ) ≤ (rHi : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hden2_pos), ← hpiHi_toNat]
      have : ((piHi52.toNat : Nat) : ℝ) ≤ ((rHi * den2 : Nat) : ℝ) := by exact_mod_cast hc
      simpa [Nat.cast_mul] using this
    calc r = π / (den2 : ℝ) := by rw [hden2R]
      _ ≤ ((piHi52 : ℝ) / S_REAL) / (den2 : ℝ) := div_le_div_of_nonneg_right hpi.2.le (by positivity)
      _ = ((piHi52 : ℝ) / (den2 : ℝ)) / S_REAL := by ring
      _ ≤ (rHi : ℝ) / S_REAL := div_le_div_of_nonneg_right hcR hSpos.le
  have hrHi_lt : rHi < S_NAT := by
    have hpi_le : piHi52.toNat ≤ 4 * S_NAT := by decide
    have : (piHi52.toNat + den2 - 1) / den2 ≤ (4 * S_NAT + den2 - 1) / den2 := Nat.div_le_div_right (by omega)
    have h2 : 4 * S_NAT + den2 - 1 < S_NAT * den2 := by
      have hS2 : 2 ≤ S_NAT := by decide
      have : 4 * S_NAT + den2 ≤ S_NAT * den2 := by nlinarith [hS2, hden2_ge8]
      omega
    have h3 : (4 * S_NAT + den2 - 1) / den2 < S_NAT := (Nat.div_lt_iff_lt_mul hden2_pos).mpr h2
    omega
  have hr2_le : r ^ 2 ≤ (r2S : ℝ) / S_REAL := by
    have hc := nat_le_ceil_mul (a := rHi * rHi) hSnat_pos
    have hcR : ((rHi : ℝ) * (rHi : ℝ)) / S_REAL ≤ (r2S : ℝ) := by
      rw [div_le_iff₀ hSpos]
      have : ((rHi * rHi : Nat) : ℝ) ≤ ((r2S * S_NAT : Nat) : ℝ) := by exact_mod_cast hc
      rw [Nat.cast_mul, Nat.cast_mul] at this; unfold S_REAL; exact this
    calc r ^ 2 ≤ ((rHi : ℝ) / S_REAL) ^ 2 := by nlinarith [hr_pos, hr_le]
      _ = (((rHi : ℝ) * (rHi : ℝ)) / S_REAL) / S_REAL := by ring
      _ ≤ (r2S : ℝ) / S_REAL := div_le_div_of_nonneg_right hcR hSpos.le
  have hr3_le : r ^ 3 ≤ (r3S : ℝ) / S_REAL := by
    have hc := nat_le_ceil_mul (a := r2S * rHi) hSnat_pos
    have hcR : ((r2S : ℝ) * (rHi : ℝ)) / S_REAL ≤ (r3S : ℝ) := by
      rw [div_le_iff₀ hSpos]
      have : ((r2S * rHi : Nat) : ℝ) ≤ ((r3S * S_NAT : Nat) : ℝ) := by exact_mod_cast hc
      rw [Nat.cast_mul, Nat.cast_mul] at this; unfold S_REAL; exact this
    calc r ^ 3 = r ^ 2 * r := by ring
      _ ≤ ((r2S : ℝ) / S_REAL) * ((rHi : ℝ) / S_REAL) := mul_le_mul hr2_le hr_le hr_pos.le (by positivity)
      _ = (((r2S : ℝ) * (rHi : ℝ)) / S_REAL) / S_REAL := by ring
      _ ≤ (r3S : ℝ) / S_REAL := div_le_div_of_nonneg_right hcR hSpos.le
  have hr2Lo_le : (r2Lo : ℝ) / S_REAL ≤ r ^ 2 := by
    have hlo1 : (rLo : ℝ) ≤ (piLo52 : ℝ) / (den2 : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hden2_pos), ← hpiLo_toNat]
      have : ((rLo * den2 : Nat) : ℝ) ≤ ((piLo52.toNat : Nat) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self piLo52.toNat den2
      simpa [Nat.cast_mul] using this
    have hrLo_le : (rLo : ℝ) / S_REAL ≤ r := by
      calc (rLo : ℝ) / S_REAL ≤ ((piLo52 : ℝ) / (den2 : ℝ)) / S_REAL := div_le_div_of_nonneg_right hlo1 hSpos.le
        _ = ((piLo52 : ℝ) / S_REAL) / (den2 : ℝ) := by ring
        _ ≤ π / (den2 : ℝ) := div_le_div_of_nonneg_right hpi.1.le (by positivity)
        _ = r := by rw [hden2R]
    have hlo2 : (r2Lo : ℝ) ≤ ((rLo : ℝ) * (rLo : ℝ)) / S_REAL := by
      rw [le_div_iff₀ hSpos]
      have : ((r2Lo * S_NAT : Nat) : ℝ) ≤ ((rLo * rLo : Nat) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (rLo * rLo) S_NAT
      rw [Nat.cast_mul, Nat.cast_mul] at this; unfold S_REAL; exact this
    calc (r2Lo : ℝ) / S_REAL ≤ (((rLo : ℝ) * (rLo : ℝ)) / S_REAL) / S_REAL := div_le_div_of_nonneg_right hlo2 hSpos.le
      _ = ((rLo : ℝ) / S_REAL) ^ 2 := by ring
      _ ≤ r ^ 2 := by nlinarith [div_nonneg (Nat.cast_nonneg rLo) hSpos.le, hrLo_le]
  exact ⟨hr_pos, hr_le, hr2_le, hr3_le, hr2Lo_le, hrHi_lt⟩

theorem checkLeafNat_sound {Q D mode k d : Nat} (hk : k < 2 ^ d)
    {dens : List FactorPoly52} {nums : List (List FactorPoly52)}
    {denSpecs : List (ℕ × List Int × List (Int × Int))} {numSpecs : List (ℕ × List Int)}
    (hdm : DensMatch dens denSpecs) (hnm : NumsMatch nums numSpecs)
    (hd_bd : dens.all factorPolyBoundsOk = true)
    (hn_bd : nums.all (·.all factorPolyBoundsOk) = true)
    (hD_eq : D = totalDenDeg (denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs, listToPolyZ x.2 ≠ 0)
    {ub : Int}
    (hchk : checkLeafNat Q D (dens.map toFactorPolyNat52) (nums.map (·.map toFactorPolyNat52)) mode k d = some ub) :
    DyadicBoundOk Q denSpecs numSpecs k d ub := by
  unfold checkLeafNat at hchk
  by_cases hbad : (Q == 0 || D == 0 || d < 2) = true
  · simp only [hbad, ↓reduceIte] at hchk; cases hchk
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [bNat_eq, bInt_eq] at hchk
  have hQ_pos : 0 < Q := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad; omega
  have hD_pos : 0 < D := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad; omega
  have hd2 : 2 ≤ d := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad; omega
  have hqd_pos : 0 < Q * D := Nat.mul_pos hQ_pos hD_pos
  have hqdR_pos : (0 : ℝ) < ((Q * D : Nat) : ℝ) := Nat.cast_pos.mpr hqd_pos
  have hSpos := S_REAL_pos
  set den2 := 2 ^ (d + 1)
  set rHi := (piHi52.toNat + den2 - 1) / den2
  set r2S := (rHi * rHi + S_NAT - 1) / S_NAT
  set rLo := piLo52.toNat / den2
  set r2Lo := (rLo * rLo) / S_NAT
  set r3S := (r2S * rHi + S_NAT - 1) / S_NAT
  set r : ℝ := π / (2 : ℝ) ^ (d + 1)
  set tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
  set a : ℝ := (k : ℝ) * π / (2 : ℝ) ^ d
  set b : ℝ := ((k + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ d
  set densPoly := denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))
  set numsPoly := numSpecs.map (fun x => (x.1, listToPolyZ x.2))
  rcases radius_bounds_of_d_ge2 hd2 with ⟨hr_pos, hr_le, hr2_le, hr3_le, hr2Lo_le, hrHi_lt⟩
  have hba : b - a = 2 * r := by dsimp only [a, b, r]; push_cast; ring
  have ha_eq : a = tm - r := by dsimp only [a, tm, r]; ring
  have hb_eq : b = tm + r := by dsimp only [b, tm, r]; push_cast; ring
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  have hb_le_pi : b ≤ π := by
    dsimp only [b]; rw [div_le_iff₀ (by positivity)]
    have hk1 : ((k + 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (show k + 1 ≤ 2 ^ d by omega)
    nlinarith [Real.pi_pos]
  have hint_g := intervalIntegrable_max_zero_docheG (Q := Q) (densPoly := densPoly) (numsPoly := numsPoly)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hden_ne x hx)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hnum_ne x hx)
    ha_nn (by linarith) hb_le_pi
  have hae_miss : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
      ∀ x ∈ numSpecs, evalListC x.2 (circleMap 0 1 t - (circleMap 0 1 t) ^ 2) ≠ 0 := by
    have hsub : Set.Ioc a b ⊆ Set.Ioc (0 : ℝ) (2 * π) := Set.Ioc_subset_Ioc ha_nn (by linarith [Real.pi_pos])
    have hmono : volume.restrict (Set.Ioc a b) ≤ volume.restrict (Set.Ioc (0 : ℝ) (2 * π)) := Measure.restrict_mono hsub le_rfl
    have hall : ∀ l : List (ℕ × List Int), (∀ x ∈ l, listToPolyZ x.2 ≠ 0) →
        ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * π))), ∀ x ∈ l, evalListC x.2 (circleMap 0 1 t - (circleMap 0 1 t) ^ 2) ≠ 0 := by
      intro l hl; induction l with
      | nil => exact Eventually.of_forall (fun _ _ h => ((List.mem_nil_iff _).mp h).elim)
      | cons x rest ih =>
        filter_upwards [ae_evalListC_ne_zero (hl x (List.mem_cons_self ..)),
          ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))] with t hx hr y hy
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact hx
        · exact hr y hyr
    exact (Measure.absolutelyContinuous_of_le hmono).ae_le (hall numSpecs hnum_ne)
  have hr_lt1 : r < 1 := by
    have hrHi_ltR : (rHi : ℝ) < S_REAL := by unfold S_REAL; exact_mod_cast hrHi_lt
    have : (rHi : ℝ) / S_REAL < 1 := (div_lt_one hSpos).mpr hrHi_ltR
    linarith
  have hqdR : (Q : ℝ) * (totalDenDeg densPoly : ℝ) = ((Q * D : Nat) : ℝ) := by
    rw [← hD_eq, Nat.cast_mul]
  have hdiv_step : ∀ (num0 num1 : Int) (s : ℝ), |s| ≤ r →
      ((num0 : ℝ) / S_REAL + ((num1 : ℝ) / S_REAL) * s) / ((Q * D : Nat) : ℝ) ≤
        ((divCeilInt num0 (Q * D) + 2 : Int) : ℝ) / S_REAL +
          ((divFloorInt num1 (Q * D) : Int) : ℝ) / S_REAL * s := by
    intro num0 num1 s hs
    have hc0 := real_le_divCeilInt num0 hqd_pos
    have hf1 := divFloorInt_spec num1 hqd_pos
    have h1 : (divFloorInt num1 (Q * D) : ℝ) ≤ (num1 : ℝ) / ((Q * D : Nat) : ℝ) := by
      rw [le_div_iff₀ hqdR_pos]; exact_mod_cast hf1.1
    have h2 : (num1 : ℝ) / ((Q * D : Nat) : ℝ) < (divFloorInt num1 (Q * D) : ℝ) + 1 := by
      rw [div_lt_iff₀ hqdR_pos]; exact_mod_cast hf1.2
    have hdiff : ((num1 : ℝ) / ((Q * D : Nat) : ℝ) - (divFloorInt num1 (Q * D) : ℝ)) * s ≤ 2 := by
      have hab : |((num1 : ℝ) / ((Q * D : Nat) : ℝ) - (divFloorInt num1 (Q * D) : ℝ)) * s| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        nlinarith [abs_nonneg s, hs, hr_lt1]
      linarith [(abs_le.mp hab).2]
    have hsplit_eq : ((num0 : ℝ) / S_REAL + ((num1 : ℝ) / S_REAL) * s) / ((Q * D : Nat) : ℝ) =
        ((num0 : ℝ) / ((Q * D : Nat) : ℝ)) / S_REAL +
        (((num1 : ℝ) / ((Q * D : Nat) : ℝ) - (divFloorInt num1 (Q * D) : ℝ)) * s) / S_REAL +
        ((divFloorInt num1 (Q * D) : ℝ) / S_REAL) * s := by ring
    rw [hsplit_eq, Int.cast_add, Int.cast_ofNat, add_div]
    have hc0' := div_le_div_of_nonneg_right hc0 hSpos.le
    have hd' := div_le_div_of_nonneg_right hdiff hSpos.le
    linarith only [hc0', hd']
  set zp := buildZPowers52 k d
  set z1x := (zp.z1x + TWO_S_INT).toNat; set z1y := (zp.z1y + TWO_S_INT).toNat
  set z2x := (zp.z2x + TWO_S_INT).toNat; set z2y := (zp.z2y + TWO_S_INT).toNat
  set z3x := (zp.z3x + TWO_S_INT).toNat; set z3y := (zp.z3y + TWO_S_INT).toNat
  set z4x := (zp.z4x + TWO_S_INT).toNat; set z4y := (zp.z4y + TWO_S_INT).toNat
  by_cases hmode : (mode == 0) = true
  · simp only [hmode, ↓reduceIte] at hchk
    cases hD : sumDensO1Nat z1x z1y z2x z2y z3x z3y z4x z4y (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S (dens.map toFactorPolyNat52) 0 0 with
    | none => simp only [hD] at hchk; cases hchk
    | some bpair =>
      cases hN : sumNumsO1Nat z1x z1y z2x z2y z3x z3y z4x z4y (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S (nums.map (·.map toFactorPolyNat52)) 0 0 with
      | none => simp only [hD, hN] at hchk; cases hchk
      | some apair =>
        rcases bpair with ⟨b0, b1⟩; rcases apair with ⟨a0, a1⟩
        simp only [hD, hN, Option.some.injEq] at hchk; subst hchk
        have hDs := sumDensO1Nat_sound hk hr_pos.le hr_le hr2_le hrHi_lt hdm hd_bd 0 0 hD
        have hNs := sumNumsO1Nat_sound hk hr_pos.le hr_le hr2_le hrHi_lt hnm hn_bd 0 0 hN
        set d0 := divCeilInt (a0 - Int.ofNat Q * b0) (Q * D) + 2
        set d1 := divFloorInt (a1 - Int.ofNat Q * b1) (Q * D)
        refine ⟨hk, fun x hx τ hτ => ?_, ?_⟩
        · have hs : |τ - tm| ≤ r := abs_le.mpr ⟨by linarith [hτ.1, ha_eq], by linarith [hτ.2, hb_eq]⟩
          have h1 := (hDs (τ - tm) hs).1 x hx
          rwa [show tm + (τ - tm) = τ by ring] at h1
        · have hpt_g : ∀ s : ℝ, |s| ≤ r →
              (∀ x ∈ numSpecs, evalListC x.2 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2) ≠ 0) →
              docheG Q densPoly numsPoly (tm + s) ≤ (d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s := by
            intro s hs hne
            have h1 := (hDs s hs).2; have h2 := hNs s hs hne
            simp only [sub_zero] at h1 h2
            unfold docheG; dsimp only [densPoly, numsPoly]; rw [hqdR]
            have hsum_num : (numSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖(listToPolyZ x.2 |>.map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum =
                (numSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum := rfl
            have hsum_den : (denSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖(listToPolyZ x.2.1 |>.map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum =
                (denSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2.1 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum := rfl
            rw [List.map_map, List.map_map]; dsimp only [Function.comp_def]; rw [hsum_num, hsum_den]
            have hnum_le : (numSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum -
                (Q : ℝ) * (denSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2.1 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum ≤
                ((a0 - Int.ofNat Q * b0 : Int) : ℝ) / S_REAL + (((a1 - Int.ofNat Q * b1 : Int) : ℝ) / S_REAL) * s := by
              have hQm := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q)
              simp only [Int.cast_sub, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
              linarith [show ((a0 : ℝ) - (Q : ℝ) * (b0 : ℝ)) / S_REAL + (((a1 : ℝ) - (Q : ℝ) * (b1 : ℝ)) / S_REAL) * s =
                ((a0 : ℝ) / S_REAL + ((a1 : ℝ) / S_REAL) * s) - (Q : ℝ) * ((b0 : ℝ) / S_REAL + ((b1 : ℝ) / S_REAL) * s) by ring]
            exact le_trans (div_le_div_of_nonneg_right hnum_le hqdR_pos.le) (hdiv_step _ _ s hs)
          have hint_lin : IntervalIntegrable (fun t => max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * (t - tm))) volume a b :=
            (continuous_const.max (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable a b
          have hae_le : (fun t => max 0 (docheG Q densPoly numsPoly t)) ≤ᵐ[volume.restrict (Set.Ioc a b)]
              (fun t => max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * (t - tm))) := by
            filter_upwards [hae_miss, ae_restrict_mem measurableSet_Ioc] with t hmiss ht
            have hs_abs : |t - tm| ≤ r := abs_le.mpr ⟨by linarith [ht.1, ha_eq], by linarith [ht.2, hb_eq]⟩
            have hteq : tm + (t - tm) = t := by ring
            have h1 := hpt_g (t - tm) hs_abs (by rwa [hteq])
            rw [hteq] at h1; exact max_le_max_left 0 h1
          have hmono_int : (∫ t in a..b, max 0 (docheG Q densPoly numsPoly t)) ≤
              ∫ s in (-r)..r, max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s) := by
            have hm1 : (∫ t in a..b, max 0 (docheG Q densPoly numsPoly t)) ≤
                ∫ t in a..b, max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * (t - tm)) := by
              rw [intervalIntegral.integral_of_le (by linarith : a ≤ b), intervalIntegral.integral_of_le (by linarith : a ≤ b)]
              exact MeasureTheory.integral_mono_ae
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_g)
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_lin) hae_le
            have hshift := intervalIntegral.integral_comp_sub_right
              (f := fun s => max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s)) (a := a) (b := b) tm
            rw [show a - tm = -r by linarith [ha_eq], show b - tm = r by linarith [hb_eq]] at hshift
            linarith only [hm1, hshift]
          have hbr_le_R : |(d1 : ℝ) / S_REAL| * r ≤
              (((d1.natAbs * rHi + S_NAT - 1) / S_NAT + (rHi + S_NAT - 1) / S_NAT + 1 : Nat) : ℝ) / S_REAL := by
            have hSnat_pos : 0 < S_NAT := by decide
            have hc := nat_le_ceil_mul (a := d1.natAbs * rHi) hSnat_pos
            have h1 : (d1.natAbs : ℝ) * (rHi : ℝ) ≤ (((d1.natAbs * rHi + S_NAT - 1) / S_NAT : Nat) : ℝ) * S_REAL := by
              have : ((d1.natAbs * rHi : Nat) : ℝ) ≤ ((((d1.natAbs * rHi + S_NAT - 1) / S_NAT) * S_NAT : Nat) : ℝ) := by
                exact_mod_cast hc
              rw [Nat.cast_mul, Nat.cast_mul] at this; unfold S_REAL; exact this
            have hle : (((d1.natAbs * rHi + S_NAT - 1) / S_NAT : Nat) : ℝ) ≤
                (((d1.natAbs * rHi + S_NAT - 1) / S_NAT + (rHi + S_NAT - 1) / S_NAT + 1 : Nat) : ℝ) := by
              exact_mod_cast Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
            rw [abs_div, abs_of_pos hSpos]
            have hna : |(d1 : ℝ)| = (d1.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [hna]
            calc (d1.natAbs : ℝ) / S_REAL * r
                ≤ (d1.natAbs : ℝ) / S_REAL * ((rHi : ℝ) / S_REAL) :=
                  mul_le_mul_of_nonneg_left hr_le (by positivity)
              _ = ((d1.natAbs : ℝ) * (rHi : ℝ)) / (S_REAL * S_REAL) := by ring
              _ ≤ ((((d1.natAbs * rHi + S_NAT - 1) / S_NAT : Nat) : ℝ) * S_REAL) / (S_REAL * S_REAL) :=
                  div_le_div_of_nonneg_right h1 (by positivity)
              _ = (((d1.natAbs * rHi + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL := by
                  field_simp [hSpos.ne']
              _ ≤ _ := div_le_div_of_nonneg_right hle hSpos.le
          rw [hba]
          exact le_trans (mul_le_mul_of_nonneg_left hmono_int (by positivity))
            (avgMaxLinHi52_aux d0 d1 ((d1.natAbs * rHi + S_NAT - 1) / S_NAT + (rHi + S_NAT - 1) / S_NAT + 1) hr_pos hbr_le_R)
  · simp only [hmode, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hD : sumDensO2Nat z1x z1y z2x z2y z3x z3y z4x z4y (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S (dens.map toFactorPolyNat52) 0 0 0 with
    | none => simp only [hD] at hchk; cases hchk
    | some btrp =>
      cases hN : sumNumsO2Nat z1x z1y z2x z2y z3x z3y z4x z4y (U_MULT * z1x) (U_MULT * z1y) (U_MULT * z2x) (U_MULT * z2y) rHi r2S r3S (nums.map (·.map toFactorPolyNat52)) 0 0 0 with
      | none => simp only [hD, hN] at hchk; cases hchk
      | some atrp =>
        rcases btrp with ⟨b0, b1, b2⟩; rcases atrp with ⟨a0, a1, a2⟩
        simp only [hD, hN, Option.some.injEq] at hchk; subst hchk
        have hDs := sumDensO2Nat_sound hk hr_pos.le hr_le hr2_le hr3_le hrHi_lt hdm hd_bd 0 0 0 hD
        have hNs := sumNumsO2Nat_sound hk hr_pos.le hr_le hr2_le hr3_le hrHi_lt hnm hn_bd 0 0 0 hN
        set d0 := divCeilInt (a0 - Int.ofNat Q * b0) (Q * D) + 2
        set d1 := divFloorInt (a1 - Int.ofNat Q * b1) (Q * D)
        set d2 := divCeilInt (a2 - Int.ofNat Q * b2) (Q * D)
        refine ⟨hk, fun x hx τ hτ => ?_, ?_⟩
        · have hs : |τ - tm| ≤ r := abs_le.mpr ⟨by linarith [hτ.1, ha_eq], by linarith [hτ.2, hb_eq]⟩
          have h1 := (hDs (τ - tm) hs).1 x hx
          rwa [show tm + (τ - tm) = τ by ring] at h1
        · have hpt_g : ∀ s : ℝ, |s| ≤ r →
              (∀ x ∈ numSpecs, evalListC x.2 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2) ≠ 0) →
              docheG Q densPoly numsPoly (tm + s) ≤ (d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s + ((d2 : ℝ) / S_REAL) * s ^ 2 := by
            intro s hs hne
            have h1 := (hDs s hs).2; have h2 := hNs s hs hne
            simp only [sub_zero] at h1 h2
            unfold docheG; dsimp only [densPoly, numsPoly]; rw [hqdR]
            have hsum_num : (numSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖(listToPolyZ x.2 |>.map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum =
                (numSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum := rfl
            have hsum_den : (denSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖(listToPolyZ x.2.1 |>.map (Int.castRingHom ℂ)).eval (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum =
                (denSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2.1 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum := rfl
            rw [List.map_map, List.map_map]; dsimp only [Function.comp_def]; rw [hsum_num, hsum_den]
            have hnum_le : (numSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum -
                (Q : ℝ) * (denSpecs.map (fun x => (x.1 : ℝ) * Real.log ‖evalListC x.2.1 (circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2)‖)).sum ≤
                ((a0 - Int.ofNat Q * b0 : Int) : ℝ) / S_REAL + (((a1 - Int.ofNat Q * b1 : Int) : ℝ) / S_REAL) * s +
                (((a2 - Int.ofNat Q * b2 : Int) : ℝ) / S_REAL) * s ^ 2 := by
              have hQm := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q)
              simp only [Int.cast_sub, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
              linarith [show ((a0 : ℝ) - (Q : ℝ) * (b0 : ℝ)) / S_REAL + (((a1 : ℝ) - (Q : ℝ) * (b1 : ℝ)) / S_REAL) * s +
                (((a2 : ℝ) - (Q : ℝ) * (b2 : ℝ)) / S_REAL) * s ^ 2 =
                ((a0 : ℝ) / S_REAL + ((a1 : ℝ) / S_REAL) * s + ((a2 : ℝ) / S_REAL) * s ^ 2) -
                (Q : ℝ) * ((b0 : ℝ) / S_REAL + ((b1 : ℝ) / S_REAL) * s + ((b2 : ℝ) / S_REAL) * s ^ 2) by ring]
            have hc2 := div_le_div_of_nonneg_right (real_le_divCeilInt (a2 - Int.ofNat Q * b2) hqd_pos) hSpos.le
            have hc2s := mul_le_mul_of_nonneg_right hc2 (sq_nonneg s)
            have hd01 := hdiv_step (a0 - Int.ofNat Q * b0) (a1 - Int.ofNat Q * b1) s hs
            have hdiv := div_le_div_of_nonneg_right hnum_le hqdR_pos.le
            have hspl : (((a0 - Int.ofNat Q * b0 : Int) : ℝ) / S_REAL + (((a1 - Int.ofNat Q * b1 : Int) : ℝ) / S_REAL) * s +
                (((a2 - Int.ofNat Q * b2 : Int) : ℝ) / S_REAL) * s ^ 2) / ((Q * D : Nat) : ℝ) =
                (((a0 - Int.ofNat Q * b0 : Int) : ℝ) / S_REAL + (((a1 - Int.ofNat Q * b1 : Int) : ℝ) / S_REAL) * s) / ((Q * D : Nat) : ℝ) +
                ((((a2 - Int.ofNat Q * b2 : Int) : ℝ) / ((Q * D : Nat) : ℝ)) / S_REAL) * s ^ 2 := by ring
            linarith only [hdiv, hspl, hd01, hc2s]
          have hint_q : IntervalIntegrable (fun t => max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * (t - tm) + ((d2 : ℝ) / S_REAL) * (t - tm) ^ 2)) volume a b :=
            (continuous_const.max ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).add
              (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))).intervalIntegrable a b
          have hae_le : (fun t => max 0 (docheG Q densPoly numsPoly t)) ≤ᵐ[volume.restrict (Set.Ioc a b)]
              (fun t => max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * (t - tm) + ((d2 : ℝ) / S_REAL) * (t - tm) ^ 2)) := by
            filter_upwards [hae_miss, ae_restrict_mem measurableSet_Ioc] with t hmiss ht
            have hs_abs : |t - tm| ≤ r := abs_le.mpr ⟨by linarith [ht.1, ha_eq], by linarith [ht.2, hb_eq]⟩
            have hteq : tm + (t - tm) = t := by ring
            have h1 := hpt_g (t - tm) hs_abs (by rwa [hteq])
            rw [hteq] at h1; exact max_le_max_left 0 h1
          have hmono_int : (∫ t in a..b, max 0 (docheG Q densPoly numsPoly t)) ≤
              ∫ s in (-r)..r, max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s + ((d2 : ℝ) / S_REAL) * s ^ 2) := by
            have hm1 : (∫ t in a..b, max 0 (docheG Q densPoly numsPoly t)) ≤
                ∫ t in a..b, max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * (t - tm) + ((d2 : ℝ) / S_REAL) * (t - tm) ^ 2) := by
              rw [intervalIntegral.integral_of_le (by linarith : a ≤ b), intervalIntegral.integral_of_le (by linarith : a ≤ b)]
              exact MeasureTheory.integral_mono_ae
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_g)
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hint_q) hae_le
            have hshift := intervalIntegral.integral_comp_sub_right
              (f := fun s => max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s + ((d2 : ℝ) / S_REAL) * s ^ 2)) (a := a) (b := b) tm
            rw [show a - tm = -r by linarith [ha_eq], show b - tm = r by linarith [hb_eq]] at hshift
            linarith only [hm1, hshift]
          have hint_qs : IntervalIntegrable (fun s => max 0 ((d0 : ℝ) / S_REAL + ((d1 : ℝ) / S_REAL) * s + ((d2 : ℝ) / S_REAL) * s ^ 2)) volume (-r) r :=
            (continuous_const.max ((continuous_const.add (continuous_const.mul continuous_id)).add
              (continuous_const.mul (continuous_id.pow 2)))).intervalIntegrable (-r) r
          rw [hba]
          exact le_trans (mul_le_mul_of_nonneg_left hmono_int (by positivity))
            (avgMaxQuadHi52_sound hr_pos hr2Lo_le hr_le hr2_le hint_qs (fun _ _ => le_rfl))

private theorem checkPanelListNatAux_sound {Q D dMax : Nat}
    {dens : List FactorPoly52} {nums : List (List FactorPoly52)}
    {denSpecs : List (ℕ × List Int × List (Int × Int))} {numSpecs : List (ℕ × List Int)}
    (hdm : DensMatch dens denSpecs) (hnm : NumsMatch nums numSpecs)
    (hd_bd : dens.all factorPolyBoundsOk = true)
    (hn_bd : nums.all (·.all factorPolyBoundsOk) = true)
    (hD_eq : D = totalDenDeg (denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs, listToPolyZ x.2 ≠ 0)
    (ps : List (Nat × Nat × Nat)) (pos : Nat) (acc : Int) {finPos : Nat} {finAcc : Int}
    (hfin_le : finPos ≤ 2 ^ dMax)
    (hchk : checkPanelListNatAux Q D (dens.map toFactorPolyNat52) (nums.map (·.map toFactorPolyNat52))
      dMax ps pos acc = some (finPos, finAcc)) :
    let a : ℝ := (pos : ℝ) * π / (2 : ℝ) ^ dMax
    let b : ℝ := (finPos : ℝ) * π / (2 : ℝ) ^ dMax
    let densPoly := denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))
    let numsPoly := numSpecs.map (fun x => (x.1, listToPolyZ x.2))
    pos ≤ finPos ∧
    (pos < finPos → ∀ x ∈ denSpecs, ∀ τ ∈ Set.Icc a b,
      (∀ p ∈ x.2.2, denQuadExact p (circleMap 0 1 τ - (circleMap 0 1 τ) ^ 2) ≠ 0) ∧
      -(60 : ℝ) ≤ (x.2.2.map (fun p => Real.log ‖denQuadExact p (circleMap 0 1 τ - (circleMap 0 1 τ) ^ 2)‖)).sum) ∧
    ∫ τ in a..b, max 0 (docheG Q densPoly numsPoly τ) ≤
      (π / (2 : ℝ) ^ dMax) * (((finAcc - acc : Int) : ℝ) / S_REAL) := by
  induction ps generalizing pos acc with
  | nil =>
    simp only [checkPanelListNatAux, Option.some.injEq, Prod.mk.injEq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    refine ⟨le_rfl, fun hlt => (lt_irrefl _ hlt).elim, ?_⟩
    simp
  | cons hd rest ih =>
    rcases hd with ⟨mode, j, dep⟩
    simp only [checkPanelListNatAux, bNat_eq, bInt_eq] at hchk
    by_cases hdep : dep > dMax
    · simp only [hdep, ↓reduceIte] at hchk; cases hchk
    simp only [hdep, ↓reduceIte] at hchk
    have hdep_le : dep ≤ dMax := Nat.le_of_not_lt hdep
    set w := 2 ^ (dMax - dep)
    by_cases hpos_ne : (pos != j * w) = true
    · simp only [hpos_ne, ↓reduceIte] at hchk; cases hchk
    simp only [hpos_ne, Bool.false_eq_true, ↓reduceIte] at hchk
    have hpos_eq : pos = j * w := by simp only [bne_iff_ne, ne_eq, not_not] at hpos_ne; exact hpos_ne
    cases hleaf : checkLeafNat Q D (dens.map toFactorPolyNat52) (nums.map (·.map toFactorPolyNat52)) mode j dep with
    | none => simp only [hleaf] at hchk; cases hchk
    | some u =>
      simp only [hleaf] at hchk
      rcases ih (pos + w) (acc + Int.ofNat w * u) hchk with ⟨hmid_le, hptR, hintR⟩
      have hw_pos : 0 < w := by positivity
      have hpos_lt_mid : pos < pos + w := by omega
      have hpow_eq : 2 ^ dMax = 2 ^ dep * w := by dsimp only [w]; rw [← pow_add, Nat.add_sub_cancel' hdep_le]
      have hj_lt : j < 2 ^ dep := by
        have h1 : (j + 1) * w ≤ 2 ^ dep * w := by
          calc (j + 1) * w = pos + w := by rw [hpos_eq]; ring
            _ ≤ finPos := hmid_le
            _ ≤ 2 ^ dMax := hfin_le
            _ = 2 ^ dep * w := hpow_eq
        have h2 : j + 1 ≤ 2 ^ dep := Nat.le_of_mul_le_mul_right h1 hw_pos
        omega
      rcases checkLeafNat_sound hj_lt hdm hnm hd_bd hn_bd hD_eq hden_ne hnum_ne hleaf with ⟨_, hptL, havgL⟩
      have h2dMaxR : (2 : ℝ) ^ dMax = (2 : ℝ) ^ dep * (w : ℝ) := by
        have : ((2 ^ dMax : Nat) : ℝ) = ((2 ^ dep * w : Nat) : ℝ) := by exact_mod_cast hpow_eq
        push_cast at this; exact this
      set a : ℝ := (pos : ℝ) * π / (2 : ℝ) ^ dMax
      set m : ℝ := ((pos + w : Nat) : ℝ) * π / (2 : ℝ) ^ dMax
      set b : ℝ := (finPos : ℝ) * π / (2 : ℝ) ^ dMax
      have ha_eq : a = (j : ℝ) * π / (2 : ℝ) ^ dep := by
        dsimp only [a]; rw [hpos_eq, h2dMaxR]; push_cast
        field_simp [(show (2 : ℝ) ^ dep ≠ 0 by positivity), (show (w : ℝ) ≠ 0 by positivity)]
      have hm_eq : m = ((j + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ dep := by
        dsimp only [m]; rw [hpos_eq, h2dMaxR]; push_cast
        field_simp [(show (2 : ℝ) ^ dep ≠ 0 by positivity), (show (w : ℝ) ≠ 0 by positivity)]
      have ha_le_m : a ≤ m := by dsimp only [a, m]; gcongr
      have hm_le_b : m ≤ b := by dsimp only [m, b]; gcongr
      have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
      have hb_le_pi : b ≤ π := by
        dsimp only [b]; rw [div_le_iff₀ (by positivity)]
        have : (finPos : ℝ) ≤ (2 : ℝ) ^ dMax := by exact_mod_cast hfin_le
        nlinarith [Real.pi_pos]
      set densPoly := denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))
      set numsPoly := numSpecs.map (fun x => (x.1, listToPolyZ x.2))
      have hintL_int := intervalIntegrable_max_zero_docheG (Q := Q) (densPoly := densPoly) (numsPoly := numsPoly)
        (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hden_ne x hx)
        (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hnum_ne x hx)
        ha_nn ha_le_m (le_trans hm_le_b hb_le_pi)
      have hintR_int := intervalIntegrable_max_zero_docheG (Q := Q) (densPoly := densPoly) (numsPoly := numsPoly)
        (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hden_ne x hx)
        (fun p hp => by rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hnum_ne x hx)
        (le_trans ha_nn ha_le_m) hm_le_b hb_le_pi
      refine ⟨by omega, fun _ x hx τ hτ => ?_, ?_⟩
      · rcases le_total τ m with hτm | hmτ
        · exact hptL x hx τ ⟨by linarith [hτ.1, ha_eq], by linarith [hτm, hm_eq]⟩
        · by_cases hmb : pos + w < finPos
          · exact hptR hmb x hx τ ⟨hmτ, hτ.2⟩
          · have hm_eq_b : m = b := by
              have hpeq : pos + w = finPos := by omega
              dsimp only [m, b]; rw [hpeq]
            exact hptL x hx τ ⟨by linarith [hτ.1, ha_eq], by linarith [hτ.2, hm_eq, hm_eq_b]⟩
      · rw [← intervalIntegral.integral_add_adjacent_intervals hintL_int hintR_int]
        have hma : m - a = π / (2 : ℝ) ^ dep := by rw [ha_eq, hm_eq]; push_cast; ring
        have hma_pos : 0 < m - a := by rw [hma]; positivity
        have hintL : ∫ τ in a..m, max 0 (docheG Q densPoly numsPoly τ) ≤
            (π / (2 : ℝ) ^ dMax) * (((Int.ofNat w * u : Int) : ℝ) / S_REAL) := by
          rw [← ha_eq, ← hm_eq] at havgL
          have hm1 := mul_le_mul_of_nonneg_left havgL hma_pos.le
          rw [mul_inv_cancel_left₀ hma_pos.ne'] at hm1
          have hrhs : (m - a) * ((u : ℝ) / S_REAL) = (π / (2 : ℝ) ^ dMax) * (((Int.ofNat w * u : Int) : ℝ) / S_REAL) := by
            rw [hma, h2dMaxR]; simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
            field_simp [(show (2 : ℝ) ^ dep ≠ 0 by positivity), (show (w : ℝ) ≠ 0 by positivity), S_REAL_pos.ne']
          linarith only [hm1, hrhs]
        have hcomb : (π / (2 : ℝ) ^ dMax) * (((Int.ofNat w * u : Int) : ℝ) / S_REAL) +
            (π / (2 : ℝ) ^ dMax) * (((finAcc - (acc + Int.ofNat w * u) : Int) : ℝ) / S_REAL) =
            (π / (2 : ℝ) ^ dMax) * (((finAcc - acc : Int) : ℝ) / S_REAL) := by
          simp only [Int.cast_sub, Int.cast_add]; ring
        linarith only [hintL, hintR, hcomb]

theorem checkPanelListNat_sound {Q D : Nat}
    {dens : List FactorPoly52} {nums : List (List FactorPoly52)}
    {denSpecs : List (ℕ × List Int × List (Int × Int))} {numSpecs : List (ℕ × List Int)}
    (hdm : DensMatch dens denSpecs) (hnm : NumsMatch nums numSpecs)
    (hd_bd : dens.all factorPolyBoundsOk = true)
    (hn_bd : nums.all (·.all factorPolyBoundsOk) = true)
    (hD_eq : D = totalDenDeg (denSpecs.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs, listToPolyZ x.2 ≠ 0)
    {ps : List (Nat × Nat × Nat)} {k d dMax : Nat} {ub : Int}
    (hchk : checkPanelListNat Q D (dens.map toFactorPolyNat52) (nums.map (·.map toFactorPolyNat52))
      ps k d dMax = some ub) :
    DyadicBoundOk Q denSpecs numSpecs k d ub := by
  unfold checkPanelListNat at hchk
  by_cases hbad : (d > dMax || k ≥ 2 ^ d) = true
  · simp only [hbad, ↓reduceIte] at hchk; cases hchk
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [bNat_eq] at hchk
  have hd_le : d ≤ dMax := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
  have hk : k < 2 ^ d := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
  set shift := dMax - d
  set startPos := k * 2 ^ shift
  set endPos := (k + 1) * 2 ^ shift
  cases haux : checkPanelListNatAux Q D (dens.map toFactorPolyNat52) (nums.map (·.map toFactorPolyNat52))
      dMax ps startPos 0 with
  | none => simp only [haux] at hchk; cases hchk
  | some res =>
    rcases res with ⟨finPos, finAcc⟩
    simp only [haux] at hchk
    by_cases hne : (finPos != endPos) = true
    · simp only [hne, ↓reduceIte] at hchk; cases hchk
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
    simp only [Option.some.injEq] at hchk
    have hfin_eq : finPos = endPos := by simp only [bne_iff_ne, ne_eq, not_not] at hne; exact hne
    subst hfin_eq; subst hchk
    have hpow_split : 2 ^ dMax = 2 ^ d * 2 ^ shift := by dsimp only [shift]; rw [← pow_add, Nat.add_sub_cancel' hd_le]
    have hend_le : endPos ≤ 2 ^ dMax := by dsimp only [endPos]; rw [hpow_split]; exact Nat.mul_le_mul_right _ (by omega)
    have hstart_lt : startPos < endPos := by
      dsimp only [startPos, endPos]
      have h2p : 0 < 2 ^ shift := by positivity
      nlinarith
    rcases checkPanelListNatAux_sound hdm hnm hd_bd hn_bd hD_eq hden_ne hnum_ne ps startPos 0 hend_le haux with ⟨_, hpt, hint⟩
    have h2dMax_eq : (2 : ℝ) ^ dMax = (2 : ℝ) ^ d * (2 : ℝ) ^ shift := by
      have : ((2 ^ dMax : Nat) : ℝ) = ((2 ^ d * 2 ^ shift : Nat) : ℝ) := by exact_mod_cast hpow_split
      push_cast at this; exact this
    have ha_eq : (startPos : ℝ) * π / (2 : ℝ) ^ dMax = (k : ℝ) * π / (2 : ℝ) ^ d := by
      dsimp only [startPos]; rw [h2dMax_eq]; push_cast
      field_simp [(show (2 : ℝ) ^ d ≠ 0 by positivity), (show (2 : ℝ) ^ shift ≠ 0 by positivity)]
    have hb_eq : (endPos : ℝ) * π / (2 : ℝ) ^ dMax = ((k + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ d := by
      dsimp only [endPos]; rw [h2dMax_eq]; push_cast
      field_simp [(show (2 : ℝ) ^ d ≠ 0 by positivity), (show (2 : ℝ) ^ shift ≠ 0 by positivity)]
    rw [ha_eq, hb_eq] at hpt hint
    refine ⟨hk, hpt hstart_lt, ?_⟩
    set a : ℝ := (k : ℝ) * π / (2 : ℝ) ^ d
    set b : ℝ := ((k + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ d
    have hba : b - a = π / (2 : ℝ) ^ d := by dsimp only [a, b]; push_cast; ring
    have hba_pos : 0 < b - a := by rw [hba]; positivity
    have havg : (b - a)⁻¹ * ∫ τ in a..b, max 0 (docheG Q (denSpecs.map (fun x => (x.1, listToPolyZ x.2.1)))
        (numSpecs.map (fun x => (x.1, listToPolyZ x.2))) τ) ≤
        ((finAcc : ℝ) / (2 : ℝ) ^ shift) / S_REAL := by
      have h1 := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hba_pos.le)
      have h2 : (b - a)⁻¹ * ((π / (2 : ℝ) ^ dMax) * (((finAcc - 0 : Int) : ℝ) / S_REAL)) =
          ((finAcc : ℝ) / (2 : ℝ) ^ shift) / S_REAL := by
        rw [hba, h2dMax_eq, sub_zero]
        field_simp [Real.pi_pos.ne', (show (2 : ℝ) ^ d ≠ 0 by positivity),
          (show (2 : ℝ) ^ shift ≠ 0 by positivity), S_REAL_pos.ne']
      linarith
    exact le_trans havg (div_le_div_of_nonneg_right (real_le_ceilDiv2Pow finAcc shift) S_REAL_pos.le)

end ZhangZagierC82aUB
