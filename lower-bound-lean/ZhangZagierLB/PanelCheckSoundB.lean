module

public import ZhangZagierLB.PanelCheckSoundMid

@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory


noncomputable def pwHermiteU (isOut : Bool) (t : ℝ) : ℝ :=
  let j := min 12287 (Nat.floor (t * 12288 / π))
  let x0 : ℝ := (j : ℝ) * π / 12288
  let x1 : ℝ := ((j + 1 : Nat) : ℝ) * π / 12288
  let n0 := evalNode isOut j
  let n1 := evalNode isOut (j + 1)
  hermiteCubic x0 x1 ((n0.uv : ℝ) / S_REAL) ((n1.uv : ℝ) / S_REAL) ((n0.ud : ℝ) / S_REAL) ((n1.ud : ℝ) / S_REAL) t

theorem pwHermiteU_eq_on_Ioo (isOut : Bool) {j : Nat} (hj : j < 12288) {t : ℝ}
    (ht1 : (j : ℝ) * π / 12288 < t) (ht2 : t < ((j + 1 : Nat) : ℝ) * π / 12288) :
    let x0 : ℝ := (j : ℝ) * π / 12288
    let x1 : ℝ := ((j + 1 : Nat) : ℝ) * π / 12288
    let n0 := evalNode isOut j; let n1 := evalNode isOut (j + 1)
    pwHermiteU isOut t =
      hermiteCubic x0 x1 ((n0.uv : ℝ) / S_REAL) ((n1.uv : ℝ) / S_REAL) ((n0.ud : ℝ) / S_REAL) ((n1.ud : ℝ) / S_REAL) t := by
  have hpi := Real.pi_pos
  have hlo : (j : ℝ) ≤ t * 12288 / π := by rw [le_div_iff₀ hpi]; linarith
  have hhi : t * 12288 / π < ((j + 1 : Nat) : ℝ) := by rw [div_lt_iff₀ hpi]; push_cast at ht2 ⊢; linarith
  have hfl : Nat.floor (t * 12288 / π) = j :=
    le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt (le_trans (Nat.cast_nonneg j) hlo)).mpr hhi)) (Nat.le_floor hlo)
  have hmin : min 12287 (Nat.floor (t * 12288 / π)) = j := by rw [hfl]; omega
  unfold pwHermiteU; dsimp only; rw [hmin]

theorem integral_cosineDensity_pwHermiteU_panel (isOut : Bool) {j : Nat} (hj : j < 12288) :
    let x0 : ℝ := (j : ℝ) * π / 12288
    let x1 : ℝ := ((j + 1 : Nat) : ℝ) * π / 12288
    let n0 := evalNode isOut j; let n1 := evalNode isOut (j + 1)
    (∫ t in x0..x1, cosineDensity certA 4095 t * pwHermiteU isOut t) =
      ∫ t in x0..x1, cosineDensity certA 4095 t *
        hermiteCubic x0 x1 ((n0.uv : ℝ) / S_REAL) ((n1.uv : ℝ) / S_REAL) ((n0.ud : ℝ) / S_REAL) ((n1.ud : ℝ) / S_REAL) t := by
  intro x0 x1 n0 n1
  refine intervalIntegral.integral_congr_ae ?_
  have h01 : x0 ≤ x1 := by dsimp only [x0, x1]; push_cast; nlinarith [Real.pi_pos]
  have hae : ∀ᵐ t ∂volume, t ≠ x0 ∧ t ≠ x1 :=
    (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
  filter_upwards [hae] with t ⟨_, hne1⟩ ht
  rw [Set.uIoc_of_le h01] at ht
  rw [pwHermiteU_eq_on_Ioo isOut hj ht.1 (lt_of_le_of_ne ht.2 hne1)]

theorem checkRangeSplit_sound (isOut : Bool) :
    ∀ (fuel jStart count : Nat) (res : Int),
      0 < count →
      (if isOut then 4096 ≤ jStart ∧ jStart + count ≤ 12288 else jStart + count ≤ 4096) →
      checkRangeSplit isOut fuel jStart count (evalNode isOut jStart) (evalNode isOut (jStart + count)) = (true, res) →
      let xL : ℝ := (jStart : ℝ) * π / 12288
      let xR : ℝ := ((jStart + count : Nat) : ℝ) * π / 12288
      let nL := evalNode isOut jStart; let nR := evalNode isOut (jStart + count)
      (∀ t ∈ Set.Icc xL xR, circleMap 0 1 t ∉ symZeroSet certPolys →
        (target52 : ℝ) / S_REAL ≤ panelG isOut t -
          (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t)‖)).sum) ∧
      ((res : ℝ) / S_REAL ≤
        (∫ t in xL..xR, cosineDensity certA 4095 t * pwHermiteU isOut t) -
        (f1Osc certA 4095 xR * ((nR.uv : ℝ) / S_REAL) - f1Osc certA 4095 xL * ((nL.uv : ℝ) / S_REAL)) +
        (f2Osc certA 4095 xR * ((nR.ud : ℝ) / S_REAL) - f2Osc certA 4095 xL * ((nL.ud : ℝ) / S_REAL))) ∧
      IntervalIntegrable (fun t => cosineDensity certA 4095 t * pwHermiteU isOut t) volume xL xR
  | 0, _, _, _, _, _, hok => by simp [checkRangeSplit] at hok
  | _ + 1, _, 0, _, hpos, _, _ => by omega
  | _ + 1, jStart, 1, res, _, hdom, hok => by
      simp only [checkRangeSplit] at hok
      have hj : if isOut then 4096 ≤ jStart ∧ jStart < 12288 else jStart < 4096 := by
        cases isOut <;> simp at hdom ⊢ <;> omega
      have h1 := checkOnePanel_sound hj hok
      dsimp only at h1
      have hj12288 : jStart < 12288 := by cases isOut <;> simp at hj <;> omega
      have hint_eq := integral_cosineDensity_pwHermiteU_panel isOut hj12288
      dsimp only at hint_eq
      refine ⟨h1.1, by rw [hint_eq]; exact h1.2, ?_⟩
      set x0 : ℝ := (jStart : ℝ) * π / 12288
      set x1 : ℝ := ((jStart + 1 : Nat) : ℝ) * π / 12288
      have h01 : x0 ≤ x1 := by dsimp only [x0, x1]; push_cast; nlinarith [Real.pi_pos]
      have hcont : IntervalIntegrable (fun t => cosineDensity certA 4095 t *
          hermiteCubic x0 x1 (((evalNode isOut jStart).uv : ℝ) / S_REAL) (((evalNode isOut (jStart + 1)).uv : ℝ) / S_REAL)
            (((evalNode isOut jStart).ud : ℝ) / S_REAL) (((evalNode isOut (jStart + 1)).ud : ℝ) / S_REAL) t) volume x0 x1 := by
        refine Continuous.intervalIntegrable ?_ x0 x1
        exact (continuous_cosineDensity certA 4095).mul (by unfold hermiteCubic; fun_prop)
      refine hcont.congr_ae ?_
      have hae : ∀ᵐ t ∂volume, t ≠ x0 ∧ t ≠ x1 := (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIoc] with t ⟨_, hne1⟩ ht
      rw [Set.uIoc_of_le h01] at ht
      rw [pwHermiteU_eq_on_Ioo isOut hj12288 ht.1 (lt_of_le_of_ne ht.2 hne1)]
  | fuel + 1, jStart, count + 2, res, _, hdom, hok => by
      simp only [checkRangeSplit, evalStrictNodeVals, evalStrictInt_eq] at hok
      set mid := (count + 2) / 2
      have hmid_pos : 0 < mid := by dsimp only [mid]; omega
      have hmid_lt : mid < count + 2 := by dsimp only [mid]; omega
      have hadd : jStart + mid + (count + 2 - mid) = jStart + (count + 2) := by omega
      cases hrL : checkRangeSplit isOut fuel jStart mid (evalNode isOut jStart) (evalNode isOut (jStart + mid)) with
      | mk okL vL =>
        cases okL with
        | false => simp only [hrL] at hok; cases hok
        | true =>
          simp only [hrL] at hok
          cases hrR : checkRangeSplit isOut fuel (jStart + mid) (count + 2 - mid) (evalNode isOut (jStart + mid)) (evalNode isOut (jStart + (count + 2))) with
          | mk okR vR =>
            cases okR with
            | false => simp only [hrR] at hok; cases hok
            | true =>
              simp only [hrR, Prod.mk.injEq, true_and] at hok
              have hres_eq : vL + vR = res := hok
              have hdomL : if isOut then 4096 ≤ jStart ∧ jStart + mid ≤ 12288 else jStart + mid ≤ 4096 := by
                cases isOut <;> simp at hdom ⊢ <;> omega
              have hdomR : if isOut then 4096 ≤ jStart + mid ∧ jStart + mid + (count + 2 - mid) ≤ 12288 else jStart + mid + (count + 2 - mid) ≤ 4096 := by
                cases isOut <;> simp at hdom ⊢ <;> omega
              have ihL := checkRangeSplit_sound isOut fuel jStart mid vL hmid_pos hdomL hrL
              have ihR := checkRangeSplit_sound isOut fuel (jStart + mid) (count + 2 - mid) vR (by omega) hdomR (by rwa [hadd])
              dsimp only at ihL ihR
              rw [hadd] at ihR
              set xM : ℝ := ((jStart + mid : Nat) : ℝ) * π / 12288
              refine ⟨?_, ?_, ihL.2.2.trans ihR.2.2⟩
              · intro t ht hnotz
                rcases le_total t xM with hle | hge
                · exact ihL.1 t ⟨ht.1, hle⟩ hnotz
                · exact ihR.1 t ⟨hge, ht.2⟩ hnotz
              · have hint_add := intervalIntegral.integral_add_adjacent_intervals ihL.2.2 ihR.2.2
                rw [← hres_eq, Int.cast_add, add_div, ← hint_add]
                linarith [ihL.2.1, ihR.2.1]

theorem checkRange_sound {isOut : Bool} {jStart count : Nat} {res : Int}
    (hpos : 0 < count)
    (hdom : if isOut then 4096 ≤ jStart ∧ jStart + count ≤ 12288 else jStart + count ≤ 4096)
    (hok : checkRange isOut jStart count = (true, res)) :
    let xL : ℝ := (jStart : ℝ) * π / 12288
    let xR : ℝ := ((jStart + count : Nat) : ℝ) * π / 12288
    let nL := evalNode isOut jStart; let nR := evalNode isOut (jStart + count)
    (∀ t ∈ Set.Icc xL xR, circleMap 0 1 t ∉ symZeroSet certPolys →
      (target52 : ℝ) / S_REAL ≤ panelG isOut t -
        (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t)‖)).sum) ∧
    ((res : ℝ) / S_REAL ≤
      (∫ t in xL..xR, cosineDensity certA 4095 t * pwHermiteU isOut t) -
      (f1Osc certA 4095 xR * ((nR.uv : ℝ) / S_REAL) - f1Osc certA 4095 xL * ((nL.uv : ℝ) / S_REAL)) +
      (f2Osc certA 4095 xR * ((nR.ud : ℝ) / S_REAL) - f2Osc certA 4095 xL * ((nL.ud : ℝ) / S_REAL))) ∧
    IntervalIntegrable (fun t => cosineDensity certA 4095 t * pwHermiteU isOut t) volume xL xR := by
  unfold checkRange at hok; simp only [evalStrictNodeVals, evalStrictInt_eq] at hok
  exact checkRangeSplit_sound isOut 8 jStart count res hpos hdom hok

def RangeOk (isOut : Bool) (jL jR : Nat) (res : Int) : Prop :=
  let xL : ℝ := (jL : ℝ) * π / 12288
  let xR : ℝ := (jR : ℝ) * π / 12288
  let nL := evalNode isOut jL; let nR := evalNode isOut jR
  (∀ t ∈ Set.Icc xL xR, circleMap 0 1 t ∉ symZeroSet certPolys →
    (target52 : ℝ) / S_REAL ≤ panelG isOut t -
      (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t)‖)).sum) ∧
  ((res : ℝ) / S_REAL ≤
    (∫ t in xL..xR, cosineDensity certA 4095 t * pwHermiteU isOut t) -
    (f1Osc certA 4095 xR * ((nR.uv : ℝ) / S_REAL) - f1Osc certA 4095 xL * ((nL.uv : ℝ) / S_REAL)) +
    (f2Osc certA 4095 xR * ((nR.ud : ℝ) / S_REAL) - f2Osc certA 4095 xL * ((nL.ud : ℝ) / S_REAL))) ∧
  IntervalIntegrable (fun t => cosineDensity certA 4095 t * pwHermiteU isOut t) volume xL xR

theorem RangeOk.of_checkRange {isOut : Bool} {jStart count jEnd : Nat} {res : Int}
    (hpos : 0 < count) (hend : jStart + count = jEnd)
    (hdom : if isOut then 4096 ≤ jStart ∧ jEnd ≤ 12288 else jEnd ≤ 4096)
    (hok : checkRange isOut jStart count = (true, res)) :
    RangeOk isOut jStart jEnd res := by
  subst hend; exact checkRange_sound hpos hdom hok

theorem RangeOk.trans {isOut : Bool} {jL jM jR : Nat} {r1 r2 r12 : Int}
    (h1 : RangeOk isOut jL jM r1) (h2 : RangeOk isOut jM jR r2) (hsum : r1 + r2 = r12) :
    RangeOk isOut jL jR r12 := by
  refine ⟨fun t ht hnotz => ?_, ?_, h1.2.2.trans h2.2.2⟩
  · rcases le_total t ((jM : ℝ) * π / 12288) with hle | hge
    · exact h1.1 t ⟨ht.1, hle⟩ hnotz
    · exact h2.1 t ⟨hge, ht.2⟩ hnotz
  · have hint := intervalIntegral.integral_add_adjacent_intervals h1.2.2 h2.2.2
    rw [← hsum, Int.cast_add, add_div, ← hint]
    linarith [h1.2.1, h2.2.1]

end ZhangZagierC82a
