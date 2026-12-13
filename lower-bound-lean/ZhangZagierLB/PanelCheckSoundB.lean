module

public import ZhangZagierLB.PanelCheckSoundMid

@[expose] public section

namespace ZhangZagierC82a

open Real Complex MeasureTheory


noncomputable def pwHermiteU (isOut : Bool) (t : ℝ) : ℝ :=
  let j := min 6143 (Nat.floor (t * 6144 / π))
  let x0 : ℝ := (j : ℝ) * π / 6144
  let x1 : ℝ := ((j + 1 : Nat) : ℝ) * π / 6144
  let n0 := evalNode isOut j
  let n1 := evalNode isOut (j + 1)
  hermiteCubic x0 x1 ((n0.uv : ℝ) / S_REAL) ((n1.uv : ℝ) / S_REAL) ((n0.ud : ℝ) / S_REAL) ((n1.ud : ℝ) / S_REAL) t

theorem pwHermiteU_eq_on_Ioo (isOut : Bool) {j : Nat} (hj : j < 6144) {t : ℝ}
    (ht1 : (j : ℝ) * π / 6144 < t) (ht2 : t < ((j + 1 : Nat) : ℝ) * π / 6144) :
    let x0 : ℝ := (j : ℝ) * π / 6144
    let x1 : ℝ := ((j + 1 : Nat) : ℝ) * π / 6144
    let n0 := evalNode isOut j; let n1 := evalNode isOut (j + 1)
    pwHermiteU isOut t =
      hermiteCubic x0 x1 ((n0.uv : ℝ) / S_REAL) ((n1.uv : ℝ) / S_REAL) ((n0.ud : ℝ) / S_REAL) ((n1.ud : ℝ) / S_REAL) t := by
  have hpi := Real.pi_pos
  have hlo : (j : ℝ) ≤ t * 6144 / π := by rw [le_div_iff₀ hpi]; linarith
  have hhi : t * 6144 / π < ((j + 1 : Nat) : ℝ) := by rw [div_lt_iff₀ hpi]; push_cast at ht2 ⊢; linarith
  have hfl : Nat.floor (t * 6144 / π) = j :=
    le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt (le_trans (Nat.cast_nonneg j) hlo)).mpr hhi)) (Nat.le_floor hlo)
  have hmin : min 6143 (Nat.floor (t * 6144 / π)) = j := by rw [hfl]; omega
  unfold pwHermiteU; dsimp only; rw [hmin]

theorem integral_cosineDensity_pwHermiteU_panel (isOut : Bool) {j : Nat} (hj : j < 6144) :
    let x0 : ℝ := (j : ℝ) * π / 6144
    let x1 : ℝ := ((j + 1 : Nat) : ℝ) * π / 6144
    let n0 := evalNode isOut j; let n1 := evalNode isOut (j + 1)
    (∫ t in x0..x1, cosineDensity certA 2000 t * pwHermiteU isOut t) =
      ∫ t in x0..x1, cosineDensity certA 2000 t *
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
      (if isOut then 2048 ≤ jStart ∧ jStart + count ≤ 6144 else jStart + count ≤ 2048) →
      checkRangeSplit isOut fuel jStart count (evalNode isOut jStart) (evalNode isOut (jStart + count)) = (true, res) →
      let xL : ℝ := (jStart : ℝ) * π / 6144
      let xR : ℝ := ((jStart + count : Nat) : ℝ) * π / 6144
      let nL := evalNode isOut jStart; let nR := evalNode isOut (jStart + count)
      (∀ t ∈ Set.Icc xL xR, circleMap 0 1 t ∉ symZeroSet certPolys →
        (target52 : ℝ) / S_REAL ≤ panelG isOut t -
          (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t)‖)).sum) ∧
      ((res : ℝ) / S_REAL ≤
        (∫ t in xL..xR, cosineDensity certA 2000 t * pwHermiteU isOut t) -
        (f1Osc certA 2000 xR * ((nR.uv : ℝ) / S_REAL) - f1Osc certA 2000 xL * ((nL.uv : ℝ) / S_REAL)) +
        (f2Osc certA 2000 xR * ((nR.ud : ℝ) / S_REAL) - f2Osc certA 2000 xL * ((nL.ud : ℝ) / S_REAL))) ∧
      IntervalIntegrable (fun t => cosineDensity certA 2000 t * pwHermiteU isOut t) volume xL xR
  | 0, _, _, _, _, _, hok => by simp [checkRangeSplit] at hok
  | _ + 1, _, 0, _, hpos, _, _ => by omega
  | _ + 1, jStart, 1, res, _, hdom, hok => by
      simp only [checkRangeSplit] at hok
      have hj : if isOut then 2048 ≤ jStart ∧ jStart < 6144 else jStart < 2048 := by
        cases isOut <;> simp at hdom ⊢ <;> omega
      have h1 := checkOnePanel_sound hj hok
      dsimp only at h1
      have hj6144 : jStart < 6144 := by cases isOut <;> simp at hj <;> omega
      have hint_eq := integral_cosineDensity_pwHermiteU_panel isOut hj6144
      dsimp only at hint_eq
      refine ⟨h1.1, by rw [hint_eq]; exact h1.2, ?_⟩
      set x0 : ℝ := (jStart : ℝ) * π / 6144
      set x1 : ℝ := ((jStart + 1 : Nat) : ℝ) * π / 6144
      have h01 : x0 ≤ x1 := by dsimp only [x0, x1]; push_cast; nlinarith [Real.pi_pos]
      have hcont : IntervalIntegrable (fun t => cosineDensity certA 2000 t *
          hermiteCubic x0 x1 (((evalNode isOut jStart).uv : ℝ) / S_REAL) (((evalNode isOut (jStart + 1)).uv : ℝ) / S_REAL)
            (((evalNode isOut jStart).ud : ℝ) / S_REAL) (((evalNode isOut (jStart + 1)).ud : ℝ) / S_REAL) t) volume x0 x1 := by
        refine Continuous.intervalIntegrable ?_ x0 x1
        exact (continuous_cosineDensity certA 2000).mul (by unfold hermiteCubic; fun_prop)
      refine hcont.congr_ae ?_
      have hae : ∀ᵐ t ∂volume, t ≠ x0 ∧ t ≠ x1 := (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIoc] with t ⟨_, hne1⟩ ht
      rw [Set.uIoc_of_le h01] at ht
      rw [pwHermiteU_eq_on_Ioo isOut hj6144 ht.1 (lt_of_le_of_ne ht.2 hne1)]
  | fuel + 1, jStart, count + 2, res, _, hdom, hok => by
      simp only [checkRangeSplit, evalStrictNodeVals, evalStrictInt_eq] at hok
      set mid := (count + 2) / 2
      have hmid_pos : 0 < mid := by dsimp only [mid]; omega
      have hmid_lt : mid < count + 2 := by dsimp only [mid]; omega
      set rL := checkRangeSplit isOut fuel jStart mid (evalNode isOut jStart) (evalNode isOut (jStart + mid))
      set rR := checkRangeSplit isOut fuel (jStart + mid) (count + 2 - mid) (evalNode isOut (jStart + mid)) (evalNode isOut (jStart + (count + 2)))
      have hadd : jStart + mid + (count + 2 - mid) = jStart + (count + 2) := by omega
      have hokL : rL.1 = true := by
        by_contra h; simp only [Bool.not_eq_true] at h; rw [h] at hok; simp at hok
      have hokR : rR.1 = true := by
        by_contra h; simp only [Bool.not_eq_true] at h
        have hL' : (!rL.1) = false := by simp [hokL]
        simp only [hL', Bool.false_eq_true, ↓reduceIte] at hok
        rw [h] at hok; simp at hok
      have hres_eq : rL.2 + rR.2 = res := by
        have hL' : (!rL.1) = false := by simp [hokL]
        have hR' : (!rR.1) = false := by simp [hokR]
        simp only [hL', Bool.false_eq_true, ↓reduceIte] at hok
        simp only [hR', Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at hok
        exact hok
      have hrL_eq : checkRangeSplit isOut fuel jStart mid (evalNode isOut jStart) (evalNode isOut (jStart + mid)) = (true, rL.2) :=
        Prod.ext hokL rfl
      have hrR_eq : checkRangeSplit isOut fuel (jStart + mid) (count + 2 - mid) (evalNode isOut (jStart + mid)) (evalNode isOut (jStart + mid + (count + 2 - mid))) = (true, rR.2) := by
        rw [hadd]; exact Prod.ext hokR rfl
      have hdomL : if isOut then 2048 ≤ jStart ∧ jStart + mid ≤ 6144 else jStart + mid ≤ 2048 := by
        cases isOut <;> simp at hdom ⊢ <;> omega
      have hdomR : if isOut then 2048 ≤ jStart + mid ∧ jStart + mid + (count + 2 - mid) ≤ 6144 else jStart + mid + (count + 2 - mid) ≤ 2048 := by
        cases isOut <;> simp at hdom ⊢ <;> omega
      have ihL := checkRangeSplit_sound isOut fuel jStart mid rL.2 hmid_pos hdomL hrL_eq
      have ihR := checkRangeSplit_sound isOut fuel (jStart + mid) (count + 2 - mid) rR.2 (by omega) hdomR hrR_eq
      dsimp only at ihL ihR
      rw [hadd] at ihR
      set xM : ℝ := ((jStart + mid : Nat) : ℝ) * π / 6144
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
    (hdom : if isOut then 2048 ≤ jStart ∧ jStart + count ≤ 6144 else jStart + count ≤ 2048)
    (hok : checkRange isOut jStart count = (true, res)) :
    let xL : ℝ := (jStart : ℝ) * π / 6144
    let xR : ℝ := ((jStart + count : Nat) : ℝ) * π / 6144
    let nL := evalNode isOut jStart; let nR := evalNode isOut (jStart + count)
    (∀ t ∈ Set.Icc xL xR, circleMap 0 1 t ∉ symZeroSet certPolys →
      (target52 : ℝ) / S_REAL ≤ panelG isOut t -
        (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t)‖)).sum) ∧
    ((res : ℝ) / S_REAL ≤
      (∫ t in xL..xR, cosineDensity certA 2000 t * pwHermiteU isOut t) -
      (f1Osc certA 2000 xR * ((nR.uv : ℝ) / S_REAL) - f1Osc certA 2000 xL * ((nL.uv : ℝ) / S_REAL)) +
      (f2Osc certA 2000 xR * ((nR.ud : ℝ) / S_REAL) - f2Osc certA 2000 xL * ((nL.ud : ℝ) / S_REAL))) ∧
    IntervalIntegrable (fun t => cosineDensity certA 2000 t * pwHermiteU isOut t) volume xL xR := by
  unfold checkRange at hok; simp only [evalStrictNodeVals, evalStrictInt_eq] at hok
  exact checkRangeSplit_sound isOut 6 jStart count res hpos hdom hok

def RangeOk (isOut : Bool) (jL jR : Nat) (res : Int) : Prop :=
  let xL : ℝ := (jL : ℝ) * π / 6144
  let xR : ℝ := (jR : ℝ) * π / 6144
  let nL := evalNode isOut jL; let nR := evalNode isOut jR
  (∀ t ∈ Set.Icc xL xR, circleMap 0 1 t ∉ symZeroSet certPolys →
    (target52 : ℝ) / S_REAL ≤ panelG isOut t -
      (certPolys.map (fun p => p.1 * Real.log ‖((symPoly p.2).map (Int.castRingHom ℂ)).eval (circleMap 0 1 t)‖)).sum) ∧
  ((res : ℝ) / S_REAL ≤
    (∫ t in xL..xR, cosineDensity certA 2000 t * pwHermiteU isOut t) -
    (f1Osc certA 2000 xR * ((nR.uv : ℝ) / S_REAL) - f1Osc certA 2000 xL * ((nL.uv : ℝ) / S_REAL)) +
    (f2Osc certA 2000 xR * ((nR.ud : ℝ) / S_REAL) - f2Osc certA 2000 xL * ((nL.ud : ℝ) / S_REAL))) ∧
  IntervalIntegrable (fun t => cosineDensity certA 2000 t * pwHermiteU isOut t) volume xL xR

theorem RangeOk.of_checkRange {isOut : Bool} {jStart count jEnd : Nat} {res : Int}
    (hpos : 0 < count) (hend : jStart + count = jEnd)
    (hdom : if isOut then 2048 ≤ jStart ∧ jEnd ≤ 6144 else jEnd ≤ 2048)
    (hok : checkRange isOut jStart count = (true, res)) :
    RangeOk isOut jStart jEnd res := by
  subst hend; exact checkRange_sound hpos hdom hok

theorem RangeOk.trans {isOut : Bool} {jL jM jR : Nat} {r1 r2 r12 : Int}
    (h1 : RangeOk isOut jL jM r1) (h2 : RangeOk isOut jM jR r2) (hsum : r1 + r2 = r12) :
    RangeOk isOut jL jR r12 := by
  refine ⟨fun t ht hnotz => ?_, ?_, h1.2.2.trans h2.2.2⟩
  · rcases le_total t ((jM : ℝ) * π / 6144) with hle | hge
    · exact h1.1 t ⟨ht.1, hle⟩ hnotz
    · exact h2.1 t ⟨hge, ht.2⟩ hnotz
  · have hint := intervalIntegral.integral_add_adjacent_intervals h1.2.2 h2.2.2
    rw [← hsum, Int.cast_add, add_div, ← hint]
    linarith [h1.2.1, h2.2.1]

end ZhangZagierC82a
