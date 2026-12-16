module

public import C82aUB.Ord2SoundC3
public import Mathlib.Tactic.NormNum.Prime
public import C82aUB.BezoutCert
public import C82aUB.NatData
public import C82aUB.Shard00
public import C82aUB.Shard01
public import C82aUB.Shard02
public import C82aUB.Shard03
public import C82aUB.Shard04
public import C82aUB.Shard05
public import C82aUB.Shard06
public import C82aUB.Shard07
public import C82aUB.Shard08
public import C82aUB.Shard09
public import C82aUB.Shard10
public import C82aUB.Shard11
public import C82aUB.Shard12
public import C82aUB.Shard13
public import C82aUB.Shard14
public import C82aUB.Shard15

@[expose] public section
namespace ZhangZagierC82aUB

open Real Complex MeasureTheory Polynomial

private def denSpecs_list : List (ℕ × List Int × List (Int × Int)) := [
  (denMult_0, denCoeffs_0, denAlphas320_0),
  (denMult_1, denCoeffs_1, denAlphas320_1),
  (denMult_2, denCoeffs_2, denAlphas320_2)
]

private def numSpecs_list : List (ℕ × List Int) := [
  (numQ_0, numCoeffs_0),
  (numQ_1, numCoeffs_1),
  (numQ_2, numCoeffs_2),
  (numQ_3, numCoeffs_3),
  (numQ_4, numCoeffs_4),
  (numQ_5, numCoeffs_5),
  (numQ_6, numCoeffs_6),
  (numQ_7, numCoeffs_7),
  (numQ_8, numCoeffs_8),
  (numQ_9, numCoeffs_9),
  (numQ_10, numCoeffs_10),
  (numQ_11, numCoeffs_11),
  (numQ_12, numCoeffs_12),
  (numQ_13, numCoeffs_13),
  (numQ_14, numCoeffs_14),
  (numQ_15, numCoeffs_15),
  (numQ_16, numCoeffs_16),
  (numQ_17, numCoeffs_17),
  (numQ_18, numCoeffs_18),
  (numQ_19, numCoeffs_19),
  (numQ_20, numCoeffs_20),
  (numQ_21, numCoeffs_21),
  (numQ_22, numCoeffs_22),
  (numQ_23, numCoeffs_23)
]

private theorem hDensMatch : DensMatch dens52_cert denSpecs_list := by
  have hd0 : DenPolyMatch denPoly52_0 (denMult_0, denCoeffs_0, denAlphas320_0) :=
    ⟨rfl, rfl, den52_align_0,
      fun _ hw => checkDenFactorQuarters320_sound denQ0_ok_0 denQ1_ok_0 denQ2_ok_0 denQ3_ok_0 denH0_ok_0 denH1_ok_0 denFactor320_ok_0 hw⟩
  have hd1 : DenPolyMatch denPoly52_1 (denMult_1, denCoeffs_1, denAlphas320_1) :=
    ⟨rfl, rfl, den52_align_1,
      fun _ hw => checkDenFactorQuarters320_sound denQ0_ok_1 denQ1_ok_1 denQ2_ok_1 denQ3_ok_1 denH0_ok_1 denH1_ok_1 denFactor320_ok_1 hw⟩
  have hd2 : DenPolyMatch denPoly52_2 (denMult_2, denCoeffs_2, denAlphas320_2) :=
    ⟨rfl, rfl, den52_align_2,
      fun _ hw => checkDenFactorQuarters320_sound denQ0_ok_2 denQ1_ok_2 denQ2_ok_2 denQ3_ok_2 denH0_ok_2 denH1_ok_2 denFactor320_ok_2 hw⟩
  exact List.Forall₂.cons hd0 (List.Forall₂.cons hd1 (List.Forall₂.cons hd2 (List.Forall₂.nil)))

private theorem hNumsMatch : NumsMatch nums52_cert numSpecs_list := by
  have hnf0 := fun w hw => checkNumFactor320_sound numFactor320_ok_0 (w := w) hw
  have hlog0 : Real.log (numLc_0 : ℝ) ≤ (numPoly52_0.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_0, numPoly52_0]
  have hn0 : NumPolyMatch numPoly52_0 (numQ_0, numCoeffs_0) :=
    ⟨rfl, numLc_0, numQuads320_0, numLins320_0,
      (hnf0 0 (by norm_num)).1, hlog0, num52_qalign_0, num52_lalign_0, fun w hw => (hnf0 w hw).2⟩
  have hnf1 := fun w hw => checkNumFactor320_sound numFactor320_ok_1 (w := w) hw
  have hlog1 : Real.log (numLc_1 : ℝ) ≤ (numPoly52_1.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_1, numPoly52_1]
  have hn1 : NumPolyMatch numPoly52_1 (numQ_1, numCoeffs_1) :=
    ⟨rfl, numLc_1, numQuads320_1, numLins320_1,
      (hnf1 0 (by norm_num)).1, hlog1, num52_qalign_1, num52_lalign_1, fun w hw => (hnf1 w hw).2⟩
  have hnf2 := fun w hw => checkNumFactor320_sound numFactor320_ok_2 (w := w) hw
  have hlog2 : Real.log (numLc_2 : ℝ) ≤ (numPoly52_2.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_2, numPoly52_2]
  have hn2 : NumPolyMatch numPoly52_2 (numQ_2, numCoeffs_2) :=
    ⟨rfl, numLc_2, numQuads320_2, numLins320_2,
      (hnf2 0 (by norm_num)).1, hlog2, num52_qalign_2, num52_lalign_2, fun w hw => (hnf2 w hw).2⟩
  have hnf3 := fun w hw => checkNumFactor320_sound numFactor320_ok_3 (w := w) hw
  have hlog3 : Real.log (numLc_3 : ℝ) ≤ (numPoly52_3.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_3, numPoly52_3]
  have hn3 : NumPolyMatch numPoly52_3 (numQ_3, numCoeffs_3) :=
    ⟨rfl, numLc_3, numQuads320_3, numLins320_3,
      (hnf3 0 (by norm_num)).1, hlog3, num52_qalign_3, num52_lalign_3, fun w hw => (hnf3 w hw).2⟩
  have hnf4 := fun w hw => checkNumFactor320_sound numFactor320_ok_4 (w := w) hw
  have hlog4 : Real.log (numLc_4 : ℝ) ≤ (numPoly52_4.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_4, numPoly52_4]
  have hn4 : NumPolyMatch numPoly52_4 (numQ_4, numCoeffs_4) :=
    ⟨rfl, numLc_4, numQuads320_4, numLins320_4,
      (hnf4 0 (by norm_num)).1, hlog4, num52_qalign_4, num52_lalign_4, fun w hw => (hnf4 w hw).2⟩
  have hnf5 := fun w hw => checkNumFactor320_sound numFactor320_ok_5 (w := w) hw
  have hlog5 : Real.log (numLc_5 : ℝ) ≤ (numPoly52_5.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_5, numPoly52_5]
  have hn5 : NumPolyMatch numPoly52_5 (numQ_5, numCoeffs_5) :=
    ⟨rfl, numLc_5, numQuads320_5, numLins320_5,
      (hnf5 0 (by norm_num)).1, hlog5, num52_qalign_5, num52_lalign_5, fun w hw => (hnf5 w hw).2⟩
  have hnf6 := fun w hw => checkNumFactor320_sound numFactor320_ok_6 (w := w) hw
  have hlog6 : Real.log (numLc_6 : ℝ) ≤ (numPoly52_6.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_6, numPoly52_6]
  have hn6 : NumPolyMatch numPoly52_6 (numQ_6, numCoeffs_6) :=
    ⟨rfl, numLc_6, numQuads320_6, numLins320_6,
      (hnf6 0 (by norm_num)).1, hlog6, num52_qalign_6, num52_lalign_6, fun w hw => (hnf6 w hw).2⟩
  have hnf7 := fun w hw => checkNumFactor320_sound numFactor320_ok_7 (w := w) hw
  have hlog7 : Real.log (numLc_7 : ℝ) ≤ (numPoly52_7.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_7, numPoly52_7]
  have hn7 : NumPolyMatch numPoly52_7 (numQ_7, numCoeffs_7) :=
    ⟨rfl, numLc_7, numQuads320_7, numLins320_7,
      (hnf7 0 (by norm_num)).1, hlog7, num52_qalign_7, num52_lalign_7, fun w hw => (hnf7 w hw).2⟩
  have hnf8 := fun w hw => checkNumFactor320_sound numFactor320_ok_8 (w := w) hw
  have hlog8 : Real.log (numLc_8 : ℝ) ≤ (numPoly52_8.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_8, numPoly52_8]
  have hn8 : NumPolyMatch numPoly52_8 (numQ_8, numCoeffs_8) :=
    ⟨rfl, numLc_8, numQuads320_8, numLins320_8,
      (hnf8 0 (by norm_num)).1, hlog8, num52_qalign_8, num52_lalign_8, fun w hw => (hnf8 w hw).2⟩
  have hnf9 := fun w hw => checkNumFactor320_sound numFactor320_ok_9 (w := w) hw
  have hlog9 : Real.log (numLc_9 : ℝ) ≤ (numPoly52_9.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_9, numPoly52_9]
  have hn9 : NumPolyMatch numPoly52_9 (numQ_9, numCoeffs_9) :=
    ⟨rfl, numLc_9, numQuads320_9, numLins320_9,
      (hnf9 0 (by norm_num)).1, hlog9, num52_qalign_9, num52_lalign_9, fun w hw => (hnf9 w hw).2⟩
  have hnf10 := fun w hw => checkNumFactor320_sound numFactor320_ok_10 (w := w) hw
  have hlog10 : Real.log (numLc_10 : ℝ) ≤ (numPoly52_10.logLcIvl.hi : ℝ) / S_REAL := by
    have h1 := (logNatFast52_sound numLogLc_ok_10).2.2
    have h2 : (((3 * S_NAT : Nat) : ℝ) / S_REAL) = (numLc_10 : ℝ) := by
      have hS : (S_NAT : ℝ) = S_REAL := rfl; rw [Nat.cast_mul, Nat.cast_ofNat, hS, mul_div_cancel_right₀ _ S_REAL_pos.ne']; unfold numLc_10; norm_num
    rwa [h2] at h1
  have hn10 : NumPolyMatch numPoly52_10 (numQ_10, numCoeffs_10) :=
    ⟨rfl, numLc_10, numQuads320_10, numLins320_10,
      (hnf10 0 (by norm_num)).1, hlog10, num52_qalign_10, num52_lalign_10, fun w hw => (hnf10 w hw).2⟩
  have hnf11 := fun w hw => checkNumFactor320_sound numFactor320_ok_11 (w := w) hw
  have hlog11 : Real.log (numLc_11 : ℝ) ≤ (numPoly52_11.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_11, numPoly52_11]
  have hn11 : NumPolyMatch numPoly52_11 (numQ_11, numCoeffs_11) :=
    ⟨rfl, numLc_11, numQuads320_11, numLins320_11,
      (hnf11 0 (by norm_num)).1, hlog11, num52_qalign_11, num52_lalign_11, fun w hw => (hnf11 w hw).2⟩
  have hnf12 := fun w hw => checkNumFactor320_sound numFactor320_ok_12 (w := w) hw
  have hlog12 : Real.log (numLc_12 : ℝ) ≤ (numPoly52_12.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_12, numPoly52_12]
  have hn12 : NumPolyMatch numPoly52_12 (numQ_12, numCoeffs_12) :=
    ⟨rfl, numLc_12, numQuads320_12, numLins320_12,
      (hnf12 0 (by norm_num)).1, hlog12, num52_qalign_12, num52_lalign_12, fun w hw => (hnf12 w hw).2⟩
  have hnf13 := fun w hw => checkNumFactor320_sound numFactor320_ok_13 (w := w) hw
  have hlog13 : Real.log (numLc_13 : ℝ) ≤ (numPoly52_13.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_13, numPoly52_13]
  have hn13 : NumPolyMatch numPoly52_13 (numQ_13, numCoeffs_13) :=
    ⟨rfl, numLc_13, numQuads320_13, numLins320_13,
      (hnf13 0 (by norm_num)).1, hlog13, num52_qalign_13, num52_lalign_13, fun w hw => (hnf13 w hw).2⟩
  have hnf14 := fun w hw => checkNumFactor320_sound numFactor320_ok_14 (w := w) hw
  have hlog14 : Real.log (numLc_14 : ℝ) ≤ (numPoly52_14.logLcIvl.hi : ℝ) / S_REAL := by
    have h1 := (logNatFast52_sound numLogLc_ok_14).2.2
    have h2 : (((2 * S_NAT : Nat) : ℝ) / S_REAL) = (numLc_14 : ℝ) := by
      have hS : (S_NAT : ℝ) = S_REAL := rfl; rw [Nat.cast_mul, Nat.cast_ofNat, hS, mul_div_cancel_right₀ _ S_REAL_pos.ne']; unfold numLc_14; norm_num
    rwa [h2] at h1
  have hn14 : NumPolyMatch numPoly52_14 (numQ_14, numCoeffs_14) :=
    ⟨rfl, numLc_14, numQuads320_14, numLins320_14,
      (hnf14 0 (by norm_num)).1, hlog14, num52_qalign_14, num52_lalign_14, fun w hw => (hnf14 w hw).2⟩
  have hnf15 := fun w hw => checkNumFactor320_sound numFactor320_ok_15 (w := w) hw
  have hlog15 : Real.log (numLc_15 : ℝ) ≤ (numPoly52_15.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_15, numPoly52_15]
  have hn15 : NumPolyMatch numPoly52_15 (numQ_15, numCoeffs_15) :=
    ⟨rfl, numLc_15, numQuads320_15, numLins320_15,
      (hnf15 0 (by norm_num)).1, hlog15, num52_qalign_15, num52_lalign_15, fun w hw => (hnf15 w hw).2⟩
  have hnf16 := fun w hw => checkNumFactor320_sound numFactor320_ok_16 (w := w) hw
  have hlog16 : Real.log (numLc_16 : ℝ) ≤ (numPoly52_16.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_16, numPoly52_16]
  have hn16 : NumPolyMatch numPoly52_16 (numQ_16, numCoeffs_16) :=
    ⟨rfl, numLc_16, numQuads320_16, numLins320_16,
      (hnf16 0 (by norm_num)).1, hlog16, num52_qalign_16, num52_lalign_16, fun w hw => (hnf16 w hw).2⟩
  have hnf17 := fun w hw => checkNumFactor320_sound numFactor320_ok_17 (w := w) hw
  have hlog17 : Real.log (numLc_17 : ℝ) ≤ (numPoly52_17.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_17, numPoly52_17]
  have hn17 : NumPolyMatch numPoly52_17 (numQ_17, numCoeffs_17) :=
    ⟨rfl, numLc_17, numQuads320_17, numLins320_17,
      (hnf17 0 (by norm_num)).1, hlog17, num52_qalign_17, num52_lalign_17, fun w hw => (hnf17 w hw).2⟩
  have hnf18 := fun w hw => checkNumFactor320_sound numFactor320_ok_18 (w := w) hw
  have hlog18 : Real.log (numLc_18 : ℝ) ≤ (numPoly52_18.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_18, numPoly52_18]
  have hn18 : NumPolyMatch numPoly52_18 (numQ_18, numCoeffs_18) :=
    ⟨rfl, numLc_18, numQuads320_18, numLins320_18,
      (hnf18 0 (by norm_num)).1, hlog18, num52_qalign_18, num52_lalign_18, fun w hw => (hnf18 w hw).2⟩
  have hnf19 := fun w hw => checkNumFactor320_sound numFactor320_ok_19 (w := w) hw
  have hlog19 : Real.log (numLc_19 : ℝ) ≤ (numPoly52_19.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_19, numPoly52_19]
  have hn19 : NumPolyMatch numPoly52_19 (numQ_19, numCoeffs_19) :=
    ⟨rfl, numLc_19, numQuads320_19, numLins320_19,
      (hnf19 0 (by norm_num)).1, hlog19, num52_qalign_19, num52_lalign_19, fun w hw => (hnf19 w hw).2⟩
  have hnf20 := fun w hw => checkNumFactor320_sound numFactor320_ok_20 (w := w) hw
  have hlog20 : Real.log (numLc_20 : ℝ) ≤ (numPoly52_20.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_20, numPoly52_20]
  have hn20 : NumPolyMatch numPoly52_20 (numQ_20, numCoeffs_20) :=
    ⟨rfl, numLc_20, numQuads320_20, numLins320_20,
      (hnf20 0 (by norm_num)).1, hlog20, num52_qalign_20, num52_lalign_20, fun w hw => (hnf20 w hw).2⟩
  have hnf21 := fun w hw => checkNumFactor320_sound numFactor320_ok_21 (w := w) hw
  have hlog21 : Real.log (numLc_21 : ℝ) ≤ (numPoly52_21.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_21, numPoly52_21]
  have hn21 : NumPolyMatch numPoly52_21 (numQ_21, numCoeffs_21) :=
    ⟨rfl, numLc_21, numQuads320_21, numLins320_21,
      (hnf21 0 (by norm_num)).1, hlog21, num52_qalign_21, num52_lalign_21, fun w hw => (hnf21 w hw).2⟩
  have hnf22 := fun w hw => checkNumFactor320_sound numFactor320_ok_22 (w := w) hw
  have hlog22 : Real.log (numLc_22 : ℝ) ≤ (numPoly52_22.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_22, numPoly52_22]
  have hn22 : NumPolyMatch numPoly52_22 (numQ_22, numCoeffs_22) :=
    ⟨rfl, numLc_22, numQuads320_22, numLins320_22,
      (hnf22 0 (by norm_num)).1, hlog22, num52_qalign_22, num52_lalign_22, fun w hw => (hnf22 w hw).2⟩
  have hnf23 := fun w hw => checkNumFactor320_sound numFactor320_ok_23 (w := w) hw
  have hlog23 : Real.log (numLc_23 : ℝ) ≤ (numPoly52_23.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_23, numPoly52_23]
  have hn23 : NumPolyMatch numPoly52_23 (numQ_23, numCoeffs_23) :=
    ⟨rfl, numLc_23, numQuads320_23, numLins320_23,
      (hnf23 0 (by norm_num)).1, hlog23, num52_qalign_23, num52_lalign_23, fun w hw => (hnf23 w hw).2⟩
  exact List.Forall₂.cons hn0 (List.Forall₂.cons hn1 (List.Forall₂.cons hn2 (List.Forall₂.cons hn3 (List.Forall₂.cons hn4 (List.Forall₂.cons hn5 (List.Forall₂.cons hn6 (List.Forall₂.cons hn7 (List.Forall₂.cons hn8 (List.Forall₂.cons hn9 (List.Forall₂.cons hn10 (List.Forall₂.cons hn11 (List.Forall₂.cons hn12 (List.Forall₂.cons hn13 (List.Forall₂.cons hn14 (List.Forall₂.cons hn15 (List.Forall₂.cons hn16 (List.Forall₂.cons hn17 (List.Forall₂.cons hn18 (List.Forall₂.cons hn19 (List.Forall₂.cons hn20 (List.Forall₂.cons hn21 (List.Forall₂.cons hn22 (List.Forall₂.cons hn23 (List.Forall₂.nil))))))))))))))))))))))))

private def posIntUb52_v2_cert : Int := 12617018571

private theorem subPanel_ok_0
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 9 6 12175375153 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_2_ok) (lift panel_3_ok) rfl) (lift panel_4_ok) rfl) (mrg (mrg (mrg (mrg (lift panel_5_ok) (mrg (mrg (mrg (lift panel_6_ok) (lift panel_7_ok) rfl) (lift panel_8_ok) rfl) (lift panel_9_ok) rfl) rfl) (lift panel_10_ok) rfl) (lift panel_11_ok) rfl) (mrg (mrg (mrg (lift panel_12_ok) (mrg (lift panel_13_ok) (mrg (lift panel_14_ok) (mrg (mrg (lift panel_15_ok) (lift panel_16_ok) rfl) (lift panel_17_ok) rfl) rfl) rfl) rfl) (lift panel_18_ok) rfl) (lift panel_19_ok) rfl) rfl) rfl)

private theorem subPanel_ok_1
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 4 5 6087687577 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_1_ok) (subPanel_ok_0 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_2
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 20 7 94109340171 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_20_ok) (mrg (mrg (lift panel_21_ok) (mrg (lift panel_22_ok) (mrg (lift panel_23_ok) (mrg (mrg (lift panel_24_ok) (mrg (lift panel_25_ok) (lift panel_26_ok) rfl) rfl) (lift panel_27_ok) rfl) rfl) rfl) rfl) (lift panel_28_ok) rfl) rfl) (mrg (lift panel_29_ok) (mrg (mrg (lift panel_30_ok) (mrg (mrg (mrg (lift panel_31_ok) (lift panel_32_ok) rfl) (mrg (mrg (lift panel_33_ok) (mrg (mrg (lift panel_34_ok) (lift panel_35_ok) rfl) (mrg (lift panel_36_ok) (lift panel_37_ok) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_38_ok) (lift panel_39_ok) rfl) (lift panel_40_ok) rfl) (lift panel_41_ok) rfl) rfl) rfl) (lift panel_42_ok) rfl) rfl) (lift panel_43_ok) rfl) rfl) rfl)

private theorem subPanel_ok_3
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 10 6 47054670086 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_2 hD_eq hden_ne hnum_ne) (mrg (lift panel_44_ok) (mrg (mrg (lift panel_45_ok) (lift panel_46_ok) rfl) (lift panel_47_ok) rfl) rfl) rfl)

private theorem subPanel_ok_4
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 22 7 19359537956 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_48_ok) (mrg (mrg (mrg (lift panel_49_ok) (mrg (lift panel_50_ok) (lift panel_51_ok) rfl) rfl) (mrg (mrg (mrg (lift panel_52_ok) (mrg (lift panel_53_ok) (lift panel_54_ok) rfl) rfl) (lift panel_55_ok) rfl) (mrg (mrg (mrg (lift panel_56_ok) (lift panel_57_ok) rfl) (lift panel_58_ok) rfl) (lift panel_59_ok) rfl) rfl) rfl) (lift panel_60_ok) rfl) rfl) (mrg (mrg (lift panel_61_ok) (mrg (lift panel_62_ok) (mrg (lift panel_63_ok) (lift panel_64_ok) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (mrg (lift panel_65_ok) (lift panel_66_ok) rfl) (lift panel_67_ok) rfl) (lift panel_68_ok) rfl) (lift panel_69_ok) rfl) (lift panel_70_ok) rfl) rfl) rfl)

private theorem subPanel_ok_5
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 11 6 9679768978 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_4 hD_eq hden_ne hnum_ne) (mrg (lift panel_71_ok) (lift panel_72_ok) rfl) rfl)

private theorem subPanel_ok_6
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 5 5 28367219532 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_3 hD_eq hden_ne hnum_ne) (subPanel_ok_5 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_7
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 2 4 17227453555 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_1 hD_eq hden_ne hnum_ne) (subPanel_ok_6 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_8
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 193 10 2837821090895 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_74_ok) (mrg (lift panel_75_ok) (mrg (mrg (mrg (mrg (lift panel_76_ok) (lift panel_77_ok) rfl) (mrg (lift panel_78_ok) (lift panel_79_ok) rfl) rfl) (mrg (mrg (lift panel_80_ok) (lift panel_81_ok) rfl) (mrg (lift panel_82_ok) (lift panel_83_ok) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_84_ok) (lift panel_85_ok) rfl) (lift panel_86_ok) rfl) (lift panel_87_ok) rfl) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (lift panel_88_ok) (mrg (mrg (mrg (lift panel_89_ok) (mrg (mrg (lift panel_90_ok) (lift panel_91_ok) rfl) (lift panel_92_ok) rfl) rfl) (lift panel_93_ok) rfl) (lift panel_94_ok) rfl) rfl) (mrg (lift panel_95_ok) (mrg (lift panel_96_ok) (mrg (lift panel_97_ok) (lift panel_98_ok) rfl) rfl) rfl) rfl) (lift panel_99_ok) rfl) (lift panel_100_ok) rfl) rfl)

private theorem subPanel_ok_9
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 96 9 1418910545448 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_73_ok) (subPanel_ok_8 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_10
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 48 8 709455272724 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_9 hD_eq hden_ne hnum_ne) (lift panel_101_ok) rfl)

private theorem subPanel_ok_11
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 24 7 421023145629 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_10 hD_eq hden_ne hnum_ne) (mrg (mrg (mrg (lift panel_102_ok) (mrg (lift panel_103_ok) (mrg (mrg (mrg (lift panel_104_ok) (lift panel_105_ok) rfl) (lift panel_106_ok) rfl) (lift panel_107_ok) rfl) rfl) rfl) (lift panel_108_ok) rfl) (lift panel_109_ok) rfl) rfl)

private theorem subPanel_ok_12
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 12 6 210511572815 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_11 hD_eq hden_ne hnum_ne) (lift panel_110_ok) rfl)

private theorem subPanel_ok_13
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 27 7 56001829011 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (mrg (mrg (lift panel_118_ok) (mrg (mrg (lift panel_119_ok) (mrg (lift panel_120_ok) (lift panel_121_ok) rfl) rfl) (mrg (lift panel_122_ok) (mrg (mrg (lift panel_123_ok) (mrg (lift panel_124_ok) (lift panel_125_ok) rfl) rfl) (lift panel_126_ok) rfl) rfl) rfl) rfl) (lift panel_127_ok) rfl) (lift panel_128_ok) rfl) (lift panel_129_ok) rfl) (mrg (lift panel_130_ok) (mrg (lift panel_131_ok) (mrg (mrg (lift panel_132_ok) (mrg (mrg (lift panel_133_ok) (lift panel_134_ok) rfl) (lift panel_135_ok) rfl) rfl) (lift panel_136_ok) rfl) rfl) rfl) rfl)

private theorem subPanel_ok_14
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 13 6 29308900606 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_111_ok) (lift panel_112_ok) rfl) (mrg (lift panel_113_ok) (mrg (mrg (mrg (lift panel_114_ok) (lift panel_115_ok) rfl) (lift panel_116_ok) rfl) (lift panel_117_ok) rfl) rfl) rfl) (subPanel_ok_13 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_15
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 6 5 119910236711 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_12 hD_eq hden_ne hnum_ne) (subPanel_ok_14 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_16
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 14 6 67216814853 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (mrg (mrg (lift panel_137_ok) (mrg (lift panel_138_ok) (mrg (mrg (lift panel_139_ok) (mrg (mrg (lift panel_140_ok) (lift panel_141_ok) rfl) (lift panel_142_ok) rfl) rfl) (mrg (lift panel_143_ok) (mrg (lift panel_144_ok) (lift panel_145_ok) rfl) rfl) rfl) rfl) rfl) (lift panel_146_ok) rfl) (lift panel_147_ok) rfl) (mrg (lift panel_148_ok) (mrg (lift panel_149_ok) (mrg (lift panel_150_ok) (mrg (lift panel_151_ok) (mrg (lift panel_152_ok) (lift panel_153_ok) rfl) rfl) rfl) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (mrg (mrg (mrg (mrg (lift panel_154_ok) (mrg (lift panel_155_ok) (mrg (lift panel_156_ok) (lift panel_157_ok) rfl) rfl) rfl) (lift panel_158_ok) rfl) (lift panel_159_ok) rfl) (lift panel_160_ok) rfl) (lift panel_161_ok) rfl) (lift panel_162_ok) rfl) (lift panel_163_ok) rfl) (mrg (mrg (mrg (lift panel_164_ok) (mrg (lift panel_165_ok) (mrg (lift panel_166_ok) (lift panel_167_ok) rfl) rfl) rfl) (lift panel_168_ok) rfl) (lift panel_169_ok) rfl) rfl) rfl)

private theorem subPanel_ok_17
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 15 6 47143318519 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_170_ok) (mrg (lift panel_171_ok) (lift panel_172_ok) rfl) rfl) (mrg (mrg (mrg (lift panel_173_ok) (mrg (mrg (mrg (mrg (lift panel_174_ok) (lift panel_175_ok) rfl) (lift panel_176_ok) rfl) (lift panel_177_ok) rfl) (lift panel_178_ok) rfl) rfl) (lift panel_179_ok) rfl) (mrg (mrg (mrg (lift panel_180_ok) (mrg (mrg (mrg (lift panel_181_ok) (lift panel_182_ok) rfl) (lift panel_183_ok) rfl) (lift panel_184_ok) rfl) rfl) (lift panel_185_ok) rfl) (lift panel_186_ok) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_187_ok) (mrg (lift panel_188_ok) (mrg (lift panel_189_ok) (mrg (lift panel_190_ok) (mrg (lift panel_191_ok) (mrg (lift panel_192_ok) (lift panel_193_ok) rfl) rfl) rfl) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (lift panel_194_ok) (lift panel_195_ok) rfl) (lift panel_196_ok) rfl) (lift panel_197_ok) rfl) (lift panel_198_ok) rfl) rfl) (lift panel_199_ok) rfl) rfl)

private theorem subPanel_ok_18
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 7 5 57180066686 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_16 hD_eq hden_ne hnum_ne) (subPanel_ok_17 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_19
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 3 4 88545151699 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_15 hD_eq hden_ne hnum_ne) (subPanel_ok_18 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_20
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 1 3 52886302627 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_7 hD_eq hden_ne hnum_ne) (subPanel_ok_19 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_21
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 0 2 26443151314 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_0_ok) (subPanel_ok_20 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_22
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 61 7 111416821748 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_210_ok) (mrg (mrg (mrg (mrg (mrg (mrg (lift panel_211_ok) (mrg (lift panel_212_ok) (mrg (mrg (lift panel_213_ok) (lift panel_214_ok) rfl) (lift panel_215_ok) rfl) rfl) rfl) (mrg (lift panel_216_ok) (lift panel_217_ok) rfl) rfl) (mrg (mrg (mrg (mrg (lift panel_218_ok) (lift panel_219_ok) rfl) (mrg (lift panel_220_ok) (lift panel_221_ok) rfl) rfl) (lift panel_222_ok) rfl) (lift panel_223_ok) rfl) rfl) (lift panel_224_ok) rfl) (lift panel_225_ok) rfl) (lift panel_226_ok) rfl) rfl) (lift panel_227_ok) rfl)

private theorem subPanel_ok_23
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 30 6 55708410874 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_209_ok) (subPanel_ok_22 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_24
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 15 5 29613171947 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_23 hD_eq hden_ne hnum_ne) (mrg (mrg (lift panel_228_ok) (mrg (mrg (lift panel_229_ok) (mrg (lift panel_230_ok) (mrg (lift panel_231_ok) (mrg (lift panel_232_ok) (mrg (mrg (lift panel_233_ok) (lift panel_234_ok) rfl) (lift panel_235_ok) rfl) rfl) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (lift panel_236_ok) (lift panel_237_ok) rfl) (lift panel_238_ok) rfl) (lift panel_239_ok) rfl) (lift panel_240_ok) rfl) rfl) rfl) (mrg (lift panel_241_ok) (lift panel_242_ok) rfl) rfl) rfl)

private theorem subPanel_ok_25
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 7 4 14806585974 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_206_ok) (mrg (lift panel_207_ok) (lift panel_208_ok) rfl) rfl) (subPanel_ok_24 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_26
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 3 3 7403292987 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_205_ok) (subPanel_ok_25 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_27
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 1 2 3701646494 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (mrg (mrg (lift panel_200_ok) (lift panel_201_ok) rfl) (lift panel_202_ok) rfl) (lift panel_203_ok) rfl) (lift panel_204_ok) rfl) (subPanel_ok_26 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_28
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 0 1 15072398904 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_21 hD_eq hden_ne hnum_ne) (subPanel_ok_27 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_29
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 16 5 6794023910 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_243_ok) (mrg (mrg (mrg (mrg (mrg (lift panel_244_ok) (mrg (lift panel_245_ok) (mrg (mrg (lift panel_246_ok) (lift panel_247_ok) rfl) (lift panel_248_ok) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (lift panel_249_ok) (mrg (lift panel_250_ok) (lift panel_251_ok) rfl) rfl) (mrg (mrg (lift panel_252_ok) (lift panel_253_ok) rfl) (lift panel_254_ok) rfl) rfl) (lift panel_255_ok) rfl) (lift panel_256_ok) rfl) rfl) (lift panel_257_ok) rfl) (lift panel_258_ok) rfl) (lift panel_259_ok) rfl) rfl) (mrg (lift panel_260_ok) (lift panel_261_ok) rfl) rfl)

private theorem subPanel_ok_30
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 17 5 4263117308 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_262_ok) (mrg (lift panel_263_ok) (mrg (mrg (lift panel_264_ok) (mrg (mrg (mrg (lift panel_265_ok) (lift panel_266_ok) rfl) (mrg (lift panel_267_ok) (mrg (lift panel_268_ok) (lift panel_269_ok) rfl) rfl) rfl) (lift panel_270_ok) rfl) rfl) (lift panel_271_ok) rfl) rfl) rfl) (lift panel_272_ok) rfl) (mrg (mrg (lift panel_273_ok) (mrg (mrg (mrg (lift panel_274_ok) (mrg (mrg (lift panel_275_ok) (lift panel_276_ok) rfl) (lift panel_277_ok) rfl) rfl) (lift panel_278_ok) rfl) (lift panel_279_ok) rfl) rfl) (lift panel_280_ok) rfl) rfl)

private theorem subPanel_ok_31
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 8 4 5528570609 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_29 hD_eq hden_ne hnum_ne) (subPanel_ok_30 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_32
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 4 3 2769847448 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_31 hD_eq hden_ne hnum_ne) (mrg (mrg (mrg (lift panel_281_ok) (mrg (mrg (lift panel_282_ok) (mrg (mrg (lift panel_283_ok) (mrg (mrg (mrg (lift panel_284_ok) (lift panel_285_ok) rfl) (lift panel_286_ok) rfl) (lift panel_287_ok) rfl) rfl) (lift panel_288_ok) rfl) rfl) (lift panel_289_ok) rfl) rfl) (lift panel_290_ok) rfl) (lift panel_291_ok) rfl) rfl)

private theorem subPanel_ok_33
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 10 4 10116874819 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_292_ok) (mrg (lift panel_293_ok) (mrg (lift panel_294_ok) (mrg (mrg (lift panel_295_ok) (mrg (lift panel_296_ok) (mrg (lift panel_297_ok) (lift panel_298_ok) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_299_ok) (lift panel_300_ok) rfl) (lift panel_301_ok) rfl) (lift panel_302_ok) rfl) rfl) rfl) rfl) rfl) (lift panel_303_ok) rfl) (mrg (lift panel_304_ok) (mrg (mrg (mrg (mrg (lift panel_305_ok) (mrg (mrg (mrg (mrg (mrg (mrg (lift panel_306_ok) (lift panel_307_ok) rfl) (lift panel_308_ok) rfl) (lift panel_309_ok) rfl) (lift panel_310_ok) rfl) (lift panel_311_ok) rfl) (lift panel_312_ok) rfl) rfl) (lift panel_313_ok) rfl) (lift panel_314_ok) rfl) (lift panel_315_ok) rfl) rfl) rfl)

private theorem subPanel_ok_34
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 2872 12 6767605352798 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (mrg (lift panel_319_ok) (mrg (lift panel_320_ok) (lift panel_321_ok) rfl) rfl) (mrg (mrg (lift panel_322_ok) (lift panel_323_ok) rfl) (mrg (lift panel_324_ok) (lift panel_325_ok) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_326_ok) (lift panel_327_ok) rfl) (mrg (lift panel_328_ok) (lift panel_329_ok) rfl) rfl) (lift panel_330_ok) rfl) rfl) (mrg (mrg (mrg (lift panel_331_ok) (mrg (lift panel_332_ok) (lift panel_333_ok) rfl) rfl) (mrg (mrg (lift panel_334_ok) (lift panel_335_ok) rfl) (mrg (lift panel_336_ok) (lift panel_337_ok) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_338_ok) (lift panel_339_ok) rfl) (mrg (mrg (lift panel_340_ok) (lift panel_341_ok) rfl) (lift panel_342_ok) rfl) rfl) (lift panel_343_ok) rfl) rfl) rfl)

private theorem subPanel_ok_35
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 1436 11 3383802676399 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_34 hD_eq hden_ne hnum_ne) (lift panel_344_ok) rfl)

private theorem subPanel_ok_36
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 718 10 1691901338200 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_35 hD_eq hden_ne hnum_ne) (lift panel_345_ok) rfl)

private theorem subPanel_ok_37
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 359 9 845950669100 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_36 hD_eq hden_ne hnum_ne) (lift panel_346_ok) rfl)

private theorem subPanel_ok_38
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 179 8 422975334550 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_318_ok) (subPanel_ok_37 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_39
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 89 7 211487667275 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_317_ok) (subPanel_ok_38 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_40
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 44 6 105743833638 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_316_ok) (subPanel_ok_39 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_41
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 22 5 52871916819 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_40 hD_eq hden_ne hnum_ne) (lift panel_347_ok) rfl)

private theorem subPanel_ok_42
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 11 4 26436456366 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_41 hD_eq hden_ne hnum_ne) (mrg (lift panel_348_ok) (mrg (mrg (lift panel_349_ok) (mrg (lift panel_350_ok) (mrg (lift panel_351_ok) (mrg (lift panel_352_ok) (mrg (lift panel_353_ok) (mrg (lift panel_354_ok) (lift panel_355_ok) rfl) rfl) rfl) rfl) rfl) rfl) (mrg (lift panel_356_ok) (lift panel_357_ok) rfl) rfl) rfl) rfl)

private theorem subPanel_ok_43
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 5 3 18276665593 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_33 hD_eq hden_ne hnum_ne) (subPanel_ok_42 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_44
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 2 2 10523256521 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_32 hD_eq hden_ne hnum_ne) (subPanel_ok_43 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_45
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 6 3 335486644 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_358_ok) (lift panel_359_ok) rfl) (mrg (lift panel_360_ok) (mrg (mrg (mrg (mrg (mrg (mrg (lift panel_361_ok) (lift panel_362_ok) rfl) (lift panel_363_ok) rfl) (lift panel_364_ok) rfl) (lift panel_365_ok) rfl) (lift panel_366_ok) rfl) (lift panel_367_ok) rfl) rfl) rfl) (mrg (mrg (lift panel_368_ok) (lift panel_369_ok) rfl) (mrg (mrg (mrg (mrg (lift panel_370_ok) (mrg (mrg (lift panel_371_ok) (mrg (mrg (lift panel_372_ok) (lift panel_373_ok) rfl) (lift panel_374_ok) rfl) rfl) (lift panel_375_ok) rfl) rfl) (lift panel_376_ok) rfl) (lift panel_377_ok) rfl) (lift panel_378_ok) rfl) rfl) rfl)

private theorem subPanel_ok_46
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 7480 13 16840259443734 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (mrg (lift panel_391_ok) (lift panel_392_ok) rfl) (mrg (lift panel_393_ok) (mrg (lift panel_394_ok) (lift panel_395_ok) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_396_ok) (lift panel_397_ok) rfl) (mrg (lift panel_398_ok) (lift panel_399_ok) rfl) rfl) (mrg (mrg (lift panel_400_ok) (lift panel_401_ok) rfl) (mrg (lift panel_402_ok) (lift panel_403_ok) rfl) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (lift panel_404_ok) (lift panel_405_ok) rfl) (lift panel_406_ok) rfl) (lift panel_407_ok) rfl) (mrg (mrg (mrg (lift panel_408_ok) (lift panel_409_ok) rfl) (mrg (lift panel_410_ok) (lift panel_411_ok) rfl) rfl) (mrg (mrg (lift panel_412_ok) (lift panel_413_ok) rfl) (mrg (lift panel_414_ok) (lift panel_415_ok) rfl) rfl) rfl) rfl) rfl)

private theorem subPanel_ok_47
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 3740 12 9727361882801 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_46 hD_eq hden_ne hnum_ne) (mrg (mrg (mrg (mrg (mrg (lift panel_416_ok) (lift panel_417_ok) rfl) (mrg (lift panel_418_ok) (lift panel_419_ok) rfl) rfl) (mrg (lift panel_420_ok) (lift panel_421_ok) rfl) rfl) (mrg (mrg (lift panel_422_ok) (lift panel_423_ok) rfl) (mrg (lift panel_424_ok) (mrg (lift panel_425_ok) (lift panel_426_ok) rfl) rfl) rfl) rfl) (lift panel_427_ok) rfl) rfl)

private theorem subPanel_ok_48
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 1870 11 4863680941401 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_47 hD_eq hden_ne hnum_ne) (lift panel_428_ok) rfl)

private theorem subPanel_ok_49
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 935 10 2431840470701 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_48 hD_eq hden_ne hnum_ne) (lift panel_429_ok) rfl)

private theorem subPanel_ok_50
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 467 9 1222612807111 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_382_ok) (mrg (lift panel_383_ok) (mrg (lift panel_384_ok) (mrg (lift panel_385_ok) (mrg (lift panel_386_ok) (mrg (lift panel_387_ok) (mrg (mrg (lift panel_388_ok) (lift panel_389_ok) rfl) (lift panel_390_ok) rfl) rfl) rfl) rfl) rfl) rfl) rfl) (subPanel_ok_49 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_51
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 233 8 611306403556 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_381_ok) (subPanel_ok_50 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_52
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 116 7 305653201778 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_380_ok) (subPanel_ok_51 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_53
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 58 6 152826600889 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_52 hD_eq hden_ne hnum_ne) (lift panel_430_ok) rfl)

private theorem subPanel_ok_54
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 29 5 76413300445 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_53 hD_eq hden_ne hnum_ne) (lift panel_431_ok) rfl)

private theorem subPanel_ok_55
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 14 4 38206650223 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_379_ok) (subPanel_ok_54 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_56
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 7 3 19264553262 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_55 hD_eq hden_ne hnum_ne) (mrg (mrg (mrg (lift panel_432_ok) (mrg (mrg (lift panel_433_ok) (mrg (lift panel_434_ok) (mrg (mrg (lift panel_435_ok) (mrg (lift panel_436_ok) (lift panel_437_ok) rfl) rfl) (mrg (mrg (lift panel_438_ok) (lift panel_439_ok) rfl) (lift panel_440_ok) rfl) rfl) rfl) rfl) (lift panel_441_ok) rfl) rfl) (lift panel_442_ok) rfl) (mrg (lift panel_443_ok) (lift panel_444_ok) rfl) rfl) rfl)

private theorem subPanel_ok_57
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 3 2 9800019953 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_45 hD_eq hden_ne hnum_ne) (subPanel_ok_56 hD_eq hden_ne hnum_ne) rfl)

private theorem subPanel_ok_58
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 1 1 10161638237 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_44 hD_eq hden_ne hnum_ne) (subPanel_ok_57 hD_eq hden_ne hnum_ne) rfl)

private theorem rootPanel_ok
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 0 0 posIntUb52_v2_cert :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_28 hD_eq hden_ne hnum_ne) (subPanel_ok_58 hD_eq hden_ne hnum_ne) rfl)

theorem zhang_zagier_essential_minimum_upper_bound (ε : ℝ) (hε : 0 < ε) :
    Set.Infinite { P : Polynomial ℤ |
      P.IsPrimitive ∧ Irreducible P ∧ 0 < P.leadingCoeff ∧ 0 < P.natDegree ∧
      zhangZagierHeight P ≤ c82aUbTarget + ε } := by
  set densPoly := denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))
  set numsPoly := numSpecs_list.map (fun x => (x.1, listToPolyZ x.2))
  rcases checkPolyLast_sound denLast_ok_0 with ⟨hdDeg0, _, hdNe0, hdMon0⟩
  have hdM0 : (listToPolyZ denCoeffs_0).Monic := hdMon0 rfl
  rcases checkPolyLast_sound denLast_ok_1 with ⟨hdDeg1, _, hdNe1, hdMon1⟩
  have hdM1 : (listToPolyZ denCoeffs_1).Monic := hdMon1 rfl
  rcases checkPolyLast_sound denLast_ok_2 with ⟨hdDeg2, _, hdNe2, hdMon2⟩
  have hdM2 : (listToPolyZ denCoeffs_2).Monic := hdMon2 rfl
  rcases checkPolyLast_sound numLast_ok_0 with ⟨hnDeg0, _, hnNe0, _⟩
  rcases checkPolyLast_sound numLast_ok_1 with ⟨hnDeg1, _, hnNe1, _⟩
  rcases checkPolyLast_sound numLast_ok_2 with ⟨hnDeg2, _, hnNe2, _⟩
  rcases checkPolyLast_sound numLast_ok_3 with ⟨hnDeg3, _, hnNe3, _⟩
  rcases checkPolyLast_sound numLast_ok_4 with ⟨hnDeg4, _, hnNe4, _⟩
  rcases checkPolyLast_sound numLast_ok_5 with ⟨hnDeg5, _, hnNe5, _⟩
  rcases checkPolyLast_sound numLast_ok_6 with ⟨hnDeg6, _, hnNe6, _⟩
  rcases checkPolyLast_sound numLast_ok_7 with ⟨hnDeg7, _, hnNe7, _⟩
  rcases checkPolyLast_sound numLast_ok_8 with ⟨hnDeg8, _, hnNe8, _⟩
  rcases checkPolyLast_sound numLast_ok_9 with ⟨hnDeg9, _, hnNe9, _⟩
  rcases checkPolyLast_sound numLast_ok_10 with ⟨hnDeg10, _, hnNe10, _⟩
  rcases checkPolyLast_sound numLast_ok_11 with ⟨hnDeg11, _, hnNe11, _⟩
  rcases checkPolyLast_sound numLast_ok_12 with ⟨hnDeg12, _, hnNe12, _⟩
  rcases checkPolyLast_sound numLast_ok_13 with ⟨hnDeg13, _, hnNe13, _⟩
  rcases checkPolyLast_sound numLast_ok_14 with ⟨hnDeg14, _, hnNe14, _⟩
  rcases checkPolyLast_sound numLast_ok_15 with ⟨hnDeg15, _, hnNe15, _⟩
  rcases checkPolyLast_sound numLast_ok_16 with ⟨hnDeg16, _, hnNe16, _⟩
  rcases checkPolyLast_sound numLast_ok_17 with ⟨hnDeg17, _, hnNe17, _⟩
  rcases checkPolyLast_sound numLast_ok_18 with ⟨hnDeg18, _, hnNe18, _⟩
  rcases checkPolyLast_sound numLast_ok_19 with ⟨hnDeg19, _, hnNe19, _⟩
  rcases checkPolyLast_sound numLast_ok_20 with ⟨hnDeg20, _, hnNe20, _⟩
  rcases checkPolyLast_sound numLast_ok_21 with ⟨hnDeg21, _, hnNe21, _⟩
  rcases checkPolyLast_sound numLast_ok_22 with ⟨hnDeg22, _, hnNe22, _⟩
  rcases checkPolyLast_sound numLast_ok_23 with ⟨hnDeg23, _, hnNe23, _⟩
  have hD_eq : D_cert = totalDenDeg densPoly := by
    simp only [densPoly, denSpecs_list, totalDenDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hdDeg0, hdDeg1, hdDeg2]
    decide
  have hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0 := by
    intro x hx; simp only [denSpecs_list, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hdNe0
    · exact hdNe1
    · exact hdNe2
  have hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0 := by
    intro x hx; simp only [numSpecs_list, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnNe0
    · exact hnNe1
    · exact hnNe2
    · exact hnNe3
    · exact hnNe4
    · exact hnNe5
    · exact hnNe6
    · exact hnNe7
    · exact hnNe8
    · exact hnNe9
    · exact hnNe10
    · exact hnNe11
    · exact hnNe12
    · exact hnNe13
    · exact hnNe14
    · exact hnNe15
    · exact hnNe16
    · exact hnNe17
    · exact hnNe18
    · exact hnNe19
    · exact hnNe20
    · exact hnNe21
    · exact hnNe22
    · exact hnNe23
  have htree := rootPanel_ok hD_eq hden_ne hnum_ne
  have h0_eq : ((0 : Nat) : ℝ) * π / (2 : ℝ) ^ (0 : Nat) = 0 := by norm_num
  have hpi_eq : ((0 + 1 : Nat) : ℝ) * π / (2 : ℝ) ^ (0 : Nat) = π := by norm_num
  rcases htree with ⟨_, hpt_den, hint_ub⟩
  rw [h0_eq, hpi_eq] at hpt_den
  rw [h0_eq, hpi_eq, sub_zero] at hint_ub
  have hmah0 : logMahler ((listToPolyZ denCoeffs_0).comp Tpoly) ≤ (denMahlerHi_0 : ℝ) / S_REAL :=
    logMahler_den_le_of_lb hdNe0
      (fun _ hw => checkDenFactorQuarters320_sound denQ0_ok_0 denQ1_ok_0 denQ2_ok_0 denQ3_ok_0 denH0_ok_0 denH1_ok_0 denFactor320_ok_0 hw)
      denMahlerHi_ok_0 (hpt_den (denMult_0, denCoeffs_0, denAlphas320_0) (by simp [denSpecs_list]))
  have hmah1 : logMahler ((listToPolyZ denCoeffs_1).comp Tpoly) ≤ (denMahlerHi_1 : ℝ) / S_REAL :=
    logMahler_den_le_of_lb hdNe1
      (fun _ hw => checkDenFactorQuarters320_sound denQ0_ok_1 denQ1_ok_1 denQ2_ok_1 denQ3_ok_1 denH0_ok_1 denH1_ok_1 denFactor320_ok_1 hw)
      denMahlerHi_ok_1 (hpt_den (denMult_1, denCoeffs_1, denAlphas320_1) (by simp [denSpecs_list]))
  have hmah2 : logMahler ((listToPolyZ denCoeffs_2).comp Tpoly) ≤ (denMahlerHi_2 : ℝ) / S_REAL :=
    logMahler_den_le_of_lb hdNe2
      (fun _ hw => checkDenFactorQuarters320_sound denQ0_ok_2 denQ1_ok_2 denQ2_ok_2 denQ3_ok_2 denH0_ok_2 denH1_ok_2 denFactor320_ok_2 hw)
      denMahlerHi_ok_2 (hpt_den (denMult_2, denCoeffs_2, denAlphas320_2) (by simp [denSpecs_list]))
  have hmah_tot : docheMahler densPoly ≤ (mahlerUb52_cert : ℝ) / S_REAL := by
    unfold docheMahler
    rw [← hD_eq]
    simp only [densPoly, denSpecs_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hDpos : (0 : ℝ) < (D_cert : ℝ) := by unfold D_cert; norm_num
    rw [div_le_iff₀ hDpos]
    have hsum_le : (denMult_0 : ℝ) * logMahler ((listToPolyZ denCoeffs_0).comp Tpoly) + (denMult_1 : ℝ) * logMahler ((listToPolyZ denCoeffs_1).comp Tpoly) + (denMult_2 : ℝ) * logMahler ((listToPolyZ denCoeffs_2).comp Tpoly) ≤ ((denMult_0 : ℝ) * (denMahlerHi_0 : ℝ) + (denMult_1 : ℝ) * (denMahlerHi_1 : ℝ) + (denMult_2 : ℝ) * (denMahlerHi_2 : ℝ)) / S_REAL := by
      have hm0 := mul_le_mul_of_nonneg_left hmah0 (Nat.cast_nonneg denMult_0)
      have hm1 := mul_le_mul_of_nonneg_left hmah1 (Nat.cast_nonneg denMult_1)
      have hm2 := mul_le_mul_of_nonneg_left hmah2 (Nat.cast_nonneg denMult_2)
      ring_nf at hm0 hm1 hm2 ⊢; linarith
    have hnum_le : ((denMult_0 : ℝ) * (denMahlerHi_0 : ℝ) + (denMult_1 : ℝ) * (denMahlerHi_1 : ℝ) + (denMult_2 : ℝ) * (denMahlerHi_2 : ℝ)) / S_REAL ≤ (mahlerUb52_cert : ℝ) / S_REAL * (D_cert : ℝ) := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ S_REAL_pos.le
      unfold denMult_0 denMahlerHi_0 denMult_1 denMahlerHi_1 denMult_2 denMahlerHi_2 mahlerUb52_cert D_cert; norm_num
    linarith
  have hdoche_le : docheBound Q_cert densPoly numsPoly ≤ c82aUbTarget := by
    unfold docheBound c82aUbTarget
    have htot : (mahlerUb52_cert : ℝ) / S_REAL + (posIntUb52_v2_cert : ℝ) / S_REAL ≤ (5037103 : ℝ) / (20000000 : ℝ) := by
      rw [S_REAL_eq]; unfold mahlerUb52_cert posIntUb52_v2_cert; norm_num
    linarith
  have : Fact (Nat.Prime PRIME_P_cert) := ⟨by unfold PRIME_P_cert; norm_num⟩
  have hcop : ∀ p ∈ numsPoly, ∀ q ∈ densPoly, ∃ (u v : Polynomial ℤ) (c : ℤ), c ≠ 0 ∧ u * p.2 + v * q.2 = Polynomial.C c := by
    intro p hp q hq
    simp only [numsPoly, numSpecs_list, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hp
    simp only [densPoly, denSpecs_list, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_0_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_0_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_0_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_1_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_1_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_1_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_2_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_2_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_2_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_3_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_3_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_3_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_4_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_4_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_4_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_5_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_5_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_5_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_6_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_6_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_6_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_7_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_7_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_7_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_8_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_8_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_8_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_9_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_9_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_9_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_10_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_10_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_10_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_11_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_11_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_11_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_12_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_12_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_12_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_13_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_13_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_13_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_14_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_14_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_14_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_15_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_15_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_15_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_16_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_16_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_16_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_17_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_17_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_17_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_18_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_18_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_18_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_19_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_19_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_19_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_20_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_20_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_20_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_21_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_21_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_21_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_22_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_22_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_22_2
    · rcases hq with rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_23_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_23_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_23_2
  have hQ_pos : 0 < Q_cert := by unfold Q_cert; omega
  have hdens_ok : ∀ p ∈ densPoly, 0 < p.1 ∧ p.2.Monic ∧ 0 < p.2.natDegree := by
    intro p hp; simp only [densPoly, denSpecs_list, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by unfold denMult_0; omega, hdM0, by rw [hdDeg0]; unfold denDeg_0; omega⟩
    · exact ⟨by unfold denMult_1; omega, hdM1, by rw [hdDeg1]; unfold denDeg_1; omega⟩
    · exact ⟨by unfold denMult_2; omega, hdM2, by rw [hdDeg2]; unfold denDeg_2; omega⟩
  have hnums_ok : ∀ p ∈ numsPoly, 0 < p.1 ∧ p.2 ≠ 0 ∧ 0 < p.2.natDegree := by
    intro p hp; simp only [numsPoly, numSpecs_list, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by unfold numQ_0; omega, hnNe0, by rw [hnDeg0]; unfold numDeg_0; omega⟩
    · exact ⟨by unfold numQ_1; omega, hnNe1, by rw [hnDeg1]; unfold numDeg_1; omega⟩
    · exact ⟨by unfold numQ_2; omega, hnNe2, by rw [hnDeg2]; unfold numDeg_2; omega⟩
    · exact ⟨by unfold numQ_3; omega, hnNe3, by rw [hnDeg3]; unfold numDeg_3; omega⟩
    · exact ⟨by unfold numQ_4; omega, hnNe4, by rw [hnDeg4]; unfold numDeg_4; omega⟩
    · exact ⟨by unfold numQ_5; omega, hnNe5, by rw [hnDeg5]; unfold numDeg_5; omega⟩
    · exact ⟨by unfold numQ_6; omega, hnNe6, by rw [hnDeg6]; unfold numDeg_6; omega⟩
    · exact ⟨by unfold numQ_7; omega, hnNe7, by rw [hnDeg7]; unfold numDeg_7; omega⟩
    · exact ⟨by unfold numQ_8; omega, hnNe8, by rw [hnDeg8]; unfold numDeg_8; omega⟩
    · exact ⟨by unfold numQ_9; omega, hnNe9, by rw [hnDeg9]; unfold numDeg_9; omega⟩
    · exact ⟨by unfold numQ_10; omega, hnNe10, by rw [hnDeg10]; unfold numDeg_10; omega⟩
    · exact ⟨by unfold numQ_11; omega, hnNe11, by rw [hnDeg11]; unfold numDeg_11; omega⟩
    · exact ⟨by unfold numQ_12; omega, hnNe12, by rw [hnDeg12]; unfold numDeg_12; omega⟩
    · exact ⟨by unfold numQ_13; omega, hnNe13, by rw [hnDeg13]; unfold numDeg_13; omega⟩
    · exact ⟨by unfold numQ_14; omega, hnNe14, by rw [hnDeg14]; unfold numDeg_14; omega⟩
    · exact ⟨by unfold numQ_15; omega, hnNe15, by rw [hnDeg15]; unfold numDeg_15; omega⟩
    · exact ⟨by unfold numQ_16; omega, hnNe16, by rw [hnDeg16]; unfold numDeg_16; omega⟩
    · exact ⟨by unfold numQ_17; omega, hnNe17, by rw [hnDeg17]; unfold numDeg_17; omega⟩
    · exact ⟨by unfold numQ_18; omega, hnNe18, by rw [hnDeg18]; unfold numDeg_18; omega⟩
    · exact ⟨by unfold numQ_19; omega, hnNe19, by rw [hnDeg19]; unfold numDeg_19; omega⟩
    · exact ⟨by unfold numQ_20; omega, hnNe20, by rw [hnDeg20]; unfold numDeg_20; omega⟩
    · exact ⟨by unfold numQ_21; omega, hnNe21, by rw [hnDeg21]; unfold numDeg_21; omega⟩
    · exact ⟨by unfold numQ_22; omega, hnNe22, by rw [hnDeg22]; unfold numDeg_22; omega⟩
    · exact ⟨by unfold numQ_23; omega, hnNe23, by rw [hnDeg23]; unfold numDeg_23; omega⟩
  have hD_pos : 0 < totalDenDeg densPoly := by rw [← hD_eq]; unfold D_cert; omega
  have hdeg_lt : totalNumDeg numsPoly < Q_cert * totalDenDeg densPoly := by
    rw [← hD_eq]
    simp only [numsPoly, numSpecs_list, totalNumDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hnDeg0, hnDeg1, hnDeg2, hnDeg3, hnDeg4, hnDeg5, hnDeg6, hnDeg7, hnDeg8, hnDeg9, hnDeg10, hnDeg11, hnDeg12, hnDeg13, hnDeg14, hnDeg15, hnDeg16, hnDeg17, hnDeg18, hnDeg19, hnDeg20, hnDeg21, hnDeg22, hnDeg23]
    decide
  exact doche_upper_bound_infinite hQ_pos hdens_ok hD_pos hnums_ok hdeg_lt hcop hdoche_le ε hε

end ZhangZagierC82aUB
