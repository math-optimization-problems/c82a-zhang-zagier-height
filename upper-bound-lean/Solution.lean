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
  (denMult_2, denCoeffs_2, denAlphas320_2),
  (denMult_3, denCoeffs_3, denAlphas320_3),
  (denMult_4, denCoeffs_4, denAlphas320_4)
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
  (numQ_19, numCoeffs_19)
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
  have hd3 : DenPolyMatch denPoly52_3 (denMult_3, denCoeffs_3, denAlphas320_3) :=
    ⟨rfl, rfl, den52_align_3,
      fun _ hw => checkDenFactorQuarters320_sound denQ0_ok_3 denQ1_ok_3 denQ2_ok_3 denQ3_ok_3 denH0_ok_3 denH1_ok_3 denFactor320_ok_3 hw⟩
  have hd4 : DenPolyMatch denPoly52_4 (denMult_4, denCoeffs_4, denAlphas320_4) :=
    ⟨rfl, rfl, den52_align_4,
      fun _ hw => checkDenFactorQuarters320_sound denQ0_ok_4 denQ1_ok_4 denQ2_ok_4 denQ3_ok_4 denH0_ok_4 denH1_ok_4 denFactor320_ok_4 hw⟩
  exact List.Forall₂.cons hd0 (List.Forall₂.cons hd1 (List.Forall₂.cons hd2 (List.Forall₂.cons hd3 (List.Forall₂.cons hd4 (List.Forall₂.nil)))))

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
    have h1 := (logNatFast52_sound numLogLc_ok_9).2.2
    have h2 : (((2 * S_NAT : Nat) : ℝ) / S_REAL) = (numLc_9 : ℝ) := by
      have hS : (S_NAT : ℝ) = S_REAL := rfl; rw [Nat.cast_mul, Nat.cast_ofNat, hS, mul_div_cancel_right₀ _ S_REAL_pos.ne']; unfold numLc_9; norm_num
    rwa [h2] at h1
  have hn9 : NumPolyMatch numPoly52_9 (numQ_9, numCoeffs_9) :=
    ⟨rfl, numLc_9, numQuads320_9, numLins320_9,
      (hnf9 0 (by norm_num)).1, hlog9, num52_qalign_9, num52_lalign_9, fun w hw => (hnf9 w hw).2⟩
  have hnf10 := fun w hw => checkNumFactor320_sound numFactor320_ok_10 (w := w) hw
  have hlog10 : Real.log (numLc_10 : ℝ) ≤ (numPoly52_10.logLcIvl.hi : ℝ) / S_REAL := by
    simp [numLc_10, numPoly52_10]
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
    have h1 := (logNatFast52_sound numLogLc_ok_12).2.2
    have h2 : (((2 * S_NAT : Nat) : ℝ) / S_REAL) = (numLc_12 : ℝ) := by
      have hS : (S_NAT : ℝ) = S_REAL := rfl; rw [Nat.cast_mul, Nat.cast_ofNat, hS, mul_div_cancel_right₀ _ S_REAL_pos.ne']; unfold numLc_12; norm_num
    rwa [h2] at h1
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
    have h1 := (logNatFast52_sound numLogLc_ok_15).2.2
    have h2 : (((2 * S_NAT : Nat) : ℝ) / S_REAL) = (numLc_15 : ℝ) := by
      have hS : (S_NAT : ℝ) = S_REAL := rfl; rw [Nat.cast_mul, Nat.cast_ofNat, hS, mul_div_cancel_right₀ _ S_REAL_pos.ne']; unfold numLc_15; norm_num
    rwa [h2] at h1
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
    have h1 := (logNatFast52_sound numLogLc_ok_17).2.2
    have h2 : (((2 * S_NAT : Nat) : ℝ) / S_REAL) = (numLc_17 : ℝ) := by
      have hS : (S_NAT : ℝ) = S_REAL := rfl; rw [Nat.cast_mul, Nat.cast_ofNat, hS, mul_div_cancel_right₀ _ S_REAL_pos.ne']; unfold numLc_17; norm_num
    rwa [h2] at h1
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
  exact List.Forall₂.cons hn0 (List.Forall₂.cons hn1 (List.Forall₂.cons hn2 (List.Forall₂.cons hn3 (List.Forall₂.cons hn4 (List.Forall₂.cons hn5 (List.Forall₂.cons hn6 (List.Forall₂.cons hn7 (List.Forall₂.cons hn8 (List.Forall₂.cons hn9 (List.Forall₂.cons hn10 (List.Forall₂.cons hn11 (List.Forall₂.cons hn12 (List.Forall₂.cons hn13 (List.Forall₂.cons hn14 (List.Forall₂.cons hn15 (List.Forall₂.cons hn16 (List.Forall₂.cons hn17 (List.Forall₂.cons hn18 (List.Forall₂.cons hn19 (List.Forall₂.nil))))))))))))))))))))

private def posIntUb52_v2_cert : Int := 28306658527

private theorem subPanel_ok_0
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 81 9 765241489974 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_11_ok) (mrg (lift panel_12_ok) (mrg (lift panel_13_ok) (mrg (mrg (lift panel_14_ok) (lift panel_15_ok) rfl) (mrg (lift panel_16_ok) (lift panel_17_ok) rfl) rfl) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (mrg (lift panel_18_ok) (lift panel_19_ok) rfl) (lift panel_20_ok) rfl) (lift panel_21_ok) rfl) (lift panel_22_ok) rfl) (lift panel_23_ok) rfl) rfl)

private theorem subPanel_ok_1
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 20 7 348073900851 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_9_ok) (lift panel_10_ok) rfl) (subPanel_ok_0 hD_eq hden_ne hnum_ne) rfl) (mrg (lift panel_24_ok) (mrg (mrg (lift panel_25_ok) (mrg (mrg (mrg (mrg (lift panel_26_ok) (lift panel_27_ok) rfl) (mrg (lift panel_28_ok) (lift panel_29_ok) rfl) rfl) (mrg (lift panel_30_ok) (lift panel_31_ok) rfl) rfl) (mrg (lift panel_32_ok) (lift panel_33_ok) rfl) rfl) rfl) (lift panel_34_ok) rfl) rfl) rfl)

private theorem subPanel_ok_2
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 22 7 205997502944 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_38_ok) (mrg (mrg (lift panel_39_ok) (mrg (mrg (mrg (lift panel_40_ok) (lift panel_41_ok) rfl) (lift panel_42_ok) rfl) (lift panel_43_ok) rfl) rfl) (lift panel_44_ok) rfl) rfl) (mrg (mrg (lift panel_45_ok) (mrg (lift panel_46_ok) (mrg (lift panel_47_ok) (mrg (lift panel_48_ok) (lift panel_49_ok) rfl) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (lift panel_50_ok) (mrg (lift panel_51_ok) (lift panel_52_ok) rfl) rfl) (mrg (lift panel_53_ok) (lift panel_54_ok) rfl) rfl) (lift panel_55_ok) rfl) (lift panel_56_ok) rfl) rfl) rfl)

private theorem subPanel_ok_3
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 23 7 8528000715 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_57_ok) (mrg (mrg (lift panel_58_ok) (mrg (mrg (lift panel_59_ok) (mrg (lift panel_60_ok) (lift panel_61_ok) rfl) rfl) (lift panel_62_ok) rfl) rfl) (lift panel_63_ok) rfl) rfl) (mrg (mrg (lift panel_64_ok) (mrg (mrg (lift panel_65_ok) (mrg (mrg (lift panel_66_ok) (lift panel_67_ok) rfl) (lift panel_68_ok) rfl) rfl) (mrg (lift panel_69_ok) (lift panel_70_ok) rfl) rfl) rfl) (lift panel_71_ok) rfl) rfl)

private theorem subPanel_ok_4
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 2 4 70324925564 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_1_ok) (mrg (mrg (mrg (lift panel_2_ok) (lift panel_3_ok) rfl) (lift panel_4_ok) rfl) (mrg (mrg (lift panel_5_ok) (lift panel_6_ok) rfl) (mrg (lift panel_7_ok) (lift panel_8_ok) rfl) rfl) rfl) rfl) (mrg (mrg (subPanel_ok_1 hD_eq hden_ne hnum_ne) (mrg (lift panel_35_ok) (mrg (lift panel_36_ok) (lift panel_37_ok) rfl) rfl) rfl) (mrg (subPanel_ok_2 hD_eq hden_ne hnum_ne) (subPanel_ok_3 hD_eq hden_ne hnum_ne) rfl) rfl) rfl)

private theorem subPanel_ok_5
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 193 10 5651697410099 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_73_ok) (mrg (mrg (lift panel_74_ok) (lift panel_75_ok) rfl) (mrg (mrg (lift panel_76_ok) (lift panel_77_ok) rfl) (mrg (lift panel_78_ok) (lift panel_79_ok) rfl) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (lift panel_80_ok) (lift panel_81_ok) rfl) (mrg (lift panel_82_ok) (lift panel_83_ok) rfl) rfl) (mrg (lift panel_84_ok) (lift panel_85_ok) rfl) rfl) (lift panel_86_ok) rfl) rfl)

private theorem subPanel_ok_6
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 216 10 4238108973251 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_99_ok) (mrg (lift panel_100_ok) (lift panel_101_ok) rfl) rfl) (mrg (mrg (lift panel_102_ok) (mrg (lift panel_103_ok) (lift panel_104_ok) rfl) rfl) (mrg (mrg (lift panel_105_ok) (lift panel_106_ok) rfl) (mrg (lift panel_107_ok) (lift panel_108_ok) rfl) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_109_ok) (lift panel_110_ok) rfl) (lift panel_111_ok) rfl) (lift panel_112_ok) rfl) rfl)

private theorem subPanel_ok_7
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 13 6 268235550707 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_90_ok) (lift panel_91_ok) rfl) (mrg (lift panel_92_ok) (mrg (mrg (mrg (lift panel_93_ok) (mrg (mrg (lift panel_94_ok) (lift panel_95_ok) rfl) (lift panel_96_ok) rfl) rfl) (lift panel_97_ok) rfl) (lift panel_98_ok) rfl) rfl) rfl) (mrg (mrg (mrg (subPanel_ok_6 hD_eq hden_ne hnum_ne) (lift panel_113_ok) rfl) (lift panel_114_ok) rfl) (mrg (mrg (lift panel_115_ok) (lift panel_116_ok) rfl) (lift panel_117_ok) rfl) rfl) rfl)

private theorem subPanel_ok_8
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 57 8 397335801521 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_120_ok) (mrg (lift panel_121_ok) (mrg (lift panel_122_ok) (mrg (mrg (lift panel_123_ok) (lift panel_124_ok) rfl) (mrg (mrg (mrg (lift panel_125_ok) (lift panel_126_ok) rfl) (mrg (lift panel_127_ok) (lift panel_128_ok) rfl) rfl) (mrg (mrg (lift panel_129_ok) (lift panel_130_ok) rfl) (mrg (lift panel_131_ok) (lift panel_132_ok) rfl) rfl) rfl) rfl) rfl) rfl) rfl)

private theorem subPanel_ok_9
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 29 7 113141484029 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (mrg (mrg (mrg (mrg (lift panel_133_ok) (lift panel_134_ok) rfl) (mrg (lift panel_135_ok) (lift panel_136_ok) rfl) rfl) (lift panel_137_ok) rfl) (lift panel_138_ok) rfl) (lift panel_139_ok) rfl) (lift panel_140_ok) rfl) (mrg (mrg (mrg (mrg (lift panel_141_ok) (mrg (mrg (lift panel_142_ok) (lift panel_143_ok) rfl) (mrg (lift panel_144_ok) (lift panel_145_ok) rfl) rfl) rfl) (lift panel_146_ok) rfl) (lift panel_147_ok) rfl) (lift panel_148_ok) rfl) rfl)

private theorem subPanel_ok_10
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 121 9 37905612887 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (mrg (lift panel_150_ok) (mrg (lift panel_151_ok) (lift panel_152_ok) rfl) rfl) (mrg (mrg (mrg (lift panel_153_ok) (lift panel_154_ok) rfl) (lift panel_155_ok) rfl) (lift panel_156_ok) rfl) rfl) (mrg (mrg (mrg (lift panel_157_ok) (mrg (lift panel_158_ok) (lift panel_159_ok) rfl) rfl) (lift panel_160_ok) rfl) (lift panel_161_ok) rfl) rfl) (lift panel_162_ok) rfl)

private theorem subPanel_ok_11
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 62 8 118671065263 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_173_ok) (mrg (lift panel_174_ok) (mrg (lift panel_175_ok) (mrg (lift panel_176_ok) (mrg (lift panel_177_ok) (mrg (lift panel_178_ok) (lift panel_179_ok) rfl) rfl) rfl) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (mrg (mrg (lift panel_180_ok) (lift panel_181_ok) rfl) (lift panel_182_ok) rfl) (mrg (lift panel_183_ok) (lift panel_184_ok) rfl) rfl) (lift panel_185_ok) rfl) (lift panel_186_ok) rfl) (lift panel_187_ok) rfl) rfl)

private theorem subPanel_ok_12
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 15 6 79334803844 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_149_ok) (subPanel_ok_10 hD_eq hden_ne hnum_ne) rfl) (mrg (lift panel_163_ok) (mrg (mrg (mrg (mrg (lift panel_164_ok) (mrg (lift panel_165_ok) (lift panel_166_ok) rfl) rfl) (mrg (mrg (lift panel_167_ok) (lift panel_168_ok) rfl) (mrg (lift panel_169_ok) (lift panel_170_ok) rfl) rfl) rfl) (lift panel_171_ok) rfl) (lift panel_172_ok) rfl) rfl) rfl) (mrg (subPanel_ok_11 hD_eq hden_ne hnum_ne) (lift panel_188_ok) rfl) rfl)

private theorem subPanel_ok_13
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 0 2 71125364834 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_0_ok) (mrg (subPanel_ok_4 hD_eq hden_ne hnum_ne) (mrg (mrg (mrg (mrg (mrg (mrg (lift panel_72_ok) (subPanel_ok_5 hD_eq hden_ne hnum_ne) rfl) (lift panel_87_ok) rfl) (lift panel_88_ok) rfl) (lift panel_89_ok) rfl) (subPanel_ok_7 hD_eq hden_ne hnum_ne) rfl) (mrg (mrg (mrg (mrg (lift panel_118_ok) (lift panel_119_ok) rfl) (subPanel_ok_8 hD_eq hden_ne hnum_ne) rfl) (subPanel_ok_9 hD_eq hden_ne hnum_ne) rfl) (subPanel_ok_12 hD_eq hden_ne hnum_ne) rfl) rfl) rfl) rfl)

private theorem subPanel_ok_14
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 122 8 584241170433 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_201_ok) (mrg (lift panel_202_ok) (mrg (lift panel_203_ok) (lift panel_204_ok) rfl) rfl) rfl) (mrg (mrg (mrg (mrg (mrg (mrg (lift panel_205_ok) (lift panel_206_ok) rfl) (mrg (mrg (lift panel_207_ok) (lift panel_208_ok) rfl) (mrg (lift panel_209_ok) (lift panel_210_ok) rfl) rfl) rfl) (mrg (mrg (lift panel_211_ok) (lift panel_212_ok) rfl) (lift panel_213_ok) rfl) rfl) (lift panel_214_ok) rfl) (lift panel_215_ok) rfl) (lift panel_216_ok) rfl) rfl)

private theorem subPanel_ok_15
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 15 5 77365436049 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_200_ok) (mrg (subPanel_ok_14 hD_eq hden_ne hnum_ne) (lift panel_217_ok) rfl) rfl) (mrg (mrg (lift panel_218_ok) (lift panel_219_ok) rfl) (mrg (lift panel_220_ok) (mrg (mrg (mrg (lift panel_221_ok) (mrg (mrg (mrg (lift panel_222_ok) (lift panel_223_ok) rfl) (lift panel_224_ok) rfl) (lift panel_225_ok) rfl) rfl) (lift panel_226_ok) rfl) (lift panel_227_ok) rfl) rfl) rfl) rfl)

private theorem subPanel_ok_16
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 0 1 40398022171 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (subPanel_ok_13 hD_eq hden_ne hnum_ne) (mrg (mrg (mrg (mrg (mrg (mrg (lift panel_189_ok) (lift panel_190_ok) rfl) (lift panel_191_ok) rfl) (lift panel_192_ok) rfl) (lift panel_193_ok) rfl) (lift panel_194_ok) rfl) (mrg (lift panel_195_ok) (mrg (mrg (lift panel_196_ok) (mrg (lift panel_197_ok) (mrg (lift panel_198_ok) (lift panel_199_ok) rfl) rfl) rfl) (subPanel_ok_15 hD_eq hden_ne hnum_ne) rfl) rfl) rfl) rfl)

private theorem subPanel_ok_17
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 32 6 49015539870 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_228_ok) (mrg (mrg (mrg (mrg (mrg (lift panel_229_ok) (mrg (lift panel_230_ok) (mrg (lift panel_231_ok) (lift panel_232_ok) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_233_ok) (lift panel_234_ok) rfl) (mrg (lift panel_235_ok) (lift panel_236_ok) rfl) rfl) (lift panel_237_ok) rfl) rfl) (lift panel_238_ok) rfl) (lift panel_239_ok) rfl) (lift panel_240_ok) rfl) rfl)

private theorem subPanel_ok_18
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 70 7 21481875892 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_251_ok) (mrg (lift panel_252_ok) (mrg (lift panel_253_ok) (mrg (lift panel_254_ok) (lift panel_255_ok) rfl) rfl) rfl) rfl) (mrg (lift panel_256_ok) (lift panel_257_ok) rfl) rfl) (mrg (mrg (mrg (mrg (lift panel_258_ok) (mrg (lift panel_259_ok) (lift panel_260_ok) rfl) rfl) (lift panel_261_ok) rfl) (lift panel_262_ok) rfl) (lift panel_263_ok) rfl) rfl)

private theorem subPanel_ok_19
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 8 4 14959572075 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (subPanel_ok_17 hD_eq hden_ne hnum_ne) (mrg (lift panel_241_ok) (lift panel_242_ok) rfl) rfl) (mrg (mrg (mrg (lift panel_243_ok) (mrg (lift panel_244_ok) (mrg (mrg (lift panel_245_ok) (mrg (mrg (lift panel_246_ok) (lift panel_247_ok) rfl) (lift panel_248_ok) rfl) rfl) (lift panel_249_ok) rfl) rfl) rfl) (lift panel_250_ok) rfl) (mrg (subPanel_ok_18 hD_eq hden_ne hnum_ne) (lift panel_264_ok) rfl) rfl) rfl)

private theorem subPanel_ok_20
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 10 4 17393696367 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_269_ok) (mrg (mrg (lift panel_270_ok) (mrg (lift panel_271_ok) (mrg (mrg (lift panel_272_ok) (mrg (lift panel_273_ok) (mrg (lift panel_274_ok) (lift panel_275_ok) rfl) rfl) rfl) (lift panel_276_ok) rfl) rfl) rfl) (mrg (lift panel_277_ok) (lift panel_278_ok) rfl) rfl) rfl) (mrg (lift panel_279_ok) (mrg (mrg (mrg (mrg (lift panel_280_ok) (mrg (mrg (mrg (mrg (lift panel_281_ok) (lift panel_282_ok) rfl) (mrg (lift panel_283_ok) (lift panel_284_ok) rfl) rfl) (lift panel_285_ok) rfl) (lift panel_286_ok) rfl) rfl) (lift panel_287_ok) rfl) (lift panel_288_ok) rfl) (lift panel_289_ok) rfl) rfl) rfl)

private theorem subPanel_ok_21
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 359 9 1453652124464 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (mrg (mrg (mrg (lift panel_296_ok) (lift panel_297_ok) rfl) (mrg (lift panel_298_ok) (mrg (lift panel_299_ok) (lift panel_300_ok) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_301_ok) (lift panel_302_ok) rfl) (lift panel_303_ok) rfl) (mrg (lift panel_304_ok) (lift panel_305_ok) rfl) rfl) rfl) (lift panel_306_ok) rfl) (lift panel_307_ok) rfl) (lift panel_308_ok) rfl)

private theorem subPanel_ok_22
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 11 4 45988112334 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (lift panel_290_ok) (mrg (lift panel_291_ok) (mrg (mrg (lift panel_292_ok) (mrg (lift panel_293_ok) (mrg (lift panel_294_ok) (lift panel_295_ok) rfl) rfl) rfl) (subPanel_ok_21 hD_eq hden_ne hnum_ne) rfl) rfl) rfl) (lift panel_309_ok) rfl) (mrg (lift panel_310_ok) (mrg (lift panel_311_ok) (mrg (mrg (lift panel_312_ok) (lift panel_313_ok) rfl) (lift panel_314_ok) rfl) rfl) rfl) rfl)

private theorem subPanel_ok_23
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 102 7 18194852069 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (mrg (mrg (mrg (lift panel_319_ok) (lift panel_320_ok) rfl) (mrg (lift panel_321_ok) (lift panel_322_ok) rfl) rfl) (mrg (mrg (lift panel_323_ok) (lift panel_324_ok) rfl) (lift panel_325_ok) rfl) rfl) (lift panel_326_ok) rfl) (lift panel_327_ok) rfl) (mrg (mrg (mrg (lift panel_328_ok) (mrg (lift panel_329_ok) (lift panel_330_ok) rfl) rfl) (lift panel_331_ok) rfl) (lift panel_332_ok) rfl) rfl)

private theorem subPanel_ok_24
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 6 3 1243757339 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (mrg (lift panel_315_ok) (lift panel_316_ok) rfl) (lift panel_317_ok) rfl) (mrg (lift panel_318_ok) (mrg (subPanel_ok_23 hD_eq hden_ne hnum_ne) (lift panel_333_ok) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_334_ok) (mrg (mrg (lift panel_335_ok) (mrg (lift panel_336_ok) (mrg (lift panel_337_ok) (mrg (lift panel_338_ok) (lift panel_339_ok) rfl) rfl) rfl) rfl) (lift panel_340_ok) rfl) rfl) (lift panel_341_ok) rfl) (mrg (mrg (lift panel_342_ok) (lift panel_343_ok) rfl) (lift panel_344_ok) rfl) rfl) rfl)

private theorem subPanel_ok_25
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 1870 11 3172990905934 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (mrg (mrg (lift panel_349_ok) (mrg (lift panel_350_ok) (lift panel_351_ok) rfl) rfl) (mrg (mrg (mrg (lift panel_352_ok) (lift panel_353_ok) rfl) (mrg (lift panel_354_ok) (lift panel_355_ok) rfl) rfl) (mrg (lift panel_356_ok) (lift panel_357_ok) rfl) rfl) rfl) (mrg (mrg (lift panel_358_ok) (lift panel_359_ok) rfl) (lift panel_360_ok) rfl) rfl) (lift panel_361_ok) rfl)

private theorem subPanel_ok_26
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 242 8 385671554221 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (lift panel_366_ok) (mrg (lift panel_367_ok) (mrg (lift panel_368_ok) (mrg (mrg (mrg (lift panel_369_ok) (lift panel_370_ok) rfl) (mrg (mrg (lift panel_371_ok) (lift panel_372_ok) rfl) (mrg (lift panel_373_ok) (lift panel_374_ok) rfl) rfl) rfl) (mrg (mrg (mrg (lift panel_375_ok) (lift panel_376_ok) rfl) (lift panel_377_ok) rfl) (lift panel_378_ok) rfl) rfl) rfl) rfl) rfl)

private theorem subPanel_ok_27
    (hD_eq : D_cert = totalDenDeg (denSpecs_list.map (fun x => (x.1, listToPolyZ x.2.1))))
    (hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0)
    (hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0) :
    DyadicBoundOk Q_cert denSpecs_list numSpecs_list 7 3 24446731796 :=
  let lift : ∀ {ps k d dMax ub},
      checkPanelListNat Q_cert D_cert densNat_cert numsNat_cert ps k d dMax = some ub →
      DyadicBoundOk Q_cert denSpecs_list numSpecs_list k d ub := fun h =>
    checkPanelListNat_sound hDensMatch hNumsMatch dens52_bounds_ok nums52_bounds_ok hD_eq hden_ne hnum_ne
      (by rw [← densNat_cert_eq, ← numsNat_cert_eq]; exact h)
  let mrg := @dyadic_merge_ok Q_cert denSpecs_list numSpecs_list hden_ne hnum_ne
  (mrg (mrg (lift panel_345_ok) (mrg (mrg (mrg (lift panel_346_ok) (mrg (lift panel_347_ok) (mrg (lift panel_348_ok) (mrg (subPanel_ok_25 hD_eq hden_ne hnum_ne) (lift panel_362_ok) rfl) rfl) rfl) rfl) (lift panel_363_ok) rfl) (lift panel_364_ok) rfl) rfl) (mrg (mrg (mrg (lift panel_365_ok) (mrg (subPanel_ok_26 hD_eq hden_ne hnum_ne) (lift panel_379_ok) rfl) rfl) (lift panel_380_ok) rfl) (mrg (lift panel_381_ok) (lift panel_382_ok) rfl) rfl) rfl)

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
  (mrg (subPanel_ok_16 hD_eq hden_ne hnum_ne) (mrg (mrg (mrg (subPanel_ok_19 hD_eq hden_ne hnum_ne) (mrg (mrg (mrg (lift panel_265_ok) (lift panel_266_ok) rfl) (lift panel_267_ok) rfl) (lift panel_268_ok) rfl) rfl) (mrg (subPanel_ok_20 hD_eq hden_ne hnum_ne) (subPanel_ok_22 hD_eq hden_ne hnum_ne) rfl) rfl) (mrg (subPanel_ok_24 hD_eq hden_ne hnum_ne) (subPanel_ok_27 hD_eq hden_ne hnum_ne) rfl) rfl) rfl)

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
  rcases checkPolyLast_sound denLast_ok_3 with ⟨hdDeg3, _, hdNe3, hdMon3⟩
  have hdM3 : (listToPolyZ denCoeffs_3).Monic := hdMon3 rfl
  rcases checkPolyLast_sound denLast_ok_4 with ⟨hdDeg4, _, hdNe4, hdMon4⟩
  have hdM4 : (listToPolyZ denCoeffs_4).Monic := hdMon4 rfl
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
  have hD_eq : D_cert = totalDenDeg densPoly := by
    simp only [densPoly, denSpecs_list, totalDenDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hdDeg0, hdDeg1, hdDeg2, hdDeg3, hdDeg4]
    decide
  have hden_ne : ∀ x ∈ denSpecs_list, listToPolyZ x.2.1 ≠ 0 := by
    intro x hx; simp only [denSpecs_list, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hdNe0
    · exact hdNe1
    · exact hdNe2
    · exact hdNe3
    · exact hdNe4
  have hnum_ne : ∀ x ∈ numSpecs_list, listToPolyZ x.2 ≠ 0 := by
    intro x hx; simp only [numSpecs_list, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  have hmah3 : logMahler ((listToPolyZ denCoeffs_3).comp Tpoly) ≤ (denMahlerHi_3 : ℝ) / S_REAL :=
    logMahler_den_le_of_lb hdNe3
      (fun _ hw => checkDenFactorQuarters320_sound denQ0_ok_3 denQ1_ok_3 denQ2_ok_3 denQ3_ok_3 denH0_ok_3 denH1_ok_3 denFactor320_ok_3 hw)
      denMahlerHi_ok_3 (hpt_den (denMult_3, denCoeffs_3, denAlphas320_3) (by simp [denSpecs_list]))
  have hmah4 : logMahler ((listToPolyZ denCoeffs_4).comp Tpoly) ≤ (denMahlerHi_4 : ℝ) / S_REAL :=
    logMahler_den_le_of_lb hdNe4
      (fun _ hw => checkDenFactorQuarters320_sound denQ0_ok_4 denQ1_ok_4 denQ2_ok_4 denQ3_ok_4 denH0_ok_4 denH1_ok_4 denFactor320_ok_4 hw)
      denMahlerHi_ok_4 (hpt_den (denMult_4, denCoeffs_4, denAlphas320_4) (by simp [denSpecs_list]))
  have hmah_tot : docheMahler densPoly ≤ (mahlerUb52_cert : ℝ) / S_REAL := by
    unfold docheMahler
    rw [← hD_eq]
    simp only [densPoly, denSpecs_list, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hDpos : (0 : ℝ) < (D_cert : ℝ) := by unfold D_cert; norm_num
    rw [div_le_iff₀ hDpos]
    have hsum_le : (denMult_0 : ℝ) * logMahler ((listToPolyZ denCoeffs_0).comp Tpoly) + (denMult_1 : ℝ) * logMahler ((listToPolyZ denCoeffs_1).comp Tpoly) + (denMult_2 : ℝ) * logMahler ((listToPolyZ denCoeffs_2).comp Tpoly) + (denMult_3 : ℝ) * logMahler ((listToPolyZ denCoeffs_3).comp Tpoly) + (denMult_4 : ℝ) * logMahler ((listToPolyZ denCoeffs_4).comp Tpoly) ≤
        ((denMult_0 : ℝ) * (denMahlerHi_0 : ℝ) + (denMult_1 : ℝ) * (denMahlerHi_1 : ℝ) + (denMult_2 : ℝ) * (denMahlerHi_2 : ℝ) + (denMult_3 : ℝ) * (denMahlerHi_3 : ℝ) + (denMult_4 : ℝ) * (denMahlerHi_4 : ℝ)) / S_REAL := by
      have hm0 := mul_le_mul_of_nonneg_left hmah0 (Nat.cast_nonneg denMult_0)
      have hm1 := mul_le_mul_of_nonneg_left hmah1 (Nat.cast_nonneg denMult_1)
      have hm2 := mul_le_mul_of_nonneg_left hmah2 (Nat.cast_nonneg denMult_2)
      have hm3 := mul_le_mul_of_nonneg_left hmah3 (Nat.cast_nonneg denMult_3)
      have hm4 := mul_le_mul_of_nonneg_left hmah4 (Nat.cast_nonneg denMult_4)
      ring_nf at hm0 hm1 hm2 hm3 hm4 ⊢; linarith
    have hnum_le : ((denMult_0 : ℝ) * (denMahlerHi_0 : ℝ) + (denMult_1 : ℝ) * (denMahlerHi_1 : ℝ) + (denMult_2 : ℝ) * (denMahlerHi_2 : ℝ) + (denMult_3 : ℝ) * (denMahlerHi_3 : ℝ) + (denMult_4 : ℝ) * (denMahlerHi_4 : ℝ)) / S_REAL ≤ (mahlerUb52_cert : ℝ) / S_REAL * (D_cert : ℝ) := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ S_REAL_pos.le
      unfold denMult_0 denMahlerHi_0 denMult_1 denMahlerHi_1 denMult_2 denMahlerHi_2 denMult_3 denMahlerHi_3 denMult_4 denMahlerHi_4 mahlerUb52_cert D_cert; norm_num
    linarith
  have hdoche_le : docheBound Q_cert densPoly numsPoly ≤ c82aUbTarget := by
    unfold docheBound c82aUbTarget
    have htot : (mahlerUb52_cert : ℝ) / S_REAL + (posIntUb52_v2_cert : ℝ) / S_REAL ≤ (157420511 : ℝ) / (625000000 : ℝ) := by
      rw [S_REAL_eq]; unfold mahlerUb52_cert posIntUb52_v2_cert; norm_num
    linarith
  have : Fact (Nat.Prime PRIME_P_cert) := ⟨by unfold PRIME_P_cert; norm_num⟩
  have hcop : ∀ p ∈ numsPoly, ∀ q ∈ densPoly, ∃ (u v : Polynomial ℤ) (c : ℤ), c ≠ 0 ∧ u * p.2 + v * q.2 = Polynomial.C c := by
    intro p hp q hq
    simp only [numsPoly, numSpecs_list, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hp
    simp only [densPoly, denSpecs_list, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_0_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_0_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_0_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_0_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_0_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_1_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_1_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_1_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_1_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_1_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_2_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_2_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_2_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_2_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_2_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_3_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_3_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_3_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_3_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_3_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_4_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_4_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_4_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_4_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_4_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_5_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_5_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_5_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_5_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_5_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_6_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_6_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_6_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_6_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_6_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_7_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_7_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_7_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_7_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_7_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_8_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_8_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_8_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_8_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_8_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_9_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_9_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_9_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_9_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_9_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_10_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_10_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_10_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_10_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_10_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_11_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_11_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_11_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_11_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_11_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_12_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_12_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_12_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_12_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_12_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_13_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_13_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_13_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_13_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_13_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_14_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_14_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_14_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_14_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_14_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_15_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_15_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_15_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_15_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_15_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_16_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_16_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_16_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_16_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_16_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_17_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_17_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_17_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_17_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_17_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_18_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_18_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_18_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_18_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_18_4
    · rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact coprime_of_checkBezoutMod hdM0 bezoutMod_ok_19_0
      · exact coprime_of_checkBezoutMod hdM1 bezoutMod_ok_19_1
      · exact coprime_of_checkBezoutMod hdM2 bezoutMod_ok_19_2
      · exact coprime_of_checkBezoutMod hdM3 bezoutMod_ok_19_3
      · exact coprime_of_checkBezoutMod hdM4 bezoutMod_ok_19_4
  have hQ_pos : 0 < Q_cert := by unfold Q_cert; omega
  have hdens_ok : ∀ p ∈ densPoly, 0 < p.1 ∧ p.2.Monic ∧ 0 < p.2.natDegree := by
    intro p hp; simp only [densPoly, denSpecs_list, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by unfold denMult_0; omega, hdM0, by rw [hdDeg0]; unfold denDeg_0; omega⟩
    · exact ⟨by unfold denMult_1; omega, hdM1, by rw [hdDeg1]; unfold denDeg_1; omega⟩
    · exact ⟨by unfold denMult_2; omega, hdM2, by rw [hdDeg2]; unfold denDeg_2; omega⟩
    · exact ⟨by unfold denMult_3; omega, hdM3, by rw [hdDeg3]; unfold denDeg_3; omega⟩
    · exact ⟨by unfold denMult_4; omega, hdM4, by rw [hdDeg4]; unfold denDeg_4; omega⟩
  have hnums_ok : ∀ p ∈ numsPoly, 0 < p.1 ∧ p.2 ≠ 0 ∧ 0 < p.2.natDegree := by
    intro p hp; simp only [numsPoly, numSpecs_list, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  have hD_pos : 0 < totalDenDeg densPoly := by rw [← hD_eq]; unfold D_cert; omega
  have hdeg_lt : totalNumDeg numsPoly < Q_cert * totalDenDeg densPoly := by
    rw [← hD_eq]
    simp only [numsPoly, numSpecs_list, totalNumDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hnDeg0, hnDeg1, hnDeg2, hnDeg3, hnDeg4, hnDeg5, hnDeg6, hnDeg7, hnDeg8, hnDeg9, hnDeg10, hnDeg11, hnDeg12, hnDeg13, hnDeg14, hnDeg15, hnDeg16, hnDeg17, hnDeg18, hnDeg19]
    decide
  exact doche_upper_bound_infinite hQ_pos hdens_ok hD_pos hnums_ok hdeg_lt hcop hdoche_le ε hε

end ZhangZagierC82aUB
