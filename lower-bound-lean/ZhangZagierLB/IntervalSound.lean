module

public import ZhangZagierLB.FixedPointSound
import ZhangZagierLB.DiscriminantNorthcott


@[expose] public section

namespace ZhangZagierC82a

def FpInterval.contains (u : FpInterval) (x : ℝ) : Prop :=
  (u.lo : ℝ) / S_REAL ≤ x ∧ x ≤ (u.hi : ℝ) / S_REAL

theorem FpInterval.point_contains (x : Int) :
    (FpInterval.point x).contains ((x : ℝ) / S_REAL) := ⟨le_rfl, le_rfl⟩

theorem FpInterval.ball_contains {x : ℝ} {c r : Int}
    (h : |x - (c : ℝ) / S_REAL| ≤ (r : ℝ) / S_REAL) :
    (FpInterval.ball c r).contains x := by
  rcases abs_le.mp h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩ <;> simp only [FpInterval.ball, Int.cast_sub, Int.cast_add, sub_div, add_div] <;> linarith

theorem FpInterval.add_contains {x y : ℝ} {u v : FpInterval}
    (hx : u.contains x) (hy : v.contains y) : (u.add v).contains (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [FpInterval.add, Int.cast_add, add_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem FpInterval.sub_contains {x y : ℝ} {u v : FpInterval}
    (hx : u.contains x) (hy : v.contains y) : (u.sub v).contains (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [FpInterval.sub, Int.cast_sub, sub_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem FpInterval.neg_contains {x : ℝ} {u : FpInterval}
    (hx : u.contains x) : u.neg.contains (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [FpInterval.neg, Int.cast_neg, neg_div] <;> linarith [hx.1, hx.2]

theorem FpInterval.maxAbs_sound {x : ℝ} {u : FpInterval} (hx : u.contains x) :
    |x| ≤ (u.maxAbs : ℝ) / S_REAL := by
  have hS := S_REAL_pos
  have hlo : -((u.lo.natAbs : ℝ)) ≤ (u.lo : ℝ) := by rw [natAbs_cast_real]; exact neg_abs_le _
  have hhi : (u.hi : ℝ) ≤ (u.hi.natAbs : ℝ) := by rw [natAbs_cast_real]; exact le_abs_self _
  have hmL : (u.lo.natAbs : ℝ) ≤ (max u.lo.natAbs u.hi.natAbs : Nat) := by exact_mod_cast le_max_left _ _
  have hmR : (u.hi.natAbs : ℝ) ≤ (max u.lo.natAbs u.hi.natAbs : Nat) := by exact_mod_cast le_max_right _ _
  have hcast : (u.maxAbs : ℝ) = ((max u.lo.natAbs u.hi.natAbs : Nat) : ℝ) := by
    simp [FpInterval.maxAbs]
  rw [hcast, abs_le]
  constructor
  · have h1 : -(((max u.lo.natAbs u.hi.natAbs : Nat) : ℝ) / S_REAL) ≤ (u.lo : ℝ) / S_REAL := by
      rw [← neg_div, div_le_div_iff_of_pos_right hS]; linarith
    linarith [hx.1]
  · have h2 : (u.hi : ℝ) / S_REAL ≤ ((max u.lo.natAbs u.hi.natAbs : Nat) : ℝ) / S_REAL := by
      rw [div_le_div_iff_of_pos_right hS]; linarith
    linarith [hx.2]

private theorem bilinear_box_bounds {x y a₁ b₁ a₂ b₂ : ℝ}
    (hx : a₁ ≤ x ∧ x ≤ b₁) (hy : a₂ ≤ y ∧ y ≤ b₂) :
    min (min (a₁ * a₂) (a₁ * b₂)) (min (b₁ * a₂) (b₁ * b₂)) ≤ x * y ∧
    x * y ≤ max (max (a₁ * a₂) (a₁ * b₂)) (max (b₁ * a₂) (b₁ * b₂)) := by
  have hlinL : ∀ z : ℝ, min (a₁ * z) (b₁ * z) ≤ x * z ∧ x * z ≤ max (a₁ * z) (b₁ * z) := fun z => by
    rcases le_total 0 z with hz | hz
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hz),
        le_trans (mul_le_mul_of_nonneg_right hx.2 hz) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hz),
        le_trans (mul_le_mul_of_nonpos_right hx.1 hz) (le_max_left _ _)⟩
  have hlinR : ∀ w : ℝ, min (w * a₂) (w * b₂) ≤ w * y ∧ w * y ≤ max (w * a₂) (w * b₂) := fun w => by
    rcases le_total 0 w with hw | hw
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 hw),
        le_trans (mul_le_mul_of_nonneg_left hy.2 hw) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 hw),
        le_trans (mul_le_mul_of_nonpos_left hy.1 hw) (le_max_left _ _)⟩
  exact ⟨le_trans (min_le_min (hlinR a₁).1 (hlinR b₁).1) (hlinL y).1,
    le_trans (hlinL y).2 (max_le_max (hlinR a₁).2 (hlinR b₁).2)⟩

private theorem div_S_min (p q : ℝ) : min p q / S_REAL = min (p / S_REAL) (q / S_REAL) := by
  have hS := S_REAL_pos
  rcases le_total p q with h | h
  · rw [min_eq_left h, min_eq_left ((div_le_div_iff_of_pos_right hS).mpr h)]
  · rw [min_eq_right h, min_eq_right ((div_le_div_iff_of_pos_right hS).mpr h)]

private theorem div_S_max (p q : ℝ) : max p q / S_REAL = max (p / S_REAL) (q / S_REAL) := by
  have hS := S_REAL_pos
  rcases le_total p q with h | h
  · rw [max_eq_right h, max_eq_right ((div_le_div_iff_of_pos_right hS).mpr h)]
  · rw [max_eq_left h, max_eq_left ((div_le_div_iff_of_pos_right hS).mpr h)]

theorem FpInterval.mul_contains {x y : ℝ} {u v : FpInterval}
    (hx : u.contains x) (hy : v.contains y) : (u.mul v).contains (x * y) := by
  have hS := S_REAL_pos
  have hc := bilinear_box_bounds hx hy
  have hprod : ∀ p q : Int, ((p : ℝ) / S_REAL) * ((q : ℝ) / S_REAL) =
      ((p * q : Int) : ℝ) / S_REAL / S_REAL := fun p q => by push_cast; field_simp [hS.ne']
  rw [hprod, hprod, hprod, hprod] at hc
  let cmin : Int := min (min (u.lo * v.lo) (u.lo * v.hi)) (min (u.hi * v.lo) (u.hi * v.hi))
  let cmax : Int := max (max (u.lo * v.lo) (u.lo * v.hi)) (max (u.hi * v.lo) (u.hi * v.hi))
  constructor
  · have hfl := (div_le_div_iff_of_pos_right hS).mpr (divScaleFloor_le_real cmin)
    have hrew : (cmin : ℝ) / S_REAL / S_REAL =
        min (min (((u.lo * v.lo : Int) : ℝ) / S_REAL / S_REAL) (((u.lo * v.hi : Int) : ℝ) / S_REAL / S_REAL))
            (min (((u.hi * v.lo : Int) : ℝ) / S_REAL / S_REAL) (((u.hi * v.hi : Int) : ℝ) / S_REAL / S_REAL)) := by
      dsimp only [cmin]; push_cast; simp only [div_S_min]
    exact le_trans hfl (by simpa [hrew] using hc.1)
  · have hcl := (div_le_div_iff_of_pos_right hS).mpr (real_le_divScaleCeil cmax)
    have hrew : (cmax : ℝ) / S_REAL / S_REAL =
        max (max (((u.lo * v.lo : Int) : ℝ) / S_REAL / S_REAL) (((u.lo * v.hi : Int) : ℝ) / S_REAL / S_REAL))
            (max (((u.hi * v.lo : Int) : ℝ) / S_REAL / S_REAL) (((u.hi * v.hi : Int) : ℝ) / S_REAL / S_REAL)) := by
      dsimp only [cmax]; push_cast; simp only [div_S_max]
    exact le_trans (by simpa [hrew] using hc.2) hcl

theorem FpInterval.scaleNonneg_contains {c : Int} (hc : 0 ≤ c) {x : ℝ} {u : FpInterval}
    (hx : u.contains x) : (u.scaleNonneg c).contains (((c : ℝ) / S_REAL) * x) := by
  have hS := S_REAL_pos
  have hcR : (0 : ℝ) ≤ (c : ℝ) / S_REAL := div_nonneg (by exact_mod_cast hc) hS.le
  have hrew : ∀ z : Int, ((c * z : Int) : ℝ) / S_REAL / S_REAL =
      ((c : ℝ) / S_REAL) * ((z : ℝ) / S_REAL) := fun z => by push_cast; field_simp [hS.ne']
  constructor
  · exact le_trans ((div_le_div_iff_of_pos_right hS).mpr (divScaleFloor_le_real (c * u.lo)))
      (by rw [hrew]; exact mul_le_mul_of_nonneg_left hx.1 hcR)
  · exact le_trans (mul_le_mul_of_nonneg_left hx.2 hcR)
      (by rw [← hrew]; exact (div_le_div_iff_of_pos_right hS).mpr (real_le_divScaleCeil (c * u.hi)))

end ZhangZagierC82a
