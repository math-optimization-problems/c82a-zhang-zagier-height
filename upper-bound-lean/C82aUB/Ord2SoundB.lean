module

public import C82aUB.Ord2SoundA


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex


private theorem toC_coords_abs_le {x y : Int} {z : ℂ} {e : Nat}
    (hz : ‖z‖ = 1) (he : ‖toC (x, y) - z‖ ≤ (e : ℝ) / S_REAL) (he512 : e ≤ 512) :
    -(S_INT + 512) ≤ x ∧ x ≤ S_INT + 512 ∧ -(S_INT + 512) ≤ y ∧ y ≤ S_INT + 512 := by
  have hSpos := S_REAL_pos
  have hnorm : ‖toC (x, y)‖ ≤ 1 + (e : ℝ) / S_REAL := by
    have htri := norm_add_le (toC (x, y) - z) z
    simp only [sub_add_cancel] at htri; linarith
  have hnormS : ‖toC (x, y)‖ * S_REAL ≤ S_REAL + (e : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hnorm hSpos.le
    have h2 : (1 + (e : ℝ) / S_REAL) * S_REAL = S_REAL + (e : ℝ) := by field_simp [hSpos.ne']
    linarith
  have heR : (e : ℝ) ≤ 512 := by exact_mod_cast he512
  have hS : (S_INT : ℝ) = S_REAL := by unfold S_INT S_REAL S_NAT; norm_num
  have hxR : |(x : ℝ)| ≤ (S_INT : ℝ) + 512 := by
    have h1 : |(x : ℝ) / S_REAL| ≤ ‖toC (x, y)‖ := by simpa [toC] using Complex.abs_re_le_norm (toC (x, y))
    rw [abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos] at h1
    linarith
  have hyR : |(y : ℝ)| ≤ (S_INT : ℝ) + 512 := by
    have h1 : |(y : ℝ) / S_REAL| ≤ ‖toC (x, y)‖ := by simpa [toC] using Complex.abs_im_le_norm (toC (x, y))
    rw [abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos] at h1
    linarith
  have hxI : -(S_INT + 512) ≤ x ∧ x ≤ S_INT + 512 := by
    rcases abs_le.mp hxR with ⟨hl, hr⟩
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  have hyI : -(S_INT + 512) ≤ y ∧ y ≤ S_INT + 512 := by
    rcases abs_le.mp hyR with ⟨hl, hr⟩
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  exact ⟨hxI.1, hxI.2, hyI.1, hyI.2⟩

theorem zpowers_abs_le {k d : Nat} (hk : k < 2 ^ d) :
    let zp := buildZPowers52 k d
    let B := S_INT + 512
    (-B ≤ zp.z1x ∧ zp.z1x ≤ B) ∧ (-B ≤ zp.z1y ∧ zp.z1y ≤ B) ∧
    (-B ≤ zp.z2x ∧ zp.z2x ≤ B) ∧ (-B ≤ zp.z2y ∧ zp.z2y ≤ B) ∧
    (-B ≤ zp.z3x ∧ zp.z3x ≤ B) ∧ (-B ≤ zp.z3y ∧ zp.z3y ≤ B) ∧
    (-B ≤ zp.z4x ∧ zp.z4x ≤ B) ∧ (-B ≤ zp.z4y ∧ zp.z4y ≤ B) := by
  intro zp B
  rcases buildZPowers52_sound hk with ⟨he1, he2, he3, he4⟩
  set tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
  have hz1 : ‖circleMap (0 : ℂ) 1 tm‖ = 1 := by
    rw [circleMap, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_one, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  have hz2 : ‖(circleMap (0 : ℂ) 1 tm) ^ 2‖ = 1 := by rw [norm_pow, hz1, one_pow]
  have hz3 : ‖(circleMap (0 : ℂ) 1 tm) ^ 3‖ = 1 := by rw [norm_pow, hz1, one_pow]
  have hz4 : ‖(circleMap (0 : ℂ) 1 tm) ^ 4‖ = 1 := by rw [norm_pow, hz1, one_pow]
  have h1 := toC_coords_abs_le hz1 he1 (by show 64 ≤ 512; omega)
  have h2 := toC_coords_abs_le hz2 he2 (by show 132 ≤ 512; omega)
  have h3 := toC_coords_abs_le hz3 he3 (by show 200 ≤ 512; omega)
  have h4 := toC_coords_abs_le hz4 he4 (by show 268 ≤ 512; omega)
  exact ⟨⟨h1.1, h1.2.1⟩, ⟨h1.2.2.1, h1.2.2.2⟩, ⟨h2.1, h2.2.1⟩, ⟨h2.2.2.1, h2.2.2.2⟩,
    ⟨h3.1, h3.2.1⟩, ⟨h3.2.2.1, h3.2.2.2⟩, ⟨h4.1, h4.2.1⟩, ⟨h4.2.2.1, h4.2.2.2⟩⟩

theorem natAbs_sub_eq_absDiff (a c : Nat) :
    (if a ≥ c then a - c else c - a) = ((a : Int) - (c : Int)).natAbs := by
  split_ifs <;> omega

theorem pos_neg_divFloor_eq {p n d : Nat} (hd : 0 < d) :
    (if p ≥ n then Int.ofNat (((p - n) * S_NAT) / d)
     else -Int.ofNat (((n - p) * S_NAT + d - 1) / d)) =
    divFloorInt (((p : Int) - (n : Int)) * S_INT) d := by
  have hS : S_INT = Int.ofNat S_NAT := rfl
  rw [hS]
  unfold divFloorInt
  split_ifs with hge
  · have heq : ((p : Int) - (n : Int)) * Int.ofNat S_NAT = Int.ofNat ((p - n) * S_NAT) := by
      have hsub : (p : Int) - (n : Int) = ((p - n : Nat) : Int) := by omega
      rw [hsub]; simp only [Int.ofNat_eq_natCast, Nat.cast_mul]
    rw [heq]
  · have hpos : 0 < (n - p) * S_NAT := Nat.mul_pos (by omega) (by decide : 0 < S_NAT)
    set m := (n - p) * S_NAT - 1
    have heq : ((p : Int) - (n : Int)) * Int.ofNat S_NAT = Int.negSucc m := by
      rw [Int.negSucc_eq]
      have h1 : (p : Int) - (n : Int) = -((n - p : Nat) : Int) := by omega
      have h3 : m + 1 = (n - p) * S_NAT := by omega
      rw [h1, Int.neg_mul]
      have h4 : (((n - p) * S_NAT : Nat) : Int) = (m : Int) + 1 := by exact_mod_cast h3.symm
      simp only [Int.ofNat_eq_natCast, ← Nat.cast_mul, h4]
    rw [heq]; dsimp only
    have hdiv : m / d + 1 = ((n - p) * S_NAT + d - 1) / d := by
      have hm : (n - p) * S_NAT + d - 1 = m + d := by omega
      rw [hm, Nat.add_div_right m hd]
    rw [Int.negSucc_eq, ← hdiv]
    simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]

private lemma mulF_abs_le_8S {a b : Int} (ha1 : -(7 * S_INT) ≤ a) (ha2 : a ≤ 7 * S_INT)
    (hb1 : -(S_INT + 512) ≤ b) (hb2 : b ≤ S_INT + 512) :
    -(8 * S_INT) ≤ mulF a b ∧ mulF a b ≤ 8 * S_INT := by
  have hSval : S_INT = 4503599627370496 := rfl
  have hmf : mulF a b = (a * b) / S_INT := by unfold mulF S_INT S_NAT; cases a * b <;> rfl
  rw [hmf]
  have hSpos : (0 : Int) < S_INT := by decide
  have hlo : -(8 * S_INT * S_INT) ≤ a * b := by nlinarith [ha1, ha2, hb1, hb2, hSval]
  have hhi : a * b ≤ 8 * S_INT * S_INT := by nlinarith [ha1, ha2, hb1, hb2, hSval]
  constructor
  · have h1 := Int.ediv_le_ediv hSpos hlo
    have h2 : (-(8 * S_INT * S_INT)) / S_INT = -(8 * S_INT) := by
      rw [← Int.neg_mul, Int.mul_ediv_cancel _ hSpos.ne']
    linarith
  · have h1 := Int.ediv_le_ediv hSpos hhi
    rw [Int.mul_ediv_cancel _ hSpos.ne'] at h1; exact h1

theorem quad_shifted_eq {u v : Int} (hu : u.natAbs ≤ 6 * S_NAT) (hv : v.natAbs ≤ 8 * S_NAT)
    {z1xi z1yi z2xi z2yi z3xi z3yi z4xi z4yi : Int}
    (hz1x : -(S_INT + 512) ≤ z1xi ∧ z1xi ≤ S_INT + 512)
    (hz1y : -(S_INT + 512) ≤ z1yi ∧ z1yi ≤ S_INT + 512)
    (hz2x : -(S_INT + 512) ≤ z2xi ∧ z2xi ≤ S_INT + 512)
    (hz2y : -(S_INT + 512) ≤ z2yi ∧ z2yi ≤ S_INT + 512)
    (hz3x : -(S_INT + 512) ≤ z3xi ∧ z3xi ≤ S_INT + 512)
    (hz3y : -(S_INT + 512) ≤ z3yi ∧ z3yi ≤ S_INT + 512)
    (hz4x : -(S_INT + 512) ≤ z4xi ∧ z4xi ≤ S_INT + 512)
    (hz4y : -(S_INT + 512) ≤ z4yi ∧ z4yi ≤ S_INT + 512) :
    let q := mkQFactorNat (u, v)
    let omU := S_INT - u
    let z1x := (z1xi + TWO_S_INT).toNat
    let z1y := (z1yi + TWO_S_INT).toNat
    let z2x := (z2xi + TWO_S_INT).toNat
    let z2y := (z2yi + TWO_S_INT).toNat
    let z3x := (z3xi + TWO_S_INT).toNat
    let z3y := (z3yi + TWO_S_INT).toNat
    let z4x := (z4xi + TWO_S_INT).toNat
    let z4y := (z4yi + TWO_S_INT).toNat
    let ux := (q.uOff * z1x) / S_NAT + MUL_BASE - 2 * q.uOff - U_MULT * z1x
    let uy := (q.uOff * z1y) / S_NAT + MUL_BASE - 2 * q.uOff - U_MULT * z1y
    let ox := (q.omOff * z2x) / S_NAT + MUL_BASE - 2 * q.omOff - U_MULT * z2x
    let oy := (q.omOff * z2y) / S_NAT + MUL_BASE - 2 * q.omOff - U_MULT * z2y
    let f0x := q.vOff + ux + ox + z4x + FOUR_S_NAT - 2 * z3x
    let f0y := V_OFF + uy + oy + z4y + FOUR_S_NAT - 2 * z3y
    let g1x := uy + 2 * oy + 4 * z4y + 24 * S_NAT - 6 * z3y
    let g1y := ux + 2 * ox + 4 * z4x + 24 * S_NAT - 6 * z3x
    let g2x := ux + 4 * ox + 16 * z4x + 72 * S_NAT - 18 * z3x
    let g2y := uy + 4 * oy + 16 * z4y + 72 * S_NAT - 18 * z3y
    let f0xi := v + mulF u z1xi + mulF omU z2xi - 2 * z3xi + z4xi
    let f0yi := mulF u z1yi + mulF omU z2yi - 2 * z3yi + z4yi
    let f1xi := -(mulF u z1yi + 2 * mulF omU z2yi - 6 * z3yi + 4 * z4yi)
    let f1yi := mulF u z1xi + 2 * mulF omU z2xi - 6 * z3xi + 4 * z4xi
    let f2xi := -(mulF u z1xi + 4 * mulF omU z2xi - 18 * z3xi + 16 * z4xi)
    let f2yi := -(mulF u z1yi + 4 * mulF omU z2yi - 18 * z3yi + 16 * z4yi)
    ((f0x : Int) - F0_OFF = f0xi) ∧ ((f0y : Int) - F0_OFF = f0yi) ∧
    ((F1_OFF : Int) - g1x = f1xi) ∧ ((g1y : Int) - F1_OFF = f1yi) ∧
    ((F2_OFF : Int) - g2x = f2xi) ∧ ((F2_OFF : Int) - g2y = f2yi) ∧
    ((g1y * f0y + g1x * F0_OFF + f0x * F1_OFF : Nat) : Int) -
      ((g1x * f0x + g1y * F0_OFF + f0y * F1_OFF : Nat) : Int) = f1xi * f0xi + f1yi * f0yi ∧
    ((g1y * f0x + g1x * f0y + F01_C2 : Nat) : Int) -
      (((g1y + g1x) * F0_OFF + (f0x + f0y) * F1_OFF : Nat) : Int) = f1yi * f0xi - f1xi * f0yi ∧
    (((g2x + g2y) * F0_OFF + (f0x + f0y) * F2_OFF : Nat) : Int) -
      ((g2x * f0x + g2y * f0y + F02_C2 : Nat) : Int) = f2xi * f0xi + f2yi * f0yi := by
  intro q omU z1x z1y z2x z2y z3x z3y z4x z4y ux uy ox oy f0x f0y g1x g1y g2x g2y
    f0xi f0yi f1xi f1yi f2xi f2yi
  have hSval : S_INT = 4503599627370496 := rfl
  have hSnat : S_NAT = 4503599627370496 := rfl
  have h2S : TWO_S_INT = 2 * S_INT := by decide
  have h4S : (FOUR_S_NAT : Int) = 4 * S_INT := by decide
  have hU8 : (U_OFF : Int) = 8 * S_INT := by decide
  have hV10 : (V_OFF : Int) = 10 * S_INT := by decide
  have hF0 : (F0_OFF : Int) = 28 * S_INT := by decide
  have hF1 : (F1_OFF : Int) = 44 * S_INT := by decide
  have hF2 : (F2_OFF : Int) = 108 * S_INT := by decide
  have hC1 : (F01_C2 : Int) = 2 * (F1_OFF : Int) * (F0_OFF : Int) := by decide
  have hC2 : (F02_C2 : Int) = 2 * (F2_OFF : Int) * (F0_OFF : Int) := by decide
  have hu7 : -(7 * S_INT) ≤ u ∧ u ≤ 7 * S_INT := by omega
  have hom7 : -(7 * S_INT) ≤ omU ∧ omU ≤ 7 * S_INT := by dsimp only [omU]; omega
  have hv8 : -(8 * S_INT) ≤ v ∧ v ≤ 8 * S_INT := by omega
  have hux : (ux : Int) = mulF u z1xi + U_OFF := shifted_mulF_eq hu7 hz1x
  have huy : (uy : Int) = mulF u z1yi + U_OFF := shifted_mulF_eq hu7 hz1y
  have hox : (ox : Int) = mulF omU z2xi + U_OFF := shifted_mulF_eq hom7 hz2x
  have hoy : (oy : Int) = mulF omU z2yi + U_OFF := shifted_mulF_eq hom7 hz2y
  have hvOff : (q.vOff : Int) = v + V_OFF := by
    dsimp only [q, mkQFactorNat]; simp only [Int.ofNat_eq_natCast]
    exact Int.toNat_of_nonneg (by omega)
  have hz3xI : (z3x : Int) = z3xi + 2 * S_INT := by dsimp only [z3x]; rw [h2S]; exact Int.toNat_of_nonneg (by omega)
  have hz3yI : (z3y : Int) = z3yi + 2 * S_INT := by dsimp only [z3y]; rw [h2S]; exact Int.toNat_of_nonneg (by omega)
  have hz4xI : (z4x : Int) = z4xi + 2 * S_INT := by dsimp only [z4x]; rw [h2S]; exact Int.toNat_of_nonneg (by omega)
  have hz4yI : (z4y : Int) = z4yi + 2 * S_INT := by dsimp only [z4y]; rw [h2S]; exact Int.toNat_of_nonneg (by omega)
  have huxb := mulF_abs_le_8S hu7.1 hu7.2 hz1x.1 hz1x.2
  have huyb := mulF_abs_le_8S hu7.1 hu7.2 hz1y.1 hz1y.2
  have hoxb := mulF_abs_le_8S hom7.1 hom7.2 hz2x.1 hz2x.2
  have hoyb := mulF_abs_le_8S hom7.1 hom7.2 hz2y.1 hz2y.2
  have hf0x : (f0x : Int) - F0_OFF = f0xi := by
    dsimp only [f0x, f0xi]
    have hle : 2 * z3x ≤ q.vOff + ux + ox + z4x + FOUR_S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  have hf0y : (f0y : Int) - F0_OFF = f0yi := by
    dsimp only [f0y, f0yi]
    have hle : 2 * z3y ≤ V_OFF + uy + oy + z4y + FOUR_S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  have hg1x : (F1_OFF : Int) - g1x = f1xi := by
    dsimp only [g1x, f1xi]
    have hle : 6 * z3y ≤ uy + 2 * oy + 4 * z4y + 24 * S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  have hg1y : (g1y : Int) - F1_OFF = f1yi := by
    dsimp only [g1y, f1yi]
    have hle : 6 * z3x ≤ ux + 2 * ox + 4 * z4x + 24 * S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  have hg2x : (F2_OFF : Int) - g2x = f2xi := by
    dsimp only [g2x, f2xi]
    have hle : 18 * z3x ≤ ux + 4 * ox + 16 * z4x + 72 * S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  have hg2y : (F2_OFF : Int) - g2y = f2yi := by
    dsimp only [g2y, f2yi]
    have hle : 18 * z3y ≤ uy + 4 * oy + 16 * z4y + 72 * S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  refine ⟨hf0x, hf0y, hg1x, hg1y, hg2x, hg2y, ?_, ?_, ?_⟩
  · push_cast; rw [← hf0x, ← hf0y, ← hg1x, ← hg1y]; ring
  · push_cast; rw [← hf0x, ← hf0y, ← hg1x, ← hg1y, hC1]; ring
  · push_cast; rw [← hf0x, ← hf0y, ← hg2x, ← hg2y, hC2]; ring

theorem lin_shifted_eq {a : Int} (ha : a.natAbs ≤ 6 * S_NAT)
    {z1xi z1yi z2xi z2yi : Int}
    (hz1x : -(S_INT + 512) ≤ z1xi ∧ z1xi ≤ S_INT + 512)
    (hz1y : -(S_INT + 512) ≤ z1yi ∧ z1yi ≤ S_INT + 512)
    (hz2x : -(S_INT + 512) ≤ z2xi ∧ z2xi ≤ S_INT + 512)
    (hz2y : -(S_INT + 512) ≤ z2yi ∧ z2yi ≤ S_INT + 512) :
    let aOff := (a + Int.ofNat A_OFF).toNat
    let z1x := (z1xi + TWO_S_INT).toNat
    let z1y := (z1yi + TWO_S_INT).toNat
    let z2x := (z2xi + TWO_S_INT).toNat
    let z2y := (z2yi + TWO_S_INT).toNat
    let f0x := aOff + z1x + FOUR_S_NAT - z2x
    let f0y := A_OFF + z1y + FOUR_S_NAT - z2y
    let g1x := z1y + 8 * S_NAT - 2 * z2y
    let g1y := z1x + 8 * S_NAT - 2 * z2x
    let g2x := z1x + 16 * S_NAT - 4 * z2x
    let g2y := z1y + 16 * S_NAT - 4 * z2y
    let f0xi := a + z1xi - z2xi
    let f0yi := z1yi - z2yi
    let f1xi := -(z1yi - 2 * z2yi)
    let f1yi := z1xi - 2 * z2xi
    let f2xi := -(z1xi - 4 * z2xi)
    let f2yi := -(z1yi - 4 * z2yi)
    ((f0x : Int) - LIN_F0_OFF = f0xi) ∧ ((f0y : Int) - LIN_F0_OFF = f0yi) ∧
    ((LIN_F1_OFF : Int) - g1x = f1xi) ∧ ((g1y : Int) - LIN_F1_OFF = f1yi) ∧
    ((LIN_F2_OFF : Int) - g2x = f2xi) ∧ ((LIN_F2_OFF : Int) - g2y = f2yi) ∧
    ((g1y * f0y + g1x * LIN_F0_OFF + f0x * LIN_F1_OFF : Nat) : Int) -
      ((g1x * f0x + g1y * LIN_F0_OFF + f0y * LIN_F1_OFF : Nat) : Int) = f1xi * f0xi + f1yi * f0yi ∧
    ((g1y * f0x + g1x * f0y + LIN_F01_C2 : Nat) : Int) -
      (((g1y + g1x) * LIN_F0_OFF + (f0x + f0y) * LIN_F1_OFF : Nat) : Int) = f1yi * f0xi - f1xi * f0yi ∧
    (((g2x + g2y) * LIN_F0_OFF + (f0x + f0y) * LIN_F2_OFF : Nat) : Int) -
      ((g2x * f0x + g2y * f0y + LIN_F02_C2 : Nat) : Int) = f2xi * f0xi + f2yi * f0yi := by
  intro aOff z1x z1y z2x z2y f0x f0y g1x g1y g2x g2y f0xi f0yi f1xi f1yi f2xi f2yi
  have hSval : S_INT = 4503599627370496 := rfl
  have hSnat : S_NAT = 4503599627370496 := rfl
  have h2S : TWO_S_INT = 2 * S_INT := by decide
  have h4S : (FOUR_S_NAT : Int) = 4 * S_INT := by decide
  have hA8 : (A_OFF : Int) = 8 * S_INT := by decide
  have hLF0 : (LIN_F0_OFF : Int) = 12 * S_INT := by decide
  have hLF1 : (LIN_F1_OFF : Int) = 6 * S_INT := by decide
  have hLF2 : (LIN_F2_OFF : Int) = 10 * S_INT := by decide
  have hLC1 : (LIN_F01_C2 : Int) = 2 * (LIN_F1_OFF : Int) * (LIN_F0_OFF : Int) := by decide
  have hLC2 : (LIN_F02_C2 : Int) = 2 * (LIN_F2_OFF : Int) * (LIN_F0_OFF : Int) := by decide
  have haOff : (aOff : Int) = a + A_OFF := by
    dsimp only [aOff]; simp only [Int.ofNat_eq_natCast]; exact Int.toNat_of_nonneg (by omega)
  have hz1xI : (z1x : Int) = z1xi + 2 * S_INT := by dsimp only [z1x]; rw [h2S]; exact Int.toNat_of_nonneg (by omega)
  have hz1yI : (z1y : Int) = z1yi + 2 * S_INT := by dsimp only [z1y]; rw [h2S]; exact Int.toNat_of_nonneg (by omega)
  have hz2xI : (z2x : Int) = z2xi + 2 * S_INT := by dsimp only [z2x]; rw [h2S]; exact Int.toNat_of_nonneg (by omega)
  have hz2yI : (z2y : Int) = z2yi + 2 * S_INT := by dsimp only [z2y]; rw [h2S]; exact Int.toNat_of_nonneg (by omega)
  have hf0x : (f0x : Int) - LIN_F0_OFF = f0xi := by
    dsimp only [f0x, f0xi]; have hle : z2x ≤ aOff + z1x + FOUR_S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  have hf0y : (f0y : Int) - LIN_F0_OFF = f0yi := by
    dsimp only [f0y, f0yi]; have hle : z2y ≤ A_OFF + z1y + FOUR_S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  have hg1x : (LIN_F1_OFF : Int) - g1x = f1xi := by
    dsimp only [g1x, f1xi]; have hle : 2 * z2y ≤ z1y + 8 * S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  have hg1y : (g1y : Int) - LIN_F1_OFF = f1yi := by
    dsimp only [g1y, f1yi]; have hle : 2 * z2x ≤ z1x + 8 * S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  have hg2x : (LIN_F2_OFF : Int) - g2x = f2xi := by
    dsimp only [g2x, f2xi]; have hle : 4 * z2x ≤ z1x + 16 * S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  have hg2y : (LIN_F2_OFF : Int) - g2y = f2yi := by
    dsimp only [g2y, f2yi]; have hle : 4 * z2y ≤ z1y + 16 * S_NAT := by omega
    rw [Nat.cast_sub hle]; push_cast; omega
  refine ⟨hf0x, hf0y, hg1x, hg1y, hg2x, hg2y, ?_, ?_, ?_⟩
  · push_cast; rw [← hf0x, ← hf0y, ← hg1x, ← hg1y]; ring
  · push_cast; rw [← hf0x, ← hf0y, ← hg1x, ← hg1y, hLC1]; ring
  · push_cast; rw [← hf0x, ← hf0y, ← hg2x, ← hg2y, hLC2]; ring


theorem norm_toC_sq_eq (x y : Int) :
    ‖toC (x, y)‖ ^ 2 = ((x.natAbs * x.natAbs + y.natAbs * y.natAbs : Nat) : ℝ) / S_REAL ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, toC_re, toC_im]
  have hx : ((x.natAbs : ℝ)) ^ 2 = (x : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  have hy : ((y.natAbs : ℝ)) ^ 2 = (y : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  simp only [Nat.cast_add, Nat.cast_mul]
  have h1 : (x : ℝ) / S_REAL * ((x : ℝ) / S_REAL) + (y : ℝ) / S_REAL * ((y : ℝ) / S_REAL) =
      ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / S_REAL ^ 2 := by ring
  have h2 : ((x.natAbs : ℝ) * (x.natAbs : ℝ) + (y.natAbs : ℝ) * (y.natAbs : ℝ)) / S_REAL ^ 2 =
      ((x.natAbs : ℝ) ^ 2 + (y.natAbs : ℝ) ^ 2) / S_REAL ^ 2 := by ring
  rw [h1, h2, hx, hy]

theorem a0Norm_div_S_le_norm_toC (x y : Int) :
    let ax := x.natAbs
    let ay := y.natAbs
    (((12 * (if ax ≥ ay then ax else ay) + 5 * (if ax ≥ ay then ay else ax)) / 13 : Nat) : ℝ) / S_REAL ≤
      ‖toC (x, y)‖ := by
  intro ax ay
  have hSpos := S_REAL_pos
  have hp := pyth_5_12_13_le_norm (toC (x, y))
  have hre : |(toC (x, y)).re| = (ax : ℝ) / S_REAL := by
    rw [toC_re, abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have him : |(toC (x, y)).im| = (ay : ℝ) / S_REAL := by
    rw [toC_im, abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hre, him] at hp
  set M : Nat := if ax ≥ ay then ax else ay
  set m : Nat := if ax ≥ ay then ay else ax
  have hmax : max ((ax : ℝ) / S_REAL) ((ay : ℝ) / S_REAL) = (M : ℝ) / S_REAL := by
    dsimp only [M]; split_ifs with h
    · exact max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) hSpos.le)
    · exact max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast (show ax ≤ ay by omega)) hSpos.le)
  have hmin : min ((ax : ℝ) / S_REAL) ((ay : ℝ) / S_REAL) = (m : ℝ) / S_REAL := by
    dsimp only [m]; split_ifs with h
    · exact min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) hSpos.le)
    · exact min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast (show ax ≤ ay by omega)) hSpos.le)
  rw [hmax, hmin] at hp
  have hfl : (((12 * M + 5 * m) / 13 : Nat) : ℝ) * 13 ≤ (12 * (M : ℝ) + 5 * (m : ℝ)) := by
    have hR : ((((12 * M + 5 * m) / 13) * 13 : Nat) : ℝ) ≤ ((12 * M + 5 * m : Nat) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (12 * M + 5 * m) 13
    push_cast at hR; exact hR
  have hle : (((12 * M + 5 * m) / 13 : Nat) : ℝ) / S_REAL ≤
      (12 * ((M : ℝ) / S_REAL) + 5 * ((m : ℝ) / S_REAL)) / 13 := by
    have h1 := div_le_div_of_nonneg_right hfl (by positivity : (0 : ℝ) ≤ 13 * S_REAL)
    have hL : (((12 * M + 5 * m) / 13 : Nat) : ℝ) * 13 / (13 * S_REAL) =
        (((12 * M + 5 * m) / 13 : Nat) : ℝ) / S_REAL := by field_simp [hSpos.ne']
    have hR : (12 * (M : ℝ) + 5 * (m : ℝ)) / (13 * S_REAL) =
        (12 * ((M : ℝ) / S_REAL) + 5 * ((m : ℝ) / S_REAL)) / 13 := by ring
    linarith
  exact le_trans hle hp

theorem norm_toC_le_alpha_max_beta_min (x y : Int) :
    let ax := x.natAbs
    let ay := y.natAbs
    ‖toC (x, y)‖ ≤ (((if ax ≥ ay then ax + (ay + 1) / 2 else ay + (ax + 1) / 2 : Nat) : ℝ)) / S_REAL := by
  intro ax ay
  have hSpos := S_REAL_pos
  have hp := norm_le_alpha_max_beta_min (toC (x, y))
  have hre : |(toC (x, y)).re| = (ax : ℝ) / S_REAL := by
    rw [toC_re, abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have him : |(toC (x, y)).im| = (ay : ℝ) / S_REAL := by
    rw [toC_im, abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hre, him] at hp
  have hhalf : ∀ n : Nat, (n : ℝ) / 2 ≤ (((n + 1) / 2 : Nat) : ℝ) := by
    intro n; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show n ≤ (n + 1) / 2 * 2 by omega)
  split_ifs with h
  · have hmx : max ((ax : ℝ) / S_REAL) ((ay : ℝ) / S_REAL) = (ax : ℝ) / S_REAL :=
      max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) hSpos.le)
    have hmn : min ((ax : ℝ) / S_REAL) ((ay : ℝ) / S_REAL) = (ay : ℝ) / S_REAL :=
      min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) hSpos.le)
    rw [hmx, hmn] at hp
    have h1 := div_le_div_of_nonneg_right (hhalf ay) hSpos.le
    push_cast; rw [add_div]; linarith [show (ay : ℝ) / S_REAL / 2 = (ay : ℝ) / 2 / S_REAL by ring]
  · have hle : ax ≤ ay := by omega
    have hmx : max ((ax : ℝ) / S_REAL) ((ay : ℝ) / S_REAL) = (ay : ℝ) / S_REAL :=
      max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hle) hSpos.le)
    have hmn : min ((ax : ℝ) / S_REAL) ((ay : ℝ) / S_REAL) = (ax : ℝ) / S_REAL :=
      min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) hSpos.le)
    rw [hmx, hmn] at hp
    have h1 := div_le_div_of_nonneg_right (hhalf ax) hSpos.le
    push_cast; rw [add_div]; linarith [show (ax : ℝ) / S_REAL / 2 = (ax : ℝ) / 2 / S_REAL by ring]

theorem nat_le_ceil_mul {a b : Nat} (hb : 0 < b) : a ≤ ((a + b - 1) / b) * b := by
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hlt := Nat.mod_lt (a + b - 1) hb
  have hcm := Nat.mul_comm b ((a + b - 1) / b)
  omega

theorem factor_o1_step {fval : ℂ} {f0x f0y f1x f1y : Int} {errNum rHi : Nat} {r s : ℝ}
    (hs : |s| ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hrHi_lt : rHi < S_NAT)
    (happrox : ‖fval - (toC (f0x, f0y) + (s : ℂ) * toC (f1x, f1y))‖ ≤ (errNum : ℝ) / S_REAL)
    (ha0_pos : 0 < (12 * (if f0x.natAbs ≥ f0y.natAbs then f0x.natAbs else f0y.natAbs) +
      5 * (if f0x.natAbs ≥ f0y.natAbs then f0y.natAbs else f0x.natAbs)) / 13)
    (hrho_lt :
      let a0Norm := (12 * (if f0x.natAbs ≥ f0y.natAbs then f0x.natAbs else f0y.natAbs) +
        5 * (if f0x.natAbs ≥ f0y.natAbs then f0y.natAbs else f0x.natAbs)) / 13
      let f1N := if f1x.natAbs ≥ f1y.natAbs then f1x.natAbs + (f1y.natAbs + 1) / 2
                 else f1y.natAbs + (f1x.natAbs + 1) / 2
      let eU := (errNum * S_NAT + a0Norm - 1) / a0Norm
      (f1N * rHi + a0Norm - 1) / a0Norm + eU + 4 < RHO_MAX) :
    let ax := f0x.natAbs
    let ay := f0y.natAbs
    let nsq := ax * ax + ay * ay
    let a0Norm := (12 * (if ax ≥ ay then ax else ay) + 5 * (if ax ≥ ay then ay else ax)) / 13
    let f1N := if f1x.natAbs ≥ f1y.natAbs then f1x.natAbs + (f1y.natAbs + 1) / 2
               else f1y.natAbs + (f1x.natAbs + 1) / 2
    let eU := (errNum * S_NAT + a0Norm - 1) / a0Norm
    let rho := (f1N * rHi + a0Norm - 1) / a0Norm + eU + 4
    let dl := (rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho)) + eU + 4
    let q1x := divFloorInt ((f1x * f0x + f1y * f0y) * S_INT) nsq
    fval ≠ 0 ∧
    |Real.log ‖fval‖ - ((1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2) + ((q1x : ℝ) / S_REAL) * s)| ≤
      (dl : ℝ) / S_REAL ∧
    |Real.log ‖fval‖ - (1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2)| ≤
      ((dl + rho : Nat) : ℝ) / S_REAL := by
  intro ax ay nsq a0Norm f1N eU rho dl q1x
  have hSpos := S_REAL_pos
  have ha0_le : (a0Norm : ℝ) / S_REAL ≤ ‖toC (f0x, f0y)‖ := a0Norm_div_S_le_norm_toC f0x f0y
  have ha0R_pos : (0 : ℝ) < (a0Norm : ℝ) := Nat.cast_pos.mpr ha0_pos
  have hf0_pos : 0 < ‖toC (f0x, f0y)‖ := lt_of_lt_of_le (div_pos ha0R_pos hSpos) ha0_le
  have hf0_ne : toC (f0x, f0y) ≠ 0 := norm_pos_iff.mp hf0_pos
  have hnsq_pos : 0 < nsq := by
    have h1 := norm_toC_sq_eq f0x f0y
    have h2 : 0 < (nsq : ℝ) / S_REAL ^ 2 := by rw [← h1]; positivity
    have h3 : (0 : ℝ) < (nsq : ℝ) := (div_pos_iff_of_pos_right (sq_pos_of_pos hSpos)).mp h2
    exact_mod_cast h3
  set f0 := toC (f0x, f0y)
  set f1 := toC (f1x, f1y)
  set u : ℂ := (fval - f0) / f0
  set δ : ℂ := (fval - (f0 + (s : ℂ) * f1)) / f0
  have hu_eq : u = (s : ℂ) * (f1 / f0) + δ := by dsimp only [u, δ]; field_simp [hf0_ne]; ring
  have h1pu : fval = f0 * (1 + u) := by dsimp only [u]; field_simp [hf0_ne]; ring
  have hδ_le : ‖δ‖ ≤ (eU : ℝ) / S_REAL := by
    rw [show ‖δ‖ = ‖fval - (f0 + (s : ℂ) * f1)‖ / ‖f0‖ from norm_div _ _]
    have h1 : ‖fval - (f0 + (s : ℂ) * f1)‖ / ‖f0‖ ≤ ((errNum : ℝ) / S_REAL) / ((a0Norm : ℝ) / S_REAL) :=
      div_le_div₀ (by positivity) happrox (div_pos ha0R_pos hSpos) ha0_le
    have h2 : ((errNum : ℝ) / S_REAL) / ((a0Norm : ℝ) / S_REAL) = (errNum : ℝ) / (a0Norm : ℝ) :=
      div_div_div_cancel_right₀ hSpos.ne' _ _
    have hceil : errNum * S_NAT ≤ eU * a0Norm := nat_le_ceil_mul ha0_pos
    have h3 : (errNum : ℝ) / (a0Norm : ℝ) ≤ (eU : ℝ) / S_REAL := by
      rw [div_le_div_iff₀ ha0R_pos hSpos]
      have hR : ((errNum * S_NAT : Nat) : ℝ) ≤ ((eU * a0Norm : Nat) : ℝ) := by exact_mod_cast hceil
      push_cast at hR; unfold S_REAL; linarith
    linarith
  have hq1s_le : ‖(s : ℂ) * (f1 / f0)‖ ≤ (((f1N * rHi + a0Norm - 1) / a0Norm : Nat) : ℝ) / S_REAL := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div]
    have hf1_le : ‖f1‖ ≤ (f1N : ℝ) / S_REAL := norm_toC_le_alpha_max_beta_min f1x f1y
    have h1 : |s| * (‖f1‖ / ‖f0‖) ≤ ((rHi : ℝ) / S_REAL) * (((f1N : ℝ) / S_REAL) / ((a0Norm : ℝ) / S_REAL)) := by
      have hdiv : ‖f1‖ / ‖f0‖ ≤ ((f1N : ℝ) / S_REAL) / ((a0Norm : ℝ) / S_REAL) :=
        div_le_div₀ (by positivity) hf1_le (div_pos ha0R_pos hSpos) ha0_le
      exact mul_le_mul (le_trans hs hr) hdiv (by positivity) (by positivity)
    have h2 : ((rHi : ℝ) / S_REAL) * (((f1N : ℝ) / S_REAL) / ((a0Norm : ℝ) / S_REAL)) =
        ((f1N : ℝ) * (rHi : ℝ) / (a0Norm : ℝ)) / S_REAL := by field_simp [hSpos.ne', ha0R_pos.ne']
    have hceil : f1N * rHi ≤ ((f1N * rHi + a0Norm - 1) / a0Norm) * a0Norm := nat_le_ceil_mul ha0_pos
    have h3 : (f1N : ℝ) * (rHi : ℝ) / (a0Norm : ℝ) ≤ (((f1N * rHi + a0Norm - 1) / a0Norm : Nat) : ℝ) := by
      rw [div_le_iff₀ ha0R_pos]
      have hR : ((f1N * rHi : Nat) : ℝ) ≤ ((((f1N * rHi + a0Norm - 1) / a0Norm) * a0Norm : Nat) : ℝ) := by
        exact_mod_cast hceil
      push_cast at hR; linarith
    exact le_trans h1 (by rw [h2]; exact div_le_div_of_nonneg_right h3 hSpos.le)
  have hu_le : ‖u‖ ≤ (rho : ℝ) / S_REAL := by
    have htri : ‖u‖ ≤ ‖(s : ℂ) * (f1 / f0)‖ + ‖δ‖ := by rw [hu_eq]; exact norm_add_le _ _
    have hrc : (rho : ℝ) = (((f1N * rHi + a0Norm - 1) / a0Norm : Nat) : ℝ) + (eU : ℝ) + 4 := by
      dsimp only [rho]; push_cast; ring
    rw [hrc, add_div, add_div]; linarith [show (0 : ℝ) ≤ 4 / S_REAL by positivity]
  have hrho_lt_S : rho < S_NAT := lt_trans hrho_lt (by decide : RHO_MAX < S_NAT)
  have hρ1 : (rho : ℝ) / S_REAL < 1 := by rw [div_lt_one hSpos]; unfold S_REAL; exact_mod_cast hrho_lt_S
  have h1pu_ne : (1 : ℂ) + u ≠ 0 := by
    intro h0
    have htri := norm_sub_norm_le (1 : ℂ) (-u)
    have hsub : (1 : ℂ) - -u = 1 + u := by ring
    rw [hsub, h0, norm_zero, norm_one, norm_neg] at htri; linarith
  have hfval_ne : fval ≠ 0 := by rw [h1pu]; exact mul_ne_zero hf0_ne h1pu_ne
  have hlog_split : Real.log ‖fval‖ = (1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2) + Real.log ‖1 + u‖ := by
    rw [h1pu, norm_mul, Real.log_mul hf0_pos.ne' (norm_pos_iff.mpr h1pu_ne).ne']
    congr 1
    have hsq := norm_toC_sq_eq f0x f0y
    have h1 : Real.log (‖f0‖ ^ 2) = 2 * Real.log ‖f0‖ := by rw [Real.log_pow]; ring
    rw [hsq] at h1; linarith
  have hftc := real_log_norm_one_add_ord1 (by positivity) hρ1 hu_le
  have hdiv_re : (f1 / f0).re = ((f1x * f0x + f1y * f0y : Int) : ℝ) / (nsq : ℝ) := by
    rw [Complex.div_re]
    have hnsq_eq : Complex.normSq f0 = (nsq : ℝ) / S_REAL ^ 2 := by rw [← Complex.sq_norm, norm_toC_sq_eq]
    rw [hnsq_eq]; simp only [f0, f1, toC_re, toC_im, Int.cast_add, Int.cast_mul]
    field_simp [hSpos.ne', (Nat.cast_pos.mpr hnsq_pos).ne']
  have hq1_err : |(f1 / f0).re - (q1x : ℝ) / S_REAL| ≤ 1 / S_REAL := by
    have hspec := divFloorInt_spec ((f1x * f0x + f1y * f0y) * S_INT) hnsq_pos
    have hnsqR : (0 : ℝ) < (nsq : ℝ) := Nat.cast_pos.mpr hnsq_pos
    have hS_int : (S_INT : ℝ) = S_REAL := by unfold S_INT S_REAL S_NAT; norm_num
    have hlo : (q1x : ℝ) * (nsq : ℝ) ≤ ((f1x * f0x + f1y * f0y : Int) : ℝ) * S_REAL := by
      have h1 : ((q1x * Int.ofNat nsq : Int) : ℝ) ≤ (((f1x * f0x + f1y * f0y) * S_INT : Int) : ℝ) := by
        exact_mod_cast hspec.1
      rw [Int.cast_mul, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, hS_int] at h1; exact h1
    have hhi : ((f1x * f0x + f1y * f0y : Int) : ℝ) * S_REAL < ((q1x : ℝ) + 1) * (nsq : ℝ) := by
      have h1 : (((f1x * f0x + f1y * f0y) * S_INT : Int) : ℝ) < (((q1x + 1) * Int.ofNat nsq : Int) : ℝ) := by
        exact_mod_cast hspec.2
      push_cast at h1 ⊢; rw [hS_int] at h1; exact h1
    rw [hdiv_re, abs_le]
    have hd1 : (q1x : ℝ) / S_REAL ≤ ((f1x * f0x + f1y * f0y : Int) : ℝ) / (nsq : ℝ) := by
      rw [div_le_div_iff₀ hSpos hnsqR]; linarith
    have hd2 : ((f1x * f0x + f1y * f0y : Int) : ℝ) / (nsq : ℝ) < ((q1x : ℝ) + 1) / S_REAL := by
      rw [div_lt_div_iff₀ hnsqR hSpos]; linarith
    rw [add_div] at hd2
    exact ⟨by linarith [show (0 : ℝ) < 1 / S_REAL by positivity], by linarith⟩
  have hr_lt1 : |s| ≤ 1 := by
    have h1 : (rHi : ℝ) / S_REAL ≤ 1 := by rw [div_le_one hSpos]; unfold S_REAL; exact_mod_cast hrHi_lt.le
    linarith [le_trans hs hr]
  have hure_err : |u.re - ((q1x : ℝ) / S_REAL) * s| ≤ (eU : ℝ) / S_REAL + 1 / S_REAL := by
    have hu_re : u.re = s * (f1 / f0).re + δ.re := by
      rw [hu_eq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hu_re, show s * (f1 / f0).re + δ.re - (q1x : ℝ) / S_REAL * s =
      s * ((f1 / f0).re - (q1x : ℝ) / S_REAL) + δ.re by ring]
    have h1 : |s * ((f1 / f0).re - (q1x : ℝ) / S_REAL)| ≤ 1 / S_REAL := by
      rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg ((f1 / f0).re - (q1x : ℝ) / S_REAL)]
    have h2 : |δ.re| ≤ (eU : ℝ) / S_REAL := le_trans (Complex.abs_re_le_norm δ) hδ_le
    linarith [abs_add_le (s * ((f1 / f0).re - (q1x : ℝ) / S_REAL)) δ.re]
  have htail_le : ((rho : ℝ) / S_REAL) ^ 2 / (2 * (1 - (rho : ℝ) / S_REAL)) ≤
      (((rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho)) : Nat) : ℝ) / S_REAL := by
    have hden_pos : 0 < 2 * (S_NAT - rho) := by omega
    have hsubR : ((S_NAT - rho : Nat) : ℝ) = S_REAL - (rho : ℝ) := by
      unfold S_REAL; rw [Nat.cast_sub hrho_lt_S.le]
    have hSr_pos : 0 < S_REAL - (rho : ℝ) := by linarith [show (rho : ℝ) < S_REAL by unfold S_REAL; exact_mod_cast hrho_lt_S]
    have heq : ((rho : ℝ) / S_REAL) ^ 2 / (2 * (1 - (rho : ℝ) / S_REAL)) =
        ((rho : ℝ) ^ 2 / (2 * (S_REAL - (rho : ℝ)))) / S_REAL := by
      field_simp [hSpos.ne', hSr_pos.ne']
    rw [heq]
    have hceil : rho * rho ≤ ((rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho))) * (2 * (S_NAT - rho)) :=
      nat_le_ceil_mul hden_pos
    have hR : (rho : ℝ) ^ 2 / (2 * (S_REAL - (rho : ℝ))) ≤
        (((rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho)) : Nat) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : ((rho * rho : Nat) : ℝ) ≤
          ((((rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho))) * (2 * (S_NAT - rho)) : Nat) : ℝ) := by
        exact_mod_cast hceil
      push_cast at h1; rw [hsubR] at h1; rw [sq]; linarith
    exact div_le_div_of_nonneg_right hR hSpos.le
  have hdl_cast : (dl : ℝ) / S_REAL =
      (((rho * rho + 2 * (S_NAT - rho) - 1) / (2 * (S_NAT - rho)) : Nat) : ℝ) / S_REAL +
      (eU : ℝ) / S_REAL + 4 / S_REAL := by
    dsimp only [dl]; push_cast; ring
  have h14 : (1 : ℝ) / S_REAL ≤ 4 / S_REAL := div_le_div_of_nonneg_right (by norm_num) hSpos.le
  have hmain : |Real.log ‖fval‖ - ((1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2) + ((q1x : ℝ) / S_REAL) * s)| ≤
      (dl : ℝ) / S_REAL := by
    rw [hlog_split, show (1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2) + Real.log ‖1 + u‖ -
      ((1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2) + (q1x : ℝ) / S_REAL * s) =
      (Real.log ‖1 + u‖ - u.re) + (u.re - (q1x : ℝ) / S_REAL * s) by ring]
    have htri := abs_add_le (Real.log ‖1 + u‖ - u.re) (u.re - (q1x : ℝ) / S_REAL * s)
    rw [hdl_cast]; linarith
  have hpt : |Real.log ‖fval‖ - (1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2)| ≤ ((dl + rho : Nat) : ℝ) / S_REAL := by
    rw [hlog_split, add_sub_cancel_left]
    have h1 : |Real.log ‖1 + u‖| ≤ |Real.log ‖1 + u‖ - u.re| + |u.re| := by
      have := abs_add_le (Real.log ‖1 + u‖ - u.re) u.re; simpa using this
    have h2 : |u.re| ≤ (rho : ℝ) / S_REAL := le_trans (Complex.abs_re_le_norm u) hu_le
    have h3 : |Real.log ‖1 + u‖ - u.re| ≤ (dl : ℝ) / S_REAL := by
      rw [hdl_cast]; linarith [show (0 : ℝ) ≤ (eU : ℝ) / S_REAL by positivity, show (0 : ℝ) ≤ 4 / S_REAL by positivity]
    push_cast; rw [add_div]; linarith
  exact ⟨hfval_ne, hmain, hpt⟩

end ZhangZagierC82aUB
