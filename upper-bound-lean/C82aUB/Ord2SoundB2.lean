module

public import C82aUB.Ord2SoundB


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex


private lemma mulF_approx_err {u : Int} {uR : ℝ} {z : ℂ} {uMag eZ : Nat}
    (hu : |uR - (u : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL))
    (huMag : |(u : ℝ) / S_REAL| ≤ (uMag : ℝ))
    (hz1 : ‖z‖ = 1)
    {zx zy : Int} (hze : ‖toC (zx, zy) - z‖ ≤ (eZ : ℝ) / S_REAL) :
    ‖(uR : ℂ) * z - toC (mulF u zx, mulF u zy)‖ ≤
      (11 / 4 + (uMag : ℝ) * (eZ : ℝ)) / S_REAL := by
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by decide
  have hm1 : ‖(uR : ℂ) * z - (((u : ℝ) / S_REAL : ℝ) : ℂ) * z‖ ≤ 5 / (4 * S_REAL) := by
    rw [← sub_mul, norm_mul, hz1, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hu
  have hm2 : ‖(((u : ℝ) / S_REAL : ℝ) : ℂ) * z - (((u : ℝ) / S_REAL : ℝ) : ℂ) * toC (zx, zy)‖ ≤
      ((uMag : ℝ) * (eZ : ℝ)) / S_REAL := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
    have h1 := mul_le_mul huMag hze (norm_nonneg _) (Nat.cast_nonneg uMag)
    linarith [show (uMag : ℝ) * ((eZ : ℝ) / S_REAL) = (uMag : ℝ) * (eZ : ℝ) / S_REAL by ring]
  have hmf : ∀ w : Int, |(u : ℝ) / S_REAL * ((w : ℝ) / S_REAL) - (mulF u w : ℝ) / S_REAL| ≤ 1 / S_REAL := by
    intro w
    have hmf_eq : mulF u w = divFloorInt (u * w) S_NAT := rfl
    have hspec := divFloorInt_spec (u * w) hSnat_pos
    rw [← hmf_eq] at hspec
    have h1 : (mulF u w : ℝ) ≤ (u : ℝ) * (w : ℝ) / S_REAL := by
      rw [le_div_iff₀ hSpos]
      have hR : ((mulF u w * Int.ofNat S_NAT : Int) : ℝ) ≤ ((u * w : Int) : ℝ) := by exact_mod_cast hspec.1
      simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast] at hR; unfold S_REAL; linarith
    have h2 : (u : ℝ) * (w : ℝ) / S_REAL < (mulF u w : ℝ) + 1 := by
      rw [div_lt_iff₀ hSpos]
      have hR : ((u * w : Int) : ℝ) < (((mulF u w + 1) * Int.ofNat S_NAT : Int) : ℝ) := by exact_mod_cast hspec.2
      simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.ofNat_eq_natCast, Int.cast_natCast] at hR
      unfold S_REAL; linarith
    rw [abs_le, show (u : ℝ) / S_REAL * ((w : ℝ) / S_REAL) = ((u : ℝ) * (w : ℝ) / S_REAL) / S_REAL by ring]
    have hlo : 0 ≤ ((u : ℝ) * (w : ℝ) / S_REAL) / S_REAL - (mulF u w : ℝ) / S_REAL := by
      rw [← sub_div]; exact div_nonneg (by linarith) hSpos.le
    have hhi : ((u : ℝ) * (w : ℝ) / S_REAL) / S_REAL - (mulF u w : ℝ) / S_REAL ≤ 1 / S_REAL := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hSpos.le
    exact ⟨by linarith [show (0 : ℝ) < 1 / S_REAL by positivity], hhi⟩
  have hm3 : ‖(((u : ℝ) / S_REAL : ℝ) : ℂ) * toC (zx, zy) - toC (mulF u zx, mulF u zy)‖ ≤ 3 / (2 * S_REAL) := by
    have hle := norm_le_alpha_max_beta_min ((((u : ℝ) / S_REAL : ℝ) : ℂ) * toC (zx, zy) - toC (mulF u zx, mulF u zy))
    have hre : ((((u : ℝ) / S_REAL : ℝ) : ℂ) * toC (zx, zy) - toC (mulF u zx, mulF u zy)).re =
        (u : ℝ) / S_REAL * ((zx : ℝ) / S_REAL) - (mulF u zx : ℝ) / S_REAL := by simp [toC]
    have him : ((((u : ℝ) / S_REAL : ℝ) : ℂ) * toC (zx, zy) - toC (mulF u zx, mulF u zy)).im =
        (u : ℝ) / S_REAL * ((zy : ℝ) / S_REAL) - (mulF u zy : ℝ) / S_REAL := by simp [toC]
    rw [hre, him] at hle
    have hmx := max_le (hmf zx) (hmf zy)
    have hmn := le_trans (min_le_left
      |(u : ℝ) / S_REAL * ((zx : ℝ) / S_REAL) - (mulF u zx : ℝ) / S_REAL|
      |(u : ℝ) / S_REAL * ((zy : ℝ) / S_REAL) - (mulF u zy : ℝ) / S_REAL|) (hmf zx)
    linarith [show 1 / S_REAL + (1 / S_REAL) / 2 = 3 / (2 * S_REAL) by ring]
  set t1 : ℂ := (uR : ℂ) * z - (((u : ℝ) / S_REAL : ℝ) : ℂ) * z
  set t2 : ℂ := (((u : ℝ) / S_REAL : ℝ) : ℂ) * z - (((u : ℝ) / S_REAL : ℝ) : ℂ) * toC (zx, zy)
  set t3 : ℂ := (((u : ℝ) / S_REAL : ℝ) : ℂ) * toC (zx, zy) - toC (mulF u zx, mulF u zy)
  have hsplit : (uR : ℂ) * z - toC (mulF u zx, mulF u zy) = t1 + t2 + t3 := by dsimp only [t1, t2, t3]; ring
  rw [hsplit]
  have htri : ‖t1 + t2 + t3‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ := le_trans (norm_add_le (t1 + t2) t3) (add_le_add (norm_add_le t1 t2) le_rfl)
  linarith [show 5 / (4 * S_REAL) + (uMag : ℝ) * (eZ : ℝ) / S_REAL + 3 / (2 * S_REAL) =
    (11 / 4 + (uMag : ℝ) * (eZ : ℝ)) / S_REAL by ring]

private lemma circleMap_unit_norm (t : ℝ) : ‖circleMap (0 : ℂ) 1 t‖ = 1 := by
  rw [circleMap, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_one, one_mul,
    Complex.norm_exp_ofReal_mul_I]

private lemma divFloor_rat_err {num : Int} {nsq : Nat} (hnsq : 0 < nsq) :
    |(num : ℝ) / (nsq : ℝ) - (divFloorInt (num * S_INT) nsq : ℝ) / S_REAL| ≤ 1 / S_REAL := by
  have hSpos := S_REAL_pos
  have hnsqR : (0 : ℝ) < (nsq : ℝ) := Nat.cast_pos.mpr hnsq
  have hspec := divFloorInt_spec (num * S_INT) hnsq
  have hS_int : (S_INT : ℝ) = S_REAL := by unfold S_INT S_REAL S_NAT; norm_num
  have hlo : (divFloorInt (num * S_INT) nsq : ℝ) * (nsq : ℝ) ≤ (num : ℝ) * S_REAL := by
    have h1 : ((divFloorInt (num * S_INT) nsq * Int.ofNat nsq : Int) : ℝ) ≤ ((num * S_INT : Int) : ℝ) := by
      exact_mod_cast hspec.1
    rw [Int.cast_mul, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, hS_int] at h1; exact h1
  have hhi : (num : ℝ) * S_REAL < ((divFloorInt (num * S_INT) nsq : ℝ) + 1) * (nsq : ℝ) := by
    have h1 : ((num * S_INT : Int) : ℝ) < (((divFloorInt (num * S_INT) nsq + 1) * Int.ofNat nsq : Int) : ℝ) := by
      exact_mod_cast hspec.2
    push_cast at h1 ⊢; rw [hS_int] at h1; exact h1
  rw [abs_le]
  have hd1 : (divFloorInt (num * S_INT) nsq : ℝ) / S_REAL ≤ (num : ℝ) / (nsq : ℝ) := by
    rw [div_le_div_iff₀ hSpos hnsqR]; linarith
  have hd2 : (num : ℝ) / (nsq : ℝ) < ((divFloorInt (num * S_INT) nsq : ℝ) + 1) / S_REAL := by
    rw [div_lt_div_iff₀ hnsqR hSpos]; linarith
  rw [add_div] at hd2
  exact ⟨by linarith [show (0 : ℝ) < 1 / S_REAL by positivity], by linarith⟩

private lemma sq_int_div_S_bounds (q : Int) :
    let q2 := (q.natAbs * q.natAbs) / S_NAT
    (q2 : ℝ) / S_REAL ≤ ((q : ℝ) / S_REAL) ^ 2 ∧
    ((q : ℝ) / S_REAL) ^ 2 < ((q2 : ℝ) + 1) / S_REAL := by
  intro q2
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by decide
  have hsq : (q.natAbs : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
  constructor
  · have hdiv : (q2 : ℝ) * S_REAL ≤ (q.natAbs : ℝ) ^ 2 := by
      have hR : ((q2 * S_NAT : Nat) : ℝ) ≤ ((q.natAbs * q.natAbs : Nat) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (q.natAbs * q.natAbs) S_NAT
      push_cast at hR; unfold S_REAL; rw [sq]; exact hR
    rw [hsq] at hdiv; rw [div_pow, div_le_div_iff₀ hSpos (sq_pos_of_pos hSpos)]; nlinarith
  · have hdm := Nat.div_add_mod (q.natAbs * q.natAbs) S_NAT
    have hlt := Nat.mod_lt (q.natAbs * q.natAbs) hSnat_pos
    have hnat : q.natAbs * q.natAbs < (q2 + 1) * S_NAT := by dsimp only [q2]; nlinarith
    have hR : (q.natAbs : ℝ) ^ 2 < ((q2 : ℝ) + 1) * S_REAL := by
      have h1 : ((q.natAbs * q.natAbs : Nat) : ℝ) < (((q2 + 1) * S_NAT : Nat) : ℝ) := by exact_mod_cast hnat
      push_cast at h1; unfold S_REAL; rw [sq]; exact h1
    rw [hsq] at hR; rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hSpos) hSpos]; nlinarith

private lemma c2_bounds (q1x q1y q2x : Int) :
    let q1x2 := (q1x.natAbs * q1x.natAbs) / S_NAT
    let q1y2 := (q1y.natAbs * q1y.natAbs) / S_NAT
    let c2Lo := divFloorInt (q2x + Int.ofNat q1y2 - Int.ofNat q1x2 - 2) 2
    let c2Hi := divCeilInt (q2x + Int.ofNat q1y2 - Int.ofNat q1x2 + 2) 2
    (c2Lo : ℝ) / S_REAL ≤ ((q2x : ℝ) / S_REAL - (((q1x : ℝ) / S_REAL) ^ 2 - ((q1y : ℝ) / S_REAL) ^ 2)) / 2 ∧
    ((q2x : ℝ) / S_REAL - (((q1x : ℝ) / S_REAL) ^ 2 - ((q1y : ℝ) / S_REAL) ^ 2)) / 2 ≤ (c2Hi : ℝ) / S_REAL := by
  intro q1x2 q1y2 c2Lo c2Hi
  have hSpos := S_REAL_pos
  rcases sq_int_div_S_bounds q1x with ⟨hx_lo, hx_hi⟩
  rcases sq_int_div_S_bounds q1y with ⟨hy_lo, hy_hi⟩
  constructor
  · have hf := divFloorInt_spec (q2x + Int.ofNat q1y2 - Int.ofNat q1x2 - 2) (by norm_num : 0 < 2)
    have h1 : (c2Lo : ℝ) * 2 ≤ (q2x : ℝ) + (q1y2 : ℝ) - (q1x2 : ℝ) - 2 := by
      have hR : ((c2Lo * Int.ofNat 2 : Int) : ℝ) ≤ ((q2x + Int.ofNat q1y2 - Int.ofNat q1x2 - 2 : Int) : ℝ) := by
        exact_mod_cast hf.1
      simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast,
        Int.cast_ofNat, Nat.cast_ofNat] at hR
      linarith
    have h2 : (c2Lo : ℝ) / S_REAL ≤ ((q2x : ℝ) / S_REAL + (q1y2 : ℝ) / S_REAL - ((q1x2 : ℝ) + 1) / S_REAL) / 2 := by
      rw [show ((q2x : ℝ) / S_REAL + (q1y2 : ℝ) / S_REAL - ((q1x2 : ℝ) + 1) / S_REAL) / 2 =
        ((q2x : ℝ) + (q1y2 : ℝ) - (q1x2 : ℝ) - 1) / (2 * S_REAL) by ring]
      rw [div_le_div_iff₀ hSpos (by linarith)]; nlinarith
    linarith
  · have hc := real_le_divCeilInt (q2x + Int.ofNat q1y2 - Int.ofNat q1x2 + 2) (by norm_num : 0 < 2)
    have h1 : ((q2x : ℝ) + (q1y2 : ℝ) - (q1x2 : ℝ) + 2) / 2 ≤ (c2Hi : ℝ) := by
      simp only [Int.cast_add, Int.cast_sub, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_ofNat,
        Nat.cast_ofNat] at hc; exact hc
    have h2 : ((q2x : ℝ) / S_REAL + ((q1y2 : ℝ) + 1) / S_REAL - (q1x2 : ℝ) / S_REAL) / 2 ≤ (c2Hi : ℝ) / S_REAL := by
      rw [show ((q2x : ℝ) / S_REAL + ((q1y2 : ℝ) + 1) / S_REAL - (q1x2 : ℝ) / S_REAL) / 2 =
        (((q2x : ℝ) + (q1y2 : ℝ) - (q1x2 : ℝ) + 1) / 2) / S_REAL by ring]
      exact div_le_div_of_nonneg_right (by linarith) hSpos.le
    linarith

private lemma quad_point_errs {k d : Nat} (hk : k < 2 ^ d) {u v : Int} {uR vR : ℝ}
    (hu : |uR - (u : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL))
    (hv : |vR - (v : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let z : ℂ := circleMap 0 1 tm
    let zp := buildZPowers52 k d
    let q := mkQFactorNat (u, v)
    let omU := S_INT - u
    let f0xi := v + mulF u zp.z1x + mulF omU zp.z2x - 2 * zp.z3x + zp.z4x
    let f0yi := mulF u zp.z1y + mulF omU zp.z2y - 2 * zp.z3y + zp.z4y
    let f1xi := -(mulF u zp.z1y + 2 * mulF omU zp.z2y - 6 * zp.z3y + 4 * zp.z4y)
    let f1yi := mulF u zp.z1x + 2 * mulF omU zp.z2x - 6 * zp.z3x + 4 * zp.z4x
    let f2xi := -(mulF u zp.z1x + 4 * mulF omU zp.z2x - 18 * zp.z3x + 16 * zp.z4x)
    let f2yi := -(mulF u zp.z1y + 4 * mulF omU zp.z2y - 18 * zp.z3y + 16 * zp.z4y)
    ‖((z - z ^ 2) ^ 2 + (uR : ℂ) * (z - z ^ 2) + (vR : ℂ)) - toC (f0xi, f0yi)‖ ≤ (q.ef0 : ℝ) / S_REAL ∧
    ‖Complex.I * ((uR : ℂ) * z + (2 * (1 - uR) : ℂ) * z ^ 2 - 6 * z ^ 3 + 4 * z ^ 4) -
      toC (f1xi, f1yi)‖ ≤ (q.ef1 : ℝ) / S_REAL ∧
    ‖-((uR : ℂ) * z + (4 * (1 - uR) : ℂ) * z ^ 2 - 18 * z ^ 3 + 16 * z ^ 4) -
      toC (f2xi, f2yi)‖ ≤ (q.ef2 : ℝ) / S_REAL ∧
    |uR| + 4 * |1 - uR| + 34 ≤ (q.m2S : ℝ) / S_REAL ∧
    |uR| + 8 * |1 - uR| + 118 ≤ (q.m3S : ℝ) / S_REAL := by
  intro tm z zp q omU f0xi f0yi f1xi f1yi f2xi f2yi
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by decide
  have h1S : (0 : ℝ) < 1 / S_REAL := by positivity
  rcases buildZPowers52_sound hk with ⟨he1, he2, he3, he4⟩
  have hz1 : ‖z‖ = 1 := circleMap_unit_norm tm
  have hz2 : ‖z ^ 2‖ = 1 := by rw [norm_pow, hz1, one_pow]
  set uMag : Nat := (u.natAbs + S_NAT - 1) / S_NAT + 1
  set omMag : Nat := (omU.natAbs + S_NAT - 1) / S_NAT + 1
  have huMag : |(u : ℝ) / S_REAL| ≤ (uMag : ℝ) := by
    rw [abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, div_le_iff₀ hSpos]
    have hnat : u.natAbs ≤ uMag * S_NAT := by have := nat_le_ceil_mul (a := u.natAbs) hSnat_pos; dsimp only [uMag]; nlinarith
    unfold S_REAL; exact_mod_cast hnat
  have homMag : |(omU : ℝ) / S_REAL| ≤ (omMag : ℝ) := by
    rw [abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, div_le_iff₀ hSpos]
    have hnat : omU.natAbs ≤ omMag * S_NAT := by have := nat_le_ceil_mul (a := omU.natAbs) hSnat_pos; dsimp only [omMag]; nlinarith
    unfold S_REAL; exact_mod_cast hnat
  have homU : |(1 - uR) - (omU : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL) := by
    have h1 : (omU : ℝ) / S_REAL = 1 - (u : ℝ) / S_REAL := by dsimp only [omU]; push_cast [S_INT_cast]; field_simp [hSpos.ne']
    rw [h1, show 1 - uR - (1 - (u : ℝ) / S_REAL) = -(uR - (u : ℝ) / S_REAL) by ring, abs_neg]; exact hu
  have hmu1 : ‖(uR : ℂ) * z - toC (mulF u zp.z1x, mulF u zp.z1y)‖ ≤ (11 / 4 + (uMag : ℝ) * 64) / S_REAL :=
    mulF_approx_err hu huMag hz1 (by simpa [zp, buildZPowers52] using he1)
  have hmu2 : ‖((1 - uR : ℝ) : ℂ) * z ^ 2 - toC (mulF omU zp.z2x, mulF omU zp.z2y)‖ ≤ (11 / 4 + (omMag : ℝ) * 132) / S_REAL :=
    mulF_approx_err homU homMag hz2 (by simpa [zp, buildZPowers52] using he2)
  have he3' : ‖z ^ 3 - toC (zp.z3x, zp.z3y)‖ ≤ (200 : ℝ) / S_REAL := by rw [norm_sub_rev]; simpa [zp, buildZPowers52] using he3
  have he4' : ‖z ^ 4 - toC (zp.z4x, zp.z4y)‖ ≤ (268 : ℝ) / S_REAL := by rw [norm_sub_rev]; simpa [zp, buildZPowers52] using he4
  set d1 : ℂ := (uR : ℂ) * z - toC (mulF u zp.z1x, mulF u zp.z1y)
  set d2 : ℂ := ((1 - uR : ℝ) : ℂ) * z ^ 2 - toC (mulF omU zp.z2x, mulF omU zp.z2y)
  set d3 : ℂ := z ^ 3 - toC (zp.z3x, zp.z3y)
  set d4 : ℂ := z ^ 4 - toC (zp.z4x, zp.z4y)
  have hu_a : |uR| ≤ (u.natAbs : ℝ) / S_REAL + 5 / (4 * S_REAL) := by
    have h1 := abs_sub_abs_le_abs_sub uR ((u : ℝ) / S_REAL)
    rw [abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h1; linarith
  have hom_a : |1 - uR| ≤ (omU.natAbs : ℝ) / S_REAL + 5 / (4 * S_REAL) := by
    have h1 := abs_sub_abs_le_abs_sub (1 - uR) ((omU : ℝ) / S_REAL)
    rw [abs_div, abs_of_pos hSpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h1; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have htoC : toC (f0xi, f0yi) = (((v : ℝ) / S_REAL : ℝ) : ℂ) + toC (mulF u zp.z1x, mulF u zp.z1y) +
        toC (mulF omU zp.z2x, mulF omU zp.z2y) - 2 * toC (zp.z3x, zp.z3y) + toC (zp.z4x, zp.z4y) := by
      apply Complex.ext <;> simp [f0xi, f0yi, toC] <;> ring
    have hsp : ((z - z ^ 2) ^ 2 + (uR : ℂ) * (z - z ^ 2) + (vR : ℂ)) - toC (f0xi, f0yi) =
        (((vR - (v : ℝ) / S_REAL : ℝ) : ℂ) + d1 + d2) + ((-2 : ℂ) * d3 + d4) := by
      rw [htoC]; dsimp only [d1, d2, d3, d4]; push_cast; ring
    rw [hsp]
    have htri := le_trans (norm_add_le (((vR - (v : ℝ) / S_REAL : ℝ) : ℂ) + d1 + d2) ((-2 : ℂ) * d3 + d4))
      (add_le_add (le_trans (norm_add_le (((vR - (v : ℝ) / S_REAL : ℝ) : ℂ) + d1) d2)
        (add_le_add (norm_add_le _ d1) le_rfl)) (norm_add_le ((-2 : ℂ) * d3) d4))
    have hv' : ‖((vR - (v : ℝ) / S_REAL : ℝ) : ℂ)‖ ≤ 5 / (4 * S_REAL) := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hv
    have h3 : ‖(-2 : ℂ) * d3‖ ≤ 2 * ((200 : ℝ) / S_REAL) := by
      rw [norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]; exact mul_le_mul_of_nonneg_left he3' (by norm_num)
    have hqN : q.ef0 = 8 + uMag * 64 + omMag * 132 + 668 := rfl
    have hq : (q.ef0 : ℝ) = 8 + (uMag : ℝ) * 64 + (omMag : ℝ) * 132 + 668 := by rw [hqN]; push_cast; ring
    rw [hq]
    have hdiff : (8 + (uMag : ℝ) * 64 + (omMag : ℝ) * 132 + 668) / S_REAL -
        (5 / (4 * S_REAL) + (11 / 4 + (uMag : ℝ) * 64) / S_REAL + (11 / 4 + (omMag : ℝ) * 132) / S_REAL +
        2 * (200 / S_REAL) + 268 / S_REAL) = (5 / 4 : ℝ) * (1 / S_REAL) := by ring
    linarith
  · have htoC : toC (f1xi, f1yi) = Complex.I * (toC (mulF u zp.z1x, mulF u zp.z1y) +
        2 * toC (mulF omU zp.z2x, mulF omU zp.z2y) - 6 * toC (zp.z3x, zp.z3y) + 4 * toC (zp.z4x, zp.z4y)) := by
      apply Complex.ext <;> simp [f1xi, f1yi, toC] <;> ring
    rw [htoC, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
    have hsp : ((uR : ℂ) * z + (2 * (1 - uR) : ℂ) * z ^ 2 - 6 * z ^ 3 + 4 * z ^ 4) -
        (toC (mulF u zp.z1x, mulF u zp.z1y) + 2 * toC (mulF omU zp.z2x, mulF omU zp.z2y) -
          6 * toC (zp.z3x, zp.z3y) + 4 * toC (zp.z4x, zp.z4y)) = (d1 + (2 : ℂ) * d2) + ((-6 : ℂ) * d3 + (4 : ℂ) * d4) := by
      dsimp only [d1, d2, d3, d4]; push_cast; ring
    rw [hsp]
    have htri := le_trans (norm_add_le (d1 + (2 : ℂ) * d2) ((-6 : ℂ) * d3 + (4 : ℂ) * d4))
      (add_le_add (norm_add_le d1 ((2 : ℂ) * d2)) (norm_add_le ((-6 : ℂ) * d3) ((4 : ℂ) * d4)))
    have h2 : ‖(2 : ℂ) * d2‖ ≤ 2 * ((11 / 4 + (omMag : ℝ) * 132) / S_REAL) := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; exact mul_le_mul_of_nonneg_left hmu2 (by norm_num)
    have h3 : ‖(-6 : ℂ) * d3‖ ≤ 6 * ((200 : ℝ) / S_REAL) := by
      rw [norm_mul, norm_neg, show ‖(6 : ℂ)‖ = 6 by norm_num]; exact mul_le_mul_of_nonneg_left he3' (by norm_num)
    have h4 : ‖(4 : ℂ) * d4‖ ≤ 4 * ((268 : ℝ) / S_REAL) := by
      rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]; exact mul_le_mul_of_nonneg_left he4' (by norm_num)
    have hqN : q.ef1 = 16 + uMag * 64 + 2 * omMag * 132 + 2272 := rfl
    have hq : (q.ef1 : ℝ) = 16 + (uMag : ℝ) * 64 + 2 * (omMag : ℝ) * 132 + 2272 := by rw [hqN]; push_cast; ring
    rw [hq]
    have hdiff : (16 + (uMag : ℝ) * 64 + 2 * (omMag : ℝ) * 132 + 2272) / S_REAL -
        ((11 / 4 + (uMag : ℝ) * 64) / S_REAL + 2 * ((11 / 4 + (omMag : ℝ) * 132) / S_REAL) +
        6 * (200 / S_REAL) + 4 * (268 / S_REAL)) = (31 / 4 : ℝ) * (1 / S_REAL) := by ring
    linarith
  · have htoC : toC (f2xi, f2yi) = -(toC (mulF u zp.z1x, mulF u zp.z1y) +
        4 * toC (mulF omU zp.z2x, mulF omU zp.z2y) - 18 * toC (zp.z3x, zp.z3y) + 16 * toC (zp.z4x, zp.z4y)) := by
      apply Complex.ext <;> simp [f2xi, f2yi, toC] <;> ring
    rw [htoC, neg_sub_neg, norm_sub_rev]
    have hsp : ((uR : ℂ) * z + (4 * (1 - uR) : ℂ) * z ^ 2 - 18 * z ^ 3 + 16 * z ^ 4) -
        (toC (mulF u zp.z1x, mulF u zp.z1y) + 4 * toC (mulF omU zp.z2x, mulF omU zp.z2y) -
          18 * toC (zp.z3x, zp.z3y) + 16 * toC (zp.z4x, zp.z4y)) = (d1 + (4 : ℂ) * d2) + ((-18 : ℂ) * d3 + (16 : ℂ) * d4) := by
      dsimp only [d1, d2, d3, d4]; push_cast; ring
    rw [hsp]
    have htri := le_trans (norm_add_le (d1 + (4 : ℂ) * d2) ((-18 : ℂ) * d3 + (16 : ℂ) * d4))
      (add_le_add (norm_add_le d1 ((4 : ℂ) * d2)) (norm_add_le ((-18 : ℂ) * d3) ((16 : ℂ) * d4)))
    have h2 : ‖(4 : ℂ) * d2‖ ≤ 4 * ((11 / 4 + (omMag : ℝ) * 132) / S_REAL) := by
      rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]; exact mul_le_mul_of_nonneg_left hmu2 (by norm_num)
    have h3 : ‖(-18 : ℂ) * d3‖ ≤ 18 * ((200 : ℝ) / S_REAL) := by
      rw [norm_mul, norm_neg, show ‖(18 : ℂ)‖ = 18 by norm_num]; exact mul_le_mul_of_nonneg_left he3' (by norm_num)
    have h4 : ‖(16 : ℂ) * d4‖ ≤ 16 * ((268 : ℝ) / S_REAL) := by
      rw [norm_mul, show ‖(16 : ℂ)‖ = 16 by norm_num]; exact mul_le_mul_of_nonneg_left he4' (by norm_num)
    have hqN : q.ef2 = 32 + uMag * 64 + 4 * omMag * 132 + 7888 := rfl
    have hq : (q.ef2 : ℝ) = 32 + (uMag : ℝ) * 64 + 4 * (omMag : ℝ) * 132 + 7888 := by rw [hqN]; push_cast; ring
    rw [hq]
    have hdiff : (32 + (uMag : ℝ) * 64 + 4 * (omMag : ℝ) * 132 + 7888) / S_REAL -
        ((11 / 4 + (uMag : ℝ) * 64) / S_REAL + 4 * ((11 / 4 + (omMag : ℝ) * 132) / S_REAL) +
        18 * (200 / S_REAL) + 16 * (268 / S_REAL)) = (73 / 4 : ℝ) * (1 / S_REAL) := by ring
    linarith
  · have hqm2 : (q.m2S : ℝ) = (u.natAbs : ℝ) + 4 * (omU.natAbs : ℝ) + 34 * S_REAL + 16 := by
      dsimp only [q, mkQFactorNat]; push_cast; unfold S_REAL; ring
    rw [hqm2]
    have hdiff : ((u.natAbs : ℝ) + 4 * (omU.natAbs : ℝ) + 34 * S_REAL + 16) / S_REAL -
        ((u.natAbs : ℝ) / S_REAL + 5 / (4 * S_REAL) + 4 * ((omU.natAbs : ℝ) / S_REAL + 5 / (4 * S_REAL)) + 34) =
        (39 / 4 : ℝ) * (1 / S_REAL) := by field_simp [hSpos.ne']; ring
    linarith
  · have hqm3 : (q.m3S : ℝ) = (u.natAbs : ℝ) + 8 * (omU.natAbs : ℝ) + 118 * S_REAL + 32 := by
      dsimp only [q, mkQFactorNat]; push_cast; unfold S_REAL; ring
    rw [hqm3]
    have hdiff : ((u.natAbs : ℝ) + 8 * (omU.natAbs : ℝ) + 118 * S_REAL + 32) / S_REAL -
        ((u.natAbs : ℝ) / S_REAL + 5 / (4 * S_REAL) + 8 * ((omU.natAbs : ℝ) / S_REAL + 5 / (4 * S_REAL)) + 118) =
        (83 / 4 : ℝ) * (1 / S_REAL) := by field_simp [hSpos.ne']; ring
    linarith

private lemma lin_point_errs {k d : Nat} (hk : k < 2 ^ d) {a : Int} {aR : ℝ}
    (ha : |aR - (a : ℝ) / S_REAL| ≤ 1 / S_REAL) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let z : ℂ := circleMap 0 1 tm
    let zp := buildZPowers52 k d
    let f0xi := a + zp.z1x - zp.z2x
    let f0yi := zp.z1y - zp.z2y
    let f1xi := -(zp.z1y - 2 * zp.z2y)
    let f1yi := zp.z1x - 2 * zp.z2x
    let f2xi := -(zp.z1x - 4 * zp.z2x)
    let f2yi := -(zp.z1y - 4 * zp.z2y)
    ‖(z - z ^ 2 + (aR : ℂ)) - toC (f0xi, f0yi)‖ ≤ (200 : ℝ) / S_REAL ∧
    ‖Complex.I * (z - 2 * z ^ 2) - toC (f1xi, f1yi)‖ ≤ (332 : ℝ) / S_REAL ∧
    ‖-(z - 4 * z ^ 2) - toC (f2xi, f2yi)‖ ≤ (600 : ℝ) / S_REAL := by
  intro tm z zp f0xi f0yi f1xi f1yi f2xi f2yi
  have hSpos := S_REAL_pos
  have h1S : (0 : ℝ) < 1 / S_REAL := by positivity
  rcases buildZPowers52_sound hk with ⟨he1, he2, _, _⟩
  set d1 : ℂ := z - toC (zp.z1x, zp.z1y)
  set d2 : ℂ := z ^ 2 - toC (zp.z2x, zp.z2y)
  have he1' : ‖d1‖ ≤ (64 : ℝ) / S_REAL := by dsimp only [d1]; rw [norm_sub_rev]; simpa [zp, buildZPowers52] using he1
  have he2' : ‖d2‖ ≤ (132 : ℝ) / S_REAL := by dsimp only [d2]; rw [norm_sub_rev]; simpa [zp, buildZPowers52] using he2
  refine ⟨?_, ?_, ?_⟩
  · have htoC : toC (f0xi, f0yi) = (((a : ℝ) / S_REAL : ℝ) : ℂ) + toC (zp.z1x, zp.z1y) - toC (zp.z2x, zp.z2y) := by
      apply Complex.ext <;> simp [f0xi, f0yi, toC] <;> ring
    rw [htoC, show (z - z ^ 2 + (aR : ℂ)) - ((((a : ℝ) / S_REAL : ℝ) : ℂ) + toC (zp.z1x, zp.z1y) - toC (zp.z2x, zp.z2y)) =
      (((aR - (a : ℝ) / S_REAL : ℝ) : ℂ) + d1) - d2 by dsimp only [d1, d2]; push_cast; ring]
    have htri := le_trans (norm_sub_le (((aR - (a : ℝ) / S_REAL : ℝ) : ℂ) + d1) d2)
      (add_le_add (norm_add_le ((aR - (a : ℝ) / S_REAL : ℝ) : ℂ) d1) le_rfl)
    have ha' : ‖((aR - (a : ℝ) / S_REAL : ℝ) : ℂ)‖ ≤ 1 / S_REAL := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha
    have hsum : 1 / S_REAL + 64 / S_REAL + 132 / S_REAL = 197 * (1 / S_REAL) := by ring
    have h200 : (200 : ℝ) / S_REAL = 200 * (1 / S_REAL) := by ring
    linarith
  · have htoC : toC (f1xi, f1yi) = Complex.I * (toC (zp.z1x, zp.z1y) - 2 * toC (zp.z2x, zp.z2y)) := by
      apply Complex.ext <;> simp [f1xi, f1yi, toC] <;> ring
    rw [htoC, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
      show (z - 2 * z ^ 2) - (toC (zp.z1x, zp.z1y) - 2 * toC (zp.z2x, zp.z2y)) = d1 - (2 : ℂ) * d2 by dsimp only [d1, d2]; ring]
    have htri := norm_sub_le d1 ((2 : ℂ) * d2)
    have h2 : ‖(2 : ℂ) * d2‖ ≤ 2 * ((132 : ℝ) / S_REAL) := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; exact mul_le_mul_of_nonneg_left he2' (by norm_num)
    have hsum : 64 / S_REAL + 2 * (132 / S_REAL) = 328 * (1 / S_REAL) := by ring
    have h332 : (332 : ℝ) / S_REAL = 332 * (1 / S_REAL) := by ring
    linarith
  · have htoC : toC (f2xi, f2yi) = -(toC (zp.z1x, zp.z1y) - 4 * toC (zp.z2x, zp.z2y)) := by
      apply Complex.ext <;> simp [f2xi, f2yi, toC] <;> ring
    rw [htoC, neg_sub_neg, norm_sub_rev,
      show (z - 4 * z ^ 2) - (toC (zp.z1x, zp.z1y) - 4 * toC (zp.z2x, zp.z2y)) = d1 - (4 : ℂ) * d2 by dsimp only [d1, d2]; ring]
    have htri := norm_sub_le d1 ((4 : ℂ) * d2)
    have h2 : ‖(4 : ℂ) * d2‖ ≤ 4 * ((132 : ℝ) / S_REAL) := by
      rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]; exact mul_le_mul_of_nonneg_left he2' (by norm_num)
    have hsum : 64 / S_REAL + 4 * (132 / S_REAL) = 592 * (1 / S_REAL) := by ring
    have h600 : (600 : ℝ) / S_REAL = 600 * (1 / S_REAL) := by ring
    linarith


private lemma merge_twoS_ceil (a b : Nat) :
    (a : ℝ) / S_REAL ^ 2 + (b : ℝ) / (2 * S_REAL ^ 2) ≤
      (((2 * a + b + TWO_S_NAT - 1) / TWO_S_NAT : Nat) : ℝ) / S_REAL := by
  have hSpos := S_REAL_pos
  have h2S_pos : 0 < TWO_S_NAT := by decide
  have h2SR : (TWO_S_NAT : ℝ) = 2 * S_REAL := by unfold TWO_S_NAT S_REAL S_NAT; norm_num
  have hc := nat_le_ceil_mul (a := 2 * a + b) h2S_pos
  have hR : ((2 * a + b : Nat) : ℝ) / (2 * S_REAL) ≤ (((2 * a + b + TWO_S_NAT - 1) / TWO_S_NAT : Nat) : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : ((2 * a + b : Nat) : ℝ) ≤ ((((2 * a + b + TWO_S_NAT - 1) / TWO_S_NAT) * TWO_S_NAT : Nat) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul, h2SR] at h1; exact h1
  have hcomb : (a : ℝ) / S_REAL ^ 2 + (b : ℝ) / (2 * S_REAL ^ 2) = (((2 * a + b : Nat) : ℝ) / (2 * S_REAL)) / S_REAL := by
    push_cast; field_simp [hSpos.ne']
  rw [hcomb]; exact div_le_div_of_nonneg_right hR hSpos.le

private lemma merge_sixS_ceil (a b c : Nat) :
    (a : ℝ) / S_REAL ^ 2 + (b : ℝ) / (2 * S_REAL ^ 2) + (c : ℝ) / (6 * S_REAL ^ 2) ≤
      (((6 * a + 3 * b + c + SIX_S_NAT - 1) / SIX_S_NAT : Nat) : ℝ) / S_REAL := by
  have hSpos := S_REAL_pos
  have h6S_pos : 0 < SIX_S_NAT := by decide
  have h6SR : (SIX_S_NAT : ℝ) = 6 * S_REAL := by unfold SIX_S_NAT S_REAL S_NAT; norm_num
  have hc := nat_le_ceil_mul (a := 6 * a + 3 * b + c) h6S_pos
  have hR : ((6 * a + 3 * b + c : Nat) : ℝ) / (6 * S_REAL) ≤
      (((6 * a + 3 * b + c + SIX_S_NAT - 1) / SIX_S_NAT : Nat) : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : ((6 * a + 3 * b + c : Nat) : ℝ) ≤ ((((6 * a + 3 * b + c + SIX_S_NAT - 1) / SIX_S_NAT) * SIX_S_NAT : Nat) : ℝ) := by
      exact_mod_cast hc
    rw [Nat.cast_mul, h6SR] at h1; exact h1
  have hcomb : (a : ℝ) / S_REAL ^ 2 + (b : ℝ) / (2 * S_REAL ^ 2) + (c : ℝ) / (6 * S_REAL ^ 2) =
      (((6 * a + 3 * b + c : Nat) : ℝ) / (6 * S_REAL)) / S_REAL := by
    push_cast; field_simp [hSpos.ne']; ring
  rw [hcomb]; exact div_le_div_of_nonneg_right hR hSpos.le

theorem quad_approx_err_o1 {k d : Nat} (hk : k < 2 ^ d) {rHi r2S : Nat} {r : ℝ}
    (_hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    {u v : Int} {uR vR : ℝ}
    (hu : |uR - (u : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL))
    (hv : |vR - (v : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let zp := buildZPowers52 k d
    let q := mkQFactorNat (u, v)
    let omU := S_INT - u
    let f0xi := v + mulF u zp.z1x + mulF omU zp.z2x - 2 * zp.z3x + zp.z4x
    let f0yi := mulF u zp.z1y + mulF omU zp.z2y - 2 * zp.z3y + zp.z4y
    let f1xi := -(mulF u zp.z1y + 2 * mulF omU zp.z2y - 6 * zp.z3y + 4 * zp.z4y)
    let f1yi := mulF u zp.z1x + 2 * mulF omU zp.z2x - 6 * zp.z3x + 4 * zp.z4x
    let f1N := if f1xi.natAbs ≥ f1yi.natAbs then f1xi.natAbs + (f1yi.natAbs + 1) / 2
               else f1yi.natAbs + (f1xi.natAbs + 1) / 2
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖(w ^ 2 + (uR : ℂ) * w + (vR : ℂ)) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi))‖ ≤
        ((q.ef0 + (2 * q.ef1 * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT : Nat) : ℝ) / S_REAL ∧
      ‖(w ^ 2 + (uR : ℂ) * w + (vR : ℂ)) - toC (f0xi, f0yi)‖ ≤
        ((q.ef0 + (2 * (f1N + q.ef1) * rHi + q.m2S * r2S + TWO_S_NAT - 1) / TWO_S_NAT : Nat) : ℝ) / S_REAL := by
  intro tm zp q omU f0xi f0yi f1xi f1yi f1N s hs
  have hSpos := S_REAL_pos
  rcases quad_point_errs hk hu hv with ⟨hf0_e, hf1_e, _, hm2_le, _⟩
  rcases quad_trig_derivs uR vR with ⟨_, hd1, hd2, hc2, hb2⟩
  have ht2 := complex_taylor2_bound (by positivity : 0 ≤ |uR| + 4 * |1 - uR| + 34) hd1 hd2 hc2 hb2 tm s
  set f_ex := fun t : ℝ => (circleMap (0 : ℂ) 1 t - (circleMap 0 1 t) ^ 2) ^ 2 +
    (uR : ℂ) * (circleMap 0 1 t - (circleMap 0 1 t) ^ 2) + (vR : ℂ)
  set z := circleMap (0 : ℂ) 1 tm
  set f1_ex := Complex.I * ((uR : ℂ) * z + (2 * (1 - uR) : ℂ) * z ^ 2 - 6 * z ^ 3 + 4 * z ^ 4)
  have hs2 : s ^ 2 ≤ (r2S : ℝ) / S_REAL := le_trans (by nlinarith [abs_le.mp hs]) hr2
  have hm2s : (|uR| + 4 * |1 - uR| + 34) * s ^ 2 / 2 ≤ ((q.m2S * r2S : Nat) : ℝ) / (2 * S_REAL ^ 2) := by
    have h1 := mul_le_mul hm2_le hs2 (sq_nonneg s) (div_nonneg (Nat.cast_nonneg _) hSpos.le)
    push_cast; linarith [show (q.m2S : ℝ) / S_REAL * ((r2S : ℝ) / S_REAL) / 2 = (q.m2S : ℝ) * (r2S : ℝ) / (2 * S_REAL ^ 2) by ring]
  have hs1 : ‖(s : ℂ) * (f1_ex - toC (f1xi, f1yi))‖ ≤ ((q.ef1 * rHi : Nat) : ℝ) / S_REAL ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    have h1 := mul_le_mul hf1_e (le_trans hs hr) (abs_nonneg s) (div_nonneg (Nat.cast_nonneg _) hSpos.le)
    push_cast; linarith [show (q.ef1 : ℝ) / S_REAL * ((rHi : ℝ) / S_REAL) = (q.ef1 : ℝ) * (rHi : ℝ) / S_REAL ^ 2 by ring]
  have h1_bound : ‖f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi))‖ ≤
      (q.ef0 : ℝ) / S_REAL + ((q.ef1 * rHi : Nat) : ℝ) / S_REAL ^ 2 + ((q.m2S * r2S : Nat) : ℝ) / (2 * S_REAL ^ 2) := by
    have hsp : f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi)) =
        (f_ex (tm + s) - f_ex tm - (s : ℂ) * f1_ex) + ((f_ex tm - toC (f0xi, f0yi)) + (s : ℂ) * (f1_ex - toC (f1xi, f1yi))) := by ring
    rw [hsp]
    have htr := le_trans (norm_add_le (f_ex (tm + s) - f_ex tm - (s : ℂ) * f1_ex)
        ((f_ex tm - toC (f0xi, f0yi)) + (s : ℂ) * (f1_ex - toC (f1xi, f1yi))))
      (add_le_add le_rfl (norm_add_le (f_ex tm - toC (f0xi, f0yi)) ((s : ℂ) * (f1_ex - toC (f1xi, f1yi)))))
    linarith
  constructor
  · have hm := merge_twoS_ceil (q.ef1 * rHi) (q.m2S * r2S)
    have heq : 2 * (q.ef1 * rHi) = 2 * q.ef1 * rHi := by ring
    rw [heq] at hm; push_cast; rw [add_div]; linarith
  · have hsp2 : f_ex (tm + s) - toC (f0xi, f0yi) =
        (f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi))) + (s : ℂ) * toC (f1xi, f1yi) := by ring
    change ‖f_ex (tm + s) - toC (f0xi, f0yi)‖ ≤ _
    rw [hsp2]
    have htr := norm_add_le (f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi))) ((s : ℂ) * toC (f1xi, f1yi))
    have hf1n : ‖(s : ℂ) * toC (f1xi, f1yi)‖ ≤ ((f1N * rHi : Nat) : ℝ) / S_REAL ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      have h1 := mul_le_mul (norm_toC_le_alpha_max_beta_min f1xi f1yi) (le_trans hs hr) (abs_nonneg s)
        (div_nonneg (Nat.cast_nonneg _) hSpos.le)
      push_cast; linarith [show (f1N : ℝ) / S_REAL * ((rHi : ℝ) / S_REAL) = (f1N : ℝ) * (rHi : ℝ) / S_REAL ^ 2 by ring]
    have hm := merge_twoS_ceil ((f1N + q.ef1) * rHi) (q.m2S * r2S)
    have heq : 2 * ((f1N + q.ef1) * rHi) = 2 * (f1N + q.ef1) * rHi := by ring
    rw [heq] at hm
    have hsum : ((q.ef1 * rHi : Nat) : ℝ) / S_REAL ^ 2 + ((f1N * rHi : Nat) : ℝ) / S_REAL ^ 2 =
        (((f1N + q.ef1) * rHi : Nat) : ℝ) / S_REAL ^ 2 := by push_cast; ring
    push_cast; rw [add_div]; linarith

theorem lin_approx_err_o1 {k d : Nat} (hk : k < 2 ^ d) {rHi r2S : Nat} {r : ℝ}
    (_hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    {a : Int} {aR : ℝ} (ha : |aR - (a : ℝ) / S_REAL| ≤ 1 / S_REAL) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let zp := buildZPowers52 k d
    let f0xi := a + zp.z1x - zp.z2x
    let f0yi := zp.z1y - zp.z2y
    let f1xi := -(zp.z1y - 2 * zp.z2y)
    let f1yi := zp.z1x - 2 * zp.z2x
    let f1N := if f1xi.natAbs ≥ f1yi.natAbs then f1xi.natAbs + (f1yi.natAbs + 1) / 2
               else f1yi.natAbs + (f1xi.natAbs + 1) / 2
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖(w + (aR : ℂ)) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi))‖ ≤
        ((200 + (664 * rHi + 5 * S_NAT * r2S + TWO_S_NAT - 1) / TWO_S_NAT : Nat) : ℝ) / S_REAL ∧
      ‖(w + (aR : ℂ)) - toC (f0xi, f0yi)‖ ≤
        ((200 + (2 * (f1N + 332) * rHi + 5 * S_NAT * r2S + TWO_S_NAT - 1) / TWO_S_NAT : Nat) : ℝ) / S_REAL := by
  intro tm zp f0xi f0yi f1xi f1yi f1N s hs
  have hSpos := S_REAL_pos
  rcases lin_point_errs hk ha with ⟨hf0_e, hf1_e, _⟩
  rcases lin_trig_derivs aR with ⟨hd1, hd2, hc2, hb2⟩
  have ht2 := complex_taylor2_bound (by norm_num : (0 : ℝ) ≤ 5) hd1 hd2 hc2 hb2 tm s
  set f_ex := fun t : ℝ => circleMap (0 : ℂ) 1 t - (circleMap 0 1 t) ^ 2 + (aR : ℂ)
  set z := circleMap (0 : ℂ) 1 tm
  set f1_ex := Complex.I * (z - 2 * z ^ 2)
  have hs2 : s ^ 2 ≤ (r2S : ℝ) / S_REAL := le_trans (by nlinarith [abs_le.mp hs]) hr2
  have hm2s : (5 : ℝ) * s ^ 2 / 2 ≤ ((5 * S_NAT * r2S : Nat) : ℝ) / (2 * S_REAL ^ 2) := by
    push_cast; unfold S_REAL
    have h1 : (5 : ℝ) * (S_NAT : ℝ) * (r2S : ℝ) / (2 * (S_NAT : ℝ) ^ 2) = 5 * ((r2S : ℝ) / (S_NAT : ℝ)) / 2 := by
      field_simp [(show (S_NAT : ℝ) ≠ 0 by unfold S_NAT; norm_num)]
    rw [h1]; unfold S_REAL at hs2; linarith
  have hs1 : ‖(s : ℂ) * (f1_ex - toC (f1xi, f1yi))‖ ≤ ((332 * rHi : Nat) : ℝ) / S_REAL ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    have h1 := mul_le_mul hf1_e (le_trans hs hr) (abs_nonneg s) (by positivity)
    push_cast; linarith [show (332 : ℝ) / S_REAL * ((rHi : ℝ) / S_REAL) = 332 * (rHi : ℝ) / S_REAL ^ 2 by ring]
  have h1_bound : ‖f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi))‖ ≤
      (200 : ℝ) / S_REAL + ((332 * rHi : Nat) : ℝ) / S_REAL ^ 2 + ((5 * S_NAT * r2S : Nat) : ℝ) / (2 * S_REAL ^ 2) := by
    have hsp : f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi)) =
        (f_ex (tm + s) - f_ex tm - (s : ℂ) * f1_ex) + ((f_ex tm - toC (f0xi, f0yi)) + (s : ℂ) * (f1_ex - toC (f1xi, f1yi))) := by ring
    rw [hsp]
    have htr := le_trans (norm_add_le (f_ex (tm + s) - f_ex tm - (s : ℂ) * f1_ex)
        ((f_ex tm - toC (f0xi, f0yi)) + (s : ℂ) * (f1_ex - toC (f1xi, f1yi))))
      (add_le_add le_rfl (norm_add_le (f_ex tm - toC (f0xi, f0yi)) ((s : ℂ) * (f1_ex - toC (f1xi, f1yi)))))
    linarith
  constructor
  · have hm := merge_twoS_ceil (332 * rHi) (5 * S_NAT * r2S)
    have heq : 2 * (332 * rHi) = 664 * rHi := by ring
    rw [heq] at hm; push_cast; rw [add_div]; linarith
  · have hsp2 : f_ex (tm + s) - toC (f0xi, f0yi) =
        (f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi))) + (s : ℂ) * toC (f1xi, f1yi) := by ring
    change ‖f_ex (tm + s) - toC (f0xi, f0yi)‖ ≤ _
    rw [hsp2]
    have htr := norm_add_le (f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi))) ((s : ℂ) * toC (f1xi, f1yi))
    have hf1n : ‖(s : ℂ) * toC (f1xi, f1yi)‖ ≤ ((f1N * rHi : Nat) : ℝ) / S_REAL ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      have h1 := mul_le_mul (norm_toC_le_alpha_max_beta_min f1xi f1yi) (le_trans hs hr) (abs_nonneg s)
        (div_nonneg (Nat.cast_nonneg _) hSpos.le)
      push_cast; linarith [show (f1N : ℝ) / S_REAL * ((rHi : ℝ) / S_REAL) = (f1N : ℝ) * (rHi : ℝ) / S_REAL ^ 2 by ring]
    have hm := merge_twoS_ceil ((f1N + 332) * rHi) (5 * S_NAT * r2S)
    have heq : 2 * ((f1N + 332) * rHi) = 2 * (f1N + 332) * rHi := by ring
    rw [heq] at hm
    have hsum : ((332 * rHi : Nat) : ℝ) / S_REAL ^ 2 + ((f1N * rHi : Nat) : ℝ) / S_REAL ^ 2 =
        (((f1N + 332) * rHi : Nat) : ℝ) / S_REAL ^ 2 := by push_cast; ring
    push_cast; rw [add_div]; linarith

theorem quad_approx_err3 {k d : Nat} (hk : k < 2 ^ d) {rHi r2S r3S : Nat} {r : ℝ}
    (_hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hr3 : r ^ 3 ≤ (r3S : ℝ) / S_REAL)
    {u v : Int} {uR vR : ℝ}
    (hu : |uR - (u : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL))
    (hv : |vR - (v : ℝ) / S_REAL| ≤ 5 / (4 * S_REAL)) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let zp := buildZPowers52 k d
    let q := mkQFactorNat (u, v)
    let omU := S_INT - u
    let f0xi := v + mulF u zp.z1x + mulF omU zp.z2x - 2 * zp.z3x + zp.z4x
    let f0yi := mulF u zp.z1y + mulF omU zp.z2y - 2 * zp.z3y + zp.z4y
    let f1xi := -(mulF u zp.z1y + 2 * mulF omU zp.z2y - 6 * zp.z3y + 4 * zp.z4y)
    let f1yi := mulF u zp.z1x + 2 * mulF omU zp.z2x - 6 * zp.z3x + 4 * zp.z4x
    let f2xi := -(mulF u zp.z1x + 4 * mulF omU zp.z2x - 18 * zp.z3x + 16 * zp.z4x)
    let f2yi := -(mulF u zp.z1y + 4 * mulF omU zp.z2y - 18 * zp.z3y + 16 * zp.z4y)
    let errNum := q.ef0 + (6 * q.ef1 * rHi + 3 * q.ef2 * r2S + q.m3S * r3S + SIX_S_NAT - 1) / SIX_S_NAT
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖(w ^ 2 + (uR : ℂ) * w + (vR : ℂ)) -
        (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi) + ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * toC (f2xi, f2yi))‖ ≤
        (errNum : ℝ) / S_REAL := by
  intro tm zp q omU f0xi f0yi f1xi f1yi f2xi f2yi errNum s hs
  have hSpos := S_REAL_pos
  rcases quad_point_errs hk hu hv with ⟨hf0_e, hf1_e, hf2_e, _, hm3_le⟩
  rcases quad_trig_deriv3 uR vR with ⟨hd1, hd2, hd3, hc3, hb3⟩
  have ht3 := complex_taylor3_bound (by positivity : 0 ≤ |uR| + 8 * |1 - uR| + 118) hd1 hd2 hd3 hc3 hb3 tm s
  set f_ex := fun t : ℝ => (circleMap (0 : ℂ) 1 t - (circleMap 0 1 t) ^ 2) ^ 2 +
    (uR : ℂ) * (circleMap 0 1 t - (circleMap 0 1 t) ^ 2) + (vR : ℂ)
  set z := circleMap (0 : ℂ) 1 tm
  set f1_ex := Complex.I * ((uR : ℂ) * z + (2 * (1 - uR) : ℂ) * z ^ 2 - 6 * z ^ 3 + 4 * z ^ 4)
  set f2_ex := -((uR : ℂ) * z + (4 * (1 - uR) : ℂ) * z ^ 2 - 18 * z ^ 3 + 16 * z ^ 4)
  have hsp : f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi) +
        ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * toC (f2xi, f2yi)) =
      (f_ex (tm + s) - (f_ex tm + f1_ex * (s : ℂ) + ((1 / 2 : ℝ) : ℂ) * f2_ex * (s : ℂ) ^ 2)) +
      (((f_ex tm - toC (f0xi, f0yi)) + (s : ℂ) * (f1_ex - toC (f1xi, f1yi))) +
        ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * (f2_ex - toC (f2xi, f2yi))) := by ring
  change ‖f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi) +
      ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * toC (f2xi, f2yi))‖ ≤ (errNum : ℝ) / S_REAL
  rw [hsp]
  have htr := le_trans (norm_add_le
      (f_ex (tm + s) - (f_ex tm + f1_ex * (s : ℂ) + ((1 / 2 : ℝ) : ℂ) * f2_ex * (s : ℂ) ^ 2))
      (((f_ex tm - toC (f0xi, f0yi)) + (s : ℂ) * (f1_ex - toC (f1xi, f1yi))) +
        ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * (f2_ex - toC (f2xi, f2yi))))
    (add_le_add le_rfl (le_trans (norm_add_le ((f_ex tm - toC (f0xi, f0yi)) + (s : ℂ) * (f1_ex - toC (f1xi, f1yi)))
        (((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * (f2_ex - toC (f2xi, f2yi))))
      (add_le_add (norm_add_le (f_ex tm - toC (f0xi, f0yi)) ((s : ℂ) * (f1_ex - toC (f1xi, f1yi)))) le_rfl)))
  have hs1 : ‖(s : ℂ) * (f1_ex - toC (f1xi, f1yi))‖ ≤ ((q.ef1 * rHi : Nat) : ℝ) / S_REAL ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    have h1 := mul_le_mul hf1_e (le_trans hs hr) (abs_nonneg s) (div_nonneg (Nat.cast_nonneg _) hSpos.le)
    push_cast; linarith [show (q.ef1 : ℝ) / S_REAL * ((rHi : ℝ) / S_REAL) = (q.ef1 : ℝ) * (rHi : ℝ) / S_REAL ^ 2 by ring]
  have hs2 : ‖((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * (f2_ex - toC (f2xi, f2yi))‖ ≤ ((q.ef2 * r2S : Nat) : ℝ) / (2 * S_REAL ^ 2) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq_abs]
    have hs2' : s ^ 2 ≤ (r2S : ℝ) / S_REAL := le_trans (by nlinarith [abs_le.mp hs]) hr2
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hs2' (by norm_num : (0 : ℝ) ≤ 1 / 2)) hf2_e (norm_nonneg _) (by positivity)
    push_cast; linarith [show (1 / 2 : ℝ) * ((r2S : ℝ) / S_REAL) * ((q.ef2 : ℝ) / S_REAL) =
      (q.ef2 : ℝ) * (r2S : ℝ) / (2 * S_REAL ^ 2) by ring]
  have hs3 : (|uR| + 8 * |1 - uR| + 118) * |s| ^ 3 / 6 ≤ ((q.m3S * r3S : Nat) : ℝ) / (6 * S_REAL ^ 2) := by
    have habs3 : |s| ^ 3 ≤ (r3S : ℝ) / S_REAL := le_trans (pow_le_pow_left₀ (abs_nonneg s) hs 3) hr3
    have hm := mul_le_mul hm3_le habs3 (pow_nonneg (abs_nonneg s) 3) (div_nonneg (Nat.cast_nonneg _) hSpos.le)
    push_cast; linarith [show (q.m3S : ℝ) / S_REAL * ((r3S : ℝ) / S_REAL) / 6 = (q.m3S : ℝ) * (r3S : ℝ) / (6 * S_REAL ^ 2) by ring]
  have ht3' : ‖f_ex (tm + s) - (f_ex tm + f1_ex * (s : ℂ) + ((1 / 2 : ℝ) : ℂ) * f2_ex * (s : ℂ) ^ 2)‖ ≤
      (|uR| + 8 * |1 - uR| + 118) * |s| ^ 3 / 6 := by
    convert ht3 using 2
  have hm := merge_sixS_ceil (q.ef1 * rHi) (q.ef2 * r2S) (q.m3S * r3S)
  have heq : 6 * (q.ef1 * rHi) + 3 * (q.ef2 * r2S) + q.m3S * r3S = 6 * q.ef1 * rHi + 3 * q.ef2 * r2S + q.m3S * r3S := by ring
  rw [heq] at hm; dsimp only [errNum]; rw [Nat.cast_add, add_div]; linarith

theorem lin_approx_err3 {k d : Nat} (hk : k < 2 ^ d) {rHi r2S r3S : Nat} {r : ℝ}
    (_hr0 : 0 ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hr3 : r ^ 3 ≤ (r3S : ℝ) / S_REAL)
    {a : Int} {aR : ℝ} (ha : |aR - (a : ℝ) / S_REAL| ≤ 1 / S_REAL) :
    let tm : ℝ := ((2 * k + 1 : ℝ) * π) / (2 : ℝ) ^ (d + 1)
    let zp := buildZPowers52 k d
    let f0xi := a + zp.z1x - zp.z2x
    let f0yi := zp.z1y - zp.z2y
    let f1xi := -(zp.z1y - 2 * zp.z2y)
    let f1yi := zp.z1x - 2 * zp.z2x
    let f2xi := -(zp.z1x - 4 * zp.z2x)
    let f2yi := -(zp.z1y - 4 * zp.z2y)
    let errNum := 200 + (1992 * rHi + 1800 * r2S + 9 * S_NAT * r3S + SIX_S_NAT - 1) / SIX_S_NAT
    ∀ s : ℝ, |s| ≤ r →
      let w : ℂ := circleMap 0 1 (tm + s) - (circleMap 0 1 (tm + s)) ^ 2
      ‖(w + (aR : ℂ)) -
        (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi) + ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * toC (f2xi, f2yi))‖ ≤
        (errNum : ℝ) / S_REAL := by
  intro tm zp f0xi f0yi f1xi f1yi f2xi f2yi errNum s hs
  have hSpos := S_REAL_pos
  rcases lin_point_errs hk ha with ⟨hf0_e, hf1_e, hf2_e⟩
  rcases lin_trig_deriv3 aR with ⟨hd1, hd2, hd3, hc3, hb3⟩
  have ht3 := complex_taylor3_bound (by norm_num : (0 : ℝ) ≤ 9) hd1 hd2 hd3 hc3 hb3 tm s
  set f_ex := fun t : ℝ => circleMap (0 : ℂ) 1 t - (circleMap 0 1 t) ^ 2 + (aR : ℂ)
  set z := circleMap (0 : ℂ) 1 tm
  set f1_ex := Complex.I * (z - 2 * z ^ 2)
  set f2_ex := -(z - 4 * z ^ 2)
  have hsp : f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi) +
        ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * toC (f2xi, f2yi)) =
      (f_ex (tm + s) - (f_ex tm + f1_ex * (s : ℂ) + ((1 / 2 : ℝ) : ℂ) * f2_ex * (s : ℂ) ^ 2)) +
      (((f_ex tm - toC (f0xi, f0yi)) + (s : ℂ) * (f1_ex - toC (f1xi, f1yi))) +
        ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * (f2_ex - toC (f2xi, f2yi))) := by ring
  change ‖f_ex (tm + s) - (toC (f0xi, f0yi) + (s : ℂ) * toC (f1xi, f1yi) +
      ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * toC (f2xi, f2yi))‖ ≤ (errNum : ℝ) / S_REAL
  rw [hsp]
  have htr := le_trans (norm_add_le
      (f_ex (tm + s) - (f_ex tm + f1_ex * (s : ℂ) + ((1 / 2 : ℝ) : ℂ) * f2_ex * (s : ℂ) ^ 2))
      (((f_ex tm - toC (f0xi, f0yi)) + (s : ℂ) * (f1_ex - toC (f1xi, f1yi))) +
        ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * (f2_ex - toC (f2xi, f2yi))))
    (add_le_add le_rfl (le_trans (norm_add_le ((f_ex tm - toC (f0xi, f0yi)) + (s : ℂ) * (f1_ex - toC (f1xi, f1yi)))
        (((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * (f2_ex - toC (f2xi, f2yi))))
      (add_le_add (norm_add_le (f_ex tm - toC (f0xi, f0yi)) ((s : ℂ) * (f1_ex - toC (f1xi, f1yi)))) le_rfl)))
  have hs1 : ‖(s : ℂ) * (f1_ex - toC (f1xi, f1yi))‖ ≤ ((332 * rHi : Nat) : ℝ) / S_REAL ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    have h1 := mul_le_mul hf1_e (le_trans hs hr) (abs_nonneg s) (by positivity)
    push_cast; linarith [show (332 : ℝ) / S_REAL * ((rHi : ℝ) / S_REAL) = 332 * (rHi : ℝ) / S_REAL ^ 2 by ring]
  have hs2 : ‖((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * (f2_ex - toC (f2xi, f2yi))‖ ≤ ((600 * r2S : Nat) : ℝ) / (2 * S_REAL ^ 2) := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), sq_abs]
    have hs2' : s ^ 2 ≤ (r2S : ℝ) / S_REAL := le_trans (by nlinarith [abs_le.mp hs]) hr2
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hs2' (by norm_num : (0 : ℝ) ≤ 1 / 2)) hf2_e (norm_nonneg _) (by positivity)
    push_cast; linarith [show (1 / 2 : ℝ) * ((r2S : ℝ) / S_REAL) * ((600 : ℝ) / S_REAL) =
      600 * (r2S : ℝ) / (2 * S_REAL ^ 2) by ring]
  have hs3 : (9 : ℝ) * |s| ^ 3 / 6 ≤ ((9 * S_NAT * r3S : Nat) : ℝ) / (6 * S_REAL ^ 2) := by
    have habs3 : |s| ^ 3 ≤ (r3S : ℝ) / S_REAL := le_trans (pow_le_pow_left₀ (abs_nonneg s) hs 3) hr3
    push_cast; unfold S_REAL
    have h1 : (9 : ℝ) * (S_NAT : ℝ) * (r3S : ℝ) / (6 * (S_NAT : ℝ) ^ 2) = 9 * ((r3S : ℝ) / (S_NAT : ℝ)) / 6 := by
      field_simp [(show (S_NAT : ℝ) ≠ 0 by unfold S_NAT; norm_num)]
    rw [h1]; unfold S_REAL at habs3; linarith
  have ht3' : ‖f_ex (tm + s) - (f_ex tm + f1_ex * (s : ℂ) + ((1 / 2 : ℝ) : ℂ) * f2_ex * (s : ℂ) ^ 2)‖ ≤
      (9 : ℝ) * |s| ^ 3 / 6 := by
    convert ht3 using 2
  have hm := merge_sixS_ceil (332 * rHi) (600 * r2S) (9 * S_NAT * r3S)
  have heq : 6 * (332 * rHi) + 3 * (600 * r2S) + 9 * S_NAT * r3S = 1992 * rHi + 1800 * r2S + 9 * S_NAT * r3S := by ring
  rw [heq] at hm; dsimp only [errNum]; rw [Nat.cast_add, add_div]; linarith


private lemma o2_poly_an_bound {q1 q2 δ : ℂ} {s : ℝ} {rho eU q2r2 : Nat}
    (hsum : ‖(s : ℂ) * q1‖ + ‖((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * q2‖ + ‖δ‖ ≤ (rho : ℝ) / S_REAL)
    (hδ : ‖δ‖ ≤ (eU : ℝ) / S_REAL)
    (hB : ‖((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * q2‖ ≤ (q2r2 : ℝ) / S_REAL) :
    let u := (s : ℂ) * q1 + ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * q2 + δ
    |(u.re - (u.re ^ 2 - u.im ^ 2) / 2) -
      (q1.re * s + ((q2.re - (q1.re ^ 2 - q1.im ^ 2)) / 2) * s ^ 2)| ≤
      (((eU * (S_NAT + rho) + rho * q2r2 + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL := by
  intro u
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by decide
  set A : ℂ := (s : ℂ) * q1
  set B : ℂ := ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * q2
  have halg : (u.re - (u.re ^ 2 - u.im ^ 2) / 2) -
      (q1.re * s + ((q2.re - (q1.re ^ 2 - q1.im ^ 2)) / 2) * s ^ 2) =
      (δ * (1 - (A + B + ((1 / 2 : ℝ) : ℂ) * δ)) - (A + ((1 / 2 : ℝ) : ℂ) * B) * B).re := by
    have h1 : (u - ((1 / 2 : ℝ) : ℂ) * u ^ 2).re = u.re - (u.re ^ 2 - u.im ^ 2) / 2 := by
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        sq, Complex.mul_re]; ring
    have h2 : (A + B - ((1 / 2 : ℝ) : ℂ) * A ^ 2).re =
        q1.re * s + ((q2.re - (q1.re ^ 2 - q1.im ^ 2)) / 2) * s ^ 2 := by
      simp only [A, B, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, sq, Complex.mul_im]; ring
    have h3 : u - ((1 / 2 : ℝ) : ℂ) * u ^ 2 - (A + B - ((1 / 2 : ℝ) : ℂ) * A ^ 2) =
        δ * (1 - (A + B + ((1 / 2 : ℝ) : ℂ) * δ)) - (A + ((1 / 2 : ℝ) : ℂ) * B) * B := by
      dsimp only [u, A, B]; push_cast; ring
    have h4 := congrArg Complex.re h3
    rw [Complex.sub_re, h1, h2] at h4; exact h4
  rw [halg]
  have h12 : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h12d : ‖((1 / 2 : ℝ) : ℂ) * δ‖ = (1 / 2) * ‖δ‖ := by rw [norm_mul, h12]
  have h12b : ‖((1 / 2 : ℝ) : ℂ) * B‖ = (1 / 2) * ‖B‖ := by rw [norm_mul, h12]
  have ht1 : ‖1 - (A + B + ((1 / 2 : ℝ) : ℂ) * δ)‖ ≤ 1 + (rho : ℝ) / S_REAL := by
    have ha := norm_sub_le (1 : ℂ) (A + B + ((1 / 2 : ℝ) : ℂ) * δ)
    have hb := le_trans (norm_add_le (A + B) (((1 / 2 : ℝ) : ℂ) * δ)) (add_le_add (norm_add_le A B) le_rfl)
    rw [norm_one] at ha; linarith [norm_nonneg δ]
  have ht2 : ‖A + ((1 / 2 : ℝ) : ℂ) * B‖ ≤ (rho : ℝ) / S_REAL := by
    have ha := norm_add_le A (((1 / 2 : ℝ) : ℂ) * B)
    linarith [norm_nonneg B, norm_nonneg δ]
  have hre := Complex.abs_re_le_norm (δ * (1 - (A + B + ((1 / 2 : ℝ) : ℂ) * δ)) - (A + ((1 / 2 : ℝ) : ℂ) * B) * B)
  have htr := norm_sub_le (δ * (1 - (A + B + ((1 / 2 : ℝ) : ℂ) * δ))) ((A + ((1 / 2 : ℝ) : ℂ) * B) * B)
  rw [norm_mul, norm_mul] at htr
  have hm1 := mul_le_mul hδ ht1 (norm_nonneg _) (by positivity)
  have hm2 := mul_le_mul ht2 hB (norm_nonneg _) (by positivity)
  have hc := nat_le_ceil_mul (a := eU * (S_NAT + rho) + rho * q2r2) hSnat_pos
  have h3 : ((eU : ℝ) / S_REAL) * (1 + (rho : ℝ) / S_REAL) + ((rho : ℝ) / S_REAL) * ((q2r2 : ℝ) / S_REAL) ≤
      (((eU * (S_NAT + rho) + rho * q2r2 + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL := by
    have heq : ((eU : ℝ) / S_REAL) * (1 + (rho : ℝ) / S_REAL) + ((rho : ℝ) / S_REAL) * ((q2r2 : ℝ) / S_REAL) =
        (((eU * (S_NAT + rho) + rho * q2r2 : Nat) : ℝ) / S_REAL) / S_REAL := by
      push_cast; unfold S_REAL; field_simp [(show (S_NAT : ℝ) ≠ 0 by unfold S_NAT; norm_num)]
    rw [heq]; apply div_le_div_of_nonneg_right _ hSpos.le
    rw [div_le_iff₀ hSpos]
    have hR : ((eU * (S_NAT + rho) + rho * q2r2 : Nat) : ℝ) ≤
        ((((eU * (S_NAT + rho) + rho * q2r2 + S_NAT - 1) / S_NAT) * S_NAT : Nat) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul] at hR; unfold S_REAL; exact hR
  linarith

private lemma o2_round_bound {q1 q2 : ℂ} {q1x q1y q2x : Int} {s : ℝ}
    (hs1 : |s| ≤ 1) (hAq : ‖q1‖ * |s| ≤ 1)
    (hq1x : |q1.re - (q1x : ℝ) / S_REAL| ≤ 1 / S_REAL)
    (hq1y : |q1.im - (q1y : ℝ) / S_REAL| ≤ 1 / S_REAL)
    (hq2x : |q2.re - (q2x : ℝ) / S_REAL| ≤ 1 / S_REAL) :
    |(q1.re * s + ((q2.re - (q1.re ^ 2 - q1.im ^ 2)) / 2) * s ^ 2) -
      (((q1x : ℝ) / S_REAL) * s +
        (((q2x : ℝ) / S_REAL - (((q1x : ℝ) / S_REAL) ^ 2 - ((q1y : ℝ) / S_REAL) ^ 2)) / 2) * s ^ 2)| ≤
      (16 : ℝ) / S_REAL := by
  have hSpos := S_REAL_pos
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_le.mp hs1]
  have hsq : ∀ (a b : ℝ), |a - b| ≤ 1 / S_REAL → |a| * |s| ≤ 1 → |(a ^ 2 - b ^ 2) * s ^ 2| ≤ 3 / S_REAL := by
    intro a b hab has
    rw [show (a ^ 2 - b ^ 2) * s ^ 2 = (a - b) * ((a + b) * s) * s by ring, abs_mul, abs_mul]
    have hab_s : |(a + b) * s| ≤ 3 := by
      have h1 : |a + b| ≤ 2 * |a| + 1 / S_REAL := by
        have htr := abs_add_le (2 * a) (b - a)
        rw [show 2 * a + (b - a) = a + b by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm] at htr
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg s)
      rw [← abs_mul] at h2
      have hS1 : 1 / S_REAL ≤ 1 := by rw [div_le_one hSpos]; unfold S_REAL S_NAT; norm_num
      nlinarith [abs_nonneg s]
    have h3 := mul_le_mul hab hab_s (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul h3 hs1 (abs_nonneg s) (by positivity)
    linarith [show (1 / S_REAL) * 3 * 1 = 3 / S_REAL by ring]
  have hqx := hsq q1.re ((q1x : ℝ) / S_REAL) hq1x (le_trans (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm q1) (abs_nonneg s)) hAq)
  have hqy := hsq q1.im ((q1y : ℝ) / S_REAL) hq1y (le_trans (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm q1) (abs_nonneg s)) hAq)
  rw [show (q1.re * s + ((q2.re - (q1.re ^ 2 - q1.im ^ 2)) / 2) * s ^ 2) -
      (((q1x : ℝ) / S_REAL) * s + (((q2x : ℝ) / S_REAL - (((q1x : ℝ) / S_REAL) ^ 2 - ((q1y : ℝ) / S_REAL) ^ 2)) / 2) * s ^ 2) =
      (q1.re - (q1x : ℝ) / S_REAL) * s + ((q2.re - (q2x : ℝ) / S_REAL) * s ^ 2 -
        ((q1.re ^ 2 - ((q1x : ℝ) / S_REAL) ^ 2) * s ^ 2 - (q1.im ^ 2 - ((q1y : ℝ) / S_REAL) ^ 2) * s ^ 2)) / 2 by ring]
  have h1 : |(q1.re - (q1x : ℝ) / S_REAL) * s| ≤ 1 / S_REAL := by rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg (q1.re - (q1x : ℝ) / S_REAL)]
  have h2 : |(q2.re - (q2x : ℝ) / S_REAL) * s ^ 2| ≤ 1 / S_REAL := by rw [abs_mul, abs_of_nonneg (sq_nonneg s)]; nlinarith [sq_nonneg s, abs_nonneg (q2.re - (q2x : ℝ) / S_REAL)]
  set t1 := (q1.re - (q1x : ℝ) / S_REAL) * s
  set t2 := (q2.re - (q2x : ℝ) / S_REAL) * s ^ 2
  set t3 := (q1.re ^ 2 - ((q1x : ℝ) / S_REAL) ^ 2) * s ^ 2
  set t4 := (q1.im ^ 2 - ((q1y : ℝ) / S_REAL) ^ 2) * s ^ 2
  have htr1 := abs_add_le t1 ((t2 - (t3 - t4)) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htr1
  have htr2 := le_trans (abs_sub t2 (t3 - t4)) (add_le_add le_rfl (abs_sub t3 t4))
  have h1S : (0 : ℝ) < 1 / S_REAL := by positivity
  linarith [show (3 : ℝ) / S_REAL = 3 * (1 / S_REAL) by ring, show (16 : ℝ) / S_REAL = 16 * (1 / S_REAL) by ring]

private lemma o2_logTail_bound {rho : Nat} (hrho_lt_S : rho < S_NAT) :
    ((rho : ℝ) / S_REAL) ^ 3 / (3 * (1 - (rho : ℝ) / S_REAL)) ≤
      (((rho * rho * rho + THREE_S_NAT * (S_NAT - rho) - 1) / (THREE_S_NAT * (S_NAT - rho)) : Nat) : ℝ) / S_REAL := by
  have hSpos := S_REAL_pos
  have hden_pos : 0 < THREE_S_NAT * (S_NAT - rho) := Nat.mul_pos (by decide) (by omega)
  have h3S : (THREE_S_NAT : ℝ) = 3 * S_REAL := by unfold THREE_S_NAT S_REAL S_NAT; norm_num
  have hsubR : ((S_NAT - rho : Nat) : ℝ) = S_REAL - (rho : ℝ) := by unfold S_REAL; rw [Nat.cast_sub hrho_lt_S.le]
  have hSr_pos : 0 < S_REAL - (rho : ℝ) := by linarith [show (rho : ℝ) < S_REAL by unfold S_REAL; exact_mod_cast hrho_lt_S]
  have heq : ((rho : ℝ) / S_REAL) ^ 3 / (3 * (1 - (rho : ℝ) / S_REAL)) =
      ((rho : ℝ) ^ 3 / (3 * S_REAL * (S_REAL - (rho : ℝ)))) / S_REAL := by
    field_simp [hSpos.ne', hSr_pos.ne']
  rw [heq]
  have hc := nat_le_ceil_mul (a := rho * rho * rho) hden_pos
  have hR : (rho : ℝ) ^ 3 / (3 * S_REAL * (S_REAL - (rho : ℝ))) ≤
      (((rho * rho * rho + THREE_S_NAT * (S_NAT - rho) - 1) / (THREE_S_NAT * (S_NAT - rho)) : Nat) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((rho * rho * rho : Nat) : ℝ) ≤
        ((((rho * rho * rho + THREE_S_NAT * (S_NAT - rho) - 1) / (THREE_S_NAT * (S_NAT - rho))) *
          (THREE_S_NAT * (S_NAT - rho)) : Nat) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h3S, hsubR] at h1
    have hpow : (rho : ℝ) ^ 3 = (rho : ℝ) * (rho : ℝ) * (rho : ℝ) := by ring
    linarith
  exact div_le_div_of_nonneg_right hR hSpos.le

private lemma o2_q_re_im_err {f0x f0y fx fy : Int} (hnsq_pos : 0 < f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs) :
    let nsq := f0x.natAbs * f0x.natAbs + f0y.natAbs * f0y.natAbs
    let q := toC (fx, fy) / toC (f0x, f0y)
    |q.re - (divFloorInt ((fx * f0x + fy * f0y) * S_INT) nsq : ℝ) / S_REAL| ≤ 1 / S_REAL ∧
    |q.im - (divFloorInt ((fy * f0x - fx * f0y) * S_INT) nsq : ℝ) / S_REAL| ≤ 1 / S_REAL := by
  intro nsq q
  have hSpos := S_REAL_pos
  have hnsq_eq : Complex.normSq (toC (f0x, f0y)) = (nsq : ℝ) / S_REAL ^ 2 := by
    rw [← Complex.sq_norm, norm_toC_sq_eq]
  have hnsqR : (nsq : ℝ) ≠ 0 := (Nat.cast_pos.mpr hnsq_pos).ne'
  constructor
  · have hre : q.re = ((fx * f0x + fy * f0y : Int) : ℝ) / (nsq : ℝ) := by
      dsimp only [q]; rw [Complex.div_re, hnsq_eq]; simp only [toC_re, toC_im, Int.cast_add, Int.cast_mul]
      field_simp [hSpos.ne', hnsqR]
    rw [hre]; exact divFloor_rat_err hnsq_pos
  · have him : q.im = ((fy * f0x - fx * f0y : Int) : ℝ) / (nsq : ℝ) := by
      dsimp only [q]; rw [Complex.div_im, hnsq_eq]; simp only [toC_re, toC_im, Int.cast_sub, Int.cast_mul]
      field_simp [hSpos.ne', hnsqR]
    rw [him]; exact divFloor_rat_err hnsq_pos

private lemma o2_pt_drop_bound {u : ℂ} {rho logTail dl : Nat}
    (hlog_le : logTail ≤ dl) (hu_le : ‖u‖ ≤ (rho : ℝ) / S_REAL)
    (hftc : |Real.log ‖1 + u‖ - (u.re - (u.re ^ 2 - u.im ^ 2) / 2)| ≤ (logTail : ℝ) / S_REAL) :
    -(((dl + rho + (rho * rho + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL) ≤ Real.log ‖1 + u‖ := by
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by decide
  have h1 := (abs_le.mp hftc).1
  have h2 : |u.re| ≤ (rho : ℝ) / S_REAL := le_trans (Complex.abs_re_le_norm u) hu_le
  have h3 : |(u.re ^ 2 - u.im ^ 2) / 2| ≤ ((rho : ℝ) / S_REAL) ^ 2 := by
    have ha : |u.re ^ 2 - u.im ^ 2| ≤ ‖u‖ ^ 2 := by
      have hre := Complex.abs_re_le_norm (u ^ 2)
      rw [sq, Complex.mul_re, ← sq, ← sq, ← sq, norm_pow] at hre; exact hre
    have hb : ‖u‖ ^ 2 ≤ ((rho : ℝ) / S_REAL) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_le 2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [sq_nonneg ((rho : ℝ) / S_REAL)]
  have hc := nat_le_ceil_mul (a := rho * rho) hSnat_pos
  have h4 : ((rho : ℝ) / S_REAL) ^ 2 ≤ (((rho * rho + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hSpos) hSpos]
    have hR : ((rho * rho : Nat) : ℝ) ≤ ((((rho * rho + S_NAT - 1) / S_NAT) * S_NAT : Nat) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_mul, Nat.cast_mul] at hR; unfold S_REAL; nlinarith [S_REAL_pos]
  have h5 : (logTail : ℝ) / S_REAL ≤ (dl : ℝ) / S_REAL :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlog_le) hSpos.le
  have hcast : ((dl + rho + (rho * rho + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL =
      (dl : ℝ) / S_REAL + (rho : ℝ) / S_REAL + (((rho * rho + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL := by
    rw [Nat.cast_add, Nat.cast_add]; ring
  rw [hcast]; linarith [neg_abs_le u.re, le_abs_self ((u.re ^ 2 - u.im ^ 2) / 2)]

theorem factor_o2_step {fval : ℂ} {f0x f0y f1x f1y f2x f2y : Int} {errNum rHi r2S : Nat} {r s : ℝ}
    (hs : |s| ≤ r) (hr : r ≤ (rHi : ℝ) / S_REAL) (hr2 : r ^ 2 ≤ (r2S : ℝ) / S_REAL)
    (hrHi_lt : rHi < S_NAT)
    (happrox : ‖fval - (toC (f0x, f0y) + (s : ℂ) * toC (f1x, f1y) +
      ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * toC (f2x, f2y))‖ ≤ (errNum : ℝ) / S_REAL)
    (ha0_pos : 0 < (12 * (if f0x.natAbs ≥ f0y.natAbs then f0x.natAbs else f0y.natAbs) +
      5 * (if f0x.natAbs ≥ f0y.natAbs then f0y.natAbs else f0x.natAbs)) / 13)
    (hrho_lt :
      let a0Norm := (12 * (if f0x.natAbs ≥ f0y.natAbs then f0x.natAbs else f0y.natAbs) +
        5 * (if f0x.natAbs ≥ f0y.natAbs then f0y.natAbs else f0x.natAbs)) / 13
      let f1N := if f1x.natAbs ≥ f1y.natAbs then f1x.natAbs + (f1y.natAbs + 1) / 2
                 else f1y.natAbs + (f1x.natAbs + 1) / 2
      let f2N := if f2x.natAbs ≥ f2y.natAbs then f2x.natAbs + (f2y.natAbs + 1) / 2
                 else f2y.natAbs + (f2x.natAbs + 1) / 2
      (2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT + 2 * a0Norm - 1) / (2 * a0Norm) + 8 < RHO_MAX) :
    let ax := f0x.natAbs
    let ay := f0y.natAbs
    let nsq := ax * ax + ay * ay
    let a0Norm := (12 * (if ax ≥ ay then ax else ay) + 5 * (if ax ≥ ay then ay else ax)) / 13
    let f1N := if f1x.natAbs ≥ f1y.natAbs then f1x.natAbs + (f1y.natAbs + 1) / 2
               else f1y.natAbs + (f1x.natAbs + 1) / 2
    let f2N := if f2x.natAbs ≥ f2y.natAbs then f2x.natAbs + (f2y.natAbs + 1) / 2
               else f2y.natAbs + (f2x.natAbs + 1) / 2
    let rho := (2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT + 2 * a0Norm - 1) / (2 * a0Norm) + 8
    let eU := (errNum * S_NAT + a0Norm - 1) / a0Norm + 8
    let q2r2 := (f2N * r2S + 2 * a0Norm - 1) / (2 * a0Norm) + 4
    let logTail := (rho * rho * rho + THREE_S_NAT * (S_NAT - rho) - 1) / (THREE_S_NAT * (S_NAT - rho))
    let polyTail := (eU * (S_NAT + rho) + rho * q2r2 + S_NAT - 1) / S_NAT + 16
    let dl := logTail + polyTail
    let q1x := divFloorInt ((f1x * f0x + f1y * f0y) * S_INT) nsq
    let q1y := divFloorInt ((f1y * f0x - f1x * f0y) * S_INT) nsq
    let q2x := divFloorInt ((f2x * f0x + f2y * f0y) * S_INT) nsq
    let q1x2 := (q1x.natAbs * q1x.natAbs) / S_NAT
    let q1y2 := (q1y.natAbs * q1y.natAbs) / S_NAT
    let c2Lo := divFloorInt (q2x + Int.ofNat q1y2 - Int.ofNat q1x2 - 2) 2
    let c2Hi := divCeilInt (q2x + Int.ofNat q1y2 - Int.ofNat q1x2 + 2) 2
    fval ≠ 0 ∧
    (1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2) + ((q1x : ℝ) / S_REAL) * s +
      ((c2Lo : ℝ) / S_REAL) * s ^ 2 - (dl : ℝ) / S_REAL ≤ Real.log ‖fval‖ ∧
    Real.log ‖fval‖ ≤ (1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2) + ((q1x : ℝ) / S_REAL) * s +
      ((c2Hi : ℝ) / S_REAL) * s ^ 2 + (dl : ℝ) / S_REAL ∧
    (1 / 2 : ℝ) * Real.log ((nsq : ℝ) / S_REAL ^ 2) -
      ((dl + rho + (rho * rho + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL ≤ Real.log ‖fval‖ := by
  intro ax ay nsq a0Norm f1N f2N rho eU q2r2 logTail polyTail dl q1x q1y q2x q1x2 q1y2 c2Lo c2Hi
  have hSpos := S_REAL_pos
  have hSnat_pos : 0 < S_NAT := by decide
  have ha0_le : (a0Norm : ℝ) / S_REAL ≤ ‖toC (f0x, f0y)‖ := a0Norm_div_S_le_norm_toC f0x f0y
  have ha0R_pos : (0 : ℝ) < (a0Norm : ℝ) := Nat.cast_pos.mpr ha0_pos
  have hf0_pos : 0 < ‖toC (f0x, f0y)‖ := lt_of_lt_of_le (div_pos ha0R_pos hSpos) ha0_le
  have hf0_ne : toC (f0x, f0y) ≠ 0 := norm_pos_iff.mp hf0_pos
  have hnsq_pos : 0 < nsq := by
    have h1 := norm_toC_sq_eq f0x f0y
    have h2 : 0 < (nsq : ℝ) / S_REAL ^ 2 := by rw [← h1]; positivity
    exact_mod_cast (div_pos_iff_of_pos_right (sq_pos_of_pos hSpos)).mp h2
  set f0 := toC (f0x, f0y)
  set f1 := toC (f1x, f1y)
  set f2 := toC (f2x, f2y)
  set q1 := f1 / f0
  set q2 := f2 / f0
  set A : ℂ := (s : ℂ) * q1
  set B : ℂ := ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * q2
  set δ : ℂ := (fval - (f0 + (s : ℂ) * f1 + ((1 / 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 * f2)) / f0
  set u : ℂ := (fval - f0) / f0
  have hu_eq : u = A + B + δ := by dsimp only [u, A, B, δ, q1, q2]; field_simp [hf0_ne]; ring
  have h1pu : fval = f0 * (1 + u) := by dsimp only [u]; field_simp [hf0_ne]; ring
  have hs2_le : s ^ 2 ≤ (r2S : ℝ) / S_REAL := le_trans (by nlinarith [abs_le.mp hs]) hr2
  have hA_le : ‖A‖ ≤ ((f1N : ℝ) * (rHi : ℝ)) / ((a0Norm : ℝ) * S_REAL) := by
    dsimp only [A, q1]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div]
    have hdiv : ‖f1‖ / ‖f0‖ ≤ ((f1N : ℝ) / S_REAL) / ((a0Norm : ℝ) / S_REAL) :=
      div_le_div₀ (by positivity) (norm_toC_le_alpha_max_beta_min f1x f1y) (div_pos ha0R_pos hSpos) ha0_le
    have hm := mul_le_mul (le_trans hs hr) hdiv (by positivity) (by positivity)
    linarith [show ((rHi : ℝ) / S_REAL) * (((f1N : ℝ) / S_REAL) / ((a0Norm : ℝ) / S_REAL)) =
      ((f1N : ℝ) * (rHi : ℝ)) / ((a0Norm : ℝ) * S_REAL) by field_simp [hSpos.ne', ha0R_pos.ne']]
  have h12 : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hB_le : ‖B‖ ≤ ((f2N : ℝ) * (r2S : ℝ)) / (2 * (a0Norm : ℝ) * S_REAL) := by
    dsimp only [B, q2]; rw [norm_mul, norm_mul, h12, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_div]
    have hdiv : ‖f2‖ / ‖f0‖ ≤ ((f2N : ℝ) / S_REAL) / ((a0Norm : ℝ) / S_REAL) :=
      div_le_div₀ (by positivity) (norm_toC_le_alpha_max_beta_min f2x f2y) (div_pos ha0R_pos hSpos) ha0_le
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hs2_le (by norm_num : (0 : ℝ) ≤ 1 / 2)) hdiv (by positivity) (by positivity)
    linarith [show (1 / 2 : ℝ) * ((r2S : ℝ) / S_REAL) * (((f2N : ℝ) / S_REAL) / ((a0Norm : ℝ) / S_REAL)) =
      ((f2N : ℝ) * (r2S : ℝ)) / (2 * (a0Norm : ℝ) * S_REAL) by field_simp [hSpos.ne', ha0R_pos.ne']]
  have hδ_raw : ‖δ‖ ≤ (errNum : ℝ) / (a0Norm : ℝ) := by
    dsimp only [δ]; rw [norm_div]
    have h1 := div_le_div₀ (by positivity) happrox (div_pos ha0R_pos hSpos) ha0_le
    rwa [div_div_div_cancel_right₀ hSpos.ne' _ _] at h1
  have hδ_le : ‖δ‖ ≤ (eU : ℝ) / S_REAL := by
    have hc := nat_le_ceil_mul (a := errNum * S_NAT) ha0_pos
    have h1 : (errNum : ℝ) / (a0Norm : ℝ) ≤ (((errNum * S_NAT + a0Norm - 1) / a0Norm : Nat) : ℝ) / S_REAL := by
      rw [div_le_div_iff₀ ha0R_pos hSpos]
      have hR : ((errNum * S_NAT : Nat) : ℝ) ≤ ((((errNum * S_NAT + a0Norm - 1) / a0Norm) * a0Norm : Nat) : ℝ) := by exact_mod_cast hc
      rw [Nat.cast_mul, Nat.cast_mul] at hR; unfold S_REAL; linarith
    have h2 : (((errNum * S_NAT + a0Norm - 1) / a0Norm : Nat) : ℝ) ≤ (eU : ℝ) := by exact_mod_cast (Nat.le_add_right _ 8 : _ ≤ eU)
    exact le_trans hδ_raw (le_trans h1 (div_le_div_of_nonneg_right h2 hSpos.le))
  have h2a0_pos : 0 < 2 * a0Norm := Nat.mul_pos (by norm_num) ha0_pos
  have hB_q2r2 : ‖B‖ ≤ (q2r2 : ℝ) / S_REAL := by
    have hc := nat_le_ceil_mul (a := f2N * r2S) h2a0_pos
    have h2 : ((f2N : ℝ) * (r2S : ℝ)) / (2 * (a0Norm : ℝ)) ≤ (((f2N * r2S + 2 * a0Norm - 1) / (2 * a0Norm) : Nat) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have hR : ((f2N * r2S : Nat) : ℝ) ≤ ((((f2N * r2S + 2 * a0Norm - 1) / (2 * a0Norm)) * (2 * a0Norm) : Nat) : ℝ) := by exact_mod_cast hc
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hR; push_cast at hR; linarith
    have h3 : (((f2N * r2S + 2 * a0Norm - 1) / (2 * a0Norm) : Nat) : ℝ) ≤ (q2r2 : ℝ) := by exact_mod_cast (Nat.le_add_right _ 4 : _ ≤ q2r2)
    have h4 := div_le_div_of_nonneg_right (le_trans h2 h3) hSpos.le
    linarith [show ((f2N : ℝ) * (r2S : ℝ)) / (2 * (a0Norm : ℝ)) / S_REAL = ((f2N : ℝ) * (r2S : ℝ)) / (2 * (a0Norm : ℝ) * S_REAL) by ring]
  have hsum_le : ‖A‖ + ‖B‖ + ‖δ‖ ≤ (rho : ℝ) / S_REAL := by
    have hc := nat_le_ceil_mul (a := 2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT) h2a0_pos
    have h1 : ((2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT : Nat) : ℝ) / (2 * (a0Norm : ℝ)) ≤
        (((2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT + 2 * a0Norm - 1) / (2 * a0Norm) : Nat) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have hR : ((2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT : Nat) : ℝ) ≤
          ((((2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT + 2 * a0Norm - 1) / (2 * a0Norm)) * (2 * a0Norm) : Nat) : ℝ) := by
        exact_mod_cast hc
      rw [Nat.cast_mul, Nat.cast_mul] at hR; simpa using hR
    have hcomb : ((f1N : ℝ) * (rHi : ℝ)) / ((a0Norm : ℝ) * S_REAL) +
        ((f2N : ℝ) * (r2S : ℝ)) / (2 * (a0Norm : ℝ) * S_REAL) + (errNum : ℝ) / (a0Norm : ℝ) =
        (((2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT : Nat) : ℝ) / (2 * (a0Norm : ℝ))) / S_REAL := by
      push_cast; unfold S_REAL; field_simp [(show (S_NAT : ℝ) ≠ 0 by unfold S_NAT; norm_num), ha0R_pos.ne']
    have h2 : (((2 * f1N * rHi + f2N * r2S + 2 * errNum * S_NAT + 2 * a0Norm - 1) / (2 * a0Norm) : Nat) : ℝ) ≤ (rho : ℝ) := by
      exact_mod_cast (Nat.le_add_right _ 8 : _ ≤ rho)
    have h3 := div_le_div_of_nonneg_right (le_trans h1 h2) hSpos.le
    linarith
  have hu_le : ‖u‖ ≤ (rho : ℝ) / S_REAL := by
    calc ‖u‖ = ‖A + B + δ‖ := by rw [hu_eq]
      _ ≤ ‖A‖ + ‖B‖ + ‖δ‖ := le_trans (norm_add_le (A + B) δ) (add_le_add (norm_add_le A B) le_rfl)
      _ ≤ (rho : ℝ) / S_REAL := hsum_le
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
  have hftc_dl : |Real.log ‖1 + u‖ - (u.re - (u.re ^ 2 - u.im ^ 2) / 2)| ≤ (logTail : ℝ) / S_REAL :=
    le_trans (real_log_norm_one_add_ord2 (by positivity) hρ1 hu_le) (o2_logTail_bound hrho_lt_S)
  have hpoly_an := o2_poly_an_bound hsum_le hδ_le hB_q2r2
  rw [← hu_eq] at hpoly_an
  rcases o2_q_re_im_err (fx := f1x) (fy := f1y) hnsq_pos with ⟨hq1x_e, hq1y_e⟩
  rcases o2_q_re_im_err (fx := f2x) (fy := f2y) hnsq_pos with ⟨hq2x_e, _⟩
  have hr_lt1 : |s| ≤ 1 := by
    have h1 : (rHi : ℝ) / S_REAL ≤ 1 := by rw [div_le_one hSpos]; unfold S_REAL; exact_mod_cast hrHi_lt.le
    linarith [le_trans hs hr]
  have hAq : ‖q1‖ * |s| ≤ 1 := by
    have h1 : ‖q1‖ * |s| = ‖A‖ := by dsimp only [A]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    linarith [norm_nonneg B, norm_nonneg δ]
  have hround_tot := o2_round_bound hr_lt1 hAq hq1x_e hq1y_e hq2x_e
  rcases c2_bounds q1x q1y q2x with ⟨hc2Lo_le, hc2Hi_ge⟩
  have hdl_eq : (dl : ℝ) / S_REAL = (logTail : ℝ) / S_REAL +
      (((eU * (S_NAT + rho) + rho * q2r2 + S_NAT - 1) / S_NAT : Nat) : ℝ) / S_REAL + 16 / S_REAL := by
    dsimp only [dl, polyTail]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]; ring
  have hcomb_abs : |Real.log ‖1 + u‖ - (((q1x : ℝ) / S_REAL) * s +
      (((q2x : ℝ) / S_REAL - (((q1x : ℝ) / S_REAL) ^ 2 - ((q1y : ℝ) / S_REAL) ^ 2)) / 2) * s ^ 2)| ≤
      (dl : ℝ) / S_REAL := by
    set X := u.re - (u.re ^ 2 - u.im ^ 2) / 2
    set Y := q1.re * s + ((q2.re - (q1.re ^ 2 - q1.im ^ 2)) / 2) * s ^ 2
    set Z := ((q1x : ℝ) / S_REAL) * s + (((q2x : ℝ) / S_REAL - (((q1x : ℝ) / S_REAL) ^ 2 - ((q1y : ℝ) / S_REAL) ^ 2)) / 2) * s ^ 2
    rw [show Real.log ‖1 + u‖ - Z = (Real.log ‖1 + u‖ - X) + ((X - Y) + (Y - Z)) by ring]
    have htr := le_trans (abs_add_le (Real.log ‖1 + u‖ - X) ((X - Y) + (Y - Z)))
      (add_le_add le_rfl (abs_add_le (X - Y) (Y - Z)))
    rw [hdl_eq]; linarith only [htr, hftc_dl, hpoly_an, hround_tot]
  refine ⟨hfval_ne, ?_, ?_, ?_⟩
  · rw [hlog_split]; have h1 := (abs_le.mp hcomb_abs).1; have h2 := mul_le_mul_of_nonneg_right hc2Lo_le (sq_nonneg s); linarith only [h1, h2]
  · rw [hlog_split]; have h1 := (abs_le.mp hcomb_abs).2; have h2 := mul_le_mul_of_nonneg_right hc2Hi_ge (sq_nonneg s); linarith only [h1, h2]
  · rw [hlog_split, sub_eq_add_neg]
    exact add_le_add le_rfl (o2_pt_drop_bound (Nat.le_add_right logTail polyTail) hu_le hftc_dl)

end ZhangZagierC82aUB
