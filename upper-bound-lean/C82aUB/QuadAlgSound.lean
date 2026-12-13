module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.FieldDivision
public import C82aUB.Doche
public import C82aUB.KernelSound
public import C82aUB.QuadCore


@[expose] public section

namespace ZhangZagierC82aUB

open Real Complex MeasureTheory Polynomial


noncomputable def listToPolyZ : List Int → Polynomial ℤ
  | [] => 0
  | c :: rest => Polynomial.C c + Polynomial.X * listToPolyZ rest

noncomputable def listToPolyMod (p : Nat) : List Nat → Polynomial (ZMod p)
  | [] => 0
  | c :: rest => Polynomial.C (c : ZMod p) + Polynomial.X * listToPolyMod p rest

theorem modP_cast_zmod (p : Nat) (hp : 0 < p) (x : Int) :
    ((modP p x : Nat) : ZMod p) = (x : ZMod p) := by
  unfold modP
  set r := x % Int.ofNat p
  have hr_mod : (r : ZMod p) = (x : ZMod p) := by
    have hdiv : x = Int.ofNat p * (x / Int.ofNat p) + r := by
      linarith [Int.emod_add_mul_ediv x (Int.ofNat p)]
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hdiv
    have hp0 : ((Int.ofNat p : ℤ) : ZMod p) = 0 := by
      change ((p : ℤ) : ZMod p) = 0
      rw [Int.cast_natCast, ZMod.natCast_self]
    simp only [Int.cast_add, Int.cast_mul, hp0, zero_mul, zero_add] at hcast
    exact hcast.symm
  have hp_ne : Int.ofNat p ≠ 0 := by
    change (p : ℤ) ≠ 0
    exact Int.natCast_ne_zero.mpr hp.ne'
  have hr_ge : 0 ≤ r := Int.emod_nonneg x hp_ne
  have hnot : ¬ (r < 0) := not_lt.mpr hr_ge
  simp only [hnot, ↓reduceIte]
  rw [← hr_mod]
  have hto : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_ge
  rw [← Int.cast_natCast (R := ZMod p), hto]

theorem listToPolyZ_map_zmod (p : Nat) (hp : 0 < p) (cs : List Int) :
    (listToPolyZ cs).map (Int.castRingHom (ZMod p)) = listToPolyMod p (cs.map (modP p)) := by
  induction cs with
  | nil => simp [listToPolyZ, listToPolyMod]
  | cons c rest ih =>
    simp only [listToPolyZ, listToPolyMod, List.map_cons, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, Int.coe_castRingHom]
    rw [ih, modP_cast_zmod p hp c]

theorem listToPolyMod_polyAddMod (p : Nat) (as bs : List Nat) :
    listToPolyMod p (polyAddMod p as bs) = listToPolyMod p as + listToPolyMod p bs := by
  induction as generalizing bs with
  | nil =>
    simp only [polyAddMod, listToPolyMod, zero_add]
    induction bs with
    | nil => simp [listToPolyMod]
    | cons b r ihr =>
      simp only [List.map_cons, listToPolyMod, ZMod.natCast_mod, ihr]
  | cons a rest ih =>
    cases bs with
    | nil =>
      simp only [polyAddMod, listToPolyMod, add_zero]
      have hmap : ∀ l : List Nat, listToPolyMod p (l.map (· % p)) = listToPolyMod p l := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ihx => simp only [List.map_cons, listToPolyMod, ZMod.natCast_mod, ihx]
      exact hmap (a :: rest)
    | cons b brest =>
      simp only [polyAddMod, listToPolyMod, ZMod.natCast_mod, Nat.cast_add, Polynomial.C_add, ih]
      ring

theorem listToPolyMod_polyScaleShiftAddMod (p : Nat) (c : Nat) :
    ∀ (bs acc : List Nat),
      listToPolyMod p (polyScaleShiftAddMod p c bs acc) =
        listToPolyMod p acc + Polynomial.C (c : ZMod p) * listToPolyMod p bs
  | [], ys => by simp [polyScaleShiftAddMod, listToPolyMod]
  | b0 :: b1 :: bss, y0 :: y1 :: ys => by
      simp only [polyScaleShiftAddMod, listToPolyMod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        Polynomial.C_add, Polynomial.C_mul, listToPolyMod_polyScaleShiftAddMod p c bss ys]
      ring
  | b :: bss, [] => by
      simp only [polyScaleShiftAddMod, listToPolyMod, zero_add, ZMod.natCast_mod, Nat.cast_mul,
        Polynomial.C_mul, listToPolyMod_polyScaleShiftAddMod p c bss []]
      ring
  | b :: bss, [y] => by
      simp only [polyScaleShiftAddMod, listToPolyMod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        Polynomial.C_add, Polynomial.C_mul, listToPolyMod_polyScaleShiftAddMod p c bss []]
      ring
  | [b], y0 :: y1 :: ys => by
      simp only [polyScaleShiftAddMod, listToPolyMod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        Polynomial.C_add, Polynomial.C_mul]
      ring

theorem listToPolyMod_polyMulModAux (p : Nat) (as bs : List Nat) :
    listToPolyMod p (polyMulModAux p as bs) = listToPolyMod p as * listToPolyMod p bs := by
  induction as with
  | nil => simp [polyMulModAux, listToPolyMod]
  | cons a rest ih =>
    simp only [polyMulModAux, listToPolyMod]
    rw [listToPolyMod_polyScaleShiftAddMod]
    simp only [listToPolyMod, Nat.cast_zero, Polynomial.C_0, zero_add, ih]
    ring

theorem listToPolyMod_isOnePolyMod (p : Nat) (cs : List Nat) (h : isOnePolyMod cs = true) :
    listToPolyMod p cs = 1 := by
  cases cs with
  | nil => simp [isOnePolyMod] at h
  | cons a rest =>
    cases a with
    | zero => simp [isOnePolyMod] at h
    | succ a' =>
      cases a' with
      | succ _ => simp [isOnePolyMod] at h
      | zero =>
        simp only [isOnePolyMod] at h
        have hzero : ∀ l : List Nat, l.all (· == 0) = true → listToPolyMod p l = 0 := by
          intro l hl; induction l with
          | nil => rfl
          | cons x xs ihx =>
            simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hl
            simp [listToPolyMod, hl.1, ihx hl.2]
        simp [listToPolyMod, hzero rest h]

private theorem coeff_finset_sum_int {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (i : ℕ) :
    (∑ x ∈ s, f x).coeff i = ∑ x ∈ s, (f x).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha]

theorem checkPolyLast_sound {cs : List Int} {deg : Nat} {lc : Int}
    (h : checkPolyLast cs deg lc = true) :
    (listToPolyZ cs).natDegree = deg ∧ (listToPolyZ cs).leadingCoeff = lc ∧
    listToPolyZ cs ≠ 0 ∧ (lc = 1 → (listToPolyZ cs).Monic) := by
  unfold checkPolyLast at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨⟨hlen, hlast⟩, hlc_ne⟩
  have hcs_ne : cs ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
  have hsplit : cs = cs.dropLast ++ [lc] := by
    have h1 := List.dropLast_append_getLast hcs_ne
    have h2 : cs.getLast hcs_ne = lc := by
      rw [List.getLast?_eq_some_getLast hcs_ne] at hlast
      exact Option.some.inj hlast
    rw [h2] at h1; exact h1.symm
  have hdrop_len : cs.dropLast.length = deg := by simp [List.length_dropLast, hlen]
  have happ : ∀ (as bs : List Int), listToPolyZ (as ++ bs) = listToPolyZ as + Polynomial.X ^ as.length * listToPolyZ bs := by
    intro as bs; induction as with
    | nil => simp [listToPolyZ]
    | cons a rest ih => simp only [List.cons_append, listToPolyZ, List.length_cons, ih, pow_succ]; ring
  have hdeg_lt : ∀ (as : List Int), (listToPolyZ as).degree < (as.length : WithBot ℕ) := by
    intro as; induction as with
    | nil => simp [listToPolyZ]
    | cons a rest ih =>
      simp only [listToPolyZ, List.length_cons]
      have hC : (Polynomial.C a).degree < ((rest.length + 1 : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.succ_pos rest.length)
      have hX : (Polynomial.X * listToPolyZ rest).degree < ((rest.length + 1 : ℕ) : WithBot ℕ) := by
        calc
          (Polynomial.X * listToPolyZ rest).degree ≤ Polynomial.X.degree + (listToPolyZ rest).degree :=
            Polynomial.degree_mul_le _ _
          _ = (1 : WithBot ℕ) + (listToPolyZ rest).degree := by rw [Polynomial.degree_X]
          _ < (1 : WithBot ℕ) + (rest.length : WithBot ℕ) := by
            cases hd : (listToPolyZ rest).degree with
            | bot => simp
            | coe n =>
              rw [hd] at ih
              have hn : n < rest.length := WithBot.coe_lt_coe.mp ih
              change ((1 + n : ℕ) : WithBot ℕ) < ((1 + rest.length : ℕ) : WithBot ℕ)
              exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_left hn 1)
          _ = ((rest.length + 1 : ℕ) : WithBot ℕ) := by
              change ((1 + rest.length : ℕ) : WithBot ℕ) = ((rest.length + 1 : ℕ) : WithBot ℕ)
              exact congrArg (fun x : ℕ => (x : WithBot ℕ)) (Nat.add_comm 1 rest.length)
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hC hX)
  have hpoly_eq : listToPolyZ cs = listToPolyZ cs.dropLast + Polynomial.X ^ deg * Polynomial.C lc := by
    conv_lhs => rw [hsplit]
    rw [happ, hdrop_len]
    simp [listToPolyZ]
  have hmon_deg : (Polynomial.X ^ deg * Polynomial.C lc : Polynomial ℤ).degree = (deg : WithBot ℕ) := by
    rw [mul_comm, Polynomial.degree_C_mul_X_pow deg hlc_ne]
  have hmon_nd : (Polynomial.X ^ deg * Polynomial.C lc : Polynomial ℤ).natDegree = deg := by
    rw [mul_comm, Polynomial.natDegree_C_mul_X_pow deg lc hlc_ne]
  have hmon_lc : (Polynomial.X ^ deg * Polynomial.C lc : Polynomial ℤ).leadingCoeff = lc := by
    rw [mul_comm, Polynomial.leadingCoeff_C_mul_X_pow]
  have hlt : (listToPolyZ cs.dropLast).degree < (Polynomial.X ^ deg * Polynomial.C lc : Polynomial ℤ).degree := by
    rw [hmon_deg, ← hdrop_len]; exact hdeg_lt cs.dropLast
  have hnd : (listToPolyZ cs).natDegree = deg := by
    rw [hpoly_eq, Polynomial.natDegree_add_eq_right_of_degree_lt hlt, hmon_nd]
  have hlead : (listToPolyZ cs).leadingCoeff = lc := by
    rw [hpoly_eq, Polynomial.leadingCoeff_add_of_degree_lt hlt, hmon_lc]
  have hne : listToPolyZ cs ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlead; exact hlc_ne hlead.symm
  refine ⟨hnd, hlead, hne, fun h1 => ?_⟩
  rw [Polynomial.Monic, hlead, h1]

theorem polyScaleShiftAddModInt_eq (p : Nat) (c : Nat) :
    ∀ (bs : List Int) (acc : List Nat),
      polyScaleShiftAddModInt p c bs acc = polyScaleShiftAddMod p c (bs.map (modP p)) acc
  | [], ys => rfl
  | b0 :: b1 :: bss, y0 :: y1 :: ys => by
      simp [polyScaleShiftAddModInt, polyScaleShiftAddMod, polyScaleShiftAddModInt_eq p c bss ys]
  | b :: bss, [] => by
      cases bss <;> simp [polyScaleShiftAddModInt, polyScaleShiftAddMod, polyScaleShiftAddModInt_eq]
  | b :: bss, [y] => by
      cases bss <;> simp [polyScaleShiftAddModInt, polyScaleShiftAddMod, polyScaleShiftAddModInt_eq]
  | [b], y0 :: y1 :: ys => by
      simp [polyScaleShiftAddModInt, polyScaleShiftAddMod]

theorem polyMulModNatInt_eq (p : Nat) (as : List Nat) (bs : List Int) :
    polyMulModNatInt p as bs = polyMulModNat p as (bs.map (modP p)) := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [polyMulModNatInt, polyMulModNat, polyMulModAux, ih, polyScaleShiftAddModInt_eq]

theorem polyMulModIntNat_eq (p : Nat) (as : List Int) (bs : List Nat) :
    polyMulModIntNat p as bs = polyMulModNat p (as.map (modP p)) bs := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [polyMulModIntNat, polyMulModNat, polyMulModAux, List.map_cons, ih]

theorem allZeroListMod_eq (p : Nat) :
    ∀ (l : List Nat), allZeroListMod p l = (l.map (· % p)).all (· == 0)
  | [] => rfl
  | x0 :: x1 :: x2 :: x3 :: xs => by
      simp only [allZeroListMod, List.map_cons, List.all_cons, allZeroListMod_eq p xs, Bool.and_assoc]
  | [x] => by simp [allZeroListMod]
  | [x0, x1] => by simp [allZeroListMod]
  | [x0, x1, x2] => by simp [allZeroListMod]

theorem allZeroMod_eq (p : Nat) :
    ∀ (as bs : List Nat), allZeroMod p as bs = (polyAddMod p as bs).all (· == 0)
  | [], bs => by simp [allZeroMod, polyAddMod, allZeroListMod_eq]
  | a0 :: a1 :: a2 :: a3 :: as, b0 :: b1 :: b2 :: b3 :: bs => by
      simp only [allZeroMod, polyAddMod, List.all_cons, allZeroMod_eq p as bs, Bool.and_assoc]
  | a :: as, [] => by simp [allZeroMod, polyAddMod, allZeroListMod_eq]
  | [a], b :: bs => by simp [allZeroMod, polyAddMod, allZeroListMod_eq]
  | [a0, a1], b :: bs => by
      cases bs with
      | nil => simp [allZeroMod, polyAddMod, allZeroListMod_eq]
      | cons b1 bs1 => simp [allZeroMod, polyAddMod, allZeroListMod_eq]
  | [a0, a1, a2], b :: bs => by
      cases bs with
      | nil => simp [allZeroMod, polyAddMod, allZeroListMod_eq]
      | cons b1 bs1 =>
        cases bs1 with
        | nil => simp [allZeroMod, polyAddMod, allZeroListMod_eq]
        | cons b2 bs2 => simp [allZeroMod, polyAddMod, allZeroListMod_eq]
  | a0 :: a1 :: a2 :: a3 :: as, [b0] => by
      simp [allZeroMod, polyAddMod, allZeroListMod_eq]
  | a0 :: a1 :: a2 :: a3 :: as, [b0, b1] => by
      simp [allZeroMod, polyAddMod, allZeroListMod_eq]
  | a0 :: a1 :: a2 :: a3 :: as, [b0, b1, b2] => by
      simp [allZeroMod, polyAddMod, allZeroListMod_eq]

theorem checkSumIsOneMod_eq (p : Nat) (as bs : List Nat) :
    checkSumIsOneMod p as bs = isOnePolyMod (polyAddMod p as bs) := by
  cases as with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b brest =>
      simp only [checkSumIsOneMod, polyAddMod, List.map_cons, allZeroListMod_eq]
      cases hb : b % p with
      | zero => simp [isOnePolyMod]
      | succ k =>
        cases k with
        | zero => simp [isOnePolyMod]
        | succ _ => simp [isOnePolyMod]
  | cons a arest =>
    cases bs with
    | nil =>
      simp only [checkSumIsOneMod, polyAddMod, List.map_cons, allZeroListMod_eq]
      cases ha : a % p with
      | zero => simp [isOnePolyMod]
      | succ k =>
        cases k with
        | zero => simp [isOnePolyMod]
        | succ _ => simp [isOnePolyMod]
    | cons b brest =>
      simp only [checkSumIsOneMod, polyAddMod, allZeroMod_eq]
      cases hab : (a + b) % p with
      | zero => simp [isOnePolyMod]
      | succ k =>
        cases k with
        | zero => simp [isOnePolyMod]
        | succ _ => simp [isOnePolyMod]

theorem coprime_of_checkBezoutMod {p : Nat} [hp : Fact (Nat.Prime p)]
    {s r : List Int} {u v : List Nat} (hmon : (listToPolyZ r).Monic)
    (hchk : checkBezoutMod p s r u v = true) :
    ∃ (uZ vZ : Polynomial ℤ) (c : ℤ), c ≠ 0 ∧
      uZ * listToPolyZ s + vZ * listToPolyZ r = Polynomial.C c := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_gt1 : ¬ (p ≤ 1) := not_le.mpr hp.out.one_lt
  unfold checkBezoutMod at hchk
  simp only [hp_gt1, ↓reduceIte, checkSumIsOneMod_eq, polyMulModIntNat_eq, polyMulModNatInt_eq] at hchk
  set S : Polynomial ℤ := listToPolyZ s
  set R : Polynomial ℤ := listToPolyZ r
  set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hbez_mod : S.map φ * listToPolyMod p u + listToPolyMod p v * R.map φ = 1 := by
    have h1 := listToPolyMod_isOnePolyMod p _ hchk
    rw [listToPolyMod_polyAddMod, polyMulModNat, polyMulModNat,
      listToPolyMod_polyMulModAux, listToPolyMod_polyMulModAux,
      ← listToPolyZ_map_zmod p hp_pos s, ← listToPolyZ_map_zmod p hp_pos r] at h1
    exact h1
  set ψ : ℤ →+* ℚ := Int.castRingHom ℚ
  set sQ : Polynomial ℚ := S.map ψ
  set rQ : Polynomial ℚ := R.map ψ
  have hrQ_mon : rQ.Monic := hmon.map ψ
  have hrQ_ne : rQ ≠ 0 := hrQ_mon.ne_zero
  set gQ : Polynomial ℚ := EuclideanDomain.gcd sQ rQ
  have hgQ_dvd_s : gQ ∣ sQ := EuclideanDomain.gcd_dvd_left sQ rQ
  have hgQ_dvd_r : gQ ∣ rQ := EuclideanDomain.gcd_dvd_right sQ rQ
  have hgQ_ne : gQ ≠ 0 := fun h0 => hrQ_ne (zero_dvd_iff.mp (h0 ▸ hgQ_dvd_r))
  have hgQ_deg0 : gQ.natDegree = 0 := by
    by_contra hpos
    have hdeg_pos : 0 < gQ.natDegree := Nat.pos_of_ne_zero hpos
    set d : ℕ := gQ.support.prod (fun i => (gQ.coeff i).den)
    have hd_pos : 0 < d := Finset.prod_pos (fun i _ => (gQ.coeff i).pos)
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hmul_int : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * gQ.coeff i := by
      intro i
      by_cases hi : i ∈ gQ.support
      · have hdvd : (gQ.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(gQ.coeff i).num * (q : ℤ), ?_⟩
        have hden_ne : ((gQ.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (gQ.coeff i).pos.ne'
        have hqQ : (d : ℚ) = ((gQ.coeff i).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
        calc
          (((gQ.coeff i).num * (q : ℤ) : ℤ) : ℚ)
            = ((gQ.coeff i).num : ℚ) * (q : ℚ) := by push_cast; rfl
          _ = ((gQ.coeff i).den : ℚ) * (q : ℚ) * (((gQ.coeff i).num : ℚ) / ((gQ.coeff i).den : ℚ)) := by
              field_simp [hden_ne]
          _ = (d : ℚ) * gQ.coeff i := by rw [← hqQ, Rat.num_div_den]
      · have h0 : gQ.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        exact ⟨0, by simp [h0]⟩
    choose zc hzc using hmul_int
    let gInt : Polynomial ℤ := ∑ i ∈ gQ.support, Polynomial.monomial i (zc i)
    have hgInt_map : gInt.map ψ = Polynomial.C (d : ℚ) * gQ := by
      ext i
      simp only [gInt, Polynomial.coeff_map, coeff_finset_sum_int, Polynomial.coeff_monomial,
        Polynomial.coeff_C_mul, Finsupp.single_apply, ψ, Int.coe_castRingHom]
      rw [Finset.sum_ite_eq']
      split_ifs with hi
      · exact hzc i
      · simp [Polynomial.notMem_support_iff.mp hi]
    have hgInt_ne : gInt ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hgInt_map
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hd_ne) hgQ_ne hgInt_map.symm
    set gZ : Polynomial ℤ := gInt.primPart
    have hgZ_prim : gZ.IsPrimitive := gInt.isPrimitive_primPart
    have hgZ_eq : Polynomial.C gInt.content * gZ = gInt := (gInt.eq_C_content_mul_primPart).symm
    have hcont_ne : gInt.content ≠ 0 := by
      intro h0
      rw [h0, Polynomial.C_0, zero_mul] at hgZ_eq
      exact hgInt_ne hgZ_eq.symm
    have hcontQ_ne : (gInt.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcont_ne
    have hgZ_map : gZ.map ψ = Polynomial.C ((d : ℚ) / (gInt.content : ℚ)) * gQ := by
      have h1 := congrArg (Polynomial.map ψ) hgZ_eq
      simp only [Polynomial.map_mul, Polynomial.map_C, ψ, Int.coe_castRingHom] at h1
      rw [hgInt_map] at h1
      have hinv : Polynomial.C ((gInt.content : ℚ)⁻¹) * (Polynomial.C (gInt.content : ℚ) * gZ.map ψ) =
          Polynomial.C ((gInt.content : ℚ)⁻¹) * (Polynomial.C (d : ℚ) * gQ) := congrArg _ h1
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcontQ_ne, Polynomial.C_1, one_mul,
        ← mul_assoc, ← Polynomial.C_mul] at hinv
      simpa [div_eq_inv_mul] using hinv
    have hfac_ne : (d : ℚ) / (gInt.content : ℚ) ≠ 0 := div_ne_zero hd_ne hcontQ_ne
    have hgZ_dvd_sQ : gZ.map ψ ∣ sQ := by
      rcases hgQ_dvd_s with ⟨k, hk⟩
      refine ⟨Polynomial.C (((d : ℚ) / (gInt.content : ℚ))⁻¹) * k, ?_⟩
      rw [hgZ_map, ← mul_assoc, mul_comm (Polynomial.C ((d : ℚ) / (gInt.content : ℚ))) gQ,
        mul_assoc gQ, ← Polynomial.C_mul, mul_inv_cancel₀ hfac_ne, Polynomial.C_1, mul_one, ← hk]
    have hgZ_dvd_rQ : gZ.map ψ ∣ rQ := by
      rcases hgQ_dvd_r with ⟨k, hk⟩
      refine ⟨Polynomial.C (((d : ℚ) / (gInt.content : ℚ))⁻¹) * k, ?_⟩
      rw [hgZ_map, ← mul_assoc, mul_comm (Polynomial.C ((d : ℚ) / (gInt.content : ℚ))) gQ,
        mul_assoc gQ, ← Polynomial.C_mul, mul_inv_cancel₀ hfac_ne, Polynomial.C_1, mul_one, ← hk]
    have hgZ_dvd_S : gZ ∣ S :=
      (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hgZ_prim).mpr hgZ_dvd_sQ
    have hgZ_dvd_R : gZ ∣ R :=
      (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hgZ_prim).mpr hgZ_dvd_rQ
    have hgZ_deg : gZ.natDegree = gQ.natDegree := by
      have h1 : (gZ.map ψ).natDegree = gZ.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective gZ
      rw [← h1, hgZ_map, Polynomial.natDegree_C_mul hfac_ne]
    have hlc_unit : IsUnit gZ.leadingCoeff := by
      rcases hgZ_dvd_R with ⟨q, hq⟩
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
      exact ⟨⟨gZ.leadingCoeff, q.leadingCoeff, hlc.symm, by rw [mul_comm]; exact hlc.symm⟩, rfl⟩
    have : Fact (1 < p) := ⟨hp.out.one_lt⟩
    have hlc_mod_unit : IsUnit (φ gZ.leadingCoeff) := hlc_unit.map φ
    have hlc_mod_ne : φ gZ.leadingCoeff ≠ 0 := hlc_mod_unit.ne_zero
    have hgZ_mod_deg : (gZ.map φ).natDegree = gZ.natDegree := by
      apply le_antisymm Polynomial.natDegree_map_le
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map]
      exact hlc_mod_ne
    have hgZ_mod_lc : (gZ.map φ).leadingCoeff = φ gZ.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hgZ_mod_deg, Polynomial.coeff_map]; rfl
    have hgZ_mod_dvd_1 : gZ.map φ ∣ (1 : Polynomial (ZMod p)) := by
      rw [← hbez_mod]
      have hd1 : gZ.map φ ∣ S.map φ := Polynomial.map_dvd φ hgZ_dvd_S
      have hd2 : gZ.map φ ∣ R.map φ := Polynomial.map_dvd φ hgZ_dvd_R
      exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)
    have hle0 : (gZ.map φ).natDegree = 0 := by
      rcases hgZ_mod_dvd_1 with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq
        exact one_ne_zero hq
      have hprod_lc_ne : (gZ.map φ).leadingCoeff * q.leadingCoeff ≠ 0 := by
        rw [hgZ_mod_lc]
        rcases hlc_mod_unit with ⟨u, hu⟩
        rw [← hu]
        intro h0
        have h1 := congrArg (fun x => ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * x) h0
        rw [mul_zero, ← mul_assoc, Units.inv_mul, one_mul] at h1
        exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne h1
      have hdeg_mul := Polynomial.natDegree_mul' hprod_lc_ne
      rw [← hq, Polynomial.natDegree_one] at hdeg_mul
      omega
    omega
  have hgQ_eq_C : gQ = Polynomial.C (gQ.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgQ_deg0
  have hg0_ne : gQ.coeff 0 ≠ 0 := fun h0 => hgQ_ne (by rw [hgQ_eq_C, h0, Polynomial.C_0])
  set c0 : ℚ := gQ.coeff 0
  set uQ : Polynomial ℚ := Polynomial.C c0⁻¹ * EuclideanDomain.gcdA sQ rQ
  set vQ : Polynomial ℚ := Polynomial.C c0⁻¹ * EuclideanDomain.gcdB sQ rQ
  have hbezQ : uQ * sQ + vQ * rQ = 1 := by
    have hab := EuclideanDomain.gcd_eq_gcd_ab sQ rQ
    change gQ = sQ * EuclideanDomain.gcdA sQ rQ + rQ * EuclideanDomain.gcdB sQ rQ at hab
    have hm := congrArg (fun f => Polynomial.C c0⁻¹ * f) hab
    have hlc : Polynomial.C c0⁻¹ * gQ = 1 := by
      conv_lhs => rw [hgQ_eq_C]
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hg0_ne, Polynomial.C_1]
    rw [hlc] at hm
    dsimp only [uQ, vQ]
    linear_combination -hm
  set cN : ℕ := uQ.support.prod (fun i => (uQ.coeff i).den) * vQ.support.prod (fun i => (vQ.coeff i).den)
  have hcN_pos : 0 < cN := mul_pos (Finset.prod_pos (fun i _ => (uQ.coeff i).pos))
    (Finset.prod_pos (fun i _ => (vQ.coeff i).pos))
  have hclear : ∀ (f : Polynomial ℚ), (∀ i ∈ f.support, (f.coeff i).den ∣ cN) →
      ∃ fZ : Polynomial ℤ, fZ.map ψ = Polynomial.C (cN : ℚ) * f := by
    intro f hdiv
    have hex : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = (cN : ℚ) * f.coeff i := by
      intro i
      by_cases hi : i ∈ f.support
      · rcases hdiv i hi with ⟨q, hq⟩
        refine ⟨(f.coeff i).num * (q : ℤ), ?_⟩
        have hden_ne : ((f.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.coeff i).pos.ne'
        have hqQ : (cN : ℚ) = ((f.coeff i).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
        calc
          (((f.coeff i).num * (q : ℤ) : ℤ) : ℚ)
            = ((f.coeff i).num : ℚ) * (q : ℚ) := by push_cast; rfl
          _ = ((f.coeff i).den : ℚ) * (q : ℚ) * (((f.coeff i).num : ℚ) / ((f.coeff i).den : ℚ)) := by
              field_simp [hden_ne]
          _ = (cN : ℚ) * f.coeff i := by rw [← hqQ, Rat.num_div_den]
      · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hi]⟩
    choose zc hzc using hex
    refine ⟨∑ i ∈ f.support, Polynomial.monomial i (zc i), ?_⟩
    ext i
    simp only [Polynomial.coeff_map, coeff_finset_sum_int, Polynomial.coeff_monomial,
      Polynomial.coeff_C_mul, Finsupp.single_apply, ψ, Int.coe_castRingHom]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · exact hzc i
    · simp [Polynomial.notMem_support_iff.mp hi]
  rcases hclear uQ (fun i hi => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hi) _) with ⟨uZ, huZ⟩
  rcases hclear vQ (fun i hi => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _) with ⟨vZ, hvZ⟩
  refine ⟨uZ, vZ, (cN : ℤ), Int.natCast_ne_zero.mpr hcN_pos.ne', ?_⟩
  apply Polynomial.map_injective ψ Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ψ, Int.coe_castRingHom, Int.cast_natCast]
  rw [huZ, hvZ]
  change Polynomial.C (cN : ℚ) * uQ * sQ + Polynomial.C (cN : ℚ) * vQ * rQ = Polynomial.C (cN : ℚ)
  linear_combination Polynomial.C (cN : ℚ) * hbezQ


noncomputable def F_REAL : ℝ := (F_NAT : ℝ)

theorem F_NAT_eq_pow : F_NAT = 2 ^ F_BITS := by
  change 1 <<< F_BITS = 2 ^ F_BITS
  rw [Nat.shiftLeft_eq, one_mul]

theorem F_NAT_pos : 0 < F_NAT := by
  rw [F_NAT_eq_pow]
  exact Nat.pow_pos (by decide)

theorem F_REAL_eq_pow : F_REAL = (2 : ℝ) ^ F_BITS := by
  unfold F_REAL
  rw [F_NAT_eq_pow, Nat.cast_pow, Nat.cast_ofNat]

theorem F_REAL_pos : (0 : ℝ) < F_REAL := by rw [F_REAL_eq_pow]; positivity

theorem F_INT_cast : (F_INT : ℝ) = F_REAL := by unfold F_INT F_REAL; simp

noncomputable def evalListC (cs : List Int) (w : ℂ) : ℂ :=
  ((listToPolyZ cs).map (Int.castRingHom ℂ)).eval w

theorem evalListC_nil (w : ℂ) : evalListC [] w = 0 := by simp [evalListC, listToPolyZ]

theorem evalListC_cons (c : Int) (rest : List Int) (w : ℂ) :
    evalListC (c :: rest) w = (c : ℂ) + w * evalListC rest w := by
  simp [evalListC, listToPolyZ]

theorem evalListC_polyAddAsc (as bs : List Int) (w : ℂ) :
    evalListC (polyAddAsc as bs) w = evalListC as w + evalListC bs w := by
  induction as generalizing bs with
  | nil => simp [polyAddAsc, evalListC_nil]
  | cons a rest ih =>
    cases bs with
    | nil => simp [polyAddAsc, evalListC_nil]
    | cons b brest =>
      simp only [polyAddAsc, evalListC_cons, Int.cast_add, ih]
      ring

theorem evalListC_polySubAsc (as bs : List Int) (w : ℂ) :
    evalListC (polySubAsc as bs) w = evalListC as w - evalListC bs w := by
  induction as generalizing bs with
  | nil =>
    simp only [polySubAsc, evalListC_nil, zero_sub]
    induction bs with
    | nil => simp [evalListC_nil]
    | cons b r ihr => simp only [List.map_cons, evalListC_cons, Int.cast_neg, ihr]; ring
  | cons a rest ih =>
    cases bs with
    | nil => simp [polySubAsc, evalListC_nil]
    | cons b brest =>
      simp only [polySubAsc, evalListC_cons, Int.cast_sub, ih]
      ring

theorem norm_evalListC_le_l1Norm2Asc (cs : List Int) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖evalListC cs w‖ ≤ (l1Norm2Asc cs : ℝ) := by
  induction cs with
  | nil => simp [evalListC_nil, l1Norm2Asc]
  | cons c rest ih =>
    rw [evalListC_cons, l1Norm2Asc]
    push_cast
    have hc : ‖(c : ℂ)‖ = (c.natAbs : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    calc
      ‖(c : ℂ) + w * evalListC rest w‖ ≤ ‖(c : ℂ)‖ + ‖w * evalListC rest w‖ := norm_add_le _ _
      _ = (c.natAbs : ℝ) + ‖w‖ * ‖evalListC rest w‖ := by rw [hc, norm_mul]
      _ ≤ (c.natAbs : ℝ) + 2 * (l1Norm2Asc rest : ℝ) := by
        have h1 : ‖w‖ * ‖evalListC rest w‖ ≤ 2 * (l1Norm2Asc rest : ℝ) :=
          mul_le_mul hw ih (norm_nonneg _) (by norm_num)
        linarith

theorem evalListC_map_mul_F (cs : List Int) (w : ℂ) :
    evalListC (cs.map (· * F_INT)) w = (F_REAL : ℂ) * evalListC cs w := by
  induction cs with
  | nil => simp [evalListC_nil]
  | cons c rest ih =>
    simp only [List.map_cons, evalListC_cons, Int.cast_mul, ih]
    have hF : (F_INT : ℂ) = (F_REAL : ℂ) := by unfold F_INT F_REAL; simp
    rw [hF]; ring

noncomputable def toC320 (p : Int × Int) : ℂ :=
  ((p.1 : ℝ) / F_REAL : ℝ) + ((p.2 : ℝ) / F_REAL : ℝ) * Complex.I

noncomputable def denQuadExact (p : Int × Int) (w : ℂ) : ℂ :=
  let α := toC320 p
  let r := α - α ^ 2
  (w - r) * (w - starRingEnd ℂ r)

theorem denQuadExact_eq_quad (p : Int × Int) (w : ℂ) :
    let α := toC320 p
    let r := α - α ^ 2
    denQuadExact p w = w ^ 2 + ((-2 * r.re : ℝ) : ℂ) * w + ((r.re ^ 2 + r.im ^ 2 : ℝ) : ℂ) := by
  intro α r
  unfold denQuadExact
  dsimp only [α, r]
  have hsum : r + starRingEnd ℂ r = ((2 * r.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  have hprod : r * starRingEnd ℂ r = ((r.re ^ 2 + r.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have h1 : (w - r) * (w - starRingEnd ℂ r) = w ^ 2 - (r + starRingEnd ℂ r) * w + r * starRingEnd ℂ r := by ring
  rw [h1, hsum, hprod]
  push_cast; ring

theorem denQuadExact_comp_T (p : Int × Int) (z : ℂ) :
    let α := toC320 p
    denQuadExact p (z - z ^ 2) =
      (z - α) * (z - (1 - α)) * (z - starRingEnd ℂ α) * (z - (1 - starRingEnd ℂ α)) := by
  intro α
  unfold denQuadExact
  dsimp only [α]
  have hconj : starRingEnd ℂ (α - α ^ 2) = starRingEnd ℂ α - (starRingEnd ℂ α) ^ 2 := by
    simp [map_sub, map_pow]
  rw [hconj]; ring

theorem norm_map_floorDiv_F_err_tight (P : List Int) (a : Int) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖evalListC (P.map (fun c => floorDiv2Pow (c * a) F_BITS)) w -
      ((a : ℝ) / F_REAL : ℂ) * evalListC P w‖ ≤ ((1 <<< P.length : Nat) : ℝ) - 1 := by
  induction P with
  | nil => simp [evalListC_nil]
  | cons c rest ih =>
    simp only [List.map_cons, evalListC_cons, List.length_cons]
    have hpow : ((1 <<< (rest.length + 1) : Nat) : ℝ) = 2 * ((1 <<< rest.length : Nat) : ℝ) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_succ]; push_cast; ring
    have hhead : ‖(floorDiv2Pow (c * a) F_BITS : ℂ) - ((a : ℝ) / F_REAL : ℂ) * (c : ℂ)‖ ≤ 1 := by
      have hspec := floorDiv2Pow_spec (c * a) F_BITS
      have hreal : |(floorDiv2Pow (c * a) F_BITS : ℝ) - ((a : ℝ) / F_REAL) * (c : ℝ)| ≤ 1 := by
        have hF : (2 : ℝ) ^ F_BITS = F_REAL := F_REAL_eq_pow.symm
        have h1 : (floorDiv2Pow (c * a) F_BITS : ℝ) * F_REAL ≤ (c : ℝ) * (a : ℝ) := by
          rw [← hF]; exact_mod_cast hspec.1
        have h2 : (c : ℝ) * (a : ℝ) < ((floorDiv2Pow (c * a) F_BITS : ℝ) + 1) * F_REAL := by
          rw [← hF]; exact_mod_cast hspec.2
        have hFpos := F_REAL_pos
        have hca : ((a : ℝ) / F_REAL) * (c : ℝ) * F_REAL = (c : ℝ) * (a : ℝ) := by
          field_simp [hFpos.ne']
        rw [abs_le]; constructor <;> nlinarith
      have hceq : (floorDiv2Pow (c * a) F_BITS : ℂ) - ((a : ℝ) / F_REAL : ℂ) * (c : ℂ) =
          (((floorDiv2Pow (c * a) F_BITS : ℝ) - ((a : ℝ) / F_REAL) * (c : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hceq, Complex.norm_real, Real.norm_eq_abs]; exact hreal
    have hsplit : ((floorDiv2Pow (c * a) F_BITS : ℂ) + w * evalListC (rest.map (fun x => floorDiv2Pow (x * a) F_BITS)) w) -
        ((a : ℝ) / F_REAL : ℂ) * ((c : ℂ) + w * evalListC rest w) =
        ((floorDiv2Pow (c * a) F_BITS : ℂ) - ((a : ℝ) / F_REAL : ℂ) * (c : ℂ)) +
        w * (evalListC (rest.map (fun x => floorDiv2Pow (x * a) F_BITS)) w - ((a : ℝ) / F_REAL : ℂ) * evalListC rest w) := by
      ring
    rw [hsplit, hpow]
    have h2 := mul_le_mul hw ih (norm_nonneg _) (by norm_num)
    calc
      ‖_‖ ≤ ‖(floorDiv2Pow (c * a) F_BITS : ℂ) - ((a : ℝ) / F_REAL : ℂ) * (c : ℂ)‖ +
          ‖w‖ * ‖evalListC (rest.map (fun x => floorDiv2Pow (x * a) F_BITS)) w - ((a : ℝ) / F_REAL : ℂ) * evalListC rest w‖ :=
        le_trans (norm_add_le _ _) (by rw [norm_mul])
      _ ≤ 1 + 2 * (((1 <<< rest.length : Nat) : ℝ) - 1) := by linarith
      _ = 2 * ((1 <<< rest.length : Nat) : ℝ) - 1 := by ring

theorem evalListC_mulQuadFusedAux (u v : Int) (P : List Int) (add0 add1 : Int) (w : ℂ) :
    evalListC (mulQuadFusedAux u v P add0 add1) w =
      (add0 : ℂ) + w * (add1 : ℂ) +
      evalListC (P.map (fun c => floorDiv2Pow (c * v) F_BITS)) w +
      w * evalListC (P.map (fun c => floorDiv2Pow (c * u) F_BITS)) w +
      w ^ 2 * evalListC P w := by
  induction P generalizing add0 add1 with
  | nil => simp [mulQuadFusedAux, evalListC_cons, evalListC_nil]
  | cons c rest ih =>
    simp only [mulQuadFusedAux, List.map_cons, evalListC_cons, ih, Int.cast_add]
    ring

theorem norm_mulQuadAsc320_err (P : List Int) (u v : Int) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖evalListC (mulQuadAsc320 P u v) w -
      evalListC P w * (w ^ 2 + ((u : ℝ) / F_REAL : ℂ) * w + ((v : ℝ) / F_REAL : ℂ))‖ ≤
      (3 * (1 <<< P.length) : Nat) := by
  unfold mulQuadAsc320
  rw [evalListC_mulQuadFusedAux]
  simp only [Int.cast_zero, mul_zero, add_zero, zero_add]
  have h1 := norm_map_floorDiv_F_err_tight P v hw
  have h2 := norm_map_floorDiv_F_err_tight P u hw
  have hsplit : (evalListC (P.map (fun c => floorDiv2Pow (c * v) F_BITS)) w +
      w * evalListC (P.map (fun c => floorDiv2Pow (c * u) F_BITS)) w + w ^ 2 * evalListC P w) -
      evalListC P w * (w ^ 2 + ((u : ℝ) / F_REAL : ℂ) * w + ((v : ℝ) / F_REAL : ℂ)) =
      (evalListC (P.map (fun c => floorDiv2Pow (c * v) F_BITS)) w - ((v : ℝ) / F_REAL : ℂ) * evalListC P w) +
      w * (evalListC (P.map (fun c => floorDiv2Pow (c * u) F_BITS)) w - ((u : ℝ) / F_REAL : ℂ) * evalListC P w) := by
    ring
  rw [hsplit]
  have hw2 := mul_le_mul hw h2 (norm_nonneg _) (by norm_num)
  calc
    ‖_‖ ≤ ‖evalListC (P.map (fun c => floorDiv2Pow (c * v) F_BITS)) w - ((v : ℝ) / F_REAL : ℂ) * evalListC P w‖ +
        ‖w‖ * ‖evalListC (P.map (fun c => floorDiv2Pow (c * u) F_BITS)) w - ((u : ℝ) / F_REAL : ℂ) * evalListC P w‖ :=
      le_trans (norm_add_le _ _) (by rw [norm_mul])
    _ ≤ (((1 <<< P.length : Nat) : ℝ) - 1) + 2 * (((1 <<< P.length : Nat) : ℝ) - 1) := by linarith
    _ ≤ ((3 * (1 <<< P.length) : Nat) : ℝ) := by push_cast; linarith

theorem norm_mulLinAsc320_err (P : List Int) (a : Int) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖evalListC (mulLinAsc320 P a) w - evalListC P w * (w + ((a : ℝ) / F_REAL : ℂ))‖ ≤
      ((1 <<< P.length : Nat) : ℝ) := by
  unfold mulLinAsc320
  rw [evalListC_polyAddAsc, evalListC_cons]
  simp only [Int.cast_zero, zero_add]
  have h1 := norm_map_floorDiv_F_err_tight P a hw
  have hsplit : (evalListC (P.map (fun c => floorDiv2Pow (c * a) F_BITS)) w + w * evalListC P w) -
      evalListC P w * (w + ((a : ℝ) / F_REAL : ℂ)) =
      evalListC (P.map (fun c => floorDiv2Pow (c * a) F_BITS)) w - ((a : ℝ) / F_REAL : ℂ) * evalListC P w := by ring
  rw [hsplit]; linarith

theorem alphaToUV320_err {ar ai u v : Int} (h : alphaToUV320 ar ai = some (u, v))
    {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖denQuadExact (ar, ai) w - (w ^ 2 + ((u : ℝ) / F_REAL : ℂ) * w + ((v : ℝ) / F_REAL : ℂ))‖ ≤
      19 / F_REAL := by
  unfold alphaToUV320 at h
  dsimp only at h
  set rRe := floorDiv2Pow (ar * F_INT - ar * ar + ai * ai) F_BITS
  set rIm := floorDiv2Pow (ai * F_INT - 2 * ar * ai) F_BITS
  by_cases hguard : (decide (rRe.natAbs > 3 * F_NAT) || decide (rIm.natAbs > 3 * F_NAT)) = true
  · simp [hguard] at h
  simp only [hguard, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hguard
  have hFpos := F_REAL_pos
  have hFpow : (2 : ℝ) ^ F_BITS = F_REAL := F_REAL_eq_pow.symm
  set α := toC320 (ar, ai)
  set r := α - α ^ 2
  have hαre : α.re = (ar : ℝ) / F_REAL := by simp [α, toC320]
  have hαim : α.im = (ai : ℝ) / F_REAL := by simp [α, toC320]
  have hr_re : r.re = ((ar : ℝ) * F_REAL - (ar : ℝ) ^ 2 + (ai : ℝ) ^ 2) / F_REAL ^ 2 := by
    simp only [r, Complex.sub_re, sq, Complex.mul_re, hαre, hαim]
    field_simp [hFpos.ne']; ring
  have hr_im : r.im = ((ai : ℝ) * F_REAL - 2 * (ar : ℝ) * (ai : ℝ)) / F_REAL ^ 2 := by
    simp only [r, Complex.sub_im, sq, Complex.mul_im, hαre, hαim]
    field_simp [hFpos.ne']; ring
  have hre_diff : |r.re - (rRe : ℝ) / F_REAL| ≤ 1 / F_REAL := by
    have hsp := floorDiv2Pow_spec (ar * F_INT - ar * ar + ai * ai) F_BITS
    have h1 : (rRe : ℝ) * F_REAL ≤ (ar : ℝ) * F_REAL - (ar : ℝ) ^ 2 + (ai : ℝ) ^ 2 := by
      have : (rRe : ℝ) * (2 : ℝ) ^ F_BITS ≤ ((ar * F_INT - ar * ar + ai * ai : Int) : ℝ) := by
        exact_mod_cast hsp.1
      rw [hFpow] at this; push_cast [F_INT_cast] at this; linarith
    have h2 : (ar : ℝ) * F_REAL - (ar : ℝ) ^ 2 + (ai : ℝ) ^ 2 < ((rRe : ℝ) + 1) * F_REAL := by
      have : ((ar * F_INT - ar * ar + ai * ai : Int) : ℝ) < ((rRe : ℝ) + 1) * (2 : ℝ) ^ F_BITS := by
        exact_mod_cast hsp.2
      rw [hFpow] at this; push_cast [F_INT_cast] at this; linarith
    rw [hr_re, abs_le]
    have hd1 : (rRe : ℝ) / F_REAL ≤ ((ar : ℝ) * F_REAL - (ar : ℝ) ^ 2 + (ai : ℝ) ^ 2) / F_REAL ^ 2 := by
      rw [div_le_div_iff₀ hFpos (sq_pos_of_pos hFpos)]; nlinarith
    have hd2 : ((ar : ℝ) * F_REAL - (ar : ℝ) ^ 2 + (ai : ℝ) ^ 2) / F_REAL ^ 2 ≤ ((rRe : ℝ) + 1) / F_REAL := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hFpos) hFpos]; nlinarith
    have h1F : 0 < 1 / F_REAL := div_pos one_pos hFpos
    constructor
    · linarith
    · linarith [show ((rRe : ℝ) + 1) / F_REAL = (rRe : ℝ) / F_REAL + 1 / F_REAL by ring]
  have him_diff : |r.im - (rIm : ℝ) / F_REAL| ≤ 1 / F_REAL := by
    have hsp := floorDiv2Pow_spec (ai * F_INT - 2 * ar * ai) F_BITS
    have h1 : (rIm : ℝ) * F_REAL ≤ (ai : ℝ) * F_REAL - 2 * (ar : ℝ) * (ai : ℝ) := by
      have : (rIm : ℝ) * (2 : ℝ) ^ F_BITS ≤ ((ai * F_INT - 2 * ar * ai : Int) : ℝ) := by exact_mod_cast hsp.1
      rw [hFpow] at this; push_cast [F_INT_cast] at this; linarith
    have h2 : (ai : ℝ) * F_REAL - 2 * (ar : ℝ) * (ai : ℝ) < ((rIm : ℝ) + 1) * F_REAL := by
      have : ((ai * F_INT - 2 * ar * ai : Int) : ℝ) < ((rIm : ℝ) + 1) * (2 : ℝ) ^ F_BITS := by exact_mod_cast hsp.2
      rw [hFpow] at this; push_cast [F_INT_cast] at this; linarith
    rw [hr_im, abs_le]
    have hd1 : (rIm : ℝ) / F_REAL ≤ ((ai : ℝ) * F_REAL - 2 * (ar : ℝ) * (ai : ℝ)) / F_REAL ^ 2 := by
      rw [div_le_div_iff₀ hFpos (sq_pos_of_pos hFpos)]; nlinarith
    have hd2 : ((ai : ℝ) * F_REAL - 2 * (ar : ℝ) * (ai : ℝ)) / F_REAL ^ 2 ≤ ((rIm : ℝ) + 1) / F_REAL := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hFpos) hFpos]; nlinarith
    have h1F : 0 < 1 / F_REAL := div_pos one_pos hFpos
    constructor
    · linarith
    · linarith [show ((rIm : ℝ) + 1) / F_REAL = (rIm : ℝ) / F_REAL + 1 / F_REAL by ring]
  have hre_bd : |(rRe : ℝ) / F_REAL| ≤ 3 := by
    rw [abs_div, abs_of_pos hFpos, div_le_iff₀ hFpos]
    have hnat : (rRe.natAbs : ℝ) ≤ 3 * F_REAL := by unfold F_REAL; exact_mod_cast hguard.1
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have him_bd : |(rIm : ℝ) / F_REAL| ≤ 3 := by
    rw [abs_div, abs_of_pos hFpos, div_le_iff₀ hFpos]
    have hnat : (rIm.natAbs : ℝ) ≤ 3 * F_REAL := by unfold F_REAL; exact_mod_cast hguard.2
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hFge1 : (1 : ℝ) ≤ F_REAL := by rw [F_REAL_eq_pow]; exact one_le_pow₀ (by norm_num)
  have hre_r_bd : |r.re| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub r.re ((rRe : ℝ) / F_REAL)
    have h1F : 1 / F_REAL ≤ 1 := (div_le_one hFpos).mpr hFge1
    linarith
  have him_r_bd : |r.im| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub r.im ((rIm : ℝ) / F_REAL)
    have h1F : 1 / F_REAL ≤ 1 := (div_le_one hFpos).mpr hFge1
    linarith
  have hu_err : |-2 * r.re - ((-2 * rRe : Int) : ℝ) / F_REAL| ≤ 2 / F_REAL := by
    have heq : -2 * r.re - ((-2 * rRe : Int) : ℝ) / F_REAL = -2 * (r.re - (rRe : ℝ) / F_REAL) := by
      push_cast; ring
    rw [heq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith [show 2 * (1 / F_REAL) = 2 / F_REAL by ring]
  have hv_err : |(r.re ^ 2 + r.im ^ 2) - (floorDiv2Pow (rRe * rRe + rIm * rIm) F_BITS : ℝ) / F_REAL| ≤ 15 / F_REAL := by
    set vI := floorDiv2Pow (rRe * rRe + rIm * rIm) F_BITS
    have hsp := floorDiv2Pow_spec (rRe * rRe + rIm * rIm) F_BITS
    have h1 : (vI : ℝ) * F_REAL ≤ (rRe : ℝ) ^ 2 + (rIm : ℝ) ^ 2 := by
      have : (vI : ℝ) * (2 : ℝ) ^ F_BITS ≤ ((rRe * rRe + rIm * rIm : Int) : ℝ) := by exact_mod_cast hsp.1
      rw [hFpow] at this; push_cast at this; linarith
    have h2 : (rRe : ℝ) ^ 2 + (rIm : ℝ) ^ 2 < ((vI : ℝ) + 1) * F_REAL := by
      have : ((rRe * rRe + rIm * rIm : Int) : ℝ) < ((vI : ℝ) + 1) * (2 : ℝ) ^ F_BITS := by exact_mod_cast hsp.2
      rw [hFpow] at this; push_cast at this; linarith
    have hv_round : |((rRe : ℝ) / F_REAL) ^ 2 + ((rIm : ℝ) / F_REAL) ^ 2 - (vI : ℝ) / F_REAL| ≤ 1 / F_REAL := by
      have heq : ((rRe : ℝ) / F_REAL) ^ 2 + ((rIm : ℝ) / F_REAL) ^ 2 = ((rRe : ℝ) ^ 2 + (rIm : ℝ) ^ 2) / F_REAL ^ 2 := by
        field_simp [hFpos.ne']
      rw [heq, abs_le]
      have hd1 : (vI : ℝ) / F_REAL ≤ ((rRe : ℝ) ^ 2 + (rIm : ℝ) ^ 2) / F_REAL ^ 2 := by
        rw [div_le_div_iff₀ hFpos (sq_pos_of_pos hFpos)]; nlinarith
      have hd2 : ((rRe : ℝ) ^ 2 + (rIm : ℝ) ^ 2) / F_REAL ^ 2 ≤ ((vI : ℝ) + 1) / F_REAL := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hFpos) hFpos]; nlinarith
      have h1F : 0 < 1 / F_REAL := div_pos one_pos hFpos
      constructor
      · linarith
      · linarith [show ((vI : ℝ) + 1) / F_REAL = (vI : ℝ) / F_REAL + 1 / F_REAL by ring]
    have hsq1 : |r.re ^ 2 - ((rRe : ℝ) / F_REAL) ^ 2| ≤ 7 / F_REAL := by
      have hid : r.re ^ 2 - ((rRe : ℝ) / F_REAL) ^ 2 = (r.re + (rRe : ℝ) / F_REAL) * (r.re - (rRe : ℝ) / F_REAL) := by ring
      rw [hid, abs_mul]
      have hsum : |r.re + (rRe : ℝ) / F_REAL| ≤ 7 := le_trans (abs_add_le _ _) (by linarith)
      have := mul_le_mul hsum hre_diff (abs_nonneg _) (by norm_num)
      linarith [show 7 * (1 / F_REAL) = 7 / F_REAL by ring]
    have hsq2 : |r.im ^ 2 - ((rIm : ℝ) / F_REAL) ^ 2| ≤ 7 / F_REAL := by
      have hid : r.im ^ 2 - ((rIm : ℝ) / F_REAL) ^ 2 = (r.im + (rIm : ℝ) / F_REAL) * (r.im - (rIm : ℝ) / F_REAL) := by ring
      rw [hid, abs_mul]
      have hsum : |r.im + (rIm : ℝ) / F_REAL| ≤ 7 := le_trans (abs_add_le _ _) (by linarith)
      have := mul_le_mul hsum him_diff (abs_nonneg _) (by norm_num)
      linarith [show 7 * (1 / F_REAL) = 7 / F_REAL by ring]
    have htri : |(r.re ^ 2 + r.im ^ 2) - (vI : ℝ) / F_REAL| ≤
        |r.re ^ 2 - ((rRe : ℝ) / F_REAL) ^ 2| + |r.im ^ 2 - ((rIm : ℝ) / F_REAL) ^ 2| +
        |((rRe : ℝ) / F_REAL) ^ 2 + ((rIm : ℝ) / F_REAL) ^ 2 - (vI : ℝ) / F_REAL| := by
      have heq : (r.re ^ 2 + r.im ^ 2) - (vI : ℝ) / F_REAL =
          (r.re ^ 2 - ((rRe : ℝ) / F_REAL) ^ 2) + (r.im ^ 2 - ((rIm : ℝ) / F_REAL) ^ 2) +
          (((rRe : ℝ) / F_REAL) ^ 2 + ((rIm : ℝ) / F_REAL) ^ 2 - (vI : ℝ) / F_REAL) := by ring
      rw [heq]
      exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    linarith [show 7 / F_REAL + 7 / F_REAL + 1 / F_REAL = 15 / F_REAL by ring]
  rw [denQuadExact_eq_quad]
  have hdiff : (w ^ 2 + ((-2 * r.re : ℝ) : ℂ) * w + ((r.re ^ 2 + r.im ^ 2 : ℝ) : ℂ)) -
      (w ^ 2 + ((((-2 * rRe : Int) : ℝ) : ℂ) / (F_REAL : ℂ)) * w +
        (((floorDiv2Pow (rRe * rRe + rIm * rIm) F_BITS : ℝ) : ℂ) / (F_REAL : ℂ))) =
      (((-2 * r.re - ((-2 * rRe : Int) : ℝ) / F_REAL : ℝ) : ℂ) * w) +
      (((r.re ^ 2 + r.im ^ 2 - (floorDiv2Pow (rRe * rRe + rIm * rIm) F_BITS : ℝ) / F_REAL : ℝ) : ℂ)) := by
    push_cast; ring
  change ‖(w ^ 2 + ((-2 * r.re : ℝ) : ℂ) * w + ((r.re ^ 2 + r.im ^ 2 : ℝ) : ℂ)) -
      (w ^ 2 + ((((-2 * rRe : Int) : ℝ) : ℂ) / (F_REAL : ℂ)) * w +
        (((floorDiv2Pow (rRe * rRe + rIm * rIm) F_BITS : ℝ) : ℂ) / (F_REAL : ℂ)))‖ ≤ 19 / F_REAL
  rw [hdiff]
  calc
    ‖_‖ ≤ ‖(((-2 * r.re - ((-2 * rRe : Int) : ℝ) / F_REAL : ℝ) : ℂ) * w)‖ +
        ‖(((r.re ^ 2 + r.im ^ 2 - (floorDiv2Pow (rRe * rRe + rIm * rIm) F_BITS : ℝ) / F_REAL : ℝ) : ℂ))‖ :=
      norm_add_le _ _
    _ = |-2 * r.re - ((-2 * rRe : Int) : ℝ) / F_REAL| * ‖w‖ +
        |(r.re ^ 2 + r.im ^ 2) - (floorDiv2Pow (rRe * rRe + rIm * rIm) F_BITS : ℝ) / F_REAL| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (2 / F_REAL) * 2 + 15 / F_REAL := by
      have hm := mul_le_mul hu_err hw (norm_nonneg w) (by positivity)
      linarith
    _ = 19 / F_REAL := by ring

theorem ceilDivNat_le_real (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivNat a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ ceilDivNat a b * b := by
    unfold ceilDivNat
    have h := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    have hmul : b * ((a + b - 1) / b) = (a + b - 1) / b * b := Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

private theorem expandDenAlphas320_sound (alphas : List (Int × Int)) (P0 P1 : List Int) (E0 E1 : Nat)
    (h : expandDenAlphas320 alphas P0 E0 = some (P1, E1))
    {w : ℂ} (hw : ‖w‖ ≤ 2) {V0 : ℂ} (hV0 : ‖evalListC P0 w - (F_REAL : ℂ) * V0‖ ≤ (E0 : ℝ)) :
    ‖evalListC P1 w - (F_REAL : ℂ) * (V0 * (alphas.map (fun p => denQuadExact p w)).prod)‖ ≤ (E1 : ℝ) := by
  induction alphas generalizing P0 E0 V0 with
  | nil =>
    simp only [expandDenAlphas320, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simpa using hV0
  | cons p rest ih =>
    rcases p with ⟨ar, ai⟩
    simp only [expandDenAlphas320] at h
    cases huv : alphaToUV320 ar ai with
    | none => simp [huv] at h
    | some uv =>
      rcases uv with ⟨u, v⟩
      simp only [huv] at h
      set qNorm := 4 * F_NAT + 2 * u.natAbs + v.natAbs + 19
      set pNorm := l1Norm2Asc P0
      set P' := mulQuadAsc320 P0 u v
      set E' := ceilDivNat (qNorm * E0) F_NAT + ceilDivNat (19 * pNorm) F_NAT + 3 * (1 <<< P0.length)
      have hFpos := F_REAL_pos
      have hFnat_pos : 0 < F_NAT := F_NAT_pos
      have hqR_norm : ‖w ^ 2 + ((u : ℝ) / F_REAL : ℂ) * w + ((v : ℝ) / F_REAL : ℂ)‖ ≤
          ((4 * F_NAT + 2 * u.natAbs + v.natAbs : Nat) : ℝ) / F_REAL := by
        have hu : ‖((u : ℝ) / F_REAL : ℂ)‖ = (u.natAbs : ℝ) / F_REAL := by
          rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hFpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hv : ‖((v : ℝ) / F_REAL : ℂ)‖ = (v.natAbs : ℝ) / F_REAL := by
          rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hFpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hw2 : ‖w ^ 2‖ ≤ 4 := by rw [norm_pow]; nlinarith [norm_nonneg w]
        have hwu : ‖((u : ℝ) / F_REAL : ℂ) * w‖ ≤ 2 * (u.natAbs : ℝ) / F_REAL := by
          rw [norm_mul, hu]
          have := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (u.natAbs : ℝ) / F_REAL)
          rw [mul_div_assoc]; linarith
        calc
          ‖w ^ 2 + ((u : ℝ) / F_REAL : ℂ) * w + ((v : ℝ) / F_REAL : ℂ)‖
            ≤ ‖w ^ 2 + ((u : ℝ) / F_REAL : ℂ) * w‖ + ‖((v : ℝ) / F_REAL : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖w ^ 2‖ + ‖((u : ℝ) / F_REAL : ℂ) * w‖) + ‖((v : ℝ) / F_REAL : ℂ)‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ 4 + 2 * (u.natAbs : ℝ) / F_REAL + (v.natAbs : ℝ) / F_REAL := by rw [hv]; linarith
          _ = ((4 * F_NAT + 2 * u.natAbs + v.natAbs : Nat) : ℝ) / F_REAL := by
            push_cast; unfold F_REAL; field_simp [F_REAL_pos.ne']
      have hqE_diff := alphaToUV320_err huv hw
      have hqE_norm : ‖denQuadExact (ar, ai) w‖ ≤ (qNorm : ℝ) / F_REAL := by
        have htri := norm_add_le (denQuadExact (ar, ai) w - (w ^ 2 + ((u : ℝ) / F_REAL : ℂ) * w + ((v : ℝ) / F_REAL : ℂ)))
          (w ^ 2 + ((u : ℝ) / F_REAL : ℂ) * w + ((v : ℝ) / F_REAL : ℂ))
        rw [sub_add_cancel] at htri
        calc
          ‖denQuadExact (ar, ai) w‖ ≤ 19 / F_REAL + ((4 * F_NAT + 2 * u.natAbs + v.natAbs : Nat) : ℝ) / F_REAL := by linarith
          _ = (qNorm : ℝ) / F_REAL := by dsimp only [qNorm]; push_cast; ring
      have hstep : ‖evalListC P' w - (F_REAL : ℂ) * (V0 * denQuadExact (ar, ai) w)‖ ≤ (E' : ℝ) := by
        set qR : ℂ := w ^ 2 + ((u : ℝ) / F_REAL : ℂ) * w + ((v : ℝ) / F_REAL : ℂ)
        set qE : ℂ := denQuadExact (ar, ai) w
        have hdecomp : evalListC P' w - (F_REAL : ℂ) * (V0 * qE) =
            (evalListC P' w - evalListC P0 w * qR) +
            evalListC P0 w * (qR - qE) +
            (evalListC P0 w - (F_REAL : ℂ) * V0) * qE := by ring
        rw [hdecomp]
        have ht1 : ‖evalListC P' w - evalListC P0 w * qR‖ ≤ ((3 * (1 <<< P0.length) : Nat) : ℝ) :=
          norm_mulQuadAsc320_err P0 u v hw
        have ht2 : ‖evalListC P0 w * (qR - qE)‖ ≤ (ceilDivNat (19 * pNorm) F_NAT : ℝ) := by
          rw [norm_mul, norm_sub_rev]
          have hp0 := norm_evalListC_le_l1Norm2Asc P0 hw
          have hm := mul_le_mul hp0 hqE_diff (norm_nonneg _) (Nat.cast_nonneg _)
          have hc := ceilDivNat_le_real (19 * pNorm) F_NAT hFnat_pos
          have heq : (pNorm : ℝ) * (19 / F_REAL) = ((19 * pNorm : Nat) : ℝ) / (F_NAT : ℝ) := by
            unfold F_REAL; push_cast; ring
          linarith
        have ht3 : ‖(evalListC P0 w - (F_REAL : ℂ) * V0) * qE‖ ≤ (ceilDivNat (qNorm * E0) F_NAT : ℝ) := by
          rw [norm_mul]
          have hm := mul_le_mul hV0 hqE_norm (norm_nonneg _) (Nat.cast_nonneg _)
          have hc := ceilDivNat_le_real (qNorm * E0) F_NAT hFnat_pos
          have heq : (E0 : ℝ) * ((qNorm : ℝ) / F_REAL) = ((qNorm * E0 : Nat) : ℝ) / (F_NAT : ℝ) := by
            unfold F_REAL; push_cast; ring
          linarith
        exact le_trans (norm_add_le _ _)
          (le_trans (add_le_add (norm_add_le _ _) le_rfl)
            (by dsimp only [E']; rw [Nat.cast_add, Nat.cast_add]; linarith))
      simpa [List.map_cons, List.prod_cons, mul_assoc] using ih P' E' h (V0 := V0 * denQuadExact (ar, ai) w) hstep

theorem norm_polyMulAsc320_err (A B : List Int) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖evalListC (polyMulAsc320 A B) w - evalListC A w * evalListC B w / (F_REAL : ℂ)‖ ≤
      (((1 <<< A.length : Nat) : ℝ) - 1) * ((1 <<< B.length : Nat) : ℝ) := by
  induction A with
  | nil => simp [polyMulAsc320, evalListC_nil]
  | cons a rest ih =>
    simp only [polyMulAsc320, evalListC_polyAddAsc, evalListC_cons, List.length_cons, Int.cast_zero, zero_add]
    have hhead := norm_map_floorDiv_F_err_tight B a hw
    have hsplit : (evalListC (B.map (fun b => floorDiv2Pow (b * a) F_BITS)) w + w * evalListC (polyMulAsc320 rest B) w) -
        ((a : ℂ) + w * evalListC rest w) * evalListC B w / (F_REAL : ℂ) =
        (evalListC (B.map (fun b => floorDiv2Pow (b * a) F_BITS)) w - ((a : ℝ) / F_REAL : ℂ) * evalListC B w) +
        w * (evalListC (polyMulAsc320 rest B) w - evalListC rest w * evalListC B w / (F_REAL : ℂ)) := by
      have hFne : (F_REAL : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr F_REAL_pos.ne'
      push_cast; field_simp [hFne]; ring
    have hmap_comm : B.map (fun b => floorDiv2Pow (a * b) F_BITS) = B.map (fun b => floorDiv2Pow (b * a) F_BITS) :=
      List.map_congr_left (fun b _ => by rw [mul_comm])
    rw [hmap_comm, hsplit]
    have hpow : ((1 <<< (rest.length + 1) : Nat) : ℝ) = 2 * ((1 <<< rest.length : Nat) : ℝ) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_succ]; push_cast; ring
    have h2 := mul_le_mul hw ih (norm_nonneg _) (by norm_num)
    calc
      ‖_‖ ≤ ‖evalListC (B.map (fun b => floorDiv2Pow (b * a) F_BITS)) w - ((a : ℝ) / F_REAL : ℂ) * evalListC B w‖ +
          ‖w‖ * ‖evalListC (polyMulAsc320 rest B) w - evalListC rest w * evalListC B w / (F_REAL : ℂ)‖ :=
        le_trans (norm_add_le _ _) (by rw [norm_mul])
      _ ≤ (((1 <<< B.length : Nat) : ℝ) - 1) + 2 * ((((1 <<< rest.length : Nat) : ℝ) - 1) * ((1 <<< B.length : Nat) : ℝ)) := by
        linarith
      _ ≤ (((1 <<< (rest.length + 1) : Nat) : ℝ) - 1) * ((1 <<< B.length : Nat) : ℝ) := by
        rw [hpow]; ring_nf; linarith

theorem evalListC_append (as bs : List Int) (w : ℂ) :
    evalListC (as ++ bs) w = evalListC as w + w ^ as.length * evalListC bs w := by
  induction as with
  | nil => simp [evalListC_nil]
  | cons a rest ih =>
    simp only [List.cons_append, evalListC_cons, List.length_cons, ih, pow_succ]
    ring

theorem evalListC_shiftZeros (k : Nat) (xs : List Int) (w : ℂ) :
    evalListC (shiftZeros k xs) w = w ^ k * evalListC xs w := by
  induction k with
  | zero => simp [shiftZeros]
  | succ n ih =>
    simp only [shiftZeros, evalListC_cons, Int.cast_zero, zero_add, ih, pow_succ]
    ring

theorem l1Norm2Asc_append (as bs : List Int) :
    l1Norm2Asc (as ++ bs) = l1Norm2Asc as + (l1Norm2Asc bs <<< as.length) := by
  induction as with
  | nil => simp [l1Norm2Asc]
  | cons a rest ih =>
    simp only [List.cons_append, l1Norm2Asc, List.length_cons, ih, Nat.shiftLeft_eq]
    rw [pow_succ]; ring

theorem l1Norm2Div_eq (fuel : Nat) (cs : List Int) : l1Norm2Div fuel cs = l1Norm2Asc cs := by
  induction fuel generalizing cs with
  | zero => rfl
  | succ f ih =>
    unfold l1Norm2Div
    split_ifs with hle
    · rfl
    · dsimp only
      rw [ih (cs.take (cs.length / 2)), ih (cs.drop (cs.length / 2))]
      set m := cs.length / 2
      have hm : m ≤ cs.length := Nat.div_le_self _ _
      have hlen : (cs.take m).length = m := by simp [List.length_take, hm]
      have hsp := l1Norm2Asc_append (cs.take m) (cs.drop m)
      rw [List.take_append_drop, hlen] at hsp
      exact hsp.symm

theorem norm_polyMulDiv320_err (fuel : Nat) (A B : List Int) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖evalListC (polyMulDiv320 fuel A B) w - evalListC A w * evalListC B w / (F_REAL : ℂ)‖ ≤
      (((1 <<< A.length : Nat) : ℝ) - 1) * ((1 <<< B.length : Nat) : ℝ) := by
  induction fuel generalizing A with
  | zero => exact norm_polyMulAsc320_err A B hw
  | succ f ih =>
    unfold polyMulDiv320
    split_ifs with hle
    · exact norm_polyMulAsc320_err A B hw
    · set m := A.length / 2
      have hm : m ≤ A.length := Nat.div_le_self _ _
      have hA1_len : (A.take m).length = m := by simp [List.length_take, hm]
      have hA2_len : (A.drop m).length = A.length - m := by simp [List.length_drop]
      have hA_eq : evalListC A w = evalListC (A.take m) w + w ^ m * evalListC (A.drop m) w := by
        have := evalListC_append (A.take m) (A.drop m) w
        rwa [List.take_append_drop, hA1_len] at this
      rw [evalListC_polyAddAsc, evalListC_shiftZeros, hA_eq]
      have hsplit : (evalListC (polyMulDiv320 f (A.take m) B) w + w ^ m * evalListC (polyMulDiv320 f (A.drop m) B) w) -
          (evalListC (A.take m) w + w ^ m * evalListC (A.drop m) w) * evalListC B w / (F_REAL : ℂ) =
          (evalListC (polyMulDiv320 f (A.take m) B) w - evalListC (A.take m) w * evalListC B w / (F_REAL : ℂ)) +
          w ^ m * (evalListC (polyMulDiv320 f (A.drop m) B) w - evalListC (A.drop m) w * evalListC B w / (F_REAL : ℂ)) := by
        have hFne : (F_REAL : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr F_REAL_pos.ne'
        field_simp [hFne]; ring
      rw [hsplit]
      have h1 := ih (A.take m)
      have h2 := ih (A.drop m)
      rw [hA1_len] at h1
      rw [hA2_len] at h2
      have hwm : ‖w ^ m‖ ≤ (2 : ℝ) ^ m := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hw m
      have h2m : ‖w ^ m‖ * ‖evalListC (polyMulDiv320 f (A.drop m) B) w - evalListC (A.drop m) w * evalListC B w / (F_REAL : ℂ)‖ ≤
          (2 : ℝ) ^ m * ((((1 <<< (A.length - m) : Nat) : ℝ) - 1) * ((1 <<< B.length : Nat) : ℝ)) :=
        mul_le_mul hwm h2 (norm_nonneg _) (by positivity)
      have hpow_m : ((1 <<< m : Nat) : ℝ) = (2 : ℝ) ^ m := by rw [Nat.shiftLeft_eq, one_mul]; push_cast; rfl
      have hpow_tot : (2 : ℝ) ^ m * ((1 <<< (A.length - m) : Nat) : ℝ) = ((1 <<< A.length : Nat) : ℝ) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]; push_cast
        rw [← pow_add, Nat.add_sub_of_le hm]
      calc
        ‖_‖ ≤ ‖evalListC (polyMulDiv320 f (A.take m) B) w - evalListC (A.take m) w * evalListC B w / (F_REAL : ℂ)‖ +
            ‖w ^ m‖ * ‖evalListC (polyMulDiv320 f (A.drop m) B) w - evalListC (A.drop m) w * evalListC B w / (F_REAL : ℂ)‖ :=
          le_trans (norm_add_le _ _) (by rw [norm_mul])
        _ ≤ (((1 <<< m : Nat) : ℝ) - 1) * ((1 <<< B.length : Nat) : ℝ) +
            (2 : ℝ) ^ m * ((((1 <<< (A.length - m) : Nat) : ℝ) - 1) * ((1 <<< B.length : Nat) : ℝ)) := by linarith
        _ = (((1 <<< A.length : Nat) : ℝ) - 1) * ((1 <<< B.length : Nat) : ℝ) := by
          rw [hpow_m]; linear_combination ((1 <<< B.length : Nat) : ℝ) * hpow_tot

theorem polyMulStep320_sound {PA PB P : List Int} {EA EB E : Nat} {VA VB w : ℂ}
    (hstep : polyMulStep320 PA EA PB EB = (P, E)) (hw : ‖w‖ ≤ 2)
    (hPA : ‖evalListC PA w - (F_REAL : ℂ) * VA‖ ≤ (EA : ℝ))
    (hPB : ‖evalListC PB w - (F_REAL : ℂ) * VB‖ ≤ (EB : ℝ)) :
    ‖evalListC P w - (F_REAL : ℂ) * (VA * VB)‖ ≤ (E : ℝ) := by
  unfold polyMulStep320 at hstep
  simp only [Prod.mk.injEq] at hstep
  rcases hstep with ⟨rfl, rfl⟩
  rw [l1Norm2Div_eq, l1Norm2Div_eq]
  have hFpos := F_REAL_pos
  have hFne : (F_REAL : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hFpos.ne'
  have hFnat_pos : 0 < F_NAT := F_NAT_pos
  have hmul_id : evalListC PA w * evalListC PB w / (F_REAL : ℂ) - (F_REAL : ℂ) * (VA * VB) =
      ((evalListC PA w - (F_REAL : ℂ) * VA) * evalListC PB w +
        evalListC PA w * (evalListC PB w - (F_REAL : ℂ) * VB) -
        (evalListC PA w - (F_REAL : ℂ) * VA) * (evalListC PB w - (F_REAL : ℂ) * VB)) / (F_REAL : ℂ) := by
    field_simp [hFne]; ring
  have hprop_bd : ‖evalListC PA w * evalListC PB w / (F_REAL : ℂ) - (F_REAL : ℂ) * (VA * VB)‖ ≤
      (ceilDivNat (l1Norm2Asc PA * EB + l1Norm2Asc PB * EA + EA * EB) F_NAT : ℝ) := by
    rw [hmul_id, norm_div, Complex.norm_real, Real.norm_of_nonneg hFpos.le]
    have h1 := norm_evalListC_le_l1Norm2Asc PA hw
    have h2 := norm_evalListC_le_l1Norm2Asc PB hw
    have ht1 : ‖(evalListC PA w - (F_REAL : ℂ) * VA) * evalListC PB w‖ ≤ (EA : ℝ) * (l1Norm2Asc PB : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hPA h2 (norm_nonneg _) (Nat.cast_nonneg _)
    have ht2 : ‖evalListC PA w * (evalListC PB w - (F_REAL : ℂ) * VB)‖ ≤ (l1Norm2Asc PA : ℝ) * (EB : ℝ) := by
      rw [norm_mul]; exact mul_le_mul h1 hPB (norm_nonneg _) (Nat.cast_nonneg _)
    have ht3 : ‖(evalListC PA w - (F_REAL : ℂ) * VA) * (evalListC PB w - (F_REAL : ℂ) * VB)‖ ≤ (EA : ℝ) * (EB : ℝ) := by
      rw [norm_mul]; exact mul_le_mul hPA hPB (norm_nonneg _) (Nat.cast_nonneg _)
    have hnum : ‖(evalListC PA w - (F_REAL : ℂ) * VA) * evalListC PB w +
        evalListC PA w * (evalListC PB w - (F_REAL : ℂ) * VB) -
        (evalListC PA w - (F_REAL : ℂ) * VA) * (evalListC PB w - (F_REAL : ℂ) * VB)‖ ≤
        ((l1Norm2Asc PA * EB + l1Norm2Asc PB * EA + EA * EB : Nat) : ℝ) := by
      exact le_trans (norm_sub_le _ _)
        (le_trans (add_le_add (norm_add_le _ _) le_rfl) (by push_cast; linarith))
    have hc := ceilDivNat_le_real (l1Norm2Asc PA * EB + l1Norm2Asc PB * EA + EA * EB) F_NAT hFnat_pos
    exact le_trans (div_le_div_of_nonneg_right hnum hFpos.le) (by simpa [F_REAL] using hc)
  have hround_bd : ‖evalListC (polyMulDiv320 4 PA PB) w - evalListC PA w * evalListC PB w / (F_REAL : ℂ)‖ ≤
      ((1 <<< (PA.length + PB.length) : Nat) : ℝ) := by
    have h1 := norm_polyMulDiv320_err 4 PA PB hw
    have hpow : ((1 <<< PA.length : Nat) : ℝ) * ((1 <<< PB.length : Nat) : ℝ) = ((1 <<< (PA.length + PB.length) : Nat) : ℝ) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, one_mul, pow_add]; push_cast; ring
    have hBnn : (0 : ℝ) ≤ ((1 <<< PB.length : Nat) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsplit : evalListC (polyMulDiv320 4 PA PB) w - (F_REAL : ℂ) * (VA * VB) =
      (evalListC (polyMulDiv320 4 PA PB) w - evalListC PA w * evalListC PB w / (F_REAL : ℂ)) +
      (evalListC PA w * evalListC PB w / (F_REAL : ℂ) - (F_REAL : ℂ) * (VA * VB)) := by ring
  rw [hsplit]
  have htri := norm_add_le
    (evalListC (polyMulDiv320 4 PA PB) w - evalListC PA w * evalListC PB w / (F_REAL : ℂ))
    (evalListC PA w * evalListC PB w / (F_REAL : ℂ) - (F_REAL : ℂ) * (VA * VB))
  push_cast; linarith

theorem checkDenFactorQuarters320_sound
    {coeffs_asc : List Int} {al0 al1 al2 al3 : List (Int × Int)}
    {Q0 Q1 Q2 Q3 H0 H1 : List Int} {EQ0 EQ1 EQ2 EQ3 EH0 EH1 tol : Nat}
    (hQ0 : expandDenAlphas320 al0 [F_INT] 0 = some (Q0, EQ0))
    (hQ1 : expandDenAlphas320 al1 [F_INT] 0 = some (Q1, EQ1))
    (hQ2 : expandDenAlphas320 al2 [F_INT] 0 = some (Q2, EQ2))
    (hQ3 : expandDenAlphas320 al3 [F_INT] 0 = some (Q3, EQ3))
    (hH0 : polyMulStep320 Q0 EQ0 Q1 EQ1 = (H0, EH0))
    (hH1 : polyMulStep320 Q2 EQ2 Q3 EQ3 = (H1, EH1))
    (hprod : checkPolyProd320 coeffs_asc H0 EH0 H1 EH1 tol = true)
    {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖evalListC coeffs_asc w - (((al0 ++ al1) ++ (al2 ++ al3)).map (fun p => denQuadExact p w)).prod‖ ≤
      (tol : ℝ) / F_REAL := by
  have hV0 : ‖evalListC [F_INT] w - (F_REAL : ℂ) * 1‖ ≤ (0 : Nat) := by
    have hF : (F_INT : ℂ) = (F_REAL : ℂ) := by unfold F_INT F_REAL; simp
    simp [evalListC_cons, evalListC_nil, hF]
  have h0 := expandDenAlphas320_sound al0 [F_INT] Q0 0 EQ0 hQ0 hw hV0
  have h1 := expandDenAlphas320_sound al1 [F_INT] Q1 0 EQ1 hQ1 hw hV0
  have h2 := expandDenAlphas320_sound al2 [F_INT] Q2 0 EQ2 hQ2 hw hV0
  have h3 := expandDenAlphas320_sound al3 [F_INT] Q3 0 EQ3 hQ3 hw hV0
  simp only [one_mul] at h0 h1 h2 h3
  have hM0 := polyMulStep320_sound hH0 hw h0 h1
  have hM1 := polyMulStep320_sound hH1 hw h2 h3
  unfold checkPolyProd320 at hprod
  rcases hres : polyMulStep320 H0 EH0 H1 EH1 with ⟨Rtot, Etot⟩
  rw [hres] at hprod
  simp only [decide_eq_true_eq] at hprod
  have hMT := polyMulStep320_sound hres hw hM0 hM1
  have hdisc : ‖evalListC Rtot w - (F_REAL : ℂ) * evalListC coeffs_asc w‖ ≤
      (l1Norm2Asc (polySubAsc Rtot (coeffs_asc.map (· * F_INT))) : ℝ) := by
    rw [← evalListC_map_mul_F, ← evalListC_polySubAsc]
    exact norm_evalListC_le_l1Norm2Asc _ hw
  have hprod_eq : (((al0 ++ al1) ++ (al2 ++ al3)).map (fun p => denQuadExact p w)).prod =
      ((al0.map (fun p => denQuadExact p w)).prod * (al1.map (fun p => denQuadExact p w)).prod) *
      ((al2.map (fun p => denQuadExact p w)).prod * (al3.map (fun p => denQuadExact p w)).prod) := by
    simp only [List.map_append, List.prod_append]
  rw [hprod_eq]
  set Vtot : ℂ := ((al0.map (fun p => denQuadExact p w)).prod * (al1.map (fun p => denQuadExact p w)).prod) *
      ((al2.map (fun p => denQuadExact p w)).prod * (al3.map (fun p => denQuadExact p w)).prod)
  have htri : ‖(F_REAL : ℂ) * (evalListC coeffs_asc w - Vtot)‖ ≤
      (l1Norm2Asc (polySubAsc Rtot (coeffs_asc.map (· * F_INT))) : ℝ) + (Etot : ℝ) := by
    have heq : (F_REAL : ℂ) * (evalListC coeffs_asc w - Vtot) =
        (evalListC Rtot w - (F_REAL : ℂ) * Vtot) -
        (evalListC Rtot w - (F_REAL : ℂ) * evalListC coeffs_asc w) := by ring
    rw [heq]
    linarith [norm_sub_le (evalListC Rtot w - (F_REAL : ℂ) * Vtot)
      (evalListC Rtot w - (F_REAL : ℂ) * evalListC coeffs_asc w)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg F_REAL_pos.le] at htri
  rw [le_div_iff₀ F_REAL_pos, mul_comm]
  rw [l1Norm2Div_eq] at hprod
  have htol : (l1Norm2Asc (polySubAsc Rtot (coeffs_asc.map (· * F_INT))) : ℝ) + (Etot : ℝ) ≤ (tol : ℝ) := by
    exact_mod_cast hprod
  linarith

theorem checkDenFactor320_sound {coeffs_asc : List Int} {alphas : List (Int × Int)} {tol : Nat}
    (h : checkDenFactor320 coeffs_asc alphas tol = true) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖evalListC coeffs_asc w - (alphas.map (fun p => denQuadExact p w)).prod‖ ≤ (tol : ℝ) / F_REAL := by
  unfold checkDenFactor320 at h
  cases hexp : expandDenAlphas320 alphas [F_INT] 0 with
  | none => simp [hexp] at h
  | some pe =>
    rcases pe with ⟨P, E⟩
    simp only [hexp, decide_eq_true_eq] at h
    have hV0 : ‖evalListC [F_INT] w - (F_REAL : ℂ) * 1‖ ≤ (0 : Nat) := by
      have hF : (F_INT : ℂ) = (F_REAL : ℂ) := by unfold F_INT F_REAL; simp
      simp [evalListC_cons, evalListC_nil, hF]
    have hPE := expandDenAlphas320_sound alphas [F_INT] P 0 E hexp hw hV0
    simp only [one_mul] at hPE
    have hdisc : ‖evalListC P w - (F_REAL : ℂ) * evalListC coeffs_asc w‖ ≤
        (l1Norm2Asc (polySubAsc P (coeffs_asc.map (· * F_INT))) : ℝ) := by
      rw [← evalListC_map_mul_F, ← evalListC_polySubAsc]
      exact norm_evalListC_le_l1Norm2Asc _ hw
    have htri : ‖(F_REAL : ℂ) * (evalListC coeffs_asc w - (alphas.map (fun p => denQuadExact p w)).prod)‖ ≤
        (l1Norm2Asc (polySubAsc P (coeffs_asc.map (· * F_INT))) : ℝ) + (E : ℝ) := by
      have heq : (F_REAL : ℂ) * (evalListC coeffs_asc w - (alphas.map (fun p => denQuadExact p w)).prod) =
          (evalListC P w - (F_REAL : ℂ) * (alphas.map (fun p => denQuadExact p w)).prod) -
          (evalListC P w - (F_REAL : ℂ) * evalListC coeffs_asc w) := by ring
      rw [heq]
      linarith [norm_sub_le (evalListC P w - (F_REAL : ℂ) * (alphas.map (fun p => denQuadExact p w)).prod)
        (evalListC P w - (F_REAL : ℂ) * evalListC coeffs_asc w)]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg F_REAL_pos.le] at htri
    rw [le_div_iff₀ F_REAL_pos, mul_comm]
    have htol : (l1Norm2Asc (polySubAsc P (coeffs_asc.map (· * F_INT))) : ℝ) + (E : ℝ) ≤ (tol : ℝ) := by
      exact_mod_cast h
    linarith

noncomputable def numQuad320 (q : Int × Int) (w : ℂ) : ℂ :=
  w ^ 2 + ((q.1 : ℝ) / F_REAL : ℂ) * w + ((q.2 : ℝ) / F_REAL : ℂ)

noncomputable def numLin320 (a : Int) (w : ℂ) : ℂ :=
  w + ((a : ℝ) / F_REAL : ℂ)

private theorem expandNumQuads320_sound (quads : List (Int × Int)) (P0 : List Int) (E0 : Nat)
    {w : ℂ} (hw : ‖w‖ ≤ 2) {V0 : ℂ} (hV0 : ‖evalListC P0 w - (F_REAL : ℂ) * V0‖ ≤ (E0 : ℝ)) :
    let res := expandNumQuads320 quads P0 E0
    ‖evalListC res.1 w - (F_REAL : ℂ) * (V0 * (quads.map (fun q => numQuad320 q w)).prod)‖ ≤ (res.2 : ℝ) := by
  induction quads generalizing P0 E0 V0 with
  | nil => simpa [expandNumQuads320] using hV0
  | cons q rest ih =>
    rcases q with ⟨u, v⟩
    simp only [expandNumQuads320]
    set qNorm := 4 * F_NAT + 2 * u.natAbs + v.natAbs
    set P' := mulQuadAsc320 P0 u v
    set E' := ceilDivNat (qNorm * E0) F_NAT + 3 * (1 <<< P0.length)
    have hFpos := F_REAL_pos
    have hFnat_pos : 0 < F_NAT := F_NAT_pos
    have hq_norm : ‖numQuad320 (u, v) w‖ ≤ (qNorm : ℝ) / F_REAL := by
      unfold numQuad320
      have hu : ‖((u : ℝ) / F_REAL : ℂ)‖ = (u.natAbs : ℝ) / F_REAL := by
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hFpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hv : ‖((v : ℝ) / F_REAL : ℂ)‖ = (v.natAbs : ℝ) / F_REAL := by
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hFpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hw2 : ‖w ^ 2‖ ≤ 4 := by rw [norm_pow]; nlinarith [norm_nonneg w]
      have hwu : ‖((u : ℝ) / F_REAL : ℂ) * w‖ ≤ 2 * (u.natAbs : ℝ) / F_REAL := by
        rw [norm_mul, hu]; rw [mul_div_assoc]
        linarith [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (u.natAbs : ℝ) / F_REAL)]
      calc
        ‖w ^ 2 + ((u : ℝ) / F_REAL : ℂ) * w + ((v : ℝ) / F_REAL : ℂ)‖
          ≤ (‖w ^ 2‖ + ‖((u : ℝ) / F_REAL : ℂ) * w‖) + ‖((v : ℝ) / F_REAL : ℂ)‖ :=
          le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 4 + 2 * (u.natAbs : ℝ) / F_REAL + (v.natAbs : ℝ) / F_REAL := by rw [hv]; linarith
        _ = (qNorm : ℝ) / F_REAL := by dsimp only [qNorm]; push_cast; unfold F_REAL; field_simp [hFpos.ne']
    have hstep : ‖evalListC P' w - (F_REAL : ℂ) * (V0 * numQuad320 (u, v) w)‖ ≤ (E' : ℝ) := by
      have hdecomp : evalListC P' w - (F_REAL : ℂ) * (V0 * numQuad320 (u, v) w) =
          (evalListC P' w - evalListC P0 w * numQuad320 (u, v) w) +
          (evalListC P0 w - (F_REAL : ℂ) * V0) * numQuad320 (u, v) w := by ring
      rw [hdecomp]
      have ht1 : ‖evalListC P' w - evalListC P0 w * numQuad320 (u, v) w‖ ≤ ((3 * (1 <<< P0.length) : Nat) : ℝ) :=
        norm_mulQuadAsc320_err P0 u v hw
      have ht2 : ‖(evalListC P0 w - (F_REAL : ℂ) * V0) * numQuad320 (u, v) w‖ ≤ (ceilDivNat (qNorm * E0) F_NAT : ℝ) := by
        rw [norm_mul]
        have hm := mul_le_mul hV0 hq_norm (norm_nonneg _) (Nat.cast_nonneg _)
        have hc := ceilDivNat_le_real (qNorm * E0) F_NAT hFnat_pos
        have heq : (E0 : ℝ) * ((qNorm : ℝ) / F_REAL) = ((qNorm * E0 : Nat) : ℝ) / (F_NAT : ℝ) := by
          unfold F_REAL; push_cast; ring
        linarith
      exact le_trans (norm_add_le _ _) (by dsimp only [E']; rw [Nat.cast_add]; linarith)
    simpa [List.map_cons, List.prod_cons, mul_assoc] using ih P' E' (V0 := V0 * numQuad320 (u, v) w) hstep

private theorem expandNumLins320_sound (lins : List Int) (P0 : List Int) (E0 : Nat)
    {w : ℂ} (hw : ‖w‖ ≤ 2) {V0 : ℂ} (hV0 : ‖evalListC P0 w - (F_REAL : ℂ) * V0‖ ≤ (E0 : ℝ)) :
    let res := expandNumLins320 lins P0 E0
    ‖evalListC res.1 w - (F_REAL : ℂ) * (V0 * (lins.map (fun a => numLin320 a w)).prod)‖ ≤ (res.2 : ℝ) := by
  induction lins generalizing P0 E0 V0 with
  | nil => simpa [expandNumLins320] using hV0
  | cons a rest ih =>
    simp only [expandNumLins320]
    set lNorm := 2 * F_NAT + a.natAbs
    set P' := mulLinAsc320 P0 a
    set E' := ceilDivNat (lNorm * E0) F_NAT + (1 <<< P0.length)
    have hFpos := F_REAL_pos
    have hFnat_pos : 0 < F_NAT := F_NAT_pos
    have hl_norm : ‖numLin320 a w‖ ≤ (lNorm : ℝ) / F_REAL := by
      unfold numLin320
      have ha : ‖((a : ℝ) / F_REAL : ℂ)‖ = (a.natAbs : ℝ) / F_REAL := by
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hFpos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      calc
        ‖w + ((a : ℝ) / F_REAL : ℂ)‖ ≤ ‖w‖ + ‖((a : ℝ) / F_REAL : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 + (a.natAbs : ℝ) / F_REAL := by rw [ha]; linarith
        _ = (lNorm : ℝ) / F_REAL := by dsimp only [lNorm]; push_cast; unfold F_REAL; field_simp [hFpos.ne']
    have hstep : ‖evalListC P' w - (F_REAL : ℂ) * (V0 * numLin320 a w)‖ ≤ (E' : ℝ) := by
      have hdecomp : evalListC P' w - (F_REAL : ℂ) * (V0 * numLin320 a w) =
          (evalListC P' w - evalListC P0 w * numLin320 a w) +
          (evalListC P0 w - (F_REAL : ℂ) * V0) * numLin320 a w := by ring
      rw [hdecomp]
      have ht1 : ‖evalListC P' w - evalListC P0 w * numLin320 a w‖ ≤ ((1 <<< P0.length : Nat) : ℝ) :=
        norm_mulLinAsc320_err P0 a hw
      have ht2 : ‖(evalListC P0 w - (F_REAL : ℂ) * V0) * numLin320 a w‖ ≤ (ceilDivNat (lNorm * E0) F_NAT : ℝ) := by
        rw [norm_mul]
        have hm := mul_le_mul hV0 hl_norm (norm_nonneg _) (Nat.cast_nonneg _)
        have hc := ceilDivNat_le_real (lNorm * E0) F_NAT hFnat_pos
        have heq : (E0 : ℝ) * ((lNorm : ℝ) / F_REAL) = ((lNorm * E0 : Nat) : ℝ) / (F_NAT : ℝ) := by
          unfold F_REAL; push_cast; ring
        linarith
      exact le_trans (norm_add_le _ _) (by dsimp only [E']; rw [Nat.cast_add]; linarith)
    simpa [List.map_cons, List.prod_cons, mul_assoc] using ih P' E' (V0 := V0 * numLin320 a w) hstep

theorem checkNumFactor320_sound {coeffs_asc : List Int} {lc : Int}
    {quads : List (Int × Int)} {lins : List Int} {tol : Nat}
    (h : checkNumFactor320 coeffs_asc lc quads lins tol = true) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    0 < lc ∧
    ‖evalListC coeffs_asc w -
      (lc : ℂ) * (quads.map (fun q => numQuad320 q w)).prod * (lins.map (fun a => numLin320 a w)).prod‖ ≤
      (tol : ℝ) / F_REAL := by
  unfold checkNumFactor320 at h
  by_cases hle : lc ≤ 0
  · simp [hle] at h
  have hlc_pos : 0 < lc := not_le.mp hle
  simp only [hle, ↓reduceIte, decide_eq_true_eq] at h
  have hV0 : ‖evalListC [lc * F_INT] w - (F_REAL : ℂ) * (lc : ℂ)‖ ≤ (0 : Nat) := by
    have hF : (F_INT : ℂ) = (F_REAL : ℂ) := by unfold F_INT F_REAL; simp
    simp [evalListC_cons, evalListC_nil, hF, mul_comm]
  have hQ := expandNumQuads320_sound quads [lc * F_INT] 0 hw hV0
  set r1 := expandNumQuads320 quads [lc * F_INT] 0
  have hL := expandNumLins320_sound lins r1.1 r1.2 hw hQ
  set r2 := expandNumLins320 lins r1.1 r1.2
  have hdisc : ‖evalListC r2.1 w - (F_REAL : ℂ) * evalListC coeffs_asc w‖ ≤
      (l1Norm2Asc (polySubAsc r2.1 (coeffs_asc.map (· * F_INT))) : ℝ) := by
    rw [← evalListC_map_mul_F, ← evalListC_polySubAsc]
    exact norm_evalListC_le_l1Norm2Asc _ hw
  refine ⟨hlc_pos, ?_⟩
  have htri : ‖(F_REAL : ℂ) * (evalListC coeffs_asc w -
      (lc : ℂ) * (quads.map (fun q => numQuad320 q w)).prod * (lins.map (fun a => numLin320 a w)).prod)‖ ≤
      (l1Norm2Asc (polySubAsc r2.1 (coeffs_asc.map (· * F_INT))) : ℝ) + (r2.2 : ℝ) := by
    have heq : (F_REAL : ℂ) * (evalListC coeffs_asc w -
        (lc : ℂ) * (quads.map (fun q => numQuad320 q w)).prod * (lins.map (fun a => numLin320 a w)).prod) =
        (evalListC r2.1 w - (F_REAL : ℂ) * ((lc : ℂ) * (quads.map (fun q => numQuad320 q w)).prod *
          (lins.map (fun a => numLin320 a w)).prod)) -
        (evalListC r2.1 w - (F_REAL : ℂ) * evalListC coeffs_asc w) := by ring
    rw [heq]
    linarith [norm_sub_le (evalListC r2.1 w - (F_REAL : ℂ) * ((lc : ℂ) * (quads.map (fun q => numQuad320 q w)).prod *
      (lins.map (fun a => numLin320 a w)).prod)) (evalListC r2.1 w - (F_REAL : ℂ) * evalListC coeffs_asc w)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg F_REAL_pos.le] at htri
  rw [le_div_iff₀ F_REAL_pos, mul_comm]
  have htol : (l1Norm2Asc (polySubAsc r2.1 (coeffs_asc.map (· * F_INT))) : ℝ) + (r2.2 : ℝ) ≤ (tol : ℝ) := by
    exact_mod_cast h
  linarith


theorem normSqLo52_sound (x : Nat) :
    let p := normSqLo52 x
    ((p.1 : ℝ) / S_REAL) * (2 : ℝ) ^ p.2 ≤ (x : ℝ) / S_REAL ^ 2 := by
  unfold normSqLo52
  dsimp only
  generalize fastLog2 x = b
  have hS : S_REAL = (2 : ℝ) ^ S_BITS := S_REAL_eq_pow
  split_ifs with hb
  · set sh := b - S_BITS
    have hshift : (x / 2 ^ sh) * 2 ^ sh ≤ x := Nat.div_mul_le_self x (2 ^ sh)
    have hR : ((x / 2 ^ sh : Nat) : ℝ) * (2 : ℝ) ^ sh ≤ (x : ℝ) := by exact_mod_cast hshift
    have hexp : (2 : ℝ) ^ (Int.ofNat sh - Int.ofNat S_BITS) = (2 : ℝ) ^ sh / S_REAL := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
        zpow_natCast, zpow_natCast, hS]
    rw [hexp, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hR (sq_nonneg S_REAL)
  · set sh := S_BITS - b
    have hR : ((x * 2 ^ sh : Nat) : ℝ) = (x : ℝ) * (2 : ℝ) ^ sh := by push_cast; rfl
    have hexp : (2 : ℝ) ^ (-(Int.ofNat (sh + S_BITS))) = ((2 : ℝ) ^ sh * S_REAL)⁻¹ := by
      rw [zpow_neg, Int.ofNat_eq_natCast, zpow_natCast, pow_add, hS]
    rw [hR, hexp]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
    have hSpos := S_REAL_pos
    have heq : (x : ℝ) * (2 : ℝ) ^ sh / S_REAL * ((2 : ℝ) ^ sh * S_REAL)⁻¹ = (x : ℝ) / S_REAL ^ 2 := by
      field_simp [h2pos.ne', hSpos.ne']
    linarith

theorem normSqHi52_sound (x : Nat) :
    let p := normSqHi52 x
    (x : ℝ) / S_REAL ^ 2 ≤ ((p.1 : ℝ) / S_REAL) * (2 : ℝ) ^ p.2 := by
  unfold normSqHi52
  dsimp only
  generalize fastLog2 x = b
  have hS : S_REAL = (2 : ℝ) ^ S_BITS := S_REAL_eq_pow
  split_ifs with hb
  · set sh := b - S_BITS
    have h2pos : 0 < 2 ^ sh := Nat.pos_of_ne_zero (by positivity)
    have hshift : x ≤ ((x + (2 ^ sh - 1)) / 2 ^ sh) * 2 ^ sh := by
      have h := Nat.div_add_mod (x + (2 ^ sh - 1)) (2 ^ sh)
      have hlt := Nat.mod_lt (x + (2 ^ sh - 1)) h2pos
      have hcomm : 2 ^ sh * ((x + (2 ^ sh - 1)) / 2 ^ sh) = (x + (2 ^ sh - 1)) / 2 ^ sh * 2 ^ sh :=
        Nat.mul_comm _ _
      omega
    have hR : (x : ℝ) ≤ (((x + (2 ^ sh - 1)) / 2 ^ sh : Nat) : ℝ) * (2 : ℝ) ^ sh := by exact_mod_cast hshift
    have hexp : (2 : ℝ) ^ (Int.ofNat sh - Int.ofNat S_BITS) = (2 : ℝ) ^ sh / S_REAL := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
        zpow_natCast, zpow_natCast, hS]
    rw [hexp, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hR (sq_nonneg S_REAL)
  · set sh := S_BITS - b
    have hR : ((x * 2 ^ sh : Nat) : ℝ) = (x : ℝ) * (2 : ℝ) ^ sh := by push_cast; rfl
    have hexp : (2 : ℝ) ^ (-(Int.ofNat (sh + S_BITS))) = ((2 : ℝ) ^ sh * S_REAL)⁻¹ := by
      rw [zpow_neg, Int.ofNat_eq_natCast, zpow_natCast, pow_add, hS]
    rw [hR, hexp]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
    have hSpos := S_REAL_pos
    have heq : (x : ℝ) * (2 : ℝ) ^ sh / S_REAL * ((2 : ℝ) ^ sh * S_REAL)⁻¹ = (x : ℝ) / S_REAL ^ 2 := by
      field_simp [h2pos.ne', hSpos.ne']
    linarith

theorem mulNormPairLo52_sound (m1 : Nat) (e1 : Int) (m2 : Nat) (e2 : Int) :
    let res := mulNormPairLo52 m1 e1 m2 e2
    ((res.1 : ℝ) / S_REAL) * (2 : ℝ) ^ res.2 ≤
      (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1) * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2) := by
  unfold mulNormPairLo52
  dsimp only
  let p := (m1 * m2) / S_NAT
  have hp_le : (p : ℝ) / S_REAL ≤ ((m1 : ℝ) / S_REAL) * ((m2 : ℝ) / S_REAL) := by
    have hnat : p * S_NAT ≤ m1 * m2 := Nat.div_mul_le_self _ _
    have hR : (p : ℝ) * S_REAL ≤ (m1 : ℝ) * (m2 : ℝ) := by unfold S_REAL; exact_mod_cast hnat
    rw [div_mul_div_comm, ← sq, div_le_div_iff₀ S_REAL_pos (sq_pos_of_pos S_REAL_pos)]
    nlinarith [S_REAL_pos]
  have hstep1 : ((p : ℝ) / S_REAL) * (2 : ℝ) ^ (e1 + e2) ≤
      (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1) * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2) := by
    have h2add : (2 : ℝ) ^ (e1 + e2) = (2 : ℝ) ^ e1 * (2 : ℝ) ^ e2 := zpow_add₀ (by norm_num) e1 e2
    calc
      ((p : ℝ) / S_REAL) * (2 : ℝ) ^ (e1 + e2)
        ≤ (((m1 : ℝ) / S_REAL) * ((m2 : ℝ) / S_REAL)) * (2 : ℝ) ^ (e1 + e2) :=
          mul_le_mul_of_nonneg_right hp_le (by positivity)
      _ = _ := by rw [h2add]; ring
  split_ifs with hge
  · have hhalf : ((p / 2 : Nat) : ℝ) * 2 ≤ (p : ℝ) := by
      have : (p / 2) * 2 ≤ p := Nat.div_mul_le_self p 2
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (e1 + e2 + 1) = 2 * (2 : ℝ) ^ (e1 + e2) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    rw [h2]
    calc
      ((p / 2 : Nat) : ℝ) / S_REAL * (2 * (2 : ℝ) ^ (e1 + e2))
        = (((p / 2 : Nat) : ℝ) * 2 / S_REAL) * (2 : ℝ) ^ (e1 + e2) := by ring
      _ ≤ ((p : ℝ) / S_REAL) * (2 : ℝ) ^ (e1 + e2) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hhalf S_REAL_pos.le) (by positivity)
      _ ≤ _ := hstep1
  · exact hstep1

private theorem nat_le_ceil_div_mul (a b : Nat) (hb : 0 < b) : a ≤ ((a + b - 1) / b) * b := by
  have h := Nat.div_add_mod (a + b - 1) b
  have hlt := Nat.mod_lt (a + b - 1) hb
  have hcomm : b * ((a + b - 1) / b) = (a + b - 1) / b * b := Nat.mul_comm _ _
  omega

private theorem nat_le_half_ceil_mul_two (n : Nat) : n ≤ ((n + 1) / 2) * 2 := by omega

private theorem S_NAT_pos_nat : 0 < S_NAT := by decide

private theorem S_INT_pos_int : (0 : Int) < S_INT := by decide

private theorem mulNormPairHi52_aux (m1 m2 p : Nat) (e1 e2 : Int) (hnat : m1 * m2 ≤ p * S_NAT) :
    let res : Nat × Int := if p ≥ 2 * S_NAT then ((p + 1) / 2, e1 + e2 + 1) else (p, e1 + e2)
    (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1) * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2) ≤
      ((res.1 : ℝ) / S_REAL) * (2 : ℝ) ^ res.2 := by
  intro res
  have hp_ge : ((m1 : ℝ) / S_REAL) * ((m2 : ℝ) / S_REAL) ≤ (p : ℝ) / S_REAL := by
    have hR : (m1 : ℝ) * (m2 : ℝ) ≤ (p : ℝ) * S_REAL := by
      unfold S_REAL
      have hcast : ((m1 * m2 : Nat) : ℝ) ≤ ((p * S_NAT : Nat) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast
      linarith
    rw [div_mul_div_comm, ← sq, div_le_div_iff₀ (sq_pos_of_pos S_REAL_pos) S_REAL_pos]
    nlinarith [S_REAL_pos]
  have hstep1 : (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1) * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2) ≤
      ((p : ℝ) / S_REAL) * (2 : ℝ) ^ (e1 + e2) := by
    have h2add : (2 : ℝ) ^ (e1 + e2) = (2 : ℝ) ^ e1 * (2 : ℝ) ^ e2 := zpow_add₀ (by norm_num) e1 e2
    calc
      (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1) * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2)
        = (((m1 : ℝ) / S_REAL) * ((m2 : ℝ) / S_REAL)) * (2 : ℝ) ^ (e1 + e2) := by rw [h2add]; ring
      _ ≤ ((p : ℝ) / S_REAL) * (2 : ℝ) ^ (e1 + e2) := mul_le_mul_of_nonneg_right hp_ge (by positivity)
  dsimp only [res]
  by_cases hge : p ≥ 2 * S_NAT
  · simp only [hge, ↓reduceIte]
    have hhalf : (p : ℝ) ≤ (((p + 1) / 2 : Nat) : ℝ) * 2 := by
      have h2c : (2 : ℝ) = ((2 : Nat) : ℝ) := by norm_num
      rw [h2c, ← Nat.cast_mul]
      linarith [Nat.cast_le (α := ℝ).mpr (nat_le_half_ceil_mul_two p)]
    have h2 : (2 : ℝ) ^ (e1 + e2 + 1) = 2 * (2 : ℝ) ^ (e1 + e2) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    rw [h2]
    calc
      _ ≤ ((p : ℝ) / S_REAL) * (2 : ℝ) ^ (e1 + e2) := hstep1
      _ ≤ ((((p + 1) / 2 : Nat) : ℝ) * 2 / S_REAL) * (2 : ℝ) ^ (e1 + e2) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hhalf S_REAL_pos.le) (by positivity)
      _ = (((p + 1) / 2 : Nat) : ℝ) / S_REAL * (2 * (2 : ℝ) ^ (e1 + e2)) := by ring
  · simp only [hge, ↓reduceIte]
    linarith [hstep1]

theorem mulNormPairHi52_sound (m1 : Nat) (e1 : Int) (m2 : Nat) (e2 : Int) :
    let res := mulNormPairHi52 m1 e1 m2 e2
    (((m1 : ℝ) / S_REAL) * (2 : ℝ) ^ e1) * (((m2 : ℝ) / S_REAL) * (2 : ℝ) ^ e2) ≤
      ((res.1 : ℝ) / S_REAL) * (2 : ℝ) ^ res.2 :=
  mulNormPairHi52_aux m1 m2 ((m1 * m2 + S_NAT - 1) / S_NAT) e1 e2
    (nat_le_ceil_div_mul (m1 * m2) S_NAT S_NAT_pos_nat)

theorem mulNormSqLo52_sound (mant : Nat) (exp : Int) (x : Nat) :
    let res := mulNormSqLo52 mant exp x
    ((res.1 : ℝ) / S_REAL) * (2 : ℝ) ^ res.2 ≤
      (((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp) * ((x : ℝ) / S_REAL ^ 2) := by
  unfold mulNormSqLo52
  dsimp only
  exact le_trans (mulNormPairLo52_sound mant exp (normSqLo52 x).1 (normSqLo52 x).2)
    (mul_le_mul_of_nonneg_left (normSqLo52_sound x)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)))

theorem mulNormSqHi52_sound (mant : Nat) (exp : Int) (x : Nat) :
    let res := mulNormSqHi52 mant exp x
    (((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp) * ((x : ℝ) / S_REAL ^ 2) ≤
      ((res.1 : ℝ) / S_REAL) * (2 : ℝ) ^ res.2 := by
  unfold mulNormSqHi52
  dsimp only
  exact le_trans (mul_le_mul_of_nonneg_left (normSqHi52_sound x)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)))
    (mulNormPairHi52_sound mant exp (normSqHi52 x).1 (normSqHi52 x).2)

theorem mulF_err (a b : Int) :
    |(mulF a b : ℝ) / S_REAL - ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL)| ≤ 1 / S_REAL := by
  have hmul_eq : mulF a b = divFloorInt (a * b) S_NAT := rfl
  rw [hmul_eq]
  have hsp := divFloorInt_spec (a * b) S_NAT_pos_nat
  have hSpos := S_REAL_pos
  have h1 : (divFloorInt (a * b) S_NAT : ℝ) * S_REAL ≤ (a : ℝ) * (b : ℝ) := by
    unfold S_REAL; exact_mod_cast hsp.1
  have h2 : (a : ℝ) * (b : ℝ) < ((divFloorInt (a * b) S_NAT : ℝ) + 1) * S_REAL := by
    unfold S_REAL; exact_mod_cast hsp.2
  have heq : ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) = ((a : ℝ) * (b : ℝ)) / S_REAL ^ 2 := by ring
  rw [heq, abs_le]
  constructor
  · have : ((a : ℝ) * (b : ℝ)) / S_REAL ^ 2 ≤ ((divFloorInt (a * b) S_NAT : ℝ) + 1) / S_REAL := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hSpos) hSpos]; nlinarith
    rw [add_div] at this; linarith
  · have : (divFloorInt (a * b) S_NAT : ℝ) / S_REAL ≤ ((a : ℝ) * (b : ℝ)) / S_REAL ^ 2 := by
      rw [div_le_div_iff₀ hSpos (sq_pos_of_pos hSpos)]; nlinarith
    linarith [div_pos one_pos hSpos]

theorem logNatFast52At_sound {x : Nat} {e : Int} {ivl : Ivl} (hx_pos : 0 < x)
    (h : logNatFast52At x e = some ivl) :
    ivl.mem (Real.log ((x : ℝ) / S_REAL)) := by
  unfold logNatFast52At at h
  dsimp only at h
  set pS : Int := if e ≥ 0 then S_INT * Int.ofNat (2 ^ e.toNat) else S_INT
  set xS : Int := if e ≥ 0 then Int.ofNat x else Int.ofNat x * Int.ofNat (2 ^ (-e).toNat)
  set num : Int := xS - pS
  set den : Nat := (xS + pS).toNat
  by_cases hbad : (den == 0 || decide (4 * num.natAbs > den)) = true
  · simp [hbad] at h
  simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  have hden_pos : 0 < den := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
    exact Nat.pos_of_ne_zero hbad.1
  have hnum_le : 4 * num.natAbs ≤ den := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
    exact Nat.le_of_not_lt hbad.2
  have hS := S_REAL_pos
  have hSbig : (1000 : ℝ) ≤ S_REAL := by rw [S_REAL_eq]; norm_num
  have hxS_pos : 0 < xS := by
    dsimp only [xS]
    split_ifs with he
    · exact Int.ofNat_lt.mpr hx_pos
    · exact Int.mul_pos (Int.ofNat_lt.mpr hx_pos) (Int.ofNat_lt.mpr (Nat.pow_pos (by decide)))
  have hpS_pos : 0 < pS := by
    dsimp only [pS]
    split_ifs with he
    · exact Int.mul_pos S_INT_pos_int (Int.ofNat_lt.mpr (Nat.pow_pos (by decide)))
    · exact S_INT_pos_int
  have hden_eq : (den : Int) = xS + pS := by
    dsimp only [den]
    exact Int.toNat_of_nonneg (Int.add_nonneg (Int.le_of_lt hxS_pos) (Int.le_of_lt hpS_pos))
  have hlog_split : Real.log ((x : ℝ) / S_REAL) =
      (e : ℝ) * Real.log 2 + Real.log ((xS : ℝ) / (pS : ℝ)) := by
    have hxSR_pos : (0 : ℝ) < (xS : ℝ) := by exact_mod_cast hxS_pos
    have hpSR_pos : (0 : ℝ) < (pS : ℝ) := by exact_mod_cast hpS_pos
    have hpow_eq : (x : ℝ) / S_REAL = (2 : ℝ) ^ e * ((xS : ℝ) / (pS : ℝ)) := by
      dsimp only [pS, xS]
      split_ifs with he
      · have hzpow : (2 : ℝ) ^ e = (2 : ℝ) ^ e.toNat := by
          conv_lhs => rw [show e = (e.toNat : ℤ) from (Int.toNat_of_nonneg he).symm]
          exact zpow_natCast 2 e.toNat
        have hpS_cast : ((S_INT * Int.ofNat (2 ^ e.toNat) : Int) : ℝ) = S_REAL * (2 : ℝ) ^ e.toNat := by
          simp only [Int.ofNat_eq_natCast]; push_cast; rw [S_INT_cast]
        have hx_cast : ((Int.ofNat x : Int) : ℝ) = (x : ℝ) := by norm_cast
        rw [hzpow, hpS_cast, hx_cast]
        field_simp [hS.ne', show (2 : ℝ) ^ e.toNat ≠ 0 by positivity]
      · have hzpow : (2 : ℝ) ^ e = ((2 : ℝ) ^ (-e).toNat)⁻¹ := by
          have hneg_nn : (0 : ℤ) ≤ -e := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge he))
          conv_lhs => rw [show e = -((-e).toNat : ℤ) by rw [Int.toNat_of_nonneg hneg_nn, Int.neg_neg]]
          rw [zpow_neg, zpow_natCast]
        have hxS_cast : ((Int.ofNat x * Int.ofNat (2 ^ (-e).toNat) : Int) : ℝ) = (x : ℝ) * (2 : ℝ) ^ (-e).toNat := by
          push_cast; norm_cast
        rw [hzpow, hxS_cast, S_INT_cast]
        field_simp [hS.ne', show (2 : ℝ) ^ (-e).toNat ≠ 0 by positivity]
    rw [hpow_eq, Real.log_mul (zpow_pos (by norm_num : (0 : ℝ) < 2) e).ne' (div_pos hxSR_pos hpSR_pos).ne',
      Real.log_zpow]
  set y : ℝ := (num : ℝ) / (den : ℝ)
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
  have hy_abs : |y| ≤ 1 / 4 := by
    have hnumR : |(num : ℝ)| = (num.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have h4 : 4 * |(num : ℝ)| ≤ (den : ℝ) := by rw [hnumR]; exact_mod_cast hnum_le
    rw [abs_div, abs_of_pos hdenR, div_le_iff₀ hdenR]; linarith
  have hy_lt1 : |y| < 1 := lt_of_le_of_lt hy_abs (by norm_num)
  have hratio_eq : (1 + y) / (1 - y) = (xS : ℝ) / (pS : ℝ) := by
    have hdenR_eq : (den : ℝ) = (xS : ℝ) + (pS : ℝ) := by exact_mod_cast hden_eq
    have hnumR_eq : (num : ℝ) = (xS : ℝ) - (pS : ℝ) := by push_cast [num]; ring
    have hpS_ne : (pS : ℝ) ≠ 0 := (show (0 : ℝ) < (pS : ℝ) by exact_mod_cast hpS_pos).ne'
    dsimp only [y]; rw [hnumR_eq, hdenR_eq]
    field_simp [hpS_ne, (show (xS : ℝ) + (pS : ℝ) ≠ 0 by
      linarith [show (0 : ℝ) < (xS : ℝ) by exact_mod_cast hxS_pos, show (0 : ℝ) < (pS : ℝ) by exact_mod_cast hpS_pos])]
    ring
  set y0 : Int := divFloorInt (num * S_INT) den
  set y2 : Int := mulF y0 y0
  have hy0_err : |(y0 : ℝ) / S_REAL - y| ≤ 1 / S_REAL := by
    have hsp := divFloorInt_spec (num * S_INT) hden_pos
    have h1 : (y0 : ℝ) * (den : ℝ) ≤ (num : ℝ) * S_REAL := by
      have : (y0 : ℝ) * (den : ℝ) ≤ ((num * S_INT : Int) : ℝ) := by exact_mod_cast hsp.1
      rwa [Int.cast_mul, S_INT_cast] at this
    have h2 : (num : ℝ) * S_REAL < ((y0 : ℝ) + 1) * (den : ℝ) := by
      have : ((num * S_INT : Int) : ℝ) < ((y0 : ℝ) + 1) * (den : ℝ) := by exact_mod_cast hsp.2
      rwa [Int.cast_mul, S_INT_cast] at this
    rw [abs_le]; constructor
    · have : y ≤ ((y0 : ℝ) + 1) / S_REAL := by dsimp only [y]; rw [div_le_div_iff₀ hdenR hS]; linarith
      rw [add_div] at this; linarith
    · have : (y0 : ℝ) / S_REAL ≤ y := by dsimp only [y]; rw [div_le_div_iff₀ hS hdenR]; linarith
      linarith [div_pos one_pos hS]
  have hy2_err : |(y2 : ℝ) / S_REAL - y ^ 2| ≤ 2 / S_REAL := by
    have hm : |(y2 : ℝ) / S_REAL - ((y0 : ℝ) / S_REAL) * ((y0 : ℝ) / S_REAL)| ≤ 1 / S_REAL := mulF_err y0 y0
    have hy0_abs : |(y0 : ℝ) / S_REAL| ≤ 1 / 4 + 1 / S_REAL := by
      have := abs_sub_abs_le_abs_sub ((y0 : ℝ) / S_REAL) y; linarith
    have hsq_diff : |((y0 : ℝ) / S_REAL) ^ 2 - y ^ 2| ≤ 1 / S_REAL := by
      have hid : ((y0 : ℝ) / S_REAL) ^ 2 - y ^ 2 = ((y0 : ℝ) / S_REAL + y) * ((y0 : ℝ) / S_REAL - y) := by ring
      rw [hid, abs_mul]
      have hsum : |(y0 : ℝ) / S_REAL + y| ≤ 1 := by
        have := abs_add_le ((y0 : ℝ) / S_REAL) y
        have h1S : 1 / S_REAL ≤ 1 / 1000 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hSbig
        linarith
      have := mul_le_mul hsum hy0_err (abs_nonneg _) zero_le_one
      linarith
    have htri := abs_add_le ((y2 : ℝ) / S_REAL - ((y0 : ℝ) / S_REAL) * ((y0 : ℝ) / S_REAL))
      (((y0 : ℝ) / S_REAL) ^ 2 - y ^ 2)
    have heq : ((y2 : ℝ) / S_REAL - ((y0 : ℝ) / S_REAL) * ((y0 : ℝ) / S_REAL)) + (((y0 : ℝ) / S_REAL) ^ 2 - y ^ 2) =
        (y2 : ℝ) / S_REAL - y ^ 2 := by ring
    rw [heq] at htri
    linarith [show 1 / S_REAL + 1 / S_REAL = 2 / S_REAL by ring]
  have hy2_abs : |(y2 : ℝ) / S_REAL| ≤ 1 / 15 := by
    have h1 := abs_sub_abs_le_abs_sub ((y2 : ℝ) / S_REAL) (y ^ 2)
    have hy2_le : |y ^ 2| ≤ 1 / 16 := by rw [abs_pow]; nlinarith [abs_nonneg y]
    have h2S : 2 / S_REAL ≤ 2 / 1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hSbig
    linarith
  have hgo_err : ∀ (fuel m : Nat) (yp acc : Int) (s_acc : ℝ) (E : ℝ),
      |(yp : ℝ) / S_REAL - y ^ (2 * m + 1)| ≤ 2 / S_REAL →
      |(acc : ℝ) / S_REAL - s_acc| ≤ E →
      |(logNatFast52Go fuel (2 * m + 1) y2 yp acc : ℝ) / S_REAL -
        (s_acc + 2 * ∑ j ∈ Finset.range fuel, y ^ (2 * (m + j) + 1) / ((2 * (m + j) + 1 : ℕ) : ℝ))| ≤
        E + (fuel : ℝ) * (5 / S_REAL) := by
    intro fuel; induction fuel with
    | zero => intro m yp acc s_acc E _ hacc; simpa [logNatFast52Go] using hacc
    | succ f ih =>
      intro m yp acc s_acc E hyp hacc
      set k := 2 * m + 1
      have hk_pos : 0 < k := Nat.succ_pos (2 * m)
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hterm_err : |(divFloorInt (2 * yp) k : ℝ) / S_REAL - 2 * y ^ k / (k : ℝ)| ≤ 5 / S_REAL := by
        have hfl := divFloorInt_spec (2 * yp) hk_pos
        have h1 : (divFloorInt (2 * yp) k : ℝ) * (k : ℝ) ≤ 2 * (yp : ℝ) := by exact_mod_cast hfl.1
        have h2 : 2 * (yp : ℝ) < ((divFloorInt (2 * yp) k : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hfl.2
        have hdiv_err : |(divFloorInt (2 * yp) k : ℝ) / S_REAL - 2 * ((yp : ℝ) / S_REAL) / (k : ℝ)| ≤ 1 / S_REAL := by
          have hkR : (0 : ℝ) < (k : ℝ) := by linarith
          rw [abs_le]; constructor
          · have : 2 * ((yp : ℝ) / S_REAL) / (k : ℝ) ≤ ((divFloorInt (2 * yp) k : ℝ) + 1) / S_REAL := by
              rw [show 2 * ((yp : ℝ) / S_REAL) / (k : ℝ) = (2 * (yp : ℝ)) / ((k : ℝ) * S_REAL) by ring,
                div_le_div_iff₀ (mul_pos hkR hS) hS]; nlinarith
            rw [add_div] at this; linarith
          · have : (divFloorInt (2 * yp) k : ℝ) / S_REAL ≤ 2 * ((yp : ℝ) / S_REAL) / (k : ℝ) := by
              rw [show 2 * ((yp : ℝ) / S_REAL) / (k : ℝ) = (2 * (yp : ℝ)) / ((k : ℝ) * S_REAL) by ring,
                div_le_div_iff₀ hS (mul_pos hkR hS)]; nlinarith
            linarith [div_pos one_pos hS]
        have hval_err : |2 * ((yp : ℝ) / S_REAL) / (k : ℝ) - 2 * y ^ k / (k : ℝ)| ≤ 4 / S_REAL := by
          have hid : 2 * ((yp : ℝ) / S_REAL) / (k : ℝ) - 2 * y ^ k / (k : ℝ) =
              (2 / (k : ℝ)) * ((yp : ℝ) / S_REAL - y ^ k) := by ring
          rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 2 / (k : ℝ))]
          have h2k : 2 / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          have := mul_le_mul h2k hyp (abs_nonneg _) (by norm_num)
          linarith [show 2 * (2 / S_REAL) = 4 / S_REAL by ring]
        have htri := abs_add_le ((divFloorInt (2 * yp) k : ℝ) / S_REAL - 2 * ((yp : ℝ) / S_REAL) / (k : ℝ))
          (2 * ((yp : ℝ) / S_REAL) / (k : ℝ) - 2 * y ^ k / (k : ℝ))
        have heq : ((divFloorInt (2 * yp) k : ℝ) / S_REAL - 2 * ((yp : ℝ) / S_REAL) / (k : ℝ)) +
            (2 * ((yp : ℝ) / S_REAL) / (k : ℝ) - 2 * y ^ k / (k : ℝ)) =
            (divFloorInt (2 * yp) k : ℝ) / S_REAL - 2 * y ^ k / (k : ℝ) := by ring
        rw [heq] at htri
        linarith [show 1 / S_REAL + 4 / S_REAL = 5 / S_REAL by ring]
      have hyp_next : |(mulF yp y2 : ℝ) / S_REAL - y ^ (2 * (m + 1) + 1)| ≤ 2 / S_REAL := by
        have hm := mulF_err yp y2
        have hpow_eq : y ^ (2 * (m + 1) + 1) = y ^ k * y ^ 2 := by
          rw [show 2 * (m + 1) + 1 = k + 2 by dsimp only [k]; ring, pow_add]
        rw [hpow_eq]
        have hdecomp : (mulF yp y2 : ℝ) / S_REAL - y ^ k * y ^ 2 =
            ((mulF yp y2 : ℝ) / S_REAL - ((yp : ℝ) / S_REAL) * ((y2 : ℝ) / S_REAL)) +
            (((yp : ℝ) / S_REAL - y ^ k) * ((y2 : ℝ) / S_REAL)) +
            (y ^ k * ((y2 : ℝ) / S_REAL - y ^ 2)) := by ring
        rw [hdecomp]
        have ht2 : |((yp : ℝ) / S_REAL - y ^ k) * ((y2 : ℝ) / S_REAL)| ≤ (2 / S_REAL) * (1 / 15) := by
          rw [abs_mul]; exact mul_le_mul hyp hy2_abs (abs_nonneg _) (by positivity)
        have hyk_le : |y ^ k| ≤ 1 / 4 := by
          rw [abs_pow]
          have h1 : |y| ^ k ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg y) hy_abs k
          have h2 : (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_pos
          linarith
        have ht3 : |y ^ k * ((y2 : ℝ) / S_REAL - y ^ 2)| ≤ (1 / 4) * (2 / S_REAL) := by
          rw [abs_mul]; exact mul_le_mul hyk_le hy2_err (abs_nonneg _) (by norm_num)
        exact le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl)
          (by
            have h2S : 2 / S_REAL = 2 * (1 / S_REAL) := by ring
            linarith [div_pos one_pos hS, h2S, hm, ht2, ht3]))
      have hacc_next : |((acc + divFloorInt (2 * yp) k : Int) : ℝ) / S_REAL - (s_acc + 2 * y ^ k / (k : ℝ))| ≤
          E + 5 / S_REAL := by
        push_cast; rw [add_div]
        have hid : (acc : ℝ) / S_REAL + (divFloorInt (2 * yp) k : ℝ) / S_REAL - (s_acc + 2 * y ^ k / (k : ℝ)) =
            ((acc : ℝ) / S_REAL - s_acc) + ((divFloorInt (2 * yp) k : ℝ) / S_REAL - 2 * y ^ k / (k : ℝ)) := by ring
        rw [hid]; linarith [abs_add_le ((acc : ℝ) / S_REAL - s_acc) ((divFloorInt (2 * yp) k : ℝ) / S_REAL - 2 * y ^ k / (k : ℝ))]
      have hstep := ih (m + 1) (mulF yp y2) (acc + divFloorInt (2 * yp) k) (s_acc + 2 * y ^ k / (k : ℝ))
        (E + 5 / S_REAL) hyp_next hacc_next
      have hk2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
      have hsum_shift : s_acc + 2 * y ^ k / (k : ℝ) +
          2 * ∑ j ∈ Finset.range f, y ^ (2 * (m + 1 + j) + 1) / ((2 * (m + 1 + j) + 1 : ℕ) : ℝ) =
          s_acc + 2 * ∑ j ∈ Finset.range (f + 1), y ^ (2 * (m + j) + 1) / ((2 * (m + j) + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [add_zero]
        have hcongr : ∑ j ∈ Finset.range f, y ^ (2 * (m + (j + 1)) + 1) / ((2 * (m + (j + 1)) + 1 : ℕ) : ℝ) =
            ∑ j ∈ Finset.range f, y ^ (2 * (m + 1 + j) + 1) / ((2 * (m + 1 + j) + 1 : ℕ) : ℝ) :=
          Finset.sum_congr rfl (fun j _ => by congr 2 <;> ring)
        rw [hcongr]; dsimp only [k]; ring
      rw [hsum_shift] at hstep
      simp only [logNatFast52Go]
      have hk2' : k + 2 = 2 * (m + 1) + 1 := by dsimp only [k]; ring
      rw [hk2', Nat.cast_add, Nat.cast_one]
      linarith [hstep, show E + 5 / S_REAL + (f : ℝ) * (5 / S_REAL) = E + ((f : ℝ) + 1) * (5 / S_REAL) by ring]
  have hser_err := hgo_err 11 0 y0 0 0 0
    (by simpa using le_trans hy0_err (by linarith [div_pos one_pos hS, show 2 / S_REAL = 1 / S_REAL + 1 / S_REAL by ring]))
    (by simp)
  simp only [zero_add] at hser_err
  have htail_le : |Real.log ((1 + y) / (1 - y)) - 2 * ∑ j ∈ Finset.range 11, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)| ≤
      9 / S_REAL := by
    have h1 := abs_log_ratio_sub_partial_sum hy_lt1 11
    have hy2_le : y ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    have h1my2_ge : (15 / 16 : ℝ) ≤ 1 - y ^ 2 := by linarith
    have hpow_le : |y| ^ 23 ≤ (1 / 4 : ℝ) ^ 23 := pow_le_pow_left₀ (abs_nonneg y) hy_abs 23
    have hnum_le' : 2 * |y| ^ 23 ≤ 2 * (1 / 4 : ℝ) ^ 23 := by linarith
    have hden_ge : ((23 : ℝ) * (15 / 16 : ℝ)) ≤ (((2 * 11 + 1 : ℕ) : ℝ) * (1 - y ^ 2)) := by push_cast; linarith
    have hfrac : 2 * |y| ^ (2 * 11 + 1) / (((2 * 11 + 1 : ℕ) : ℝ) * (1 - y ^ 2)) ≤
        (2 * (1 / 4 : ℝ) ^ 23) / (23 * (15 / 16 : ℝ)) :=
      div_le_div₀ (by positivity) hnum_le' (by positivity) hden_ge
    have hnum_tiny : (2 * (1 / 4 : ℝ) ^ 23) / (23 * (15 / 16 : ℝ)) ≤ 9 / S_REAL := by rw [S_REAL_eq]; norm_num
    exact le_trans h1 (le_trans hfrac hnum_tiny)
  have hlog_y_err : |(logNatFast52Go 11 1 y2 y0 0 : ℝ) / S_REAL - Real.log ((1 + y) / (1 - y))| ≤ 64 / S_REAL := by
    have htri := abs_add_le ((logNatFast52Go 11 1 y2 y0 0 : ℝ) / S_REAL -
        2 * ∑ j ∈ Finset.range 11, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
      (2 * ∑ j ∈ Finset.range 11, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) - Real.log ((1 + y) / (1 - y)))
    have heq : ((logNatFast52Go 11 1 y2 y0 0 : ℝ) / S_REAL -
        2 * ∑ j ∈ Finset.range 11, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) +
        (2 * ∑ j ∈ Finset.range 11, y ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) - Real.log ((1 + y) / (1 - y))) =
        (logNatFast52Go 11 1 y2 y0 0 : ℝ) / S_REAL - Real.log ((1 + y) / (1 - y)) := by ring
    rw [heq] at htri
    rw [abs_sub_comm] at htail_le
    have h55 : ((11 : ℕ) : ℝ) * (5 / S_REAL) = 55 / S_REAL := by push_cast; ring
    linarith [htri, hser_err, htail_le, h55, show 55 / S_REAL + 9 / S_REAL = 64 / S_REAL by ring]
  have hln2 := log_two_mem_52
  have heln_lo : ((if e ≥ 0 then e * ln2Lo52 else e * ln2Hi52 : Int) : ℝ) / S_REAL ≤ (e : ℝ) * Real.log 2 := by
    split_ifs with he
    · have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hln2.1.le heR
    · have heR : (e : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp he))
      push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hln2.2.le heR
  have heln_hi : (e : ℝ) * Real.log 2 ≤ ((if e ≥ 0 then e * ln2Hi52 else e * ln2Lo52 : Int) : ℝ) / S_REAL := by
    split_ifs with he
    · have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hln2.2.le heR
    · have heR : (e : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp he))
      push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hln2.1.le heR
  rw [← h, hlog_split, ← hratio_eq]
  rw [abs_le] at hlog_y_err
  unfold Ivl.mem; dsimp only
  constructor
  · rw [Int.cast_sub, Int.cast_add, Int.cast_ofNat, sub_div, add_div _ _ S_REAL]; linarith
  · rw [Int.cast_add, Int.cast_add, Int.cast_ofNat, add_div _ _ S_REAL, add_div _ _ S_REAL]; linarith

theorem logNatFast52_sound {x : Nat} {ivl : Ivl} (h : logNatFast52 x = some ivl) :
    0 < x ∧ ivl.mem (Real.log ((x : ℝ) / S_REAL)) := by
  unfold logNatFast52 at h
  by_cases hx0 : x = 0
  · subst hx0; simp at h
  · have hbeq : (x == 0) = false := beq_false_of_ne hx0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨Nat.pos_of_ne_zero hx0, logNatFast52At_sound (Nat.pos_of_ne_zero hx0) h⟩

theorem halfLogNormLo52_sound {mant : Nat} {exp out : Int}
    (h : halfLogNormLo52 mant exp = some out) :
    0 < mant ∧ (out : ℝ) / S_REAL ≤ Real.log (((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp) / 2 := by
  unfold halfLogNormLo52 at h
  cases hlog : logNatFast52 mant with
  | none => simp [hlog] at h
  | some iv =>
    simp only [hlog, Option.map_some, Option.some.injEq] at h
    rcases logNatFast52_sound hlog with ⟨hm_pos, hlo, _⟩
    refine ⟨hm_pos, ?_⟩
    have hmR : (0 : ℝ) < (mant : ℝ) / S_REAL := div_pos (Nat.cast_pos.mpr hm_pos) S_REAL_pos
    have h2p : (0 : ℝ) < (2 : ℝ) ^ exp := by positivity
    rw [Real.log_mul hmR.ne' h2p.ne', Real.log_zpow]
    have hln2 := log_two_mem_52
    have heln : ((if exp ≥ 0 then exp * ln2Lo52 else exp * ln2Hi52 : Int) : ℝ) / S_REAL ≤ (exp : ℝ) * Real.log 2 := by
      split_ifs with he
      · have heR : (0 : ℝ) ≤ (exp : ℝ) := by exact_mod_cast he
        push_cast; rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hln2.1.le heR
      · have heR : (exp : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp he))
        push_cast; rw [mul_div_assoc]
        exact mul_le_mul_of_nonpos_left hln2.2.le heR
    have hfl := floorDiv2Pow_le_real ((if exp ≥ 0 then exp * ln2Lo52 else exp * ln2Hi52) + iv.lo) 1
    rw [h] at hfl
    have h1 : (out : ℝ) / S_REAL ≤ (((if exp ≥ 0 then exp * ln2Lo52 else exp * ln2Hi52 : Int) : ℝ) / S_REAL + (iv.lo : ℝ) / S_REAL) / 2 := by
      have hS := S_REAL_pos
      rw [Int.cast_add, pow_one] at hfl
      rw [div_le_div_iff₀ hS (by norm_num : (0 : ℝ) < 2)]
      have : (((if exp ≥ 0 then exp * ln2Lo52 else exp * ln2Hi52 : Int) : ℝ) / S_REAL + (iv.lo : ℝ) / S_REAL) * S_REAL =
          ((if exp ≥ 0 then exp * ln2Lo52 else exp * ln2Hi52 : Int) : ℝ) + (iv.lo : ℝ) := by
        field_simp [hS.ne']
      nlinarith
    linarith

theorem halfLogNormHi52_sound {mant : Nat} {exp out : Int}
    (h : halfLogNormHi52 mant exp = some out) :
    0 < mant ∧ Real.log (((mant : ℝ) / S_REAL) * (2 : ℝ) ^ exp) / 2 ≤ (out : ℝ) / S_REAL := by
  unfold halfLogNormHi52 at h
  cases hlog : logNatFast52 mant with
  | none => simp [hlog] at h
  | some iv =>
    simp only [hlog, Option.map_some, Option.some.injEq] at h
    rcases logNatFast52_sound hlog with ⟨hm_pos, _, hhi⟩
    refine ⟨hm_pos, ?_⟩
    have hmR : (0 : ℝ) < (mant : ℝ) / S_REAL := div_pos (Nat.cast_pos.mpr hm_pos) S_REAL_pos
    have h2p : (0 : ℝ) < (2 : ℝ) ^ exp := by positivity
    rw [Real.log_mul hmR.ne' h2p.ne', Real.log_zpow]
    have hln2 := log_two_mem_52
    have heln : (exp : ℝ) * Real.log 2 ≤ ((if exp ≥ 0 then exp * ln2Hi52 else exp * ln2Lo52 : Int) : ℝ) / S_REAL := by
      split_ifs with he
      · have heR : (0 : ℝ) ≤ (exp : ℝ) := by exact_mod_cast he
        push_cast; rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hln2.2.le heR
      · have heR : (exp : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp he))
        push_cast; rw [mul_div_assoc]
        exact mul_le_mul_of_nonpos_left hln2.1.le heR
    have hcl := real_le_ceilDiv2Pow ((if exp ≥ 0 then exp * ln2Hi52 else exp * ln2Lo52) + iv.hi) 1
    rw [h] at hcl
    have h1 : (((if exp ≥ 0 then exp * ln2Hi52 else exp * ln2Lo52 : Int) : ℝ) / S_REAL + (iv.hi : ℝ) / S_REAL) / 2 ≤ (out : ℝ) / S_REAL := by
      have hS := S_REAL_pos
      rw [Int.cast_add, pow_one] at hcl
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hS]
      have : (((if exp ≥ 0 then exp * ln2Hi52 else exp * ln2Lo52 : Int) : ℝ) / S_REAL + (iv.hi : ℝ) / S_REAL) * S_REAL =
          ((if exp ≥ 0 then exp * ln2Hi52 else exp * ln2Lo52 : Int) : ℝ) + (iv.hi : ℝ) := by
        field_simp [hS.ne']
      nlinarith
    linarith


theorem circleAverage_log_denQuadExact (p : Int × Int) :
    CircleIntegrable (fun z : ℂ => Real.log ‖denQuadExact p (z - z ^ 2)‖) 0 1 ∧
    Real.circleAverage (fun z : ℂ => Real.log ‖denQuadExact p (z - z ^ 2)‖) 0 1 =
      2 * (Real.posLog ‖toC320 p‖ + Real.posLog ‖1 - toC320 p‖) := by
  set α := toC320 p
  set a1 := α
  set a2 := 1 - α
  set a3 := starRingEnd ℂ α
  set a4 := 1 - starRingEnd ℂ α
  have hae : ∀ᵐ θ ∂(volume.restrict (Set.uIoc 0 (2 * π))),
      Real.log ‖denQuadExact p (circleMap 0 1 θ - (circleMap 0 1 θ) ^ 2)‖ =
      Real.log ‖circleMap 0 1 θ - a1‖ + Real.log ‖circleMap 0 1 θ - a2‖ +
      Real.log ‖circleMap 0 1 θ - a3‖ + Real.log ‖circleMap 0 1 θ - a4‖ := by
    filter_upwards [ae_circleMap_ne a1, ae_circleMap_ne a2, ae_circleMap_ne a3, ae_circleMap_ne a4] with θ h1 h2 h3 h4
    rw [denQuadExact_comp_T]
    have hn1 : ‖circleMap 0 1 θ - a1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h1)
    have hn2 : ‖circleMap 0 1 θ - a2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h2)
    have hn3 : ‖circleMap 0 1 θ - a3‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h3)
    have hn4 : ‖circleMap 0 1 θ - a4‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h4)
    rw [norm_mul, norm_mul, norm_mul,
      Real.log_mul (mul_ne_zero (mul_ne_zero hn1 hn2) hn3) hn4,
      Real.log_mul (mul_ne_zero hn1 hn2) hn3,
      Real.log_mul hn1 hn2]
  have hi1 := circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (r := 1) (a := a1)
  have hi2 := circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (r := 1) (a := a2)
  have hi3 := circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (r := 1) (a := a3)
  have hi4 := circleIntegrable_log_norm_sub_const (c := (0 : ℂ)) (r := 1) (a := a4)
  have hisum : CircleIntegrable (fun z : ℂ =>
      Real.log ‖z - a1‖ + Real.log ‖z - a2‖ + Real.log ‖z - a3‖ + Real.log ‖z - a4‖) 0 1 :=
    ((hi1.add hi2).add hi3).add hi4
  have hci : CircleIntegrable (fun z : ℂ => Real.log ‖denQuadExact p (z - z ^ 2)‖) 0 1 :=
    hisum.congr_ae (hae.mono (fun _ h => h.symm))
  refine ⟨hci, ?_⟩
  have hca_eq : Real.circleAverage (fun z => Real.log ‖denQuadExact p (z - z ^ 2)‖) 0 1 =
      Real.circleAverage (fun z => Real.log ‖z - a1‖ + Real.log ‖z - a2‖ + Real.log ‖z - a3‖ + Real.log ‖z - a4‖) 0 1 := by
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
    congr 1
    exact intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)
  rw [hca_eq]
  change Real.circleAverage (((fun z => Real.log ‖z - a1‖) + (fun z => Real.log ‖z - a2‖)) +
    (fun z => Real.log ‖z - a3‖) + (fun z => Real.log ‖z - a4‖)) 0 1 = _
  rw [Real.circleAverage_add ((hi1.add hi2).add hi3) hi4,
    Real.circleAverage_add (hi1.add hi2) hi3, Real.circleAverage_add hi1 hi2,
    circleAverage_log_norm_sub_unit, circleAverage_log_norm_sub_unit,
    circleAverage_log_norm_sub_unit, circleAverage_log_norm_sub_unit]
  have hn3 : ‖a3‖ = ‖α‖ := Complex.norm_conj α
  have hn4 : ‖a4‖ = ‖1 - α‖ := by
    have : a4 = starRingEnd ℂ (1 - α) := by simp [a4]
    rw [this, Complex.norm_conj]
  rw [hn3, hn4]; ring

private theorem denMahlerProd52_sound (alphas : List (Int × Int)) (m0 : Nat) (e0 : Int)
    (hm0 : 0 < m0) :
    let res := denMahlerProd52 alphas m0 e0
    (((m0 : ℝ) / S_REAL) * (2 : ℝ) ^ e0) *
      (alphas.map (fun p => max 1 (‖toC320 p‖ ^ 2) * max 1 (‖1 - toC320 p‖ ^ 2))).prod ≤
      ((res.1 : ℝ) / S_REAL) * (2 : ℝ) ^ res.2 := by
  induction alphas generalizing m0 e0 with
  | nil => simp [denMahlerProd52]
  | cons p rest ih =>
    rcases p with ⟨ar, ai⟩
    simp only [denMahlerProd52, List.map_cons, List.prod_cons]
    set ax := floorDiv2Pow ar 268
    set ay := floorDiv2Pow ai 268
    set r1x := ax.natAbs + 1
    set r1y := ay.natAbs + 1
    set nsq1 := r1x * r1x + r1y * r1y
    set r2x := (S_INT - ax).natAbs + 1
    set nsq2 := r2x * r2x + r1y * r1y
    let s2 := S_NAT * S_NAT
    have hshift : ∀ z : Int, |(z : ℝ) / F_REAL - (floorDiv2Pow z 268 : ℝ) / S_REAL| ≤ 1 / S_REAL := by
      intro z
      have hsp := floorDiv2Pow_spec z 268
      have hF : F_REAL = S_REAL * (2 : ℝ) ^ (268 : Nat) := by
        rw [F_REAL_eq_pow, S_REAL_eq_pow, ← pow_add]; congr 1
      have h1 : (floorDiv2Pow z 268 : ℝ) * (2 : ℝ) ^ (268 : Nat) ≤ (z : ℝ) := by
        have h := Int.cast_le (R := ℝ).mpr hsp.1
        rwa [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
      have h2 : (z : ℝ) < ((floorDiv2Pow z 268 : ℝ) + 1) * (2 : ℝ) ^ (268 : Nat) := by
        have h := Int.cast_lt (R := ℝ).mpr hsp.2
        rwa [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_pow, Int.cast_ofNat] at h
      have hSpos := S_REAL_pos
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (268 : Nat) := pow_pos (by norm_num : (0 : ℝ) < 2) 268
      generalize (2 : ℝ) ^ (268 : Nat) = P268 at hF h1 h2 h2p
      rw [hF, abs_le]
      constructor
      · have : (floorDiv2Pow z 268 : ℝ) / S_REAL ≤ (z : ℝ) / (S_REAL * P268) := by
          rw [div_le_div_iff₀ hSpos (mul_pos hSpos h2p)]; nlinarith
        linarith [div_pos one_pos hSpos]
      · have : (z : ℝ) / (S_REAL * P268) ≤ ((floorDiv2Pow z 268 : ℝ) + 1) / S_REAL := by
          rw [div_le_div_iff₀ (mul_pos hSpos h2p) hSpos]; nlinarith
        rw [add_div] at this; linarith
    have hre1 : |(ar : ℝ) / F_REAL| ≤ (r1x : ℝ) / S_REAL := by
      have h := hshift ar
      have ha : |(ax : ℝ) / S_REAL| = (ax.natAbs : ℝ) / S_REAL := by
        rw [abs_div, abs_of_pos S_REAL_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have := abs_sub_abs_le_abs_sub ((ar : ℝ) / F_REAL) ((ax : ℝ) / S_REAL)
      dsimp only [r1x]; push_cast; rw [add_div]; linarith
    have him1 : |(ai : ℝ) / F_REAL| ≤ (r1y : ℝ) / S_REAL := by
      have h := hshift ai
      have ha : |(ay : ℝ) / S_REAL| = (ay.natAbs : ℝ) / S_REAL := by
        rw [abs_div, abs_of_pos S_REAL_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have := abs_sub_abs_le_abs_sub ((ai : ℝ) / F_REAL) ((ay : ℝ) / S_REAL)
      dsimp only [r1y]; push_cast; rw [add_div]; linarith
    have hre2 : |1 - (ar : ℝ) / F_REAL| ≤ (r2x : ℝ) / S_REAL := by
      have h := hshift ar
      have ha : |1 - (ax : ℝ) / S_REAL| = ((S_INT - ax).natAbs : ℝ) / S_REAL := by
        have heq : 1 - (ax : ℝ) / S_REAL = ((S_INT - ax : Int) : ℝ) / S_REAL := by
          push_cast [S_INT_cast]; field_simp [S_REAL_pos.ne']
        rw [heq, abs_div, abs_of_pos S_REAL_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hdiff : |(1 - (ar : ℝ) / F_REAL) - (1 - (ax : ℝ) / S_REAL)| ≤ 1 / S_REAL := by
        simpa [sub_sub_sub_cancel_left, abs_sub_comm] using h
      have := abs_sub_abs_le_abs_sub (1 - (ar : ℝ) / F_REAL) (1 - (ax : ℝ) / S_REAL)
      dsimp only [r2x]; push_cast; rw [add_div]; linarith
    have hnsq1 : ‖toC320 (ar, ai)‖ ^ 2 ≤ (nsq1 : ℝ) / S_REAL ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [toC320, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_I_re, Complex.mul_I_im, zero_add, add_zero, neg_zero]
      have h1 : ((ar : ℝ) / F_REAL) ^ 2 ≤ ((r1x : ℝ) / S_REAL) ^ 2 := by nlinarith [sq_abs ((ar : ℝ) / F_REAL), abs_nonneg ((ar : ℝ) / F_REAL)]
      have h2 : ((ai : ℝ) / F_REAL) ^ 2 ≤ ((r1y : ℝ) / S_REAL) ^ 2 := by nlinarith [sq_abs ((ai : ℝ) / F_REAL), abs_nonneg ((ai : ℝ) / F_REAL)]
      dsimp only [nsq1]; push_cast; ring_nf at h1 h2 ⊢; linarith
    have hnsq2 : ‖1 - toC320 (ar, ai)‖ ^ 2 ≤ (nsq2 : ℝ) / S_REAL ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [toC320, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_I_re, Complex.mul_I_im, zero_add, add_zero, neg_zero, zero_sub]
      have h1 : (1 - (ar : ℝ) / F_REAL) ^ 2 ≤ ((r2x : ℝ) / S_REAL) ^ 2 := by nlinarith [sq_abs (1 - (ar : ℝ) / F_REAL), abs_nonneg (1 - (ar : ℝ) / F_REAL)]
      have h2 : (-((ai : ℝ) / F_REAL)) ^ 2 ≤ ((r1y : ℝ) / S_REAL) ^ 2 := by
        rw [neg_sq]; nlinarith [sq_abs ((ai : ℝ) / F_REAL), abs_nonneg ((ai : ℝ) / F_REAL)]
      dsimp only [nsq2]; push_cast; ring_nf at h1 h2 ⊢; linarith
    have hm1_step :
        let p1 := if nsq1 ≤ s2 then (m0, e0) else mulNormSqHi52 m0 e0 nsq1
        0 < p1.1 ∧
        (((m0 : ℝ) / S_REAL) * (2 : ℝ) ^ e0) * max 1 (‖toC320 (ar, ai)‖ ^ 2) ≤
          ((p1.1 : ℝ) / S_REAL) * (2 : ℝ) ^ p1.2 := by
      split_ifs with hle
      · have hleR : (nsq1 : ℝ) / S_REAL ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos S_REAL_pos)]
          unfold S_REAL; have : (nsq1 : ℝ) ≤ (s2 : ℝ) := by exact_mod_cast hle
          dsimp only [s2] at this; push_cast at this; linarith
        refine ⟨hm0, ?_⟩
        rw [max_eq_left (le_trans hnsq1 hleR), mul_one]
      · have hgt : 0 < nsq1 := Nat.lt_of_le_of_lt (Nat.zero_le s2) (not_le.mp hle)
        have hpos : 0 < (mulNormSqHi52 m0 e0 nsq1).1 := by
          have h := mulNormSqHi52_sound m0 e0 nsq1
          dsimp only at h
          by_contra h0; push Not at h0
          have h0' : (mulNormSqHi52 m0 e0 nsq1).1 = 0 := Nat.eq_zero_of_le_zero h0
          rw [h0', Nat.cast_zero, zero_div, zero_mul] at h
          have hlhs : (0 : ℝ) < (((m0 : ℝ) / S_REAL) * (2 : ℝ) ^ e0) * ((nsq1 : ℝ) / S_REAL ^ 2) :=
            mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr hm0) S_REAL_pos) (by positivity))
              (div_pos (Nat.cast_pos.mpr hgt) (sq_pos_of_pos S_REAL_pos))
          linarith
        have h1_le : (1 : ℝ) ≤ (nsq1 : ℝ) / S_REAL ^ 2 := by
          rw [one_le_div (sq_pos_of_pos S_REAL_pos)]
          have : (s2 : ℝ) ≤ (nsq1 : ℝ) := by exact_mod_cast (le_of_lt (not_le.mp hle))
          dsimp only [s2] at this; unfold S_REAL; push_cast at this; linarith
        refine ⟨hpos, le_trans (mul_le_mul_of_nonneg_left (max_le h1_le hnsq1)
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)))
          (mulNormSqHi52_sound m0 e0 nsq1)⟩
    set p1 := if nsq1 ≤ s2 then (m0, e0) else mulNormSqHi52 m0 e0 nsq1
    have hm2_step :
        let p2 := if nsq2 ≤ s2 then p1 else mulNormSqHi52 p1.1 p1.2 nsq2
        0 < p2.1 ∧
        (((p1.1 : ℝ) / S_REAL) * (2 : ℝ) ^ p1.2) * max 1 (‖1 - toC320 (ar, ai)‖ ^ 2) ≤
          ((p2.1 : ℝ) / S_REAL) * (2 : ℝ) ^ p2.2 := by
      split_ifs with hle
      · have hleR : (nsq2 : ℝ) / S_REAL ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos S_REAL_pos)]
          unfold S_REAL; have : (nsq2 : ℝ) ≤ (s2 : ℝ) := by exact_mod_cast hle
          dsimp only [s2] at this; push_cast at this; linarith
        refine ⟨hm1_step.1, ?_⟩
        rw [max_eq_left (le_trans hnsq2 hleR), mul_one]
      · have hgt : 0 < nsq2 := Nat.lt_of_le_of_lt (Nat.zero_le s2) (not_le.mp hle)
        have hpos : 0 < (mulNormSqHi52 p1.1 p1.2 nsq2).1 := by
          have h := mulNormSqHi52_sound p1.1 p1.2 nsq2
          dsimp only at h
          by_contra h0; push Not at h0
          have h0' : (mulNormSqHi52 p1.1 p1.2 nsq2).1 = 0 := Nat.eq_zero_of_le_zero h0
          rw [h0', Nat.cast_zero, zero_div, zero_mul] at h
          have hlhs : (0 : ℝ) < (((p1.1 : ℝ) / S_REAL) * (2 : ℝ) ^ p1.2) * ((nsq2 : ℝ) / S_REAL ^ 2) :=
            mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr hm1_step.1) S_REAL_pos) (by positivity))
              (div_pos (Nat.cast_pos.mpr hgt) (sq_pos_of_pos S_REAL_pos))
          linarith
        have h1_le : (1 : ℝ) ≤ (nsq2 : ℝ) / S_REAL ^ 2 := by
          rw [one_le_div (sq_pos_of_pos S_REAL_pos)]
          have : (s2 : ℝ) ≤ (nsq2 : ℝ) := by exact_mod_cast (le_of_lt (not_le.mp hle))
          dsimp only [s2] at this; unfold S_REAL; push_cast at this; linarith
        refine ⟨hpos, le_trans (mul_le_mul_of_nonneg_left (max_le h1_le hnsq2)
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (by positivity)))
          (mulNormSqHi52_sound p1.1 p1.2 nsq2)⟩
    set p2 := if nsq2 ≤ s2 then p1 else mulNormSqHi52 p1.1 p1.2 nsq2
    have hrest_nn : 0 ≤ (rest.map (fun p => max 1 (‖toC320 p‖ ^ 2) * max 1 (‖1 - toC320 p‖ ^ 2))).prod := by
      refine List.prod_nonneg (fun x hx => ?_)
      rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
    have hcomb : (((m0 : ℝ) / S_REAL) * (2 : ℝ) ^ e0) *
        (max 1 (‖toC320 (ar, ai)‖ ^ 2) * max 1 (‖1 - toC320 (ar, ai)‖ ^ 2)) ≤
        ((p2.1 : ℝ) / S_REAL) * (2 : ℝ) ^ p2.2 := by
      rw [← mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right hm1_step.2 (le_trans zero_le_one (le_max_left _ _))) hm2_step.2
    exact le_trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcomb hrest_nn)
      (ih p2.1 p2.2 hm2_step.1)

theorem exp_60_lt_10_pow_27 : Real.exp 60 < (10 : ℝ) ^ 27 := by
  have he : Real.exp 1 < 2.72 := by
    have := Real.exp_one_lt_d9
    linarith
  have hpow : Real.exp 60 = (Real.exp 1) ^ 60 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  have h1 : (Real.exp 1) ^ 60 < (2.72 : ℝ) ^ 60 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have h2 : (2.72 : ℝ) ^ 60 < (10 : ℝ) ^ 27 := by norm_num
  linarith

theorem logMahler_den_le_of_lb
    {coeffs_asc : List Int} {alphas : List (Int × Int)} {mHi : Int}
    (hRne : listToPolyZ coeffs_asc ≠ 0)
    (hfac : ∀ w : ℂ, ‖w‖ ≤ 2 →
      ‖evalListC coeffs_asc w - (alphas.map (fun p => denQuadExact p w)).prod‖ ≤ (TOL_320 : ℝ) / F_REAL)
    (hmah : denMahlerHi52 alphas = some mHi)
    (hlb : ∀ t ∈ Set.Icc (0 : ℝ) π,
      (∀ p ∈ alphas, denQuadExact p (circleMap 0 1 t - (circleMap 0 1 t) ^ 2) ≠ 0) ∧
      -(60 : ℝ) ≤ (alphas.map (fun p => Real.log ‖denQuadExact p (circleMap 0 1 t - (circleMap 0 1 t) ^ 2)‖)).sum) :
    logMahler ((listToPolyZ coeffs_asc).comp Tpoly) ≤ (mHi : ℝ) / S_REAL := by
  set R : Polynomial ℤ := listToPolyZ coeffs_asc
  set RT : Polynomial ℤ := R.comp Tpoly
  have hRT_ne : RT ≠ 0 := by
    intro h0
    have hlc := Polynomial.leadingCoeff_comp (p := R) (q := Tpoly) (by rw [natDegree_Tpoly]; norm_num)
    change RT.leadingCoeff = R.leadingCoeff * Tpoly.leadingCoeff ^ R.natDegree at hlc
    rw [h0, Polynomial.leadingCoeff_zero, leadingCoeff_Tpoly] at hlc
    have : R.leadingCoeff = 0 := (mul_eq_zero.mp hlc.symm).resolve_right (pow_ne_zero _ (by norm_num))
    exact Polynomial.leadingCoeff_ne_zero.mpr hRne this
  rw [logMahler_eq_circleAverage hRT_ne]
  set G : ℂ → ℂ := fun z => (alphas.map (fun p => denQuadExact p (z - z ^ 2))).prod
  have hG_conj : ∀ (p : Int × Int) (z : ℂ),
      denQuadExact p (starRingEnd ℂ z - (starRingEnd ℂ z) ^ 2) = starRingEnd ℂ (denQuadExact p (z - z ^ 2)) := by
    intro p z
    rw [denQuadExact_eq_quad, denQuadExact_eq_quad]
    simp only [map_add, map_mul, map_pow, map_sub, Complex.conj_ofReal]
  have hlb_all : ∀ θ : ℝ,
      (∀ p ∈ alphas, denQuadExact p (circleMap 0 1 θ - (circleMap 0 1 θ) ^ 2) ≠ 0) ∧
      -(60 : ℝ) ≤ (alphas.map (fun p => Real.log ‖denQuadExact p (circleMap 0 1 θ - (circleMap 0 1 θ) ^ 2)‖)).sum := by
    intro θ
    set t0 := θ - (⌊θ / (2 * π)⌋ : ℝ) * (2 * π)
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    have ht0_ge : 0 ≤ t0 := by
      have := Int.floor_le (θ / (2 * π))
      rw [le_div_iff₀ h2pi] at this; dsimp only [t0]; linarith
    have ht0_lt : t0 < 2 * π := by
      have := Int.lt_floor_add_one (θ / (2 * π))
      rw [div_lt_iff₀ h2pi] at this; dsimp only [t0]; linarith
    have hcm_eq : circleMap (0 : ℂ) 1 θ = circleMap 0 1 t0 := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, t0]
      rw [show ((θ - (⌊θ / (2 * π)⌋ : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + (-⌊θ / (2 * π)⌋ : ℤ) * (2 * π * Complex.I) by push_cast; ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hcm_eq]
    by_cases hle : t0 ≤ π
    · exact hlb t0 ⟨ht0_ge, hle⟩
    · set t1 := 2 * π - t0
      have ht1_mem : t1 ∈ Set.Icc (0 : ℝ) π := ⟨by linarith, by linarith⟩
      have hcm_conj : circleMap (0 : ℂ) 1 t0 = starRingEnd ℂ (circleMap 0 1 t1) := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, t1]
        rw [← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [show (t0 : ℂ) * Complex.I = ((2 * π - t0 : ℝ) : ℂ) * -Complex.I + (1 : ℤ) * (2 * π * Complex.I) by
          push_cast; ring]
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hcm_conj]
      rcases hlb t1 ht1_mem with ⟨hne1, hsum1⟩
      refine ⟨fun p hp => ?_, ?_⟩
      · rw [hG_conj]; exact (map_ne_zero (starRingEnd ℂ)).mpr (hne1 p hp)
      · have heq : alphas.map (fun p => Real.log ‖denQuadExact p (starRingEnd ℂ (circleMap 0 1 t1) -
            (starRingEnd ℂ (circleMap 0 1 t1)) ^ 2)‖) =
            alphas.map (fun p => Real.log ‖denQuadExact p (circleMap 0 1 t1 - (circleMap 0 1 t1) ^ 2)‖) := by
          refine List.map_congr_left (fun p _ => by rw [hG_conj, Complex.norm_conj])
        rwa [heq]
  have hpt : ∀ θ : ℝ,
      Real.log ‖(RT.map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ)‖ ≤
      (alphas.map (fun p => Real.log ‖denQuadExact p (circleMap 0 1 θ - (circleMap 0 1 θ) ^ 2)‖)).sum +
        (100000 : ℝ) / S_REAL := by
    intro θ
    set z := circleMap (0 : ℂ) 1 θ
    set w := z - z ^ 2
    have hz1 : ‖z‖ = 1 := by simp [z, circleMap]
    have hw2 : ‖w‖ ≤ 2 := by
      calc ‖z - z ^ 2‖ ≤ ‖z‖ + ‖z ^ 2‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz1]; norm_num
    have hRT_eval : (RT.map (Int.castRingHom ℂ)).eval z = evalListC coeffs_asc w := by
      dsimp only [RT, R, evalListC, Tpoly, w]
      rw [Polynomial.map_comp, Polynomial.eval_comp]
      simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    rw [hRT_eval]
    rcases hlb_all θ with ⟨hne, hsum_ge⟩
    have hlogG : Real.log ‖G z‖ = (alphas.map (fun p => Real.log ‖denQuadExact p w‖)).sum := by
      dsimp only [G]
      clear hsum_ge hfac hmah hlb hlb_all
      induction alphas with
      | nil => simp
      | cons p r ih =>
        have hp_ne : ‖denQuadExact p w‖ ≠ 0 := norm_ne_zero_iff.mpr (hne p (List.mem_cons_self ..))
        have hr_ne : ‖(r.map (fun q => denQuadExact q w)).prod‖ ≠ 0 := by
          rw [norm_ne_zero_iff]
          exact List.prod_ne_zero (fun h0 => by
            rcases List.mem_map.mp h0 with ⟨q, hq, hq0⟩
            exact hne q (List.mem_cons_of_mem _ hq) hq0)
        simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul]
        rw [Real.log_mul hp_ne hr_ne, ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
    have hG_pos : 0 < ‖G z‖ := by
      dsimp only [G]
      rw [norm_pos_iff]
      exact List.prod_ne_zero (fun h0 => by
        rcases List.mem_map.mp h0 with ⟨q, hq, hq0⟩
        exact hne q hq hq0)
    have hG_ge : Real.exp (-60) ≤ ‖G z‖ := by
      rw [← Real.exp_log hG_pos]; exact Real.exp_le_exp.mpr (by linarith [hlogG])
    have herr : ‖evalListC coeffs_asc w - G z‖ ≤ (TOL_320 : ℝ) / F_REAL := hfac w hw2
    have htol_le : (TOL_320 : ℝ) / F_REAL ≤ (10 : ℝ) ^ (-38 : ℤ) := by
      unfold TOL_320
      have hdiv : (F_NAT / 100000000000000000000000000000000000000) * 100000000000000000000000000000000000000 ≤ F_NAT :=
        Nat.div_mul_le_self _ _
      have hR : ((F_NAT / 100000000000000000000000000000000000000 : Nat) : ℝ) * (10 : ℝ) ^ (38 : Nat) ≤ F_REAL := by
        have h10 : ((100000000000000000000000000000000000000 : Nat) : ℝ) = (10 : ℝ) ^ (38 : Nat) := by norm_num
        unfold F_REAL; rw [← h10]; exact_mod_cast hdiv
      rw [show (10 : ℝ) ^ (-38 : ℤ) = ((10 : ℝ) ^ (38 : Nat))⁻¹ by norm_num, div_le_iff₀ F_REAL_pos,
        inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ (38 : Nat))]
      exact hR
    have hnorm_le : ‖evalListC coeffs_asc w‖ ≤ ‖G z‖ + (10 : ℝ) ^ (-38 : ℤ) := by
      have htri := norm_add_le (evalListC coeffs_asc w - G z) (G z)
      rw [sub_add_cancel] at htri
      have hle : ‖evalListC coeffs_asc w - G z‖ ≤ (10 : ℝ) ^ (-38 : ℤ) := le_trans herr htol_le
      linarith
    by_cases h0 : evalListC coeffs_asc w = 0
    · rw [h0, norm_zero, Real.log_zero]
      exfalso
      have hpos_diff : (10 : ℝ) ^ (-38 : ℤ) < ‖G z‖ := by
        have h1 : (10 : ℝ) ^ (-38 : ℤ) < (10 : ℝ) ^ (-27 : ℤ) := by norm_num
        have h2 : (10 : ℝ) ^ (-27 : ℤ) < Real.exp (-60) := by
          rw [Real.exp_neg, show (10 : ℝ) ^ (-27 : ℤ) = ((10 : ℝ) ^ (27 : Nat))⁻¹ by norm_num]
          exact inv_strictAnti₀ (Real.exp_pos 60) exp_60_lt_10_pow_27
        linarith
      have : ‖G z‖ ≤ (TOL_320 : ℝ) / F_REAL := by rw [h0, zero_sub, norm_neg] at herr; exact herr
      exact not_lt_of_ge (le_trans this htol_le) hpos_diff
    · have hRpos : 0 < ‖evalListC coeffs_asc w‖ := norm_pos_iff.mpr h0
      have hratio : (10 : ℝ) ^ (-38 : ℤ) / ‖G z‖ ≤ (100000 : ℝ) / S_REAL := by
        have hinv : ‖G z‖⁻¹ ≤ Real.exp 60 := by
          exact (inv_le_iff_one_le_mul₀ hG_pos).mpr (by
            have : Real.exp (-60) * Real.exp 60 = 1 := by rw [← Real.exp_add]; simp
            nlinarith [Real.exp_pos 60])
        have hbd : (10 : ℝ) ^ (-38 : ℤ) / ‖G z‖ ≤ (10 : ℝ) ^ (-38 : ℤ) * (10 : ℝ) ^ 27 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (le_trans hinv exp_60_lt_10_pow_27.le) (by positivity)
        have hnum : (10 : ℝ) ^ (-38 : ℤ) * (10 : ℝ) ^ 27 ≤ (100000 : ℝ) / S_REAL := by
          rw [S_REAL_eq]; norm_num
        linarith
      calc
        Real.log ‖evalListC coeffs_asc w‖
          ≤ Real.log (‖G z‖ + (10 : ℝ) ^ (-38 : ℤ)) := Real.log_le_log hRpos hnorm_le
        _ = Real.log (‖G z‖ * (1 + (10 : ℝ) ^ (-38 : ℤ) / ‖G z‖)) := by
            congr 1; field_simp [hG_pos.ne']
        _ = Real.log ‖G z‖ + Real.log (1 + (10 : ℝ) ^ (-38 : ℤ) / ‖G z‖) :=
            Real.log_mul hG_pos.ne' (by positivity)
        _ ≤ Real.log ‖G z‖ + (10 : ℝ) ^ (-38 : ℤ) / ‖G z‖ := by
            have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (10 : ℝ) ^ (-38 : ℤ) / ‖G z‖)
            linarith
        _ ≤ (alphas.map (fun p => Real.log ‖denQuadExact p w‖)).sum + (100000 : ℝ) / S_REAL := by
            rw [hlogG]; linarith
  have hsum_ca : ∀ l : List (Int × Int),
      CircleIntegrable (fun z : ℂ => (l.map (fun p => Real.log ‖denQuadExact p (z - z ^ 2)‖)).sum) 0 1 ∧
      Real.circleAverage (fun z : ℂ => (l.map (fun p => Real.log ‖denQuadExact p (z - z ^ 2)‖)).sum) 0 1 =
        (l.map (fun p => 2 * (Real.posLog ‖toC320 p‖ + Real.posLog ‖1 - toC320 p‖))).sum := by
    intro l; induction l with
    | nil => exact ⟨circleIntegrable_const 0 0 1, by simp [Real.circleAverage_const]⟩
    | cons p r ih =>
      have hfn : (fun z : ℂ => ((p :: r).map (fun q => Real.log ‖denQuadExact q (z - z ^ 2)‖)).sum) =
          (fun z => Real.log ‖denQuadExact p (z - z ^ 2)‖) +
          (fun z => (r.map (fun q => Real.log ‖denQuadExact q (z - z ^ 2)‖)).sum) := by ext z; simp
      rw [hfn]
      rcases circleAverage_log_denQuadExact p with ⟨hip, hap⟩
      refine ⟨hip.add ih.1, ?_⟩
      rw [Real.circleAverage_add hip ih.1, hap, ih.2]; simp
  rcases hsum_ca alphas with ⟨hi_sum, ha_sum⟩
  have hci_RT : CircleIntegrable (fun z : ℂ => Real.log ‖(RT.map (Int.castRingHom ℂ)).eval z‖) 0 1 := by
    have hcont : Continuous (fun θ : ℝ => Real.log ‖(RT.map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ)‖) := by
      refine Continuous.log (((RT.map (Int.castRingHom ℂ)).continuous.comp (continuous_circleMap 0 1)).norm) (fun θ => ?_)
      rw [norm_ne_zero_iff]
      set z := circleMap (0 : ℂ) 1 θ
      set w := z - z ^ 2
      have hRT_eval : (RT.map (Int.castRingHom ℂ)).eval z = evalListC coeffs_asc w := by
        dsimp only [RT, R, evalListC, Tpoly, w]
        rw [Polynomial.map_comp, Polynomial.eval_comp]
        simp [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
      rw [hRT_eval]
      intro h0
      have hz1 : ‖z‖ = 1 := by simp [z, circleMap]
      have hw2 : ‖w‖ ≤ 2 := le_trans (norm_sub_le _ _) (by rw [norm_pow, hz1]; norm_num)
      have herr : ‖evalListC coeffs_asc w - G z‖ ≤ (TOL_320 : ℝ) / F_REAL := hfac w hw2
      rcases hlb_all θ with ⟨hne, hsum_ge⟩
      have hG_pos : 0 < ‖G z‖ := norm_pos_iff.mpr (List.prod_ne_zero (fun h0' => by
        rcases List.mem_map.mp h0' with ⟨q, hq, hq0⟩; exact hne q hq hq0))
      have hlogG_aux : ∀ l : List (Int × Int), (∀ q ∈ l, denQuadExact q w ≠ 0) →
          Real.log ‖(l.map (fun p => denQuadExact p w)).prod‖ = (l.map (fun p => Real.log ‖denQuadExact p w‖)).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons p r ih =>
          intro hne'
          have hp_ne := norm_ne_zero_iff.mpr (hne' p (List.mem_cons_self ..))
          have hr_ne := norm_ne_zero_iff.mpr (List.prod_ne_zero (fun h0' => by
            rcases List.mem_map.mp h0' with ⟨q, hq, hq0⟩; exact hne' q (List.mem_cons_of_mem _ hq) hq0))
          simp only [List.map_cons, List.prod_cons, List.sum_cons, norm_mul]
          rw [Real.log_mul hp_ne hr_ne, ih (fun q hq => hne' q (List.mem_cons_of_mem _ hq))]
      have hlogG : Real.log ‖G z‖ = (alphas.map (fun p => Real.log ‖denQuadExact p w‖)).sum :=
        hlogG_aux alphas hne
      have hG_ge : Real.exp (-60) ≤ ‖G z‖ := by rw [← Real.exp_log hG_pos]; exact Real.exp_le_exp.mpr (by linarith)
      have htol_le : (TOL_320 : ℝ) / F_REAL ≤ (10 : ℝ) ^ (-38 : ℤ) := by
        unfold TOL_320
        have hdiv := Nat.div_mul_le_self F_NAT 100000000000000000000000000000000000000
        have hR : ((F_NAT / 100000000000000000000000000000000000000 : Nat) : ℝ) * (10 : ℝ) ^ (38 : Nat) ≤ F_REAL := by
          have h10 : ((100000000000000000000000000000000000000 : Nat) : ℝ) = (10 : ℝ) ^ (38 : Nat) := by norm_num
          unfold F_REAL; rw [← h10]; exact_mod_cast hdiv
        rw [show (10 : ℝ) ^ (-38 : ℤ) = ((10 : ℝ) ^ (38 : Nat))⁻¹ by norm_num,
          div_le_iff₀ F_REAL_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        exact hR
      have h2 : (10 : ℝ) ^ (-27 : ℤ) < Real.exp (-60) := by
        rw [Real.exp_neg, show (10 : ℝ) ^ (-27 : ℤ) = ((10 : ℝ) ^ (27 : Nat))⁻¹ by norm_num]
        exact inv_strictAnti₀ (Real.exp_pos 60) exp_60_lt_10_pow_27
      have h1 : (10 : ℝ) ^ (-38 : ℤ) < (10 : ℝ) ^ (-27 : ℤ) := by norm_num
      have : ‖G z‖ ≤ (TOL_320 : ℝ) / F_REAL := by rw [h0, zero_sub, norm_neg] at herr; exact herr
      exact not_lt_of_ge (le_trans this htol_le) (lt_trans h1 (lt_of_lt_of_le h2 hG_ge))
    exact hcont.intervalIntegrable 0 (2 * π)
  have hca_le : Real.circleAverage (fun z => Real.log ‖(RT.map (Int.castRingHom ℂ)).eval z‖) 0 1 ≤
      (alphas.map (fun p => 2 * (Real.posLog ‖toC320 p‖ + Real.posLog ‖1 - toC320 p‖))).sum +
        (100000 : ℝ) / S_REAL := by
    have hmono := Real.circleAverage_mono hci_RT (hi_sum.add (circleIntegrable_const _ _ _)) (fun z hz => by
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have ⟨θ, hθ⟩ : ∃ θ : ℝ, circleMap 0 1 θ = z := by
        refine ⟨Complex.arg z, ?_⟩
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
        have := Complex.norm_mul_exp_arg_mul_I z
        simpa [hz] using this
      rw [← hθ]
      exact hpt θ)
    rw [Real.circleAverage_add hi_sum (circleIntegrable_const _ _ _), ha_sum, Real.circleAverage_const] at hmono
    exact hmono
  have hsum_eq_log : (alphas.map (fun p => 2 * (Real.posLog ‖toC320 p‖ + Real.posLog ‖1 - toC320 p‖))).sum =
      Real.log (alphas.map (fun p => max 1 (‖toC320 p‖ ^ 2) * max 1 (‖1 - toC320 p‖ ^ 2))).prod := by
    have h2posLog : ∀ x : ℝ, 0 ≤ x → 2 * Real.posLog x = Real.log (max 1 (x ^ 2)) := by
      intro x hx
      unfold Real.posLog
      by_cases hle : x ≤ 1
      · have hsq : x ^ 2 ≤ 1 := by nlinarith
        rw [max_eq_left (Real.log_nonpos hx hle), max_eq_left hsq, Real.log_one, mul_zero]
      · push Not at hle
        have hsq : 1 ≤ x ^ 2 := by nlinarith
        rw [max_eq_right (Real.log_nonneg hle.le), max_eq_right hsq, Real.log_pow]; ring
    have haux : ∀ l : List (Int × Int),
        (l.map (fun p => 2 * (Real.posLog ‖toC320 p‖ + Real.posLog ‖1 - toC320 p‖))).sum =
        Real.log (l.map (fun p => max 1 (‖toC320 p‖ ^ 2) * max 1 (‖1 - toC320 p‖ ^ 2))).prod := by
      intro l; induction l with
      | nil => simp
      | cons p r ih =>
        simp only [List.map_cons, List.sum_cons, List.prod_cons]
        have h1 : 0 < max 1 (‖toC320 p‖ ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have h2 : 0 < max 1 (‖1 - toC320 p‖ ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hr_pos : 0 < (r.map (fun q => max 1 (‖toC320 q‖ ^ 2) * max 1 (‖1 - toC320 q‖ ^ 2))).prod :=
          List.prod_pos (fun y hy => by
            rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
            exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
              (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
        rw [Real.log_mul (mul_pos h1 h2).ne' hr_pos.ne', Real.log_mul h1.ne' h2.ne', ← ih]
        have hp1 := h2posLog ‖toC320 p‖ (norm_nonneg _)
        have hp2 := h2posLog ‖1 - toC320 p‖ (norm_nonneg _)
        linarith
    exact haux alphas
  unfold denMahlerHi52 at hmah
  let res := denMahlerProd52 alphas S_NAT 0
  change (logNatFast52 res.1).map (fun iv =>
    (if res.2 ≥ 0 then res.2 * ln2Hi52 else res.2 * ln2Lo52) + iv.hi + 100000) = some mHi at hmah
  cases hlog : logNatFast52 res.1 with
  | none => simp [hlog] at hmah
  | some iv =>
    simp only [hlog, Option.map_some, Option.some.injEq] at hmah
    rcases logNatFast52_sound hlog with ⟨hm_pos, _, hhi⟩
    have hprod := denMahlerProd52_sound alphas S_NAT 0 S_NAT_pos_nat
    have hs1 : ((S_NAT : ℝ) / S_REAL) * (2 : ℝ) ^ (0 : Int) = 1 := by
      rw [zpow_zero, mul_one, show (S_NAT : ℝ) = S_REAL from rfl, div_self S_REAL_pos.ne']
    rw [hs1, one_mul] at hprod
    have hprod_pos : 0 < (alphas.map (fun p => max 1 (‖toC320 p‖ ^ 2) * max 1 (‖1 - toC320 p‖ ^ 2))).prod :=
      List.prod_pos (fun y hy => by
        rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
        exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
          (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have hlog_le : Real.log (alphas.map (fun p => max 1 (‖toC320 p‖ ^ 2) * max 1 (‖1 - toC320 p‖ ^ 2))).prod ≤
        Real.log (((res.1 : ℝ) / S_REAL) * (2 : ℝ) ^ res.2) := Real.log_le_log hprod_pos hprod
    have hmR : 0 < (res.1 : ℝ) / S_REAL := div_pos (Nat.cast_pos.mpr hm_pos) S_REAL_pos
    rw [Real.log_mul hmR.ne' (by positivity), Real.log_zpow] at hlog_le
    have hln2 := log_two_mem_52
    have heln : (res.2 : ℝ) * Real.log 2 ≤ ((if res.2 ≥ 0 then res.2 * ln2Hi52 else res.2 * ln2Lo52 : Int) : ℝ) / S_REAL := by
      split_ifs with he
      · have heR : (0 : ℝ) ≤ (res.2 : ℝ) := by exact_mod_cast he
        push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hln2.2.le heR
      · have heR : (res.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp he))
        push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hln2.1.le heR
    have hmHi_eq : (mHi : ℝ) / S_REAL =
        ((if res.2 ≥ 0 then res.2 * ln2Hi52 else res.2 * ln2Lo52 : Int) : ℝ) / S_REAL +
        (iv.hi : ℝ) / S_REAL + (100000 : ℝ) / S_REAL := by
      rw [← hmah]; push_cast; ring
    linarith [hca_le, hsum_eq_log, hlog_le, heln, hhi, hmHi_eq]

end ZhangZagierC82aUB
