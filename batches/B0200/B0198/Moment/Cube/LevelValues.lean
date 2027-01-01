module

public import B0198.Moment.Cube.GroupRingComponents
public import B0198.RamifiedCharacters.Arithmetic.NormalizedIsotropy
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField B0198.RamifiedCharacters
open B0198.Cohomology hiding Place

variable {D : Datum} {T : Set (Space D.n)}

def unitSquareRoot {L : Type} [Field L] [IsAlgClosed L] (u : Lˣ) : Lˣ :=
  Units.mk0 (Classical.choose (IsAlgClosed.exists_pow_nat_eq (u : L) two_pos)) (by
    intro h
    have e := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (u : L) two_pos)
    rw [h, zero_pow two_ne_zero] at e
    exact u.ne_zero e.symm)

theorem unitSquareRoot_sq {L : Type} [Field L] [IsAlgClosed L] (u : Lˣ) :
    unitSquareRoot u ^ 2 = u :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val]
    exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (u : L) two_pos))

def twoPowerRoots (L : Type) [Field L] [IsAlgClosed L] : ℕ → Lˣ
  | 0 => 1
  | 1 => -1
  | k + 2 => unitSquareRoot (twoPowerRoots L (k + 1))

theorem twoPowerRoots_succ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (k : ℕ) :
    IsPrimitiveRoot (twoPowerRoots L (k + 1)) (2 ^ (k + 1)) := by
  induction k with
  | zero =>
    rw [← IsPrimitiveRoot.coe_units_iff]
    change IsPrimitiveRoot ((-1 : Lˣ) : L) 2
    rw [Units.val_neg, Units.val_one]
    exact IsPrimitiveRoot.neg_one 0 (by norm_num)
  | succ k ih =>
    have sq : twoPowerRoots L (k + 2) ^ 2 = twoPowerRoots L (k + 1) := unitSquareRoot_sq _
    have hnot : ¬ twoPowerRoots L (k + 2) ^ 2 ^ (k + 1) = 1 := by
      rw [pow_succ, mul_comm, pow_mul, sq]
      exact ih.pow_ne_one_of_pos_of_lt (by positivity) (pow_lt_pow_right₀ one_lt_two
        (Nat.lt_succ_self k))
    have hfin : twoPowerRoots L (k + 2) ^ 2 ^ (k + 1 + 1) = 1 := by
      rw [pow_succ 2 (k + 1), mul_comm, pow_mul, sq]
      exact ih.pow_eq_one
    have o := orderOf_eq_prime_pow hnot hfin
    rw [← o]
    exact IsPrimitiveRoot.orderOf _

theorem rootSystem_spec' (L : Type) {F : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (k : ℕ) :
    IsPrimitiveRoot (rootSystem L k) (2 ^ k) ∧ rootSystem L (k + 1) ^ 2 = rootSystem L k := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed (R := F)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have ex : ∃ ζ : ℕ → Lˣ, ∀ k, IsPrimitiveRoot (ζ k) (2 ^ k) ∧ ζ (k + 1) ^ 2 = ζ k := by
    refine ⟨twoPowerRoots L, fun k => ⟨?_, ?_⟩⟩
    · cases k with
      | zero => exact IsPrimitiveRoot.one
      | succ k => exact twoPowerRoots_succ L k
    · cases k with
      | zero =>
        change (-1 : Lˣ) ^ 2 = 1
        rw [neg_one_sq]
      | succ k => exact unitSquareRoot_sq _
  exact Classical.epsilon_spec ex k

theorem rootSystem_pow_two_pow (r m : ℕ) :
    rootSystem D.L (m + r) ^ (2 ^ r) = rootSystem D.L m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul', ← Nat.add_assoc, (rootSystem_spec' D.L (F := D.F) (m + r)).2, ih]

theorem rootSystem_two_pow_four : rootSystem D.L 2 ^ 4 = 1 := by
  have h := rootSystem_pow_two_pow (D := D) 2 0
  rw [zero_add] at h
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, h]
  exact IsPrimitiveRoot.one_right_iff.mp (by simpa using (rootSystem_spec' D.L (F := D.F) 0).1)

theorem lattice_integral (hT : IsStableLattice D.ρ T) {x y : Space D.n} (hx : x ∈ Lat D T)
    (hy : y ∈ Lat D T) : ‖normalScale D T * D.β x y‖ ≤ 1 := by
  have base : ∀ x ∈ T, ∀ y ∈ T, ‖normalScale D T * D.β x y‖ ≤ 1 :=
    (Classical.epsilon_spec (B0198.RamifiedCharacters.normalized_isotropy D.F D.L D.n D.ρ D.S
      D.C D.β D.ne D.iso T hT)).2.1
  unfold Lat at hx hy
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact base x hx y hy
    | zero => simp
    | add y z _ _ h1 h2 =>
      rw [map_add, mul_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
    | neg y _ h => rw [map_neg, mul_neg, norm_neg]; exact h
  | zero => simp
  | add x z _ _ h1 h2 =>
    rw [map_add, LinearMap.add_apply, mul_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  | neg x _ h => rw [map_neg, LinearMap.neg_apply, mul_neg, norm_neg]; exact h

def latticeValue (hT : IsStableLattice D.ρ T) (x y : Lat D T) : ℤ_[2] :=
  ⟨normalScale D T * D.β x y, lattice_integral hT x.2 y.2⟩

theorem latticeValue_coe (hT : IsStableLattice D.ρ T) (x y : Lat D T) :
    (latticeValue hT x y : ℚ_[2]) = normalScale D T * D.β x y := rfl

theorem toResidue_eq_iff {k : ℕ} (a b : Lat D T) :
    toResidue D T k a = toResidue D T k b ↔ (b : Space D.n) - a ∈ scaled D T k := by
  unfold toResidue
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
    AddSubgroup.coe_neg, neg_add_eq_sub]

theorem two_pow_zmod_eq_zero (k : ℕ) : (2 : ZMod (2 ^ k)) ^ k = 0 := by
  rw [show (2 : ZMod (2 ^ k)) = ((2 : ℕ) : ZMod (2 ^ k)) by norm_cast, ← Nat.cast_pow,
    ZMod.natCast_self]

theorem latticeValue_scaled_left (hT : IsStableLattice D.ρ T) {k : ℕ} (x x' y : Lat D T)
    (h : (x' : Space D.n) - x ∈ scaled D T k) :
    PadicInt.toZModPow k (latticeValue hT x' y) = PadicInt.toZModPow k (latticeValue hT x y) := by
  obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.mp h
  have key : latticeValue hT x' y = latticeValue hT x y + 2 ^ k * latticeValue hT ⟨z, hz⟩ y := by
    apply PadicInt.ext
    push_cast [latticeValue_coe]
    have e' : (x' : Space D.n) = x + (2 ^ k : ℕ) • z := by
      rw [← sub_eq_iff_eq_add']
      exact e.symm
    rw [e', map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    have c2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by exact_mod_cast PadicInt.coe_natCast (p := 2) 2
    rw [c2]
    push_cast
    ring
  rw [key, map_add, map_mul, map_pow, map_ofNat, two_pow_zmod_eq_zero, zero_mul, add_zero]

theorem latticeValue_scaled_right (hT : IsStableLattice D.ρ T) {k : ℕ} (x y y' : Lat D T)
    (h : (y' : Space D.n) - y ∈ scaled D T k) :
    PadicInt.toZModPow k (latticeValue hT x y') = PadicInt.toZModPow k (latticeValue hT x y) := by
  obtain ⟨z, hz, e⟩ := AddSubgroup.mem_map.mp h
  have key : latticeValue hT x y' = latticeValue hT x y + 2 ^ k * latticeValue hT x ⟨z, hz⟩ := by
    apply PadicInt.ext
    push_cast [latticeValue_coe]
    have e' : (y' : Space D.n) = y + (2 ^ k : ℕ) • z := by
      rw [← sub_eq_iff_eq_add']
      exact e.symm
    rw [e', map_add, map_nsmul, nsmul_eq_mul]
    have c2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by exact_mod_cast PadicInt.coe_natCast (p := 2) 2
    rw [c2]
    push_cast
    ring
  rw [key, map_add, map_mul, map_pow, map_ofNat, two_pow_zmod_eq_zero, zero_mul, add_zero]

theorem latticeValue_scaled (hT : IsStableLattice D.ρ T) {k : ℕ} (x x' y y' : Lat D T)
    (hx : (x' : Space D.n) - x ∈ scaled D T k) (hy : (y' : Space D.n) - y ∈ scaled D T k) :
    PadicInt.toZModPow k (latticeValue hT x' y') = PadicInt.toZModPow k (latticeValue hT x y) := by
  rw [latticeValue_scaled_left hT x x' y' hx, latticeValue_scaled_right hT x y y' hy]

theorem levelBeta_mk (hT : IsStableLattice D.ρ T) (k : ℕ) (x y : Lat D T) :
    levelBeta T k (toResidue D T k x) (toResidue D T k y) =
      PadicInt.toZModPow k (latticeValue hT x y) := by
  let p := fun c : ZMod (2 ^ k) => ∃ x₁ y₁ : Lat D T, toResidue D T k x = toResidue D T k x₁ ∧
    toResidue D T k y = toResidue D T k y₁ ∧
    c = B0198.Twists.reduction k (normalScale D T * D.β x₁ y₁)
  obtain ⟨x₁, y₁, hx, hy, hc⟩ := Classical.epsilon_spec (p := p) ⟨_, x, y, rfl, rfl, rfl⟩
  change Classical.epsilon p = _
  rw [hc]
  unfold B0198.Twists.reduction
  rw [dite_eq_left (lattice_integral hT x₁.2 y₁.2)]
  change PadicInt.toZModPow k (latticeValue hT x₁ y₁) = _
  rw [toResidue_eq_iff] at hx hy
  exact latticeValue_scaled hT x x₁ y y₁ hx hy

theorem betaFour_mk (hT : IsStableLattice D.ρ T) (x y : Lat D T) :
    Local.betaFour D T (toResidue D T 2 x) (toResidue D T 2 y) =
      ((PadicInt.toZModPow 2 (latticeValue hT x y)).val : R) := by
  let p := fun b : R => ∃ x₁ y₁ : Lat D T, toResidue D T 2 x = toResidue D T 2 x₁ ∧
    toResidue D T 2 y = toResidue D T 2 y₁ ∧
    ∃ t : ℤ_[2], (t : ℚ_[2]) = normalScale D T * D.β x₁ y₁ ∧
      b = ((PadicInt.toZModPow 2 t).val : R)
  obtain ⟨x₁, y₁, hx, hy, t, ht, hb⟩ :=
    Classical.epsilon_spec (p := p) ⟨_, x, y, rfl, rfl, latticeValue hT x y, rfl, rfl⟩
  change Classical.epsilon p = _
  rw [hb]
  have e : t = latticeValue hT x₁ y₁ := PadicInt.ext ht
  rw [e]
  rw [toResidue_eq_iff] at hx hy
  rw [latticeValue_scaled hT x x₁ y y₁ hx hy]

theorem toZModPow_val_mod (v : ℤ_[2]) (n : ℕ) (hn : 2 ≤ n) :
    (PadicInt.toZModPow 2 v).val = (PadicInt.toZModPow n v).val % 4 := by
  have h := PadicInt.zmod_cast_comp_toZModPow (p := 2) 2 n hn
  have e : PadicInt.toZModPow 2 v =
      ZMod.castHom (pow_dvd_pow 2 hn) (ZMod (2 ^ 2)) (PadicInt.toZModPow n v) := by
    rw [← h]
    rfl
  rw [e, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rfl

theorem rootSystem_pow_val (k : ℕ) (a : ZMod (2 ^ (k + 1 + 3))) :
    (rootSystem D.L (k + 1 + 3) ^ (2 ^ (k + 2))) ^ a.val = rootSystem D.L 2 ^ (a.val % 4) := by
  have h := rootSystem_pow_two_pow (D := D) (k + 2) 2
  rw [show 2 + (k + 2) = k + 1 + 3 by omega] at h
  rw [h]
  conv_lhs => rw [← Nat.mod_add_div a.val 4]
  rw [pow_add, pow_mul, rootSystem_two_pow_four, one_pow, mul_one]

theorem two_pow_smul_levelForm (d : LowDatum D) (hT : IsStableLattice D.ρ d.lattice) (k : ℕ)
    (x y : Lat D d.lattice) :
    (2 ^ (k + 2) : ℕ) • levelForm d (k + 1) (toResidue D d.lattice (k + 1 + 3) x)
      (toResidue D d.lattice (k + 1 + 3) y) =
      Additive.ofMul (rootSystem D.L 2 ^
        (Local.betaFour D d.lattice (toResidue D d.lattice 2 x)
          (toResidue D d.lattice 2 y)).val) := by
  unfold levelForm
  rw [levelBeta_mk hT, betaFour_mk hT, ← ofMul_pow, pow_right_comm, rootSystem_pow_val,
    ZMod.val_natCast, toZModPow_val_mod (latticeValue hT x y) (k + 1 + 3) (by omega), Nat.mod_mod]

end B0198.Moment.Cube
