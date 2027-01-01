module

public import B0198.Moment.Local.ResidueLaws
public import B0198.RamifiedCharacters.Arithmetic.NormalizedIsotropy
public import B0198.RamifiedCharacters.Arithmetic.IsotropyTransfer

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment

variable {D : Datum} {T : Set (Space D.n)}

theorem normalScale_property (hT : IsStableLattice D.ρ T) :
    normalScale D T ≠ 0 ∧ (∀ x ∈ T, ∀ y ∈ T, ‖normalScale D T * D.β x y‖ ≤ 1) ∧
    (∃ x ∈ T, ∃ y ∈ T, normalScale D T * D.β x y = 1) ∧
    ∀ v : Place D.F, IsOld D.S v → ∀ (ψ : decomposition D.L v →* ℤˣ)
      (u w : B0198.Twists.cocycles (localTwist D.L D.ρ v ψ)), (∀ d, u.1 d ∈ T) →
      (∀ d, w.1 d ∈ T) → Submodule.Quotient.mk u ∈ D.C v ψ →
      Submodule.Quotient.mk w ∈ D.C v ψ →
      ∀ k : ℕ, 0 < k → ∃ b : decomposition D.L v → ZMod (2 ^ k), IsLocallyConstant b ∧
        ∀ g h, B0198.Twists.reduction k (normalScale D T * D.β (u.1 g)
          (localTwist D.L D.ρ v ψ g (w.1 h))) =
          b g + PadicInt.toZModPow k (B0198.Twists.cyclotomic D.L g.val) * b h - b (g * h) :=
  Classical.epsilon_spec (B0198.RamifiedCharacters.normalized_isotropy D.F D.L D.n D.ρ D.S
    D.C D.β D.ne D.iso T hT)

theorem lattice_integral (hT : IsStableLattice D.ρ T) {x y : Space D.n} (hx : x ∈ Lat D T)
    (hy : y ∈ Lat D T) : ‖normalScale D T * D.β x y‖ ≤ 1 := by
  have base := (normalScale_property hT).2.1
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

noncomputable def latticeValue (hT : IsStableLattice D.ρ T) (x y : Lat D T) : ℤ_[2] :=
  ⟨normalScale D T * D.β x y, lattice_integral hT x.2 y.2⟩

theorem latticeValue_coe (hT : IsStableLattice D.ρ T) (x y : Lat D T) :
    (latticeValue hT x y : ℚ_[2]) = normalScale D T * D.β x y := rfl

theorem latticeValue_add_left (hT : IsStableLattice D.ρ T) (x x' y : Lat D T) :
    latticeValue hT (x + x') y = latticeValue hT x y + latticeValue hT x' y := by
  apply PadicInt.ext
  simp only [PadicInt.coe_add, latticeValue_coe, AddSubgroup.coe_add, map_add,
    LinearMap.add_apply, mul_add]

theorem latticeValue_add_right (hT : IsStableLattice D.ρ T) (x y y' : Lat D T) :
    latticeValue hT x (y + y') = latticeValue hT x y + latticeValue hT x y' := by
  apply PadicInt.ext
  simp only [PadicInt.coe_add, latticeValue_coe, AddSubgroup.coe_add, map_add, mul_add]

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
  rw [key, map_add, map_mul, map_pow, map_ofNat]
  have z2 : (2 : ZMod (2 ^ k)) ^ k = 0 := by
    rw [show (2 : ZMod (2 ^ k)) = ((2 : ℕ) : ZMod (2 ^ k)) by norm_cast, ← Nat.cast_pow,
      ZMod.natCast_self]
  rw [z2, zero_mul, add_zero]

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
  rw [key, map_add, map_mul, map_pow, map_ofNat]
  have z2 : (2 : ZMod (2 ^ k)) ^ k = 0 := by
    rw [show (2 : ZMod (2 ^ k)) = ((2 : ℕ) : ZMod (2 ^ k)) by norm_cast, ← Nat.cast_pow,
      ZMod.natCast_self]
  rw [z2, zero_mul, add_zero]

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
  rw [latticeValue_scaled_left hT x x₁ y₁ hx, latticeValue_scaled_right hT x y y₁ hy]

end B0198.Moment.Local
