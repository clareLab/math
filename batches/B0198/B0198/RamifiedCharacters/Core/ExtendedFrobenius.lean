module

public import B0198.RamifiedCharacters.Core.ExtendedInertia

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters
open scoped Pointwise

variable {D : Datum}

open scoped Classical in
theorem sign_eq_quadraticCharacter (a : SquareClass D.F) (g : Gal(D.L/D.F)) :
    (if g (squareRoot D.L a) = squareRoot D.L a then (1 : ℚ_[2]) else -1) =
      (((quadraticCharacter D.L a g : ℤˣ) : ℤ) : ℚ_[2]) := by
  change _ = (((if g (squareRoot D.L a) = squareRoot D.L a then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) :
    ℚ_[2])
  split_ifs <;> simp

theorem twist_inertia_apply (a : SquareClass D.F) {p : PrimeIdeal D.F} (hpS : p ∉ D.S)
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) (w : Space D.n) :
    B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g w =
      (((quadraticCharacter D.L a g : ℤˣ) : ℤ) : ℚ_[2]) • w := by
  have over := primeAbove_spec (L := D.L) p
  rw [quadraticCharacter_smul, sign_eq_quadraticCharacter, LinearMap.smul_apply,
    D.unram p hpS _ over.1 over.2 g hg, one_apply_eq_self]

theorem representative_inertia_eq {d : LowDatum D} {k : ℕ} {a : SquareClass D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice k} (hθ : θ ∈ representatives d k a)
    {p : PrimeIdeal D.F} (hpS : p ∉ D.S) (hodd : ¬ Even (ord p (Quotient.out a)))
    {g g' : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F))
    (hg' : g' ∈ (primeAbove D.L p).inertia Gal(D.L/D.F))
    (hχ : quadraticCharacter D.L a g = quadraticCharacter D.L a g') : θ g = θ g' := by
  have odd : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h => hpS (D.dyadic p h)
  obtain ⟨w, -, hw, hx⟩ := (allowed_ramified d k a p odd hpS hodd _).1 (hθ.2.2 (.inl p))
  have e := hx ⟨g, Ideal.inertia_le_stabilizer _ hg⟩
  have e' := hx ⟨g', Ideal.inertia_le_stabilizer _ hg'⟩
  change θ g = _ at e
  change θ g' = _ at e'
  rw [e, e']
  congr 1
  apply Subtype.ext
  show B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g w - w =
    B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g' w - w
  rw [twist_inertia_apply a hpS hg, twist_inertia_apply a hpS hg', hχ]

theorem extendedCocycle_inertia_eq (hS : IsEnlargedSet D (enlargedSet D)) {d : LowDatum D}
    (hd : HasReferencePair d) {a : SquareClass D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives d 2 a)
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) {p : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) (hodd : ¬ Even (ord p (Quotient.out a)))
    {g g' : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F))
    (hg' : g' ∈ (primeAbove D.L p).inertia Gal(D.L/D.F))
    (hχ : quadraticCharacter D.L a g = quadraticCharacter D.L a g') :
    extendedCocycle d a θ g = extendedCocycle d a θ g' := by
  have hpS : p ∉ D.S := fun h => hp (hS.1 h)
  have e₀ := referenceClass_even hS d hp
  have hc := (referenceCocycle_spec hd).1
  have h₀ := quadraticCharacter_inertia (referenceClass d) hpS e₀ hg
  have h₀' := quadraticCharacter_inertia (referenceClass d) hpS e₀ hg'
  apply Prod.ext
  · apply scaleResidue_injective 1 1
    rw [extendedCocycle_fst hd hcol, extendedCocycle_fst hd hcol]
    unfold referenceDifference
    rw [representative_inertia hc hpS e₀ hg, representative_inertia hc hpS e₀ hg', smul_zero,
      smul_zero, representative_inertia_eq hθ hpS hodd hg hg' hχ]
  · show referenceSign d a g = referenceSign d a g'
    unfold referenceSign
    rw [hχ, h₀, h₀']

theorem conj_mem_inertia {p : PrimeIdeal D.F} {φ τ : Gal(D.L/D.F)}
    (hφ : φ ∈ decomposition D.L (.inl p)) (hτ : τ ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) :
    φ * τ * φ⁻¹ ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) := by
  have e := Ideal.inertia_smul (M := Gal(D.L/D.F)) φ (primeAbove D.L p)
  rw [MulAction.mem_stabilizer_iff.mp hφ] at e
  rw [e]
  exact Subgroup.mem_map.mpr ⟨τ, hτ, by simp⟩

theorem extendedCocycle_selTau_fixed (hS : IsEnlargedSet D (enlargedSet D)) {d : LowDatum D}
    (hd : HasReferencePair d) {a : SquareClass D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives d 2 a)
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) {p : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) (hodd : ¬ Even (ord p (Quotient.out a))) :
    extendedAction d (selPhi D.L p) (extendedCocycle d a θ (selTau D.L p)) =
      extendedCocycle d a θ (selTau D.L p) := by
  have hT := lattice_stable d
  have hpS : p ∉ D.S := fun h => hp (hS.1 h)
  have odd : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h => hpS (D.dyadic p h)
  set φ := selPhi D.L p
  set τ := selTau D.L p
  have hτ : τ ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) := selTau_mem_inertia a hpS odd hodd
  have hφ : φ ∈ decomposition D.L (.inl p) := (selPhi_spec p).2
  have hconj := conj_mem_inertia hφ hτ
  have hχ : quadraticCharacter D.L a (φ * τ * φ⁻¹) = quadraticCharacter D.L a τ := by
    rw [map_mul, map_mul, map_inv, mul_comm (quadraticCharacter D.L a φ), mul_assoc,
      mul_inv_cancel, mul_one]
  have hτres := inertia_le_fixingSubgroup hT hS.1 hp hτ
  have h₁ : extendedCocycle d a θ 1 = 0 := by
    have e := extendedCocycle_mul hd hθ hcol 1 1
    rw [mul_one, (extendedAction_laws d).1] at e
    simpa using e
  have h₂ : extendedCocycle d a θ φ + extendedAction d φ (extendedCocycle d a θ φ⁻¹) = 0 := by
    rw [← extendedCocycle_mul hd hθ hcol, mul_inv_cancel, h₁]
  have h₃ : extendedCocycle d a θ (φ * τ * φ⁻¹) =
      extendedAction d φ (extendedCocycle d a θ τ) := by
    rw [extendedCocycle_mul hd hθ hcol, extendedCocycle_mul hd hθ hcol φ τ,
      (extendedAction_laws d).2.1, extendedAction_trivial d hτres, add_right_comm, h₂, zero_add]
  rw [← h₃]
  exact extendedCocycle_inertia_eq hS hd hθ hcol hp hodd hconj hτ hχ

end B0198.Moment
