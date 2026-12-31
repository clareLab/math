module

public import B0198.RamifiedCharacters.Core.ExtendedCocycles

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

theorem quadraticCharacter_inertia (a : SquareClass D.F) {p : PrimeIdeal D.F} (hpS : p ∉ D.S)
    (even : Even (ord p (Quotient.out a))) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) : quadraticCharacter D.L a g = 1 := by
  have over := primeAbove_spec (L := D.L) p
  have odd : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h => hpS (D.dyadic p h)
  have fixed := unramified_square_root D.F D.L p (primeAbove D.L p) odd over.1 over.2
    (Quotient.out a) (even_iff_two_dvd.mp even) (squareRoot D.L a) (squareRoot_sq D.L a) g hg
  simp [quadraticCharacter, fixed]

theorem quadraticCharacter_selTau (a : SquareClass D.F) {p : PrimeIdeal D.F} (hpS : p ∉ D.S)
    (hodd : ¬ Even (ord p (Quotient.out a))) : quadraticCharacter D.L a (selTau D.L p) = -1 := by
  have odd : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h => hpS (D.dyadic p h)
  have moves := selTau_moves a hpS odd hodd
  simp [quadraticCharacter, moves]

theorem representative_inertia {d : LowDatum D} {k : ℕ} {a : SquareClass D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice k} (hθ : θ ∈ representatives d k a)
    {p : PrimeIdeal D.F} (hpS : p ∉ D.S) (even : Even (ord p (Quotient.out a)))
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) : θ g = 0 := by
  have odd : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h => hpS (D.dyadic p h)
  exact ((allowed_unramified d k a p odd hpS even _).1 (hθ.2.2 (.inl p))).2.2
    ⟨g, Ideal.inertia_le_stabilizer _ hg⟩ hg

theorem referenceClass_even (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) :
    Even (ord p (Quotient.out (referenceClass d))) := by
  by_contra h
  exact hp (hS.2.2 d ⟨fun h' => hp (hS.1 h'), h⟩)

theorem extendedCocycle_inertia (hS : IsEnlargedSet D (enlargedSet D)) {d : LowDatum D}
    (hd : HasReferencePair d) {a : SquareClass D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hθ : θ ∈ representatives d 2 a)
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) {p : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) (even : Even (ord p (Quotient.out a))) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) : extendedCocycle d a θ g = 0 := by
  have hpS : p ∉ D.S := fun h => hp (hS.1 h)
  have e₀ := referenceClass_even hS d hp
  have hθg := representative_inertia hθ hpS even hg
  have hcg := representative_inertia (referenceCocycle_spec hd).1 hpS e₀ hg
  have h₁ := quadraticCharacter_inertia a hpS even hg
  have h₂ := quadraticCharacter_inertia (referenceClass d) hpS e₀ hg
  apply Prod.ext
  · apply scaleResidue_injective 1 1
    rw [extendedCocycle_fst hd hcol]
    show referenceDifference d a θ g = scaleResidue D d.lattice 1 1 0
    rw [scaleResidue_zero]
    unfold referenceDifference
    rw [hθg, hcg, smul_zero, sub_zero]
  · show referenceSign d a g = 0
    unfold referenceSign
    rw [h₁, h₂, ite_eq_left rfl]

theorem extendedCocycle_selTau (hS : IsEnlargedSet D (enlargedSet D)) {d : LowDatum D}
    (hd : HasReferencePair d) {a : SquareClass D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) {p : PrimeIdeal D.F}
    (hp : p ∉ enlargedSet D) (hodd : ¬ Even (ord p (Quotient.out a))) :
    extendedCocycle d a θ (selTau D.L p) = (inertiaLabel d 2 θ p, 1) := by
  have hpS : p ∉ D.S := fun h => hp (hS.1 h)
  have odd : (2 : 𝓞 D.F) ∉ p.asIdeal := fun h => hpS (D.dyadic p h)
  have e₀ := referenceClass_even hS d hp
  have hτ := selTau_mem_inertia a hpS odd hodd
  have hcτ := representative_inertia (referenceCocycle_spec hd).1 hpS e₀ hτ
  have h₁ := quadraticCharacter_selTau a hpS hodd
  have h₂ := quadraticCharacter_inertia (referenceClass d) hpS e₀ hτ
  apply Prod.ext
  · apply scaleResidue_injective 1 1
    rw [extendedCocycle_fst hd hcol]
    show referenceDifference d a θ (selTau D.L p) =
      scaleResidue D d.lattice 1 1 (inertiaLabel d 2 θ p)
    unfold referenceDifference
    rw [hcτ, smul_zero, sub_zero]
    have h₀ : residueMap D d.lattice 2 1 (θ (selTau D.L p)) = 0 := by
      rw [hcol]
      exact column_selTau d a hpS odd hodd
    obtain ⟨x, hx⟩ := mem_range_scaleResidue 1 1 h₀
    obtain ⟨y, rfl⟩ := exists_toResidue 1 x
    rw [scaleResidue_toResidue_two, pow_one] at hx
    obtain ⟨y', e₁, e₂⟩ := Classical.epsilon_spec (p := fun s => ∃ y : Lat D d.lattice,
      θ (selTau D.L p) = toResidue D d.lattice 2 (2 • y) ∧ s = toResidue D d.lattice 1 y)
      ⟨_, y, hx.symm, rfl⟩
    have hl : inertiaLabel d 2 θ p = toResidue D d.lattice 1 y' := e₂
    rw [hl, scaleResidue_toResidue_two, pow_one, ← e₁]
  · show referenceSign d a (selTau D.L p) = 1
    unfold referenceSign
    rw [h₁, h₂, ite_eq_right units_neg_one_ne_one]

theorem isFull_iff_extendedCocycle (hS : IsEnlargedSet D (enlargedSet D)) {d : LowDatum D}
    (hd : HasReferencePair d) {X : ℕ} {a : SquareClass D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hcol : ∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) :
    IsFull d 2 X a θ ↔ AddSubgroup.closure {m | ∃ p ∈ largePrimes D X a, ∃ g : Gal(D.L/D.F),
      m = extendedAction d g (extendedCocycle d a θ (selTau D.L p))} = ⊤ := by
  have key : ∀ p ∈ largePrimes D X a,
      extendedCocycle d a θ (selTau D.L p) = (inertiaLabel d 2 θ p, 1) :=
    fun p hp => extendedCocycle_selTau hS hd hcol hp.1.1 hp.1.2
  have hset : {m : Residue D d.lattice 1 × ZMod 2 | ∃ p ∈ largePrimes D X a,
      ∃ g : Gal(D.L/D.F), m = (residueAction D d.lattice 1 g (inertiaLabel d 2 θ p) +
        d.column g, 1)} = {m | ∃ p ∈ largePrimes D X a, ∃ g : Gal(D.L/D.F),
      m = extendedAction d g (extendedCocycle d a θ (selTau D.L p))} := by
    ext m
    constructor
    · rintro ⟨p, hp, g, rfl⟩
      exact ⟨p, hp, g, by rw [key p hp]; simp [extendedAction]⟩
    · rintro ⟨p, hp, g, rfl⟩
      exact ⟨p, hp, g, by rw [key p hp]; simp [extendedAction]⟩
  unfold IsFull
  rw [hset]

end B0198.Moment
