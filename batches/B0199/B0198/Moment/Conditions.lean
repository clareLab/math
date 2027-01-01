module

public import B0198.Moment.Defs

@[expose] public section

namespace B0198.Moment.Main

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

def LocalColumnLaws : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (k : ℕ), 1 ≤ k → ∀ a : SquareClass D.F,
    (∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ D.S →
      Even (ord p (Quotient.out a)) →
      ∀ x : decomposition D.L (.inl p) → Residue D d.lattice k,
        x ∈ localAllowed d k a (.inl p) ↔ IsLocallyConstant x ∧
          (∀ g h, x (g * h) = x g + twistedAction D d.lattice k a g.1 (x h)) ∧
          ∀ g : decomposition D.L (.inl p),
            g.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) → x g = 0) ∧
    (∀ v : Place D.F,
      (∀ x ∈ localAllowed d (k + 1) a v,
        (fun g => residueMap D d.lattice (k + 1) k (x g)) ∈ localAllowed d k a v) ∧
      ∀ x ∈ localAllowed d k a v, ∃ y ∈ localAllowed d (k + 1) a v,
        ∀ g, residueMap D d.lattice (k + 1) k (y g) = x g) ∧
    (∀ (v : Place D.F) (m : ℕ) (x : decomposition D.L v → Residue D d.lattice k),
      x ∈ localAllowed d k a v ↔
        (fun g => scaleResidue D d.lattice k m (x g)) ∈ localAllowed d (k + m) a v) ∧
    (∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ D.S →
      Even (ord p (Quotient.out a)) →
      (∀ x ∈ localAllowed d k a (.inl p), ∃ u : decomposition D.L (.inl p) → Space D.n,
        Continuous u ∧
        (∀ g h, u (g * h) =
          u g + B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 (u h)) ∧
        (∀ g : decomposition D.L (.inl p),
          g.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) → u g = 0) ∧
        ∃ hu : ∀ g, u g ∈ Lat D d.lattice, ∀ g, x g = toResidue D d.lattice k ⟨u g, hu g⟩) ∧
      ∀ u w : decomposition D.L (.inl p) → Space D.n, Continuous u → Continuous w →
        (∀ g h, u (g * h) =
          u g + B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 (u h)) →
        (∀ g h, w (g * h) =
          w g + B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 (w h)) →
        (∀ g, u g ∈ Lat D d.lattice) → (∀ g, w g ∈ Lat D d.lattice) →
        (∀ g : decomposition D.L (.inl p),
          g.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) → u g = 0 ∧ w g = 0) →
        ∀ h : selPhi D.L p ∈ decomposition D.L (.inl p),
          u ⟨selPhi D.L p, h⟩ - w ⟨selPhi D.L p, h⟩ ∈ scaled D d.lattice k →
          ∀ g, u g - w g ∈ scaled D d.lattice k) ∧
    ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ D.S →
      ¬ Even (ord p (Quotient.out a)) →
      ∀ x : decomposition D.L (.inl p) → Residue D d.lattice k,
        x ∈ localAllowed d k a (.inl p) ↔ ∃ w : Space D.n, (2 : ℚ_[2]) • w ∈ Lat D d.lattice ∧
          ∃ hw : ∀ g : decomposition D.L (.inl p),
            B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g.1 w - w ∈ Lat D d.lattice,
          ∀ g, x g = toResidue D d.lattice k ⟨_, hw g⟩

end B0198.Moment.Main
