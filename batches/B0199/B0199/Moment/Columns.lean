module

public import B0199.Moment.Defs

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

def LevelColumnsP : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (k : ℕ), 1 ≤ k → ∀ χ : PChar D.p D.F D.L,
    (∀ q : PrimeIdeal D.F, q ∉ D.S → ¬ ramifiedAt D.p D.L χ q →
      ∀ x : decomposition D.L (.inl q) → Residue D d.lattice k,
        x ∈ localAllowed D d.lattice k χ (.inl q) ↔
          IsLocallyConstant x ∧
          (∀ g h, x (g * h) = x g + twistedAct D d.lattice k χ g.1 (x h)) ∧
          ∀ g : decomposition D.L (.inl q), g.1 ∈ (primeAbove D.L q).inertia Gal(D.L/D.F) →
            x g = 0) ∧
    (∀ v : Place D.F,
      (∀ x ∈ localAllowed D d.lattice (k + 1) χ v,
        (fun g => residueMap D d.lattice (Nat.le_succ k) (x g)) ∈
          localAllowed D d.lattice k χ v) ∧
      ∀ x ∈ localAllowed D d.lattice k χ v, ∃ y ∈ localAllowed D d.lattice (k + 1) χ v,
        ∀ g, residueMap D d.lattice (Nat.le_succ k) (y g) = x g) ∧
    (∀ (v : Place D.F) (a : ℕ) (x : decomposition D.L v → Residue D d.lattice k),
      x ∈ localAllowed D d.lattice k χ v ↔
        (fun g => scaleResidue D d.lattice a k (x g)) ∈ localAllowed D d.lattice (k + a) χ v) ∧
    (∀ q : PrimeIdeal D.F, q ∉ D.S → ¬ ramifiedAt D.p D.L χ q →
      ∀ x ∈ localAllowed D d.lattice k χ (.inl q), ∀ y ∈ localAllowed D d.lattice k χ (.inl q),
        ∀ φ ∈ frobLifts D q, ∀ hφ : φ ∈ decomposition D.L (.inl q),
          x ⟨φ, hφ⟩ = y ⟨φ, hφ⟩ → x = y) ∧
    ∀ q : PrimeIdeal D.F, q ∉ D.S → ramifiedAt D.p D.L χ q →
      ∀ x : decomposition D.L (.inl q) → Residue D d.lattice k,
        x ∈ localAllowed D d.lattice k χ (.inl q) ↔
          ∃ w : SpaceP D.p D.n, lam D w ∈ Lat D d.lattice ∧
            ∃ hw : ∀ g : decomposition D.L (.inl q),
                twistP D.p D.ρ D.Z χ.1 g w - w ∈ Lat D d.lattice,
              ∀ g, x g = Submodule.Quotient.mk (p := lamLat D d.lattice k) ⟨_, hw g⟩

end B0199.Moment.Main
