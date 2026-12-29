module

public import B0182.Statements.Main

@[expose] public section

namespace B0182

namespace Statements

open MeasureTheory

def AbramovPrimeField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), k ≤ p + 2 → ∀ (X : Type) [MeasurableSpace X]
    [AddAction (ℕ →₀ ZMod p) X] (μ : Measure X), IsSystem (ℕ →₀ ZMod p) μ →
      IsErgodicAction (ℕ →₀ ZMod p) μ → IsOfOrderAtMost (ℕ →₀ ZMod p) μ k →
        IsAbramov (ℕ →₀ ZMod p) μ k

def StrongInversePrimeField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k →
    (StrongInverse p k (fun n : ℕ => Fin n → ZMod p) ↔ k ≤ p + 2)

def AbramovBoundedExponent : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] [Countable Γ], (∃ m : ℕ, 0 < m ∧ ∀ g : Γ, m • g = 0) →
    ∀ k : ℕ, 2 ≤ k →
      ((∀ (X : Type) [MeasurableSpace X] [AddAction Γ X] (μ : Measure X), IsSystem Γ μ →
          IsErgodicAction Γ μ → IsOfOrderAtMost Γ μ k → IsAbramov Γ μ k) ↔
        ∀ p : ℕ, p.Prime → (primary Γ p).Infinite →
          ((p • ·) '' primary Γ p).Finite ∧ k ≤ p + 2)

def StrongInverseFamilies : Prop :=
  ∀ (m k : ℕ) [NeZero m], 2 ≤ k → ∀ {ι : Type} (G : ι → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)], (∀ i (g : G i), m • g = 0) →
      (StrongInverse m k G ↔ ∀ p : ℕ, p.Prime → p ∣ m →
        BddAbove (Set.range fun i => Nat.card ((p • ·) '' primary (G i) p)) ∧
          (p + 2 < k → BddAbove (Set.range fun i => Nat.card (primary (G i) p))))

def NonAbramovFactors : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e k : ℕ), (e = 1 ∧ p + 3 ≤ k) ∨ (2 ≤ e ∧ 2 ≤ k) →
    ∃ (X Y : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y)
      (_ : AddAction (ℕ →₀ ZMod (p ^ e)) X) (_ : AddAction (ℕ →₀ ZMod (p ^ e)) Y)
      (μ : Measure X) (ν : Measure Y) (π : Y → X),
      IsSystem (ℕ →₀ ZMod (p ^ e)) μ ∧ IsSystem (ℕ →₀ ZMod (p ^ e)) ν ∧
      IsErgodicAction (ℕ →₀ ZMod (p ^ e)) μ ∧ IsOfOrderAtMost (ℕ →₀ ZMod (p ^ e)) μ k ∧
      ¬ IsAbramov (ℕ →₀ ZMod (p ^ e)) μ k ∧
      IsErgodicAction (ℕ →₀ ZMod (p ^ e)) ν ∧ IsAbramov (ℕ →₀ ZMod (p ^ e)) ν k ∧
      Measurable π ∧ Measure.map π ν = μ ∧ ∀ (γ : ℕ →₀ ZMod (p ^ e)) y, π (γ +ᵥ y) = γ +ᵥ π y

def AbramovStrongInversePrimeRange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k →
    ((∀ (X : Type) [MeasurableSpace X] [AddAction (ℕ →₀ ZMod p) X] (μ : Measure X),
        IsCountablyGeneratedSystem (ℕ →₀ ZMod p) μ → IsErgodicAction (ℕ →₀ ZMod p) μ →
          IsOfOrderAtMost (ℕ →₀ ZMod p) μ k → IsAbramov (ℕ →₀ ZMod p) μ k) ↔ k ≤ p + 2) ∧
      (StrongInverse p k (fun n : ℕ => Fin n → ZMod p) ↔ k ≤ p + 2)

def StrongInverseTorsion : Prop :=
  ∀ (m k : ℕ) [NeZero m], 1 ≤ k →
    (StrongInverse m k (fun G : TorsionGroup m => G.carrier) ↔
      k = 1 ∨ (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → k ≤ p + 2))

def AbramovTorsion : Prop :=
  ∀ (m k : ℕ) [NeZero m], 1 ≤ k →
    ((∀ (X : Type) [MeasurableSpace X] [AddAction (ℕ →₀ ZMod m) X] (μ : Measure X),
        IsSystem (ℕ →₀ ZMod m) μ → IsErgodicAction (ℕ →₀ ZMod m) μ →
          IsOfOrderAtMost (ℕ →₀ ZMod m) μ k → IsAbramov (ℕ →₀ ZMod m) μ k) ↔
      k = 1 ∨ (Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → k ≤ p + 2))

end Statements

end B0182
