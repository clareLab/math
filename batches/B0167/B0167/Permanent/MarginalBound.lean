module

public import B0167.Statements.Main

@[expose] public section

namespace B0167

open Finset Real

def RowEntropyPermanent : Prop :=
  ∀ (K : ℝ), 1 ≤ K → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 1 ≤ A i j ∧ A i j ≤ K) →
    ∀ ν : Equiv.Perm (Fin n) → ℝ, IsLaw ν →
      ∑ i, relEntropy (rowMarginal ν i) (rowMarginal (permanentLaw A) i) ≤
        (2 * K ^ 2 + 16 * log K + 4) * relEntropy ν (permanentLaw A)

def SiteEntropyColouring : Prop :=
  ∀ (K : ℝ), 1 ≤ K → ∀ (n s : ℕ) (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ),
    (∀ x a, 1 ≤ A x a ∧ A x a ≤ K) → ∀ (Q : Finset (Fin n)) (τ : Fin n → Fin s),
      let E := (colourings k).filter fun σ => ∀ x ∈ Q, σ x = τ x
      E.Nonempty → ∀ ν : (Fin n → Fin s) → ℝ, IsLaw ν → (∀ σ ∉ E, ν σ = 0) →
        ∑ x ∈ univ \ Q,
            relEntropy (siteMarginal ν x) (siteMarginal (condLaw (fieldLaw k A) E) x) ≤
          (2 * K ^ 2 + 16 * log K + 4) * relEntropy ν (condLaw (fieldLaw k A) E)

end B0167
