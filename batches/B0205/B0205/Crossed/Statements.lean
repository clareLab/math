module

public import B0205.Statements.Main

@[expose] public noncomputable section

namespace B0205.Statements

open B0194 Filter Topology

universe u

def CrossedProductApproximation : Prop :=
  ∀ (G E R I : Type u) [Group G] [DivisionRing E] [Ring R] (C : CrossedProduct E G R)
    (l : Filter I) [l.NeBot] (P : FiniteQuotientFamily G I), P.Growing l →
    LocallyIndicable G ∧
    (∀ (D₁ D₂ : Type u) [DivisionRing D₁] [DivisionRing D₂] (φ₁ : R →+* D₁) (φ₂ : R →+* D₂),
      IsHughesFreeCP C D₁ φ₁ → IsHughesFreeCP C D₂ φ₂ →
        ∃! f : D₁ ≃+* D₂, f.toRingHom.comp φ₁ = φ₂) ∧
    (Nonempty (SylvesterRank R) →
      ∃ (D : Type u) (_ : DivisionRing D) (φ : R →+* D), IsHughesFreeCP C D φ) ∧
    ∀ (s : SylvesterRank R) (D : Type u) [DivisionRing D] (φ : R →+* D), IsHughesFreeCP C D φ →
      ∀ (m n : ℕ) (A : Mat R m n),
        Tendsto (fun i => s.rankOf (C.twistMatrix (leftAction (P.π i)) A) /
          Fintype.card (P.Q i)) l (𝓝 (rowRank (A.map φ) : ℝ))

def CrossedProductGreatestRank : Prop :=
  ∀ (G E R I : Type u) [Group G] [DivisionRing E] [Ring R] (C : CrossedProduct E G R)
    (l : Filter I) [l.NeBot] (P : FiniteQuotientFamily G I), P.Growing l →
    ∀ (p : ℕ) [Fact p.Prime] [CharP E p], (∀ᶠ i in l, IsPGroup p (P.π i).range) →
    ∀ (s : SylvesterRank R) (D : Type u) [DivisionRing D] (φ : R →+* D), IsHughesFreeCP C D φ →
      ∀ (m n : ℕ) (A : Mat R m n), s.rank A ≤ rowRank (A.map φ)

def PGroupTwistDomination : Prop :=
  ∀ (G E R X : Type u) [Group G] [DivisionRing E] [Ring R] [Fintype X] [Nonempty X]
    (C : CrossedProduct E G R) (p : ℕ) [Fact p.Prime] [CharP E p] (ρ : G →* Equiv.Perm X),
    IsPGroup p ρ.range → ∀ (s : SylvesterRank R) (m n : ℕ) (A : Mat R m n),
      s.rank A ≤ s.rankOf (C.twistMatrix ρ A) / Fintype.card X

def CrossedProductUniqueness : Prop :=
  ∀ (G E R : Type u) [Group G] [DivisionRing E] [Ring R] (C : CrossedProduct E G R),
    LocallyIndicable G →
    ∀ (D₁ D₂ : Type u) [DivisionRing D₁] [DivisionRing D₂] (φ₁ : R →+* D₁) (φ₂ : R →+* D₂),
      IsHughesFreeCP C D₁ φ₁ → IsHughesFreeCP C D₂ φ₂ →
        (∀ (m n : ℕ) (A : Mat R m n), rowRank (A.map φ₁) = rowRank (A.map φ₂)) ∧
        ∃! f : D₁ ≃+* D₂, f.toRingHom.comp φ₁ = φ₂

def CrossedProductExactTwist : Prop :=
  ∀ (G E R D X : Type u) [Group G] [DivisionRing E] [Ring R] [DivisionRing D] [Fintype X]
    (C : CrossedProduct E G R) (φ : R →+* D), LocallyIndicable G → IsHughesFreeCP C D φ →
    ∀ (ρ : G →* Equiv.Perm X) (m n : ℕ) (A : Mat R m n),
      rowRank ((C.twistMatrix ρ A).map φ) = Fintype.card X * rowRank (A.map φ)

end B0205.Statements
