module

public import B0205.Statements.Main

@[expose] public noncomputable section

namespace B0205

open B0194 Filter Topology
open scoped Classical

universe u v

namespace Statements

def PermutationApproximation : Prop :=
  ∀ (G E I : Type u) [Group G] [DivisionRing E] (l : Filter I) [l.NeBot] (X : I → Type u)
    [∀ i, MulAction G (X i)] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)],
    StabilizerGrowth G X l →
    LocallyIndicable G ∧ UniqueHughesFree E G ∧
      ∀ (D : Type v) [DivisionRing D] (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
        ∀ (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n),
          Tendsto (fun i => permRank (X i) A) l (𝓝 (rowRank (A.map φ) : ℝ))

def UniformPermutationApproximation : Prop :=
  ∀ (G I : Type u) [Group G] (l : Filter I) (X : I → Type u)
    [∀ i, MulAction G (X i)] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)],
    StabilizerGrowth G X l → ∀ (T : Finset G) (m n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in l,
      ∀ (E : Type u) (D : Type v) [DivisionRing E] [DivisionRing D]
        (φ : MonoidAlgebra E G →+* D), IsHughesFree E G D φ →
        ∀ A : Mat (MonoidAlgebra E G) m n, (∀ j k, (A j k).coeff.support ⊆ T) →
          |permRank (X i) A - rowRank (A.map φ)| ≤ ε

def CofinalStabilizerGrowth : Prop :=
  ∀ (G I : Type u) [Group G] (l : Filter I) (X : I → Type u) [∀ i, MulAction G (X i)]
    [∀ i, Fintype (X i)], LocallyIndicable G →
    (∀ K : Subgroup G, K.FG → IsSeparableSubgroup K) →
    (∀ N : Subgroup G, N.Normal → N.FiniteIndex →
      Tendsto (fun i => ((Finset.univ.filter fun x : X i =>
        MulAction.stabilizer G x ≤ N).card : ℝ) / Fintype.card (X i)) l (𝓝 1)) →
    StabilizerGrowth G X l

def CosetStabilizerGrowth : Prop :=
  ∀ (G I : Type u) [Group G] (l : Filter I) (V : I → Subgroup G) [∀ i, (V i).FiniteIndex],
    LocallyIndicable G → (∀ K : Subgroup G, K.FG → IsSeparableSubgroup K) →
    (∀ N : Subgroup G, N.Normal → N.FiniteIndex → ∀ᶠ i in l, V i ≤ N) →
    @StabilizerGrowth G I _ (fun i => G ⧸ V i) (fun _ => inferInstance)
      (fun i => (V i).fintypeQuotientOfFiniteIndex) l

def FarberNecessity : Prop :=
  (∀ (G E X : Type u) [Group G] [DivisionRing E] [MulAction G X] [Fintype X]
    (g : G), permRank X (minusOne (E := E) g) ≤ 1 - (orbitCount X g : ℝ) / Fintype.card X) ∧
  (∀ (G E I : Type u) (D : Type v) [Group G] [DivisionRing E] [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D), Function.Injective φ →
    ∀ (l : Filter I) (X : I → Type u) [∀ i, MulAction G (X i)] [∀ i, Fintype (X i)]
      (g : G), g ≠ 1 →
      Tendsto (fun i => permRank (X i) (minusOne (E := E) g)) l
        (𝓝 (rowRank ((minusOne (E := E) g).map φ) : ℝ)) →
      Tendsto (fun i => (orbitCount (X i) g : ℝ) / Fintype.card (X i)) l (𝓝 0) ∧
      Tendsto (fun i => (fixedCount (X i) g : ℝ) / Fintype.card (X i)) l (𝓝 0)) ∧
  (∀ (G I : Type u) [Group G], IsTorsionFree G →
    ∀ (l : Filter I) (X : I → Type u) [∀ i, MulAction G (X i)] [∀ i, Fintype (X i)],
      (∀ g : G, g ≠ 1 →
        Tendsto (fun i => (orbitCount (X i) g : ℝ) / Fintype.card (X i)) l (𝓝 0)) ↔
      (∀ g : G, g ≠ 1 →
        Tendsto (fun i => (fixedCount (X i) g : ℝ) / Fintype.card (X i)) l (𝓝 0)))

end Statements

end B0205
