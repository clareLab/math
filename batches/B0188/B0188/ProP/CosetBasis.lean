module

public import B0188.ProP.CosetDescent
public import B0188.ProP.ColumnSpace
public import B0188.ProP.CosetFactorization
public import B0188.ProP.FiniteQuotient

@[expose] public section

open B0176 B0183

namespace B0188

universe u v

def CosetBasis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G], IsProPGroup p G →
    TopologicallyGeneratedByFiniteSet G → TorsionFreeGroup G →
    ∀ (H : Subgroup G) [CompactSpace H], IsOpen (H : Set G) → FreeByPadicIntegers p H →
    ∀ (e : Fin H.index ≃ G ⧸ H) (k : Type u) [Field k] [CharP k p],
    HasIntegralApproximation H k →
    ∀ {a c : ℕ} (A : Mat (completedGroupAlgebra G k) a c) (B),
      IsCosetRestriction H e A B →
      ∀ P : Mat (completedGroupAlgebra H k) (a * H.index) (innerRank B),
      (∃ Q : Mat (completedGroupAlgebra H k) (innerRank B) (c * H.index), B = P * Q) →
      (∀ n, Function.Injective (fun X : Mat (completedGroupAlgebra H k) (innerRank B) n =>
        P * X)) →
      (∀ (T : Mat (completedGroupAlgebra H k) (a * H.index) (innerRank B))
        (V : Mat (completedGroupAlgebra H k) (innerRank B) (c * H.index)), B = T * V →
        ∃ F : Mat (completedGroupAlgebra H k) (innerRank B) (innerRank B), T = P * F) →
      ∀ U : OpenNormalSubgroup G, U.toSubgroup ≤ H → (∀ x : G, x ^ p ∈ U → x ∈ H) →
      ∃ (m : ℕ) (D : Mat (completedGroupAlgebra G k) a m)
        (J : Mat (completedGroupAlgebra H k) (innerRank B) (m * H.index)),
        m * H.index ≤ innerRank B ∧ IsCosetRestriction H e D (P * J) ∧
        ∃ Y : Mat (MonoidAlgebra k (GroupQuotient (subgroupIntersection H U)))
          (m * H.index) (innerRank B),
          J.map (quotientEvaluation k (subgroupIntersection H U)) * Y = 1

theorem cosetRankInequality_of_cosetBasis (hr : ResidualFreeByPadicRank.{u, v})
    (hd : CosetBasis.{u, v}) : CosetRankInequality.{u, v} := by
  intro p _ G _ _ _ _ _ hg hf ht H _ ho hb e k _ _ a c A B hB
  have hh := IsProPGroup.subgroup H hg
  have ha : HasIntegralApproximation H k := hr p H hh (hf.open_subgroup H ho) hb k
  let ch := (IsProPGroup.separatingChain_of_finite_generation hg hf).some
  obtain ⟨P, Q, hq, hi, hm⟩ :=
    HasIntegralApproximation.exists_greatest_leftFactor hh (ch.subgroupChain H) ha B
  obtain ⟨U, hu, hp⟩ := ht.exists_openNormalSubgroup ch H ho p (Fact.out : p.Prime).pos
  obtain ⟨m, D, J, he, hD, Y, hy⟩ :=
    hd p G hg hf ht H ho hb e k ha A B hB P ⟨Q, hq⟩ hi hm U hu hp
  obtain ⟨L, hl⟩ := exists_mul_one_of_quotient hh J _ Y hy
  have heq : B = P * J * (L * Q) := hq.trans (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc J, hl, Matrix.one_mul])
  obtain ⟨X, hx⟩ := exists_mul_of_cosetRestriction H ho e ch A B D _ hB hD (L * Q) heq
  exact (Nat.mul_le_mul_right _ (innerRank_le_of_eq_mul D X hx)).trans he

theorem virtualApproximation_of_cosetBasis (hr : ResidualFreeByPadicRank.{u, v})
    (hd : CosetBasis.{u, v}) : Statements.VirtualApproximation.{u, v} :=
  virtualApproximation_of_cosetRankInequality hr (cosetRankInequality_of_cosetBasis hr hd)

end B0188
