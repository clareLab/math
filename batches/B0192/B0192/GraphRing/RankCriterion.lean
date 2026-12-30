module

public import B0192.CrossedProduct.MatrixCriterion
public import B0192.GraphRing.FiniteReduction

public section

namespace B0192

universe u

open MulAction

theorem graphCombination_iff_subgroupTwist : GraphCombination.{u} ↔
    ∀ (G K : Type u) [Group G] [IsMulFG G] [DivisionRing K] (T : TreeAction G)
      (X : CrossedProduct K G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))),
      T.HasFiniteQuotient → IsLocallyIndicable G → (∀ v, X.IsHughesFree _ (i v)) →
        ∃ U : DivRep (X.treeRing T i), U.IsUniversal ∧
          ∀ H : Subgroup (⊤ : Subgroup G), H.FG → H ≠ ⊥ →
            ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (X.sub (H.map (⊤ : Subgroup G).subtype))),
              ∃ α : H →* Multiplicative ℤ, (∃ x, α x ≠ 1) ∧
                rightRank (A.map (X.subgroupTwist (X.treeRep T i U) α)) ≤
                  rightRank (A.map (X.subgroupMap (X.treeRep T i U) H)) := by
  rw [graphCombination_iff_finiteQuotient]
  constructor
  · intro h G K _ _ _ T X i ht hg hi
    obtain ⟨U, hu, hf⟩ := h G K T X i ht hg hi
    exact ⟨U, hu, ((X.isHughesFree_iff_subgroupTwist _).mp hf).2⟩
  · intro h G K _ _ _ T X i ht hg hi
    obtain ⟨U, hu, hf⟩ := h G K T X i ht hg hi
    exact ⟨U, hu, (X.isHughesFree_iff_subgroupTwist _).mpr
      ⟨X.isEpic_treeRep T i (fun v => (hi v).2.2.1) hu.2.1, hf⟩⟩

end B0192
