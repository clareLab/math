module

public import B0193.Arithmetic.FiniteUnramified
public import B0193.Arithmetic.InfiniteUnramified

public section

namespace B0193

theorem ordinary_unramified : Statements.OrdinaryUnramified := by
  intro K L _ _ _ _ _ _
  rw [← finite_unramified K L, ← infinite_unramified K L]
  exact ⟨fun h => ⟨fun g hg => h g (.inl hg), fun g hg => h g (.inr hg)⟩,
    fun h g hg => Or.elim hg (h.1 g) (h.2 g)⟩

end B0193
