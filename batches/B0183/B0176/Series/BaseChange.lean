module

public import B0176.Series.ConstantTermDescent

@[expose] public section

noncomputable section

namespace B0176

universe u v w

namespace Series

variable {k : Type u} [Field k] {K : Type v} [Field K] {X : Type w} {a b : ℕ}

theorem innerRank_algebraic [Algebra k K] [Algebra.IsAlgebraic k K] (A : Mat (Series k X) a b) :
    innerRank A = innerRank (A.map (map (algebraMap k K))) := by
  refine le_antisymm ?_ (innerRank_map_le (mapRingHom (algebraMap k K)) A)
  obtain ⟨P, Q, hPQ, hinj⟩ := exists_eq_mul_injective (A.map (map (algebraMap k K)))
  obtain ⟨E, _, hE⟩ := exists_field_for_constants (k := k) P hinj
  have he : (A.map (map (algebraMap k E))).map (map (algebraMap E K)) = P * Q := by
    rw [← hPQ]
    ext i j w
    exact (IsScalarTower.algebraMap_apply k E K _).symm
  exact (innerRank_finite_extension (K := E) A).trans_le
    (innerRank_le_of_constants (algebraMap E K) _ P Q he hE)

theorem innerRank_extension (φ : k →+* K) (A : Mat (Series k X) a b) :
    innerRank A = innerRank (A.map (map φ)) :=
  innerRank_of_algebraicClosure φ A (innerRank_algebraic A)

end Series

theorem fieldExtensionRank : FieldExtensionRank.{u, v, w} :=
  fun _ _ _ _ φ _ _ _ A => (Series.innerRank_extension φ A).le

theorem seriesBaseChange : Statements.SeriesBaseChange.{u, v, w} :=
  seriesBaseChange_of fieldExtensionRank

end B0176
