module

public import B0192.Complex.Subtree
public import B0192.Complex.FreeProduct
public import B0192.Complex.Power.Theorems
public import B0192.Complex.FundamentalGroup

public section

namespace B0192

universe u

namespace PolygonalComplex

variable {X : PolygonalComplex.{u}}

theorem empty_embedding (X : PolygonalComplex.{u}) :
    IsHereditarilyHughesFreeEmbeddable (X.Presentation ∅) := by
  obtain ⟨r, hr⟩ := projection_lift (X := X) (S := ∅) (MonoidHom.id _) (by simp)
  have he : Function.LeftInverse (X.projection ∅) r := by
    intro g
    obtain ⟨a, rfl⟩ := X.projection_surjective ∅ g
    rw [hr]
    rfl
  exact isHereditarilyHughesFreeEmbeddable_of_injective r he.injective
    (isHereditarilyHughesFreeEmbeddable_freeGroup _)

theorem presentation_embedding (hn : X.HasNoProperPowers)
    (h : ∀ S : Set X.D, S.Finite → S.Nonempty → ∃ d ∈ S, ∃ e ∈ (X.boundary d).edges,
      (∀ a ∈ S \ {d}, e ∉ (X.boundary a).edges) ∧
      ∀ (y : X.V) (p : X.Path (X.start d) y) (q : X.Path y y), e ∉ q.edges →
        X.projection (S \ {d}) (X.boundary d).word ≠
          X.projection (S \ {d}) (p.word * q.word * p.word⁻¹))
    (U : Set X.D) (hs : U.Finite) : IsHereditarilyHughesFreeEmbeddable (X.Presentation U) := by
  classical
  rcases U.eq_empty_or_nonempty with hU | hU
  · subst U
    exact X.empty_embedding
  · obtain ⟨d, hd, e, _, he, hw⟩ := h U hs hU
    let T := U \ {d}
    have hf : T.Finite := hs.sdiff
    have hh := presentation_embedding hn h T hf
    have hl (b : X.edgeSubgroup T e) :
        ¬ IsConj (X.projection T (X.boundary d).word) b.val := by
      intro hc
      obtain ⟨y, p, q, hq, hk⟩ := exists_conjugate_path he (X.boundary d) b hc
      exact hw y p q hq hk
    have hp := hn.nonpower (S := T) d (fun hd => hd.2 rfl)
    have hr := (isHNN_of_avoids he).quotient_of_nonpower hh hl hp
    obtain ⟨f⟩ := X.exists_equiv_delete_disk T d
    have heq : insert d T = U := Set.insert_sdiff_self_of_mem hd
    rw [← heq]
    exact isHereditarilyHughesFreeEmbeddable_of_mulEquiv f hr
termination_by hs.toFinset.card
decreasing_by
  apply Finset.card_lt_card
  apply Set.Finite.toFinset_ssubset_toFinset.mpr
  exact ⟨Set.sdiff_subset, fun h => (h hd).2 rfl⟩

end PolygonalComplex

theorem complexEmbedding : ComplexEmbedding.{u} := by
  intro X _ h hn x
  let L := X.loops Set.univ x
  exact isHereditarilyHughesFreeEmbeddable_of_injective L.subtype L.subtype_injective
    (PolygonalComplex.presentation_embedding hn (fun S _ => h S) Set.univ Set.finite_univ)


end B0192
