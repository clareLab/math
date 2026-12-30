module

public import B0192.Complex.Theorems
public import B0192.Criteria.RelatorDerivative
public import B0192.Criteria.DerivativeRestriction
public import B0192.Criteria.Fox.Theorems

public section

namespace B0192

open MonoidAlgebra

universe u

namespace PolygonalComplex

variable {X : PolygonalComplex.{u}}

theorem exists_projection_delete_disk (U : Set X.D) {d : X.D} (hd : d ∈ U) :
    let T := U \ {d}
    ∃ q : X.Presentation T →* X.Presentation U, Function.Surjective q ∧
      (∀ a, q (X.projection T a) = X.projection U a) ∧
        q.ker = Subgroup.normalClosure {X.projection T (X.boundary d).word} := by
  intro T
  let w := X.projection T (X.boundary d).word
  let N := Subgroup.normalClosure {w}
  let p := QuotientGroup.mk' N
  obtain ⟨q, hq⟩ := projection_factor (X := X) (show T ⊆ U from Set.sdiff_subset)
  refine ⟨q, ?_, hq, le_antisymm ?_ ?_⟩
  · intro y
    obtain ⟨a, rfl⟩ := X.projection_surjective U y
    exact ⟨_, hq a⟩
  · obtain ⟨r, hr⟩ := projection_lift (X := X) (S := U) (p.comp (X.projection T)) (by
      intro i hi
      rw [MonoidHom.comp_apply]
      by_cases he : i = d
      · subst i
        exact (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.subset_normalClosure (Set.mem_singleton w))
      rw [projection_boundary (show i ∈ T from ⟨hi, he⟩), map_one])
    intro y hy
    obtain ⟨a, rfl⟩ := X.projection_surjective T y
    rw [MonoidHom.mem_ker, hq] at hy
    apply (QuotientGroup.eq_one_iff _).mp
    change (p.comp (X.projection T)) a = 1
    rw [← hr, hy, map_one]
  apply Subgroup.normalClosure_le_normal
  rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, hq]
  exact projection_boundary hd

theorem exists_derivative_delete_disk (k : Type u) [Field k]
    (hn : X.HasNoProperPowers) (h : X.IsReducible)
    (U : Set X.D) (hs : U.Finite) (hu : U.Nonempty) :
    ∃ d ∈ U, ∃ e : X.E, (∀ a ∈ U \ {d}, e ∉ (X.boundary a).edges) ∧
      ∃ q : X.Presentation (U \ {d}) →* X.Presentation U,
        (∀ x, q (X.projection (U \ {d}) x) = X.projection U x) ∧
        Function.Injective (q.comp (X.edgeSubgroup (U \ {d}) e).subtype) ∧
        ∃ D : X.Presentation (U \ {d}) → MonoidAlgebra k (X.Presentation U),
          (∀ a b, D (a * b) = D a + of k _ (q a) * D b) ∧
            D (X.projection (U \ {d}) (X.boundary d).word) ≠ 0 := by
  obtain ⟨d, hd, e, _, he, hw⟩ := h U hu
  let T := U \ {d}
  let w := X.projection T (X.boundary d).word
  let A := X.edgeSubgroup T e
  let t := X.projection T (FreeGroup.of e)
  obtain ⟨q, hq, hq', hk⟩ := exists_projection_delete_disk (X := X) U hd
  refine ⟨d, hd, e, he, q, hq', ?_⟩
  have hp := hn.nonpower (S := T) d (fun hd => hd.2 rfl)
  have hl (a : A) : ¬ IsConj w a.val := by
    intro hc
    obtain ⟨y, p, r, hr, hy⟩ := exists_conjugate_path he (X.boundary d) a hc
    exact hw y p r hr hy
  have hf := isHNN_of_avoids he
  by_cases hb : ∃ b : Subgroup.zpowers t, IsConj w b.val
  · obtain ⟨b, hb⟩ := hb
    exact hf.derivative_of_conjugate q hk hp k (b := b) hb
  have ht := presentation_embedding hn (fun S _ => h S) T hs.sdiff
  have hg := presentation_embedding hn (fun S _ => h S) U hs
  exact hf.derivative_of_mixed q hk hp k (ht A).1 (ht _).1 hq
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hg ⊤)).1 hl
    (fun b hb' => hb ⟨b, hb'⟩)

theorem exists_derivative_of_reducible (k : Type u) [Field k]
    (hn : X.HasNoProperPowers) (h : X.IsReducible)
    (U : Set X.D) (hs : U.Finite) (S : Finset X.D) (hS : S.Nonempty) (hu : ↑S ⊆ U) :
    ∃ j ∈ S, ∃ d : FreeGroup X.E → MonoidAlgebra k (X.Presentation U),
      (∀ a b, d (a * b) = d a + of k _ (X.projection U a) * d b) ∧
        d (X.boundary j).word ≠ 0 ∧ ∀ i ∈ S, i ≠ j → d (X.boundary i).word = 0 := by
  classical
  obtain ⟨a, ha⟩ := hS
  obtain ⟨d, hd, e, he, q, hq, hi, D, hD, hn'⟩ :=
    exists_derivative_delete_disk k hn h U hs ⟨a, hu ha⟩
  let T := U \ {d}
  by_cases hm : d ∈ S
  · refine ⟨d, hm, D ∘ X.projection T, ?_, hn', ?_⟩
    · intro x y
      simp only [Function.comp_apply, map_mul, hD]
      rw [show q (X.projection T x) = X.projection U x from hq x]
    intro i hi' hne
    have h0 : D 1 = 0 := by simpa only [one_mul, map_one, left_eq_add] using hD 1 1
    rw [Function.comp_apply, projection_boundary (show i ∈ T from ⟨hu hi', hne⟩), h0]
  have ht : ↑S ⊆ T := fun i hi' => ⟨hu hi', fun h' => hm ((Set.mem_singleton_iff.mp h') ▸ hi')⟩
  obtain ⟨j, hj, d', hd', hn'', hz⟩ :=
    exists_derivative_of_reducible k hn h T hs.sdiff S ⟨a, ha⟩ ht
  have hw (i) (hi' : i ∈ S) := word_mem_of_avoids (X.boundary i) (he i (ht hi'))
  obtain ⟨f, hf, hf', hh⟩ := exists_derivative_of_injective (X.edgeSubgroup T e)
    (X.projection T) q hi d' hd' (X.boundary j).word hn'' e
    (fun _ hi' => edge_mem T hi') (hw j hj)
  refine ⟨j, hj, f, ?_, hf', fun i hi' hne => hh _ (hw i hi') (hz i hi' hne)⟩
  intro x y
  rw [hf, show q (X.projection T x) = X.projection U x from hq x]
termination_by hs.toFinset.card
decreasing_by
  apply Finset.card_lt_card
  apply Set.Finite.toFinset_ssubset_toFinset.mpr
  exact ⟨Set.sdiff_subset, fun h => (h hd).2 rfl⟩

end PolygonalComplex

theorem complexCoherence : ComplexCoherence.{u} := by
  intro X _ h hn x H k _
  let r (a : X.D) := (X.boundary a).word
  have he : (X.projection Set.univ).ker = Subgroup.normalClosure (Set.range r) := by
    rw [PolygonalComplex.projection, QuotientGroup.ker_mk', PolygonalComplex.relations,
      Set.image_univ]
  have hg := PolygonalComplex.presentation_embedding hn (fun S _ => h S)
    Set.univ Set.finite_univ
  have hh := foxDerivativeCoherence X.E X.D _ k (X.projection Set.univ) r
    (X.projection_surjective _) he
    (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hg ⊤))
    (fun S hS => PolygonalComplex.exists_derivative_of_reducible k hn h Set.univ
      Set.finite_univ S hS (Set.subset_univ _)) (X.loops Set.univ x)
  exact isCoherent_groupAlgebra_of_left k (isLeftCoherent_groupAlgebra_subgroup H hh.1)


end B0192
