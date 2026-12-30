module

public import B0192.Complex.Theorems
public import B0192.CrossedProduct.FiniteRelations
public import B0192.Tree.TranslatedRelations

public section

namespace B0192

universe u

theorem hereditaryFiniteRelations : HereditaryFiniteRelations.{u} := by
  intro P G _ _ p hp
  constructor
  · intro hg F hf
    exact ⟨G, inferInstance, p, MonoidHom.id _, fun _ => rfl,
      fun _ hx => MonoidHom.mem_ker.mp (hf hx), hg⟩
  intro h L
  let A := L.comap p
  let f := (p.comp A.subtype).codRestrict L (fun x => x.2)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := hp x.val
    exact ⟨⟨y, show p y ∈ L from hy.symm ▸ x.2⟩, Subtype.ext hy⟩
  apply isHughesFreeEmbeddable_of_finite_relations f hs
  intro F hf
  let T := F.map (Function.Embedding.subtype (· ∈ A))
  have ht : (T : Set P) ⊆ p.ker := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp (hf hb)))
  obtain ⟨H, _, q, r, he, hk, hh⟩ := h T ht
  let B := L.comap r
  let g := (q.comp A.subtype).codRestrict B (fun x => show r (q x.val) ∈ L by
    rw [he]
    exact x.2)
  let t := (r.comp B.subtype).codRestrict L (fun y => y.2)
  refine ⟨B, inferInstance, g, t, fun x => Subtype.ext (he x.val), fun x hx => ?_, hh B⟩
  exact Subtype.ext (hk _ (Finset.mem_map.mpr ⟨x, hx, rfl⟩))

theorem finite_subset_normalClosure {P I : Type u} [Group P] (r : I → P)
    (F : Finset P) (h : (F : Set P) ⊆ Subgroup.normalClosure (Set.range r)) :
    ∃ T : Set I, T.Finite ∧ (F : Set P) ⊆ Subgroup.normalClosure (r '' T) := by
  choose t ht using fun a : F => mem_normalClosure_finite_image r (h a.2)
  refine ⟨⋃ a, (t a : Set I), Set.finite_iUnion (fun a => (t a).finite_toSet), ?_⟩
  intro x hx
  let a : F := ⟨x, hx⟩
  exact Subgroup.normalClosure_mono (Set.image_mono (Set.subset_iUnion _ a)) (ht a)

theorem infiniteComplexEmbedding : InfiniteComplexEmbedding.{u} := by
  intro X hn h x
  let L := X.loops Set.univ x
  apply isHereditarilyHughesFreeEmbeddable_of_injective L.subtype L.subtype_injective
  apply (hereditaryFiniteRelations _ _ (X.projection Set.univ) (X.projection_surjective _)).mpr
  intro F hf
  let r (a : X.D) := (X.boundary a).word
  have he : (X.projection Set.univ).ker = Subgroup.normalClosure (Set.range r) := by
    rw [PolygonalComplex.projection, QuotientGroup.ker_mk', PolygonalComplex.relations,
      Set.image_univ]
  rw [he] at hf
  obtain ⟨T, ht, hk⟩ := finite_subset_normalClosure r F hf
  obtain ⟨f, hf⟩ := PolygonalComplex.projection_factor (X := X) (Set.subset_univ T)
  refine ⟨X.Presentation T, inferInstance, X.projection T, f, hf, fun a ha => ?_,
    PolygonalComplex.presentation_embedding hn h T ht⟩
  exact (QuotientGroup.eq_one_iff _).mpr (hk ha)


end B0192
