module

public import B0194.Rank.StrongAtiyah
public import B0194.Rank.AmenableSubgroup

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra

universe u v w z

variable {G : Type u} [Group G]

theorem MaximalComplexRank.of_coamenable (K : Subgroup G) (hk : IsCoamenable K)
    (h : MaximalComplexRank K) : MaximalComplexRank G := by
  intro s hd m n X
  have he := h (s.comap (mapDomainRingHom ℂ K.subtype)) (by
    intro m n A
    change vnRank A ≤ _
    rw [← vnRank_map_hom K.subtype_injective A]
    exact hd _ _ _)
  obtain ⟨A, rfl⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) X
  refine relativelyMaximal_of_isCoamenable K hk ⊤ (s.comap (toComplexHom ⊤ G))
    (fun _ _ Y => hd _ _ (Y.map (toComplex ⊤))) ?_ m n A
  intro m n B
  have hh : (B.map (mapDomain K.subtype)).map (toComplex ⊤) =
      (B.map (toComplex ⊤)).map (mapDomain K.subtype) :=
    Matrix.ext fun i j => toComplex_mapDomain ⊤ (B i j)
  change s.rank ((B.map (mapDomain K.subtype)).map (toComplex ⊤)) =
    vnRank ((B.map (mapDomain K.subtype)).map (toComplex ⊤))
  rw [hh, vnRank_map_hom K.subtype_injective]
  exact he _ _ _

theorem maximalPreimages_extensionClosed :
    ExtensionClosed.{u} (fun H _ => IsAmenable H) (fun H _ => MaximalPreimages H) := by
  intro G _ K _ h ha F _ f hf
  let g := (QuotientGroup.mk' K).comp f
  have he : g.ker = K.comap f := by
    ext x
    exact QuotientGroup.eq_one_iff _
  have hh := isCoamenable_ker_of_isAmenable g (ha.subgroup g.range)
  rw [he] at hh
  exact MaximalComplexRank.of_coamenable _ hh
    (h _ (comapInclusion f K) (locallyIndicable_comap_kernel f hf K))

theorem ClassLPlus.maximalPreimages (h : ClassLPlus G) : MaximalPreimages G :=
  h (fun H _ => MaximalPreimages H)
    (fun _ _ _ _ e h' => h'.of_injective (f := e.symm.toMonoidHom) e.symm.injective)
    (fun _ _ h' => h'.maximalPreimages)
    (fun _ _ K h' => h'.of_injective K.subtype_injective)
    maximalPreimages_unionClosed maximalPreimages_treeClosed maximalPreimages_extensionClosed

theorem MaximalPreimages.tendsto (h : MaximalPreimages G)
    {F : Type v} [Group F] {I : Type w} {Q : I → Type z} [∀ j, Group (Q j)]
    {q : F →* G} {p : ∀ j, F →* Q j} {l : Filter I} (hc : MarkedConvergence q p l)
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ F) m n) :
    Tendsto (fun j => vnRank (A.map (mapDomain (p j)))) l
      (𝓝 (vnRank (A.map (mapDomain q)))) := by
  have he : MarkedConvergence q.rangeRestrict p l := by
    intro x
    filter_upwards [hc x] with j hj
    exact hj.trans ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩
  rw [← vnRank_rangeRestrict]
  exact he.tendsto_of_maximal q.rangeRestrict_surjective
    (h.of_injective q.range.subtype_injective).maximal A

theorem ClassLPlus.markedApproximation (h : ClassLPlus G) {r : ℕ} (q : FreeGroup (Fin r) →* G) :
    MarkedApproximation q := by
  intro N _ hN m n A
  have he : MarkedConvergence q (fun j => QuotientGroup.mk' (N j)) atTop := by
    intro g
    filter_upwards [hN g] with j hj
    exact (QuotientGroup.eq_one_iff g).trans hj
  exact h.maximalPreimages.tendsto he A

end B0194
