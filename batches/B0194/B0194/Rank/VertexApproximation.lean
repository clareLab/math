module

public import B0194.Rank.LocalTreeApproximation

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra

universe u

variable {F I : Type*} {G : Type u} [Group F] [Group G] {Q : I → Type*} [∀ i, Group (Q i)]
  {q : F →* G} {p : ∀ i, F →* Q i} {l : Filter I}

theorem mapDomain_comp_subtype {H : Type*} [Group H] (K : Subgroup F) (f : F →* H)
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ K) m n) :
    A.map (mapDomain (f.comp K.subtype)) = (A.map (mapDomain K.subtype)).map (mapDomain f) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply]
  induction A i j using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [mapDomain_add, hx, hy]
  | single t x => rw [mapDomain_single, mapDomain_single, mapDomain_single]; rfl

theorem ConvergesInRank.subgroup (h : ConvergesInRank q p l) (K : Subgroup F) :
    ConvergesInRank (q.comp K.subtype) (fun i => (p i).comp K.subtype) l := by
  intro m n A
  simp only [mapDomain_comp_subtype]
  exact h _ _ _

theorem comapInclusion_surjective (hq : Function.Surjective q) (H : Subgroup G) :
    Function.Surjective (comapInclusion q H) := by
  intro t
  obtain ⟨x, hx⟩ := hq t.val
  have hm : q x ∈ H := hx.symm ▸ t.property
  exact ⟨⟨x, hm⟩, Subtype.ext hx⟩

theorem agreesOnSubgroup_of_rankConvergence {ω : Ultrafilter I}
    (hq : Function.Surjective q) (hω : (ω : Filter I) ≤ l)
    (r : SylvesterRank (MonoidAlgebra ℂ G))
    (hr : ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n),
      Tendsto (fun i => vnRank (A.map (mapDomain (p i)))) ω (𝓝 (r.rank (A.map (mapDomain q)))))
    (H : Subgroup G)
    (hc : ConvergesInRank (q.comp (H.comap q).subtype)
      (fun i => (p i).comp (H.comap q).subtype) l) : AgreesOnSubgroup r H := by
  intro m n A
  let K := H.comap q
  let j := comapInclusion q H
  obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix (mapDomainRingHom ℂ j)
    (mapDomainRingHom_surjective (comapInclusion_surjective hq H)) A
  have he : (B.map (mapDomainRingHom ℂ j)).map (mapDomain H.subtype) =
      (B.map (mapDomain K.subtype)).map (mapDomain q) := by
    rw [← mapDomain_comp_subtype]
    refine Matrix.ext fun a b => ?_
    change mapDomain H.subtype (mapDomain j (B a b)) = mapDomain (q.comp K.subtype) (B a b)
    induction B a b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mapDomain_add, hx, hy]
    | single t x => rw [mapDomain_single, mapDomain_single, mapDomain_single]; rfl
  rw [← vnRank_map_hom H.subtype_injective, he]
  have ht := (hc m n B).mono_left hω
  simp only [mapDomain_comp_subtype] at ht
  exact tendsto_nhds_unique (hr m n _) ht

theorem MarkedConvergence.rankConvergence_iff_of_tree {T : TreeAction G}
    (h : MarkedConvergence q p l) (hq : Function.Surjective q)
    (hs : ∀ x y, T.graph.Adj x y → SelectionPreserved ((T.stab y).subgroupOf (T.stab x))) :
    ConvergesInRank q p l ↔ ∀ v, ConvergesInRank (q.comp ((T.stab v).comap q).subtype)
      (fun i => (p i).comp ((T.stab v).comap q).subtype) l := by
  refine ⟨fun hc _ => hc.subgroup _, fun hc m n A => ?_⟩
  rw [Filter.tendsto_iff_ultrafilter]
  intro ω hω
  have h' : MarkedConvergence q p (ω : Filter I) := fun g => (h g).filter_mono hω
  obtain ⟨r, hd, hr⟩ := h'.exists_rank hq
  have ha (v) := agreesOnSubgroup_of_rankConvergence hq hω r hr (T.stab v) (hc v)
  have he := le_antisymm (TreeAction.rank_le_of_agreesOnSubgroup hs r ha (A.map (mapDomain q)))
    (hd m n _)
  rw [← he]
  exact hr m n A

end B0194
