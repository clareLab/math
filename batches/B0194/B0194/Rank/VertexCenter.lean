module

public import B0194.Rank.CutProjection
public import B0194.Rank.CenterDenominator
public import B0194.Rank.VertexRankGroup

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace
open scoped InnerProductSpace Classical

variable {ι κ G V : Type*} [Group G] [MulAction G V] [Fintype ι] [Fintype κ]
  (L : AddSubgroup (L2 G))

def ContainsCenterRanks (H : Subgroup G) : Prop :=
  ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ H) m n),
    induceCenter H.subtype_injective (centerRank A) ∈ L

theorem centerDim_mem_of_finite_columns (label : ι → V)
    (hd : ∀ i, ContainsCenterRanks L (MulAction.stabilizer G (label i)))
    (X : Submodule ℂ (L2 (ι × G))) (hc : IsClosed (X : Set (L2 (ι × G))))
    (hi : IsRightInvariant X)
    (hs : ∀ v, ∀ x ∈ X, l2Select {p : ι × G | p.2⁻¹ • label p.1 = v} x ∈ X)
    (T : L2 (κ × G) →L[ℂ] L2 (ι × G)) (ht : CommutesWithRightTranslations T)
    (hf : ∀ j, (Function.support (T (lp.single 2 (j, 1) 1) : ι × G → ℂ)).Finite)
    (he : T.range.topologicalClosure = X) : centerDim X ∈ L := by
  let C := OrbitCoordinates.ofLabel G label
  rw [C.centerDim_eq X hc hi hs]
  refine L.sum_mem fun a _ => ?_
  have hh : ContainsCenterRanks L (C.H a) := by
    obtain ⟨i, hi'⟩ := OrbitCoordinates.ofLabel_representative (G := G) label a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi']
    exact hd i
  obtain ⟨J, _, A, ha⟩ := exists_matrix_fibre_range (fun i => C.e ⟨a, i⟩) (C.t a)
    (orbitEmbedding_injective C.r C.e C.t a) (fun _ _ => rfl) T ht hf (by
      rw [he, range_orbitEmbedding C.r C.e C.t label C.disjoint C.transport]
      exact hs _)
  rw [he] at ha
  rw [← ha, centerDim_closure]
  change induceCenter (C.H a).subtype_injective (centerRank A) ∈ L
  rw [← centerRank_reindex_rows A (Fintype.equivFin _).symm,
    ← centerRank_reindex _ (Fintype.equivFin _).symm]
  exact hh _ _ _

variable {T : TreeAction G} {ρ ε : Type*} [Fintype ρ] [Fintype ε] {row : ρ → T.V}
  {loc : κ → T.V} {edge : ε → T.V × T.V} {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}

theorem IsIncidence.centerRank_mem_of_finite_edges (h : IsIncidence T row loc edge M)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e))
    (h1 : centerTrace (lp.single 2 (1 : G) (1 : ℂ)) ∈ L)
    (hv : ∀ v, ContainsCenterRanks L (T.stab v))
    (he : ∀ H : Subgroup G, Finite H → ContainsCenterRanks L H) :
    centerRank M ∈ L := by
  have hm := h.isIncidenceOperator
  have ha := hm.admissible
  obtain ⟨hc, hi⟩ := (TreeAction.isInvariantSpace_iff _).mp ha.1
  obtain ⟨hc', hi'⟩ := (TreeAction.isInvariantSpace_iff _).mp ha.2.1
  let D := cutDomain T edge (convolveCLM M).ker
  let P := D.topologicalClosure.starProjection
  have hp : CommutesWithRightTranslations P := starProjection_commutes _ hi.closure
  have hs := @finite_support_cutProjection _ _ T κ ε _ edge
    (Classical.typeDecidableEq _) h.1 hf (convolveCLM M).ker
  have hd (i) : ContainsCenterRanks L (MulAction.stabilizer G (T.position loc edge i)) := by
    rcases i with j | j
    · have eq : MulAction.stabilizer G (T.position loc edge (Sum.inl j)) = T.stab (loc j) := by
        ext g
        exact ⟨fun h => TreeAction.Position.vertex.inj (T := T) h,
          fun h => congrArg (TreeAction.Position.vertex (T := T)) h⟩
      rw [eq]
      exact hv _
    · let a : T.Edge := ⟨edge j, h.1 j⟩
      have hh : MulAction.stabilizer G (T.position loc edge (Sum.inr j)) ≤ T.edgeStab a :=
        fun g hg => TreeAction.fixes_endpoints (T := T) (h.1 j) (g := g) hg
      have := hf a
      exact he _ (Finite.of_injective (Subgroup.inclusion hh) (Subgroup.inclusion_injective hh))
  rw [centerRank_cut h]
  refine L.add_mem (L.sub_mem (L.nsmul_mem h1 _) ?_) ?_
  · exact centerDim_mem_of_finite_columns L (T.position loc edge) hd _ hc hi hm.select_position
      P hp hs (range_closure_projection hc)
  · refine centerDim_mem_of_finite_columns L row (fun i => hv (row i)) _ hc' hi'
      hm.vertex_projection (convolveCLM M ∘L P) ((convolveCLM_commutes _).comp hp)
      (fun i => finite_support_convolveCLM _ _ (hs i)) ?_
    exact congrArg Submodule.topologicalClosure (range_comp_projection _ hc)

theorem centerRank_mem_of_finite_edges (T : TreeAction G)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e))
    (h1 : centerTrace (lp.single 2 (1 : G) (1 : ℂ)) ∈ L)
    (hv : ∀ v, ContainsCenterRanks L (T.stab v))
    (he : ∀ H : Subgroup G, Finite H → ContainsCenterRanks L H)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) : centerRank A ∈ L := by
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  have h := (isIncidence_linearMatrix T o A).centerRank_mem_of_finite_edges L hf h1 hv he
  rw [centerRank_linearMatrix] at h
  simpa only [add_sub_cancel_right] using L.sub_mem h
    (L.nsmul_mem h1 (Fintype.card (LinearAux T o A)))

theorem centerValuedAtiyah_finite_edges (T : TreeAction G)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e))
    (hv : ∀ v, CenterValuedAtiyah ⊤ (T.stab v)) : CenterValuedAtiyah ⊤ G := by
  rw [centerValuedAtiyah_iff]
  intro m n A
  exact centerRank_mem_of_finite_edges _ T hf (centerTrace_one_mem ⊤)
    (fun v _ _ B => induceCenter_mem _ ((hv v).centerRank_mem B))
    (fun H _ _ _ B => induceCenter_mem _ (discreteCenterRanks_finite.1.centerRank_mem B)) _

end B0194
