module

public import B0194.Rank.CenterSupport
public import B0194.Rank.FiniteEdges

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

variable {G : Type*} [Group G] {T : TreeAction G} {ρ κ ε : Type*}
  {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
  {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}

theorem IsIncidence.position_center (h : IsIncidence T row loc edge M)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e)) (hd : ∀ v, DiscreteCenterRanks (T.stab v))
    (i : κ ⊕ ε) : DiscreteCenterRanks (MulAction.stabilizer G (T.position loc edge i)) := by
  rcases i with j | j
  · have he : MulAction.stabilizer G (T.position loc edge (Sum.inl j)) = T.stab (loc j) := by
      ext g
      exact ⟨fun h => TreeAction.Position.vertex.inj (T := T) h,
        fun h => congrArg (TreeAction.Position.vertex (T := T)) h⟩
    rw [he]
    exact hd _
  · let e : T.Edge := ⟨edge j, h.1 j⟩
    have hh : MulAction.stabilizer G (T.position loc edge (Sum.inr j)) ≤ T.edgeStab e :=
      fun g hg => TreeAction.fixes_endpoints (T := T) (h.1 j) (g := g) hg
    have := hf e
    have := Finite.of_injective (Subgroup.inclusion hh) (Subgroup.inclusion_injective hh)
    exact discreteCenterRanks_finite

variable [Fintype ρ] [Fintype κ] [Fintype ε]

theorem IsIncidence.centerRank_mem (h : IsIncidence T row loc edge M)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e)) (hd : ∀ v, DiscreteCenterRanks (T.stab v)) :
    centerRank M ∈ centerTraceGroup ⊤ G := by
  have hm := h.isIncidenceOperator
  have ha := hm.admissible
  obtain ⟨hc, hi⟩ := (TreeAction.isInvariantSpace_iff _).mp ha.1
  obtain ⟨hc', hi'⟩ := (TreeAction.isInvariantSpace_iff _).mp ha.2.1
  have hx := dense_finite_support_cutDomain (κ := κ) h.1 hf (convolveCLM M).ker
  rw [centerRank_cut h]
  refine AddSubgroup.add_mem _ (AddSubgroup.sub_mem _
    (AddSubgroup.nsmul_mem _ (centerTrace_one_mem ⊤) _) ?_) ?_
  · exact centerDim_mem_of_orbits (T.position loc edge) (h.position_center hf hd)
      _ hc hi hx hm.select_position
  · exact centerDim_mem_of_orbits row (fun i => hd (row i)) _ hc' hi'
      (hx.map (convolveCLM M) (finite_support_convolveCLM M)) hm.vertex_projection

theorem centerValuedAtiyah_of_finite_edges (T : TreeAction G)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e)) (hd : ∀ v, DiscreteCenterRanks (T.stab v)) :
    CenterValuedAtiyah ⊤ G := by
  classical
  rw [centerValuedAtiyah_iff]
  intro m n A
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  have h := (isIncidence_linearMatrix T o (A.map (toComplex ⊤))).centerRank_mem hf hd
  rw [centerRank_linearMatrix] at h
  simpa only [add_sub_cancel_right] using (centerTraceGroup ⊤ G).sub_mem h
    ((centerTraceGroup ⊤ G).nsmul_mem (centerTrace_one_mem ⊤)
      (Fintype.card (LinearAux T o (A.map (toComplex ⊤)))))

theorem centerValuedAtiyah_of_finite_stabilizers (T : TreeAction G)
    (hf : ∀ v, Finite (T.stab v)) : CenterValuedAtiyah ⊤ G := by
  refine centerValuedAtiyah_of_finite_edges T ?_ (fun v => ?_)
  · intro e
    have := hf e.1.1
    have he : T.edgeStab e ≤ T.stab e.1.1 := inf_le_left
    exact Finite.of_injective (Subgroup.inclusion he) (Subgroup.inclusion_injective he)
  · have := hf v
    exact discreteCenterRanks_finite

end B0194
