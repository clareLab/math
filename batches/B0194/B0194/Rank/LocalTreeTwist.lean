module

public import B0194.Rank.OrbitTwistBound
public import B0194.Rank.TwistedRank

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type u} [Group G] {T : TreeAction G}
  {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)

theorem Twists.comp_injective {H : Type u} [Group H] {i : H →* G} (h : Twists π)
    (hi : Function.Injective i) : Twists (π.comp i) := by
  intro m n A
  rw [twist_eq_twistOf, ← vnRank_map_hom hi, ← twistOf_mapDomain, vnRank_twistOf π h,
    vnRank_map_hom hi]

variable (hl : ∀ v, (∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
    (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) ∨
    ∀ w, T.graph.Adj v w → T.stab v ≤ T.stab w)
  (hv : ∀ v, Twists (π.comp (T.stab v).subtype))

include hl hv

theorem IsIncidence.le_vnRank_twistOf {ρ ε : Type u} {κ : Type}
    [Fintype ρ] [Fintype κ] [Fintype ε] {row : ρ → T.V} {loc : κ → T.V}
    {edge : ε → T.V × T.V} {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}
    (hm : IsIncidence T row loc edge M) : d * vnRank M ≤ vnRank (twistOf π M) := by
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have hc (a : C.A) : Twists (π.comp (C.H a).subtype) := by
    have ha : ∃ v, C.H a ≤ T.stab v := by
      obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
      unfold OrbitCoordinates.H
      rw [show C.r a = _ from hi]
      rcases i with j | j
      · exact ⟨loc j, fun _ hg => TreeAction.Position.vertex.inj (T := T) hg⟩
      · exact ⟨(edge j).1, fun g hg => (TreeAction.fixes_endpoints
          (T := T) (hm.1 j) (g := g) hg).1⟩
    obtain ⟨v, h⟩ := ha
    exact Twists.comp_injective (π.comp (T.stab v).subtype) (i := Subgroup.inclusion h)
      (hv v) (Subgroup.inclusion_injective h)
  have hr (b : R.A) : Twists (π.comp (R.H b).subtype) := hv (R.r b)
  have he : ∀ i, T.position loc edge (sumProduct κ ε d i).1 =
      T.position (fun j : κ × Fin d => loc j.1) (fun j : ε × Fin d => edge j.1) i := by
    rintro (i | j) <;> rfl
  have ha := reindex_attainsMinimum (label := fun p => T.position loc edge p.1)
    (sumProduct κ ε d) he (hm.twist π) (C.prod d) (R.prod d)
  refine C.le_vnRank_twistOf π R hc hr M ?_ hm.isIncidenceOperator.respectsStabilizers ha
  intro a b u hu hn
  rcases hl (R.r b) with h | h
  · exact Or.inl h
  right
  have hp := hm.isIncidenceOperator.incidentPosition_of_block C R a b u hn
  have ht : (C.inclusion a u hu).range = ⊤ := by
    rcases TreeAction.inclusion_range_of_incidentPosition C R a b u hu hp with ht | ⟨w, hw, ht⟩
    · exact ht
    rw [ht]
    exact top_unique fun g _ => h w hw g.property
  exact MonoidHom.range_eq_top.mp ht

theorem TreeAction.twists_of_stabilizers : Twists π := by
  intro m n A
  refine le_antisymm (vnRank_twist_le_of_local π (T := T) ?_ A) ?_
  · intro v
    rcases hl v with h | h
    · exact Or.inl h
    refine Or.inr ⟨fun w hw => ?_, hv v⟩
    have he : (T.stab w).subgroupOf (T.stab v) = ⊤ :=
      top_unique fun g _ => h w hw g.property
    rw [he]
    exact HasCoamenableSeries.top
  classical
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  have h := (isIncidence_linearMatrix T o A).le_vnRank_twistOf π hl hv
  rw [vnRank_linearMatrix, vnRank_twistOf_linearMatrix, mul_add] at h
  exact le_of_add_le_add_right h

omit hl hv in
theorem TreeAction.twists_of_local_stabilizers
    (hs : ∀ v, ∀ S : Finset (T.stab v), ∃ L : Subgroup (T.stab v),
      (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) : Twists π :=
  twists_of_stabilizers π (T := T) (fun v => Or.inl (hs v))
    (fun v => twists_of_local_virtuallyLocallyIndicable (hs v) _)

end B0194
