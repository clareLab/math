module

public import B0194.Rank.SeparableMinimum
public import B0194.Rank.FiniteEdges
public import B0194.Groups.TorsionFree

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

universe u

variable {G L : Type u} [Group G] [Group L] {d : ℕ}

namespace OrbitCoordinates

variable {V V' : Type*} [MulAction G V] [MulAction G V']
  {ι ρ : Type u} {label : ι → V} {row : ρ → V'}
  (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  (f : G →* L) (hc : ∀ a, Function.Injective (f.comp (C.H a).subtype))
  (hr : ∀ b, Function.Injective (f.comp (R.H b).subtype))

theorem total_sourceSelection_le (W : C.Family) (t : ℝ) :
    C.total (C.sourceSelection f hc W t) ≤ C.targetTotal f hc W t := by
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← dim_induced (hc a) (C.sourceSelection f hc W t a)]
  exact isDimension.mono (induced_restrictedSpace_le _ _)

theorem total_sourceSelection_eq (W : C.Family)
    (hs : ∀ a, W a = ⊤ ∨ IsSeparableSubgroup (f.comp (C.H a).subtype).range)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    C.total (C.sourceSelection f hc W t) = C.targetTotal f hc W t := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← dim_induced (hc a) (C.sourceSelection f hc W t a)]
  exact congrArg dim (selection_target (hc a) (W a) (hs a) ht)

include hc hr in
theorem denominator_of_separable [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra ℂ G))
    (hm : RespectsStabilizers label row (convolveCLM M)) (hd : RankDenominator L d) (hp : 0 < d)
    (W : C.Family) (Y : R.Family) (h : C.MapsTo R (convolveCLM M) W Y)
    (he : vnRank M = (Fintype.card ι : ℝ) - C.total W + R.total Y)
    (hs : ∀ a, W a = ⊤ ∨ IsSeparableSubgroup (f.comp (C.H a).subtype).range) :
    ∃ z : ℤ, (d : ℝ) * vnRank M = z := by
  obtain ⟨t, ht, hu⟩ := C.exists_targetSelection R f hc hr hd hp W Y
  have ha := C.mapsTo_sourceSelection R f hc hr M h hs ht
  have hl := C.rank_le R _ (convolveCLM_commutes M) hm ha
  rw [C.total_sourceSelection_eq f hc W hs ht, ← opRange_eq_range, ← vnRank_eq_vnDim] at hl
  have hr' := R.total_sourceSelection_le f hr Y t
  have he' : vnRank M = (Fintype.card ι : ℝ) - C.targetTotal f hc W t +
      R.targetTotal f hr Y t := by linarith
  obtain ⟨x, hx⟩ := C.targetTotal_denominator f hc W t hd hp
  obtain ⟨y, hy⟩ := R.targetTotal_denominator f hr Y t hd hp
  refine ⟨(d : ℤ) * Fintype.card ι - x + y, ?_⟩
  rw [he', mul_add, mul_sub, hx, hy]
  push_cast
  rfl

end OrbitCoordinates

variable {T : TreeAction G} {ρ ε : Type u} {κ : Type} [Fintype ρ] [Fintype ε] [Fintype κ]
  {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
  {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}

omit [Fintype κ] [Fintype ε] in
theorem local_orbit_top (C : OrbitCoordinates G (T.position loc edge)) (W : C.Family)
    (hl : ∀ x : L2 ((κ ⊕ ε) × G), (∀ j g, (x : _ → ℂ) (Sum.inr j, g) = 0) →
      x ∈ (C.assemble W).1) (a : C.A) {v : T.V} (hv : C.r a = .vertex v) :
    W a = ⊤ := by
  apply top_unique
  intro x _
  have hx : l2Extend _ (orbitEmbedding_injective C.r C.e C.t a) x ∈ (C.assemble W).1 := by
    refine hl _ fun j g => l2Extend_apply_of_not_mem _ _ _ _ ?_
    intro p he
    have hh : (Sum.inr j, g) ∈ Set.range (orbitEmbedding C.r C.e C.t a) := ⟨p, he⟩
    rw [range_orbitEmbedding C.r C.e C.t _ C.disjoint C.transport] at hh
    change g⁻¹ • T.position loc edge (Sum.inr j) = C.r a at hh
    rw [hv] at hh
    exact nomatch hh
  have he := (C.mem_assemble W _).mp hx a 1
  rwa [orbitRestriction_one, l2Restrict_l2Extend] at he

theorem IsIncidence.rank_of_separable (hm : IsIncidence T row loc edge M)
    (f : G →* L) (hd : RankDenominator L d) (hp : 0 < d)
    (hf : ∀ v, Function.Injective (f.comp (T.stab v).subtype))
    (hs : ∀ e : T.Edge, IsSeparableSubgroup ((T.edgeStab e).map f)) :
    ∃ z : ℤ, (d : ℝ) * vnRank M = z := by
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have ho := hm.isIncidenceOperator
  have ha := ho.admissible
  let X : InvariantSubspace (κ ⊕ ε) G := ⟨_, (TreeAction.isInvariantSpace_iff _).mp ha.1⟩
  let Z : InvariantSubspace ρ G := ⟨_, (TreeAction.isInvariantSpace_iff _).mp ha.2.1⟩
  obtain ⟨W, hw⟩ := C.exists_assemble X ho.select_position
  obtain ⟨Y, hy⟩ := R.exists_assemble Z ho.vertex_projection
  have hsub (a : C.A) : ∃ v, C.H a ≤ T.stab v := by
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi]
    rcases i with j | j
    · exact ⟨loc j, fun _ hg => TreeAction.Position.vertex.inj (T := T) hg⟩
    · exact ⟨(edge j).1, fun g hg => (TreeAction.fixes_endpoints (T := T) (hm.1 j) (g := g) hg).1⟩
  have hc (a : C.A) : Function.Injective (f.comp (C.H a).subtype) := by
    obtain ⟨v, h⟩ := hsub a
    exact (hf v).comp (Subgroup.inclusion_injective h)
  refine C.denominator_of_separable R f hc (fun b => hf (R.r b)) M ho.respectsStabilizers
    hd hp W Y (C.mapsTo_of_assemble R _ ?_) ?_ ?_
  · rw [hw, hy]
    exact ha.2.2.2.2.2
  · rw [C.total_eq, R.total_eq, hw, hy, vnRank_eq_vnDim, opRange_eq_range]
    exact ho.rank_eq
  · intro a
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    rcases i with j | j
    · left
      apply local_orbit_top C W _ a (v := loc j) hi
      rw [hw]
      exact ha.2.2.1
    right
    let e : T.Edge := ⟨edge j, hm.1 j⟩
    have he : C.H a = T.edgeStab e := by
      unfold OrbitCoordinates.H
      rw [show C.r a = _ from hi]
      ext g
      constructor
      · exact fun hg => TreeAction.fixes_endpoints (T := T) (hm.1 j) (g := g) hg
      · rintro ⟨hg, hg'⟩
        change g • (edge j).1 = (edge j).1 at hg
        change g • (edge j).2 = (edge j).2 at hg'
        change TreeAction.Position.midpoint (T := T) s(g • (edge j).1, g • (edge j).2) = _
        rw [hg, hg']
        rfl
    have he' : (f.comp (C.H a).subtype).range = (C.H a).map f := by
      ext l
      exact ⟨fun ⟨x, h⟩ => ⟨x, x.2, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
    rw [he', he]
    exact hs e

theorem rankDenominator_of_separableEdges (T : TreeAction G) (f : G →* L)
    (hd : RankDenominator L d) (hp : 0 < d)
    (hf : ∀ v, Function.Injective (f.comp (T.stab v).subtype))
    (hs : ∀ e : T.Edge, IsSeparableSubgroup ((T.edgeStab e).map f)) : RankDenominator G d := by
  apply (rankDenominator_iff_incidence T).mpr
  intro ρ ε κ _ _ _ row loc edge M hm
  exact hm.rank_of_separable f hd hp hf hs

theorem separable_edges_atiyah : Statements.SeparableEdgesAtiyah.{u} := by
  intro G L _ _ T f ht hd hf hs
  refine ⟨isTorsionFree_of_separableEdges T f ht hf, ?_⟩
  have he : RankDenominator L 1 := by
    intro m n A
    simpa using hd m n A
  intro m n A
  simpa using rankDenominator_of_separableEdges T f he zero_lt_one hf hs m n A

end B0194
