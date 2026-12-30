module

public import B0194.Rank.SubfieldCenter
public import B0194.Rank.EquivariantSelection
public import B0194.Rank.CenterSelection

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspaceOver TreeAction

universe u

variable {F G : Type u} [Group F] [Group G] {T : TreeAction G} {k : Subfield ℂ}

theorem PPSubspaceOver.selection_surjective {i : F →* G} (hi : Function.Injective i)
    (hs : Function.Surjective i) {ι : Type u} [Fintype ι] (k : Subfield ℂ)
    (W : InvariantSubspace ι F) (t : ℝ) :
    selection k (induced hi W) t = induced hi (selection k W t) := by
  let e := MulEquiv.ofBijective i ⟨hi, hs⟩
  let Y := selection k (induced hi W) t
  have hy : PPClosureOver k Y := selection_mem _ _ _
  have he := selection_of_induced hi W t _
    (hy.induce (i := e.symm.toMonoidHom) e.symm.injective) (induced_equiv_symm e Y)
  rw [he]
  exact (induced_equiv_symm e Y).symm

def SelectionPreservedOver (k : Subfield ℂ) (H : Subgroup G) : Prop :=
  ∀ (K : Type u) [Group K] (i : K →* G) (hi : Function.Injective i), i.range = H →
    ∀ (ι : Type u) [Fintype ι] (X : InvariantSubspace ι K) (s : ℝ),
      selection k (induced hi X) s = induced hi (selection k X s)

theorem TreeAction.centerRank_incidence_over {ρ ε : Type u} {κ : Type}
    [Fintype ρ] [Fintype ε] [Fintype κ] {row : ρ → T.V} {loc : κ → T.V}
    {edge : ε → T.V × T.V} {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}
    (hm : IsIncidence T row loc edge M) (hk : ∀ i j g, (M i j).coeff g ∈ k)
    (hs : ∀ x y, T.graph.Adj x y → SelectionPreservedOver k ((T.stab y).subgroupOf (T.stab x)))
    {d : ℕ} (hp : 0 < d) (hd : ∀ v, RankDenominator (T.stab v) d)
    (hv : ∀ v, CenterValuedAtiyah k (T.stab v)) : centerRank M ∈ centerTraceGroup k G := by
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have ho := hm.isIncidenceOperator
  refine C.centerRank_mem_of_selection R hk ?_ hp ?_ (fun b => hd (R.r b)) ?_
    (fun b => hv (R.r b)) ho.respectsStabilizers (ho.attainsMinimum C R)
  · intro a b u hu hn X t
    have he := ho.incidentPosition_of_block C R a b u hn
    rcases inclusion_range_of_incidentPosition C R a b u hu he with ht | ⟨w, hw, ht⟩
    · exact selection_surjective (C.inclusion_injective a u hu) (MonoidHom.range_eq_top.mp ht) k X t
    exact hs _ w hw _ _ (C.inclusion_injective a u hu) ht _ X t
  · intro a
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi]
    exact hm.position_denominator hd i
  · intro a
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi]
    rcases i with j | j
    · exact ⟨T.stab (loc j), fun _ hg => Position.vertex.inj (T := T) hg, hv (loc j)⟩
    exact ⟨T.stab (edge j).1, fun g hg =>
      (fixes_endpoints (T := T) (hm.1 j) (g := g) hg).1, hv (edge j).1⟩

end B0194
