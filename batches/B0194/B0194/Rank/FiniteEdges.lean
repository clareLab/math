module

public import B0194.Rank.ClassTRanks
public import B0194.Rank.OrbitSupport

@[expose] public noncomputable section

namespace B0194

variable {G : Type*} [Group G] {T : TreeAction G} {ρ κ ε : Type*}
  {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
  {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)} {d : ℕ}

theorem finite_edge_transporters (e : T.Edge) (he : Finite (T.edgeStab e)) (f : Sym2 T.V) :
    {g : G | s(g⁻¹ • e.1.1, g⁻¹ • e.1.2) = f}.Finite := by
  let S := {g : G | s(g⁻¹ • e.1.1, g⁻¹ • e.1.2) = f}
  change S.Finite
  by_cases h : S.Nonempty
  · obtain ⟨k, hk⟩ := h
    refine (Set.finite_range (fun t : T.edgeStab e => (t : G) * k)).subset fun g hg => ?_
    have h1 : g⁻¹ • TreeAction.Position.midpoint (T := T) s(e.1.1, e.1.2) =
        k⁻¹ • TreeAction.Position.midpoint (T := T) s(e.1.1, e.1.2) :=
      congrArg TreeAction.Position.midpoint
        ((show s(g⁻¹ • e.1.1, g⁻¹ • e.1.2) = f from hg).trans
          (show s(k⁻¹ • e.1.1, k⁻¹ • e.1.2) = f from hk).symm)
    have h2 : (g * k⁻¹) • TreeAction.Position.midpoint (T := T) s(e.1.1, e.1.2) =
        TreeAction.Position.midpoint s(e.1.1, e.1.2) := by
      rw [mul_smul, ← h1, smul_inv_smul]
    exact ⟨⟨_, TreeAction.fixes_endpoints (T := T) e.2 h2⟩, inv_mul_cancel_right _ _⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact Set.finite_empty

theorem finite_edgeCoords [Fintype ε] (h : ∀ j, T.graph.Adj (edge j).1 (edge j).2)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e)) (f : Sym2 T.V) :
    (edgeCoords T (κ := κ) edge f).Finite := by
  have ht (j : ε) := finite_edge_transporters (T := T) ⟨edge j, h j⟩ (hf _) f
  refine (Set.finite_iUnion fun j =>
    (ht j).image (fun g : G => ((Sum.inr j : κ ⊕ ε), g))).subset ?_
  rintro ⟨i | j, g⟩ hg
  · exact False.elim hg
  · exact Set.mem_iUnion.mpr ⟨j, g, hg, rfl⟩

theorem dense_finite_support_cutDomain [Fintype ε] (h : ∀ j, T.graph.Adj (edge j).1 (edge j).2)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e)) (P : Submodule ℂ (L2 ((κ ⊕ ε) × G))) :
    HasDenseFiniteSupport (cutDomain T edge P) := by
  classical
  intro Y hc hy x hx
  refine (hasSum_l2Select_fibre (coordinateGroup (G := G) edge) x).mem hc ?_
  rintro (_ | f)
  · rw [coordinateGroup_preimage_none]
    refine ((l2Select localCoords).hasSum (lp.hasSum_single (p := 2) (by simp) x)).mem hc ?_
    intro p
    refine hy _ (l2Select_localCoords_mem_cutDomain _) ((Set.finite_singleton p).subset ?_)
    intro q hq
    by_contra hn
    apply hq
    rw [l2Select_apply]
    by_cases hq' : q ∈ localCoords
    · rw [Set.indicator_of_mem hq']
      exact lp.single_apply_ne _ _ _ (show q ≠ p from hn)
    · rw [Set.indicator_of_notMem hq']
  · rw [coordinateGroup_preimage_some]
    refine hy _ (l2Select_edgeCoords_mem_cutDomain hx f) ((finite_edgeCoords h hf f).subset ?_)
    intro q hq
    by_contra hn
    apply hq
    rw [l2Select_apply, Set.indicator_of_notMem hn]

theorem IsIncidence.position_denominator (h : IsIncidence T row loc edge M)
    (hd : ∀ v, RankDenominator (T.stab v) d) (i : κ ⊕ ε) :
    RankDenominator (MulAction.stabilizer G (T.position loc edge i)) d := by
  suffices ∃ x, MulAction.stabilizer G (T.position loc edge i) ≤ T.stab x by
    obtain ⟨x, hx⟩ := this
    exact (hd x).comap _ (Subgroup.inclusion_injective hx)
  rcases i with i | j
  · exact ⟨loc i, fun _ hg => TreeAction.Position.vertex.inj (T := T) hg⟩
  · exact ⟨(edge j).1, fun g hg =>
      (TreeAction.fixes_endpoints (T := T) (h.1 j) (g := g) hg).1⟩

variable [Fintype ρ] [Fintype κ] [Fintype ε]

theorem IsIncidence.rank_of_dense_finite_support (h : IsIncidence T row loc edge M)
    (hp : 0 < d) (hd : ∀ v, RankDenominator (T.stab v) d)
    (hx : HasDenseFiniteSupport (cutDomain T edge (convolveCLM M).ker)) :
    ∃ z : ℤ, (d : ℝ) * vnRank M = z := by
  have hm := h.isIncidenceOperator
  have ha := hm.admissible
  obtain ⟨hc, hi⟩ := (TreeAction.isInvariantSpace_iff _).mp ha.1
  obtain ⟨hc', hi'⟩ := (TreeAction.isInvariantSpace_iff _).mp ha.2.1
  obtain ⟨x, he⟩ := vnDim_denominator_of_orbits (T.position loc edge) hp
    (h.position_denominator hd) _ hc hi hx hm.select_position
  obtain ⟨y, he'⟩ := vnDim_denominator_of_orbits (G := G) row hp (fun i => hd (row i)) _ hc' hi'
    (hx.map (convolveCLM M) (finite_support_convolveCLM M)) hm.vertex_projection
  refine ⟨(d : ℤ) * Fintype.card (κ ⊕ ε) - x + y, ?_⟩
  rw [vnRank_eq_vnDim, opRange_eq_range, hm.rank_eq, mul_add, mul_sub, he, he']
  push_cast
  rfl

theorem rankDenominator_of_finite_edges (T : TreeAction G)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e)) (hp : 0 < d)
    (hd : ∀ v, RankDenominator (T.stab v) d) : RankDenominator G d := by
  apply (rankDenominator_iff_incidence T).mpr
  intro ρ ε κ _ _ _ row loc edge M h
  exact h.rank_of_dense_finite_support hp hd
    (dense_finite_support_cutDomain h.1 hf _)

end B0194

namespace B0194

universe u

theorem finite_edge_ranks : Statements.FiniteEdgeRanks.{u} := by
  intro G _ T hf d hp
  constructor
  · intro h v
    exact RankDenominator.comap h (T.stab v).subtype (T.stab v).subtype_injective
  · exact rankDenominator_of_finite_edges T hf hp

end B0194
