module

public import B0194.Groups.FixedSubtree
public import B0194.Rank.FiniteSubgroupSelection
public import B0194.Rank.FiniteIndexSelection
public import B0194.Rank.SelectedMinimum

@[expose] public noncomputable section

namespace B0194

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {ι ρ : Type u}
  {label : ι → T.Position} {row : ρ → T.V} {d : ℕ}

theorem finiteIndex_inclusion (h : T.HasFiniteOrbitsOnInfiniteEdges)
    (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
    (a : C.A) (b : R.A) (v : G) (hv : ∀ g : C.H a, v⁻¹ * (g : G) * v ∈ R.H b)
    [Infinite (C.H a)] (ha : T.IsGeometric (C.r a)) :
    (C.inclusion a v hv).range.FiniteIndex := by
  let p := v⁻¹ • C.r a
  let j := (R.H b).subtype.comp (C.inclusion a v hv)
  have hj : Function.Injective j :=
    (R.H b).subtype_injective.comp (C.inclusion_injective a v hv)
  have : Infinite j.range := Infinite.of_injective j.rangeRestrict
    (fun _ _ he => hj (congrArg (fun z : j.range => (z : G)) he))
  have hx : j.range ≤ T.stab (R.r b) := by
    rintro _ ⟨g, rfl⟩
    exact hv g
  have hk : j.range ≤ MulAction.stabilizer G p := by
    rintro _ ⟨g, rfl⟩
    change (v⁻¹ * (g : G) * v) • (v⁻¹ • C.r a) = v⁻¹ • C.r a
    rw [mul_smul, smul_inv_smul, mul_smul, show (g : G) • C.r a = C.r a from g.2]
  refine TreeAction.finiteIndex_of_orbit (R.r b) p _
    (h.positions _ _ (TreeAction.isGeometric_smul _ ha) j.range hx hk) ?_
  intro g hg
  have hm : v * (g : G) * v⁻¹ ∈ C.H a := by
    change (v * (g : G) * v⁻¹) • C.r a = C.r a
    change (g : G) • (v⁻¹ • C.r a) = v⁻¹ • C.r a at hg
    rw [mul_smul, mul_smul, hg, smul_inv_smul]
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  change v⁻¹ * (v * (g : G) * v⁻¹) * v = (g : G)
  group

theorem TreeAction.HasFiniteOrbitsOnInfiniteEdges.commutes (h : T.HasFiniteOrbitsOnInfiniteEdges)
    (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
    (ha : ∀ a, T.IsGeometric (C.r a)) : C.CommutesWithSelection R := by
  intro a b v hv X t
  cases finite_or_infinite (C.H a) with
  | inl hf => exact selection_induced_of_isPP _ (isPP_of_finite X) t
  | inr hi =>
    have := finiteIndex_inclusion h C R a b v hv (ha a)
    exact selection_induced_finiteIndex (C.inclusion_injective a v hv) X t

theorem TreeAction.HasFiniteOrbitsOnInfiniteEdges.rankDenominator_iff
    (h : T.HasFiniteOrbitsOnInfiniteEdges)
    (hp : 0 < d) : RankDenominator G d ↔ ∀ x, RankDenominator (T.stab x) d := by
  refine ⟨fun hG x => hG.comap _ (T.stab x).subtype_injective, fun hd => ?_⟩
  apply (rankDenominator_iff_incidence T).mpr
  intro ρ ε κ _ _ _ row loc edge M hm
  let C := OrbitCoordinates.ofLabel G (T.position loc edge)
  let R := OrbitCoordinates.ofLabel G row
  have hc : ∀ a, RankDenominator (C.H a) d := by
    intro a
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi]
    exact hm.position_denominator hd i
  have hr : ∀ b, RankDenominator (R.H b) d := fun b => hd (R.r b)
  have he := hm.isIncidenceOperator
  have ha (a : C.A) : T.IsGeometric (C.r a) := by
    obtain ⟨i, hi⟩ := OrbitCoordinates.ofLabel_representative (G := G) (T.position loc edge) a
    rw [show C.r a = _ from hi]
    rcases i with j | j
    · trivial
    · exact ⟨_, _, hm.1 j, rfl⟩
  exact C.rank_denominator R M hp hc hr (h.commutes C R ha) he.respectsStabilizers
    (he.attainsMinimum C R)

theorem rankDenominator_iff_of_locallyFinite (h : ∀ x, (T.graph.neighborSet x).Finite)
    (hp : 0 < d) : RankDenominator G d ↔ ∀ x, RankDenominator (T.stab x) d :=
  TreeAction.HasFiniteOrbitsOnInfiniteEdges.rankDenominator_iff (T := T)
    (fun x y ha _ => T.hasFiniteSuborbits_of_locallyFinite h x y ha) hp

end B0194
