module

public import B0194.Rank.StabilizerMinimum

@[expose] public noncomputable section

namespace B0194.TreeAction

universe u

variable {G : Type u} [Group G] {T : TreeAction G}
  {ρ ε : Type u} {κ : Type*} {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
  {M : L2 ((κ ⊕ ε) × G) →L[ℂ] L2 (ρ × G)}

def IncidentPosition (v : T.V) (p : T.Position) : Prop :=
  p = Position.vertex v ∨ ∃ w, T.graph.Adj v w ∧ p = Position.midpoint s(v, w)

theorem incidentPosition_smul {v : T.V} {p : T.Position} (hp : IncidentPosition v p) (g : G) :
    IncidentPosition (g • v) (g • p) := by
  rcases hp with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨g • w, T.adj_smul g hw, rfl⟩

theorem IsIncidenceOperator.incidentPosition (hm : T.IsIncidenceOperator row loc edge M)
    {p : ρ × G} {q : (κ ⊕ ε) × G} (h : T.incident row loc edge p q) :
    IncidentPosition (p.2⁻¹ • row p.1) (q.2⁻¹ • T.position loc edge q.1) := by
  obtain ⟨i | j, g⟩ := q
  · exact Or.inl (congrArg Position.vertex h)
  · change g⁻¹ • (edge j).1 = p.2⁻¹ • row p.1 ∨ g⁻¹ • (edge j).2 = p.2⁻¹ • row p.1 at h
    have ha := T.adj_smul g⁻¹ (hm.1 j)
    right
    rcases h with h | h
    · rw [← h]
      exact ⟨_, ha, rfl⟩
    · rw [← h]
      exact ⟨_, ha.symm, congrArg Position.midpoint Sym2.eq_swap⟩

variable (C : OrbitCoordinates G (T.position loc edge)) (R : OrbitCoordinates G row)
  (a : C.A) (b : R.A) (v : G)

theorem IsIncidenceOperator.incidentPosition_of_block
    (hm : T.IsIncidenceOperator row loc edge M) (hn : C.block R M a b v ≠ 0) :
    IncidentPosition (R.r b) (v⁻¹ • C.r a) := by
  by_contra hn'
  apply hn
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun ⟨i, g⟩ => ?_)
  let p := orbitEmbedding R.r R.e R.t b (i, g)
  change (M (C.blockExtension a v (R.H b) x) : ρ × G → ℂ) p = 0
  refine hm.2.2 p _ fun q hq => l2Extend_apply_of_not_mem _
    (C.blockEmbedding_injective a v (R.H b)) x q ?_
  rintro ⟨j, k⟩ rfl
  have hp : p.2⁻¹ • row p.1 = R.r b := by
    change (R.t b i * (g : G))⁻¹ • row (R.e ⟨b, i⟩) = _
    rw [← R.transport, mul_inv_rev, mul_smul, inv_smul_smul]
    exact (g⁻¹ : R.H b).2
  have he : (C.blockEmbedding a v (R.H b) (j, k)).2⁻¹ •
      T.position loc edge (C.blockEmbedding a v (R.H b) (j, k)).1 =
        (k : G)⁻¹ • (v⁻¹ • C.r a) := by
    change (C.t a j * v * (k : G))⁻¹ • T.position loc edge (C.e ⟨a, j⟩) = _
    rw [← C.transport, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
  have h := hm.incidentPosition hq
  rw [hp, he] at h
  have hh := incidentPosition_smul h (k : G)
  rw [smul_inv_smul, show (k : G) • R.r b = R.r b from k.2] at hh
  exact hn' hh

variable (hv : ∀ g : C.H a, v⁻¹ * (g : G) * v ∈ R.H b)

theorem mem_inclusion_range (g : R.H b) :
    g ∈ (C.inclusion a v hv).range ↔ (g : G) • (v⁻¹ • C.r a) = v⁻¹ • C.r a := by
  constructor
  · rintro ⟨h, rfl⟩
    change (v⁻¹ * (h : G) * v) • (v⁻¹ • C.r a) = _
    rw [mul_smul, smul_inv_smul, mul_smul, show (h : G) • C.r a = C.r a from h.2]
  · intro hg
    have hm : v * (g : G) * v⁻¹ ∈ C.H a := by
      change (v * (g : G) * v⁻¹) • C.r a = C.r a
      rw [mul_smul, mul_smul, hg, smul_inv_smul]
    refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
    change v⁻¹ * (v * (g : G) * v⁻¹) * v = (g : G)
    group

theorem inclusion_range_of_incidentPosition (h : IncidentPosition (R.r b) (v⁻¹ • C.r a)) :
    (C.inclusion a v hv).range = ⊤ ∨ ∃ w, T.graph.Adj (R.r b) w ∧
      (C.inclusion a v hv).range = (T.stab w).subgroupOf (T.stab (R.r b)) := by
  rcases h with he | ⟨w, ha, he⟩
  · left
    refine top_unique fun g _ => ?_
    rw [mem_inclusion_range C R a b v hv, he]
    exact congrArg Position.vertex (show (g : G) • R.r b = R.r b from g.2)
  · right
    refine ⟨w, ha, ?_⟩
    ext g
    rw [mem_inclusion_range C R a b v hv, he]
    change _ ↔ (g : G) • w = w
    refine ⟨fun h => (fixes_endpoints ha h).2, fun hg => ?_⟩
    change Position.midpoint (T := T) s((g : G) • R.r b, (g : G) • w) = _
    rw [show (g : G) • R.r b = R.r b from g.2, hg]

end B0194.TreeAction
