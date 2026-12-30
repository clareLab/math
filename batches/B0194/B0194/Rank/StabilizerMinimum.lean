module

public import B0194.Lattice.OrbitMinimum
public import B0194.Rank.TreeMinimum

@[expose] public noncomputable section

namespace B0194.TreeAction

universe u

variable {G : Type u} [Group G] (T : TreeAction G)

inductive Position
  | vertex (x : T.V)
  | midpoint (e : Sym2 T.V)

instance : MulAction G T.Position where
  smul g := fun
    | .vertex x => .vertex (g • x)
    | .midpoint e => .midpoint (Sym2.map (g • ·) e)
  one_smul := by
    rintro (x | e)
    · exact congrArg Position.vertex (one_smul G x)
    · apply congrArg Position.midpoint
      induction e using Sym2.inductionOn with
      | _ x y =>
        change s((1 : G) • x, (1 : G) • y) = s(x, y)
        rw [one_smul, one_smul]
  mul_smul := by
    rintro g h (x | e)
    · exact congrArg Position.vertex (mul_smul g h x)
    · apply congrArg Position.midpoint
      induction e using Sym2.inductionOn with
      | _ x y =>
        change s((g * h) • x, (g * h) • y) = s(g • h • x, g • h • y)
        rw [mul_smul, mul_smul]

variable {T} {ρ κ ε : Type*} {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
  {M : L2 ((κ ⊕ ε) × G) →L[ℂ] L2 (ρ × G)}

variable (T loc edge) in
def position : κ ⊕ ε → T.Position :=
  Sum.elim (fun i => .vertex (loc i)) (fun j => .midpoint s((edge j).1, (edge j).2))

theorem fixes_endpoints {x y : T.V} (h : T.graph.Adj x y) {g : G}
    (he : g • (Position.midpoint (T := T) s(x, y)) = Position.midpoint s(x, y)) :
    g • x = x ∧ g • y = y := by
  have e : s(g • x, g • y) = s(x, y) := Position.midpoint.inj he
  exact (Sym2.eq_iff.mp e).resolve_right fun h' => T.not_inversion g h h'.1 h'.2

namespace IsIncidenceOperator

variable (hM : T.IsIncidenceOperator row loc edge M)
include hM

theorem respectsStabilizers :
    OrbitCoordinates.RespectsStabilizers (T.position loc edge) row M := by
  intro p x hx
  refine hM.2.2 p x fun q hq => hx q ?_
  rintro g hg
  change g • (p.2⁻¹ • row p.1) = p.2⁻¹ • row p.1
  obtain ⟨i, k⟩ := q
  rcases i with i | j
  · have e : k⁻¹ • loc i = p.2⁻¹ • row p.1 := hq
    rw [← e]
    exact Position.vertex.inj (T := T) hg
  · have h := fixes_endpoints (T := T) (T.adj_smul k⁻¹ (hM.1 j)) (g := g) hg
    change k⁻¹ • (edge j).1 = p.2⁻¹ • row p.1 ∨ k⁻¹ • (edge j).2 = p.2⁻¹ • row p.1 at hq
    rcases hq with e | e
    · rw [← e]
      exact h.1
    · rw [← e]
      exact h.2

theorem select_position (v : T.Position) (x : L2 ((κ ⊕ ε) × G))
    (hx : x ∈ cutDomain T edge M.ker) :
    l2Select {p : (κ ⊕ ε) × G | p.2⁻¹ • T.position loc edge p.1 = v} x ∈
      cutDomain T edge M.ker := by
  rcases v with v | f
  · refine hM.admissible.2.2.1 _ fun j g => ?_
    rw [l2Select_apply, Set.indicator_of_notMem]
    change Position.midpoint _ ≠ Position.vertex v
    exact fun h => nomatch h
  · have e : {p : (κ ⊕ ε) × G | p.2⁻¹ • T.position loc edge p.1 = Position.midpoint f} =
        edgeCoords T edge f := by
      ext ⟨i, g⟩
      rcases i with i | j
      · change Position.vertex (g⁻¹ • loc i) = Position.midpoint f ↔ False
        exact iff_false_intro fun h => nomatch h
      · change Position.midpoint (T := T) s(g⁻¹ • (edge j).1, g⁻¹ • (edge j).2) =
          Position.midpoint f ↔ _
        exact Position.midpoint.injEq _ _ |>.to_iff
    rw [e]
    exact l2Select_edgeCoords_mem_cutDomain hx f

variable [Fintype κ] [Fintype ε] [Fintype ρ]
  (C : OrbitCoordinates G (T.position loc edge)) (R : OrbitCoordinates G row)

theorem attainsMinimum : C.AttainsMinimum R M := by
  have h := hM.admissible
  let D : InvariantSubspace (κ ⊕ ε) G := ⟨_, (isInvariantSpace_iff _).mp h.1⟩
  let Z : InvariantSubspace ρ G := ⟨_, (isInvariantSpace_iff _).mp h.2.1⟩
  exact C.attainsMinimum_of_projection R M D Z hM.select_position hM.vertex_projection
    h.2.2.2.2.2 hM.rank_eq

theorem stabilizer_minimum :
    IsLeast (Set.range fun W : C.Family =>
      (∑ a, ((Fintype.card (C.J a) : ℝ) - InvariantSubspace.dim (W a))) +
        ∑ b, InvariantSubspace.dim (C.images R M hM.commutes W b)) (vnDim M.range) :=
  C.minimum_formula R M hM.commutes hM.respectsStabilizers (hM.attainsMinimum C R)

end IsIncidenceOperator

end B0194.TreeAction
