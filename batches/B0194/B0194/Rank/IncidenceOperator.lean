module

public import B0194.Rank.Cut

@[expose] public noncomputable section

namespace B0194

variable {G : Type*} [Group G] {T : TreeAction G} {ρ κ ε : Type*}
  {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
  {M : L2 ((κ ⊕ ε) × G) →L[ℂ] L2 (ρ × G)}

theorem IsIncidence.isIncidenceOperator [Fintype ρ] [Fintype κ] [Fintype ε]
    {A : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)} (hA : IsIncidence T row loc edge A) :
    T.IsIncidenceOperator row loc edge (convolveCLM A) := by
  refine ⟨hA.1, ?_, ?_⟩
  · intro h x y he p
    have e : y = rightTranslate h x := lp.ext (funext he)
    rw [e, convolveCLM_commutes, rightTranslate_apply]
  · rintro ⟨i, g⟩ x hx
    rw [convolveCLM_apply]
    simp only [convolve, Finsupp.sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun h hh => ?_
    rw [hx, mul_zero]
    rcases j with j | j
    · change (h⁻¹ * g)⁻¹ • loc j = g⁻¹ • row i
      rw [mul_inv_rev, inv_inv, mul_smul, hA.2.1 i j h hh]
    · change (h⁻¹ * g)⁻¹ • (edge j).1 = g⁻¹ • row i ∨ (h⁻¹ * g)⁻¹ • (edge j).2 = g⁻¹ • row i
      rw [mul_inv_rev, inv_inv, mul_smul, mul_smul]
      exact (hA.2.2 i j h hh).imp (congrArg (g⁻¹ • ·)) (congrArg (g⁻¹ • ·))

namespace TreeAction.IsIncidenceOperator

variable (hM : T.IsIncidenceOperator row loc edge M)
include hM

theorem commutes : CommutesWithRightTranslations M :=
  fun h x => lp.ext (funext (hM.2.1 h x (rightTranslate h x) fun _ => rfl))

theorem invariant_ker : IsRightInvariant M.ker := by
  intro h x hx
  change M (rightTranslate h x) = 0
  rw [hM.commutes, show M x = 0 from hx, map_zero]

theorem congr_at (p : ρ × G) {x y : L2 ((κ ⊕ ε) × G)}
    (he : ∀ q, T.incident row loc edge p q → (x : _ → ℂ) q = (y : _ → ℂ) q) :
    (M x : ρ × G → ℂ) p = (M y : ρ × G → ℂ) p := by
  have h := hM.2.2 p (x - y) fun q hq => by
    rw [lp.coeFn_sub, Pi.sub_apply, he q hq, sub_self]
  rwa [map_sub, lp.coeFn_sub, Pi.sub_apply, sub_eq_zero] at h

theorem incident_treeSide {p : ρ × G} {q : (κ ⊕ ε) × G}
    (hi : T.incident row loc edge p q) (u w : T.V) :
    q ∈ colCoords T loc edge (treeSide T.graph u w) ↔
      p ∈ rowCoords T row (treeSide T.graph u w) ∨
        (p ∈ rowCoords T row {w} ∧ q ∈ edgeCoords T (κ := κ) edge s(u, w)) := by
  obtain ⟨j, g⟩ := q
  rcases j with j | j
  · change g⁻¹ • loc j = p.2⁻¹ • row p.1 at hi
    change g⁻¹ • loc j ∈ treeSide T.graph u w ↔
      p.2⁻¹ • row p.1 ∈ treeSide T.graph u w ∨ (_ ∧ False)
    rw [hi, and_false, or_false]
  · have hadj := T.adj_smul g⁻¹ (hM.1 j)
    change g⁻¹ • (edge j).1 = p.2⁻¹ • row p.1 ∨ g⁻¹ • (edge j).2 = p.2⁻¹ • row p.1 at hi
    change (g⁻¹ • (edge j).1 ∈ treeSide T.graph u w ∨ g⁻¹ • (edge j).2 ∈ treeSide T.graph u w) ↔
      p.2⁻¹ • row p.1 ∈ treeSide T.graph u w ∨
        (p.2⁻¹ • row p.1 = w ∧ s(g⁻¹ • (edge j).1, g⁻¹ • (edge j).2) = s(u, w))
    rcases hi with h | h
    · rw [← h]
      exact mem_treeSide_or_iff hadj
    · rw [← h, or_comm, Sym2.eq_swap (a := g⁻¹ • (edge j).1)]
      exact mem_treeSide_or_iff hadj.symm

theorem cut_identity {u w : T.V} (huw : T.graph.Adj u w) (x : L2 ((κ ⊕ ε) × G)) :
    M (l2Select (colCoords T loc edge (treeSide T.graph u w)) x) =
      l2Select (rowCoords T row (treeSide T.graph u w)) (M x) +
        l2Select (rowCoords T row {w}) (M (l2Select (edgeCoords T edge s(u, w)) x)) := by
  refine lp.ext (funext fun p => ?_)
  rw [lp.coeFn_add, Pi.add_apply, l2Select_apply, l2Select_apply]
  by_cases hp : p ∈ rowCoords T row (treeSide T.graph u w)
  · have hn : p ∉ rowCoords T row {w} := by
      intro hw
      have h : p.2⁻¹ • row p.1 ∈ treeSide T.graph u w := hp
      rw [show p.2⁻¹ • row p.1 = w from hw] at h
      exact notMem_treeSide T.isTree.isAcyclic huw h
    rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hn, add_zero]
    apply hM.congr_at
    intro q hq
    rw [l2Select_apply, Set.indicator_of_mem ((hM.incident_treeSide hq u w).2 (.inl hp))]
  rw [Set.indicator_of_notMem hp, zero_add]
  by_cases hw : p ∈ rowCoords T row {w}
  · rw [Set.indicator_of_mem hw]
    apply hM.congr_at
    intro q hq
    have hc := hM.incident_treeSide hq u w
    simp only [hp, hw, false_or, true_and] at hc
    rw [l2Select_apply, l2Select_apply]
    by_cases h : q ∈ edgeCoords T (κ := κ) edge s(u, w)
    · rw [Set.indicator_of_mem (hc.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hc.mp h), Set.indicator_of_notMem h]
  · rw [Set.indicator_of_notMem hw]
    refine hM.2.2 p _ fun q hq => ?_
    rw [l2Select_apply, Set.indicator_of_notMem]
    rw [hM.incident_treeSide hq u w]
    exact fun h => h.elim hp fun h' => hw h'.1

theorem edge_image {u w : T.V} (huw : T.graph.Adj u w) {z : L2 ((κ ⊕ ε) × G)}
    (hz : z ∈ edgeSpace T edge M.ker s(u, w)) :
    l2Select (rowCoords T row {w}) (M z) ∈
      ((cutDomain T edge M.ker).map
        (M : L2 ((κ ⊕ ε) × G) →ₗ[ℂ] L2 (ρ × G))).topologicalClosure := by
  let F := (l2Select (rowCoords T row {w})).comp M
  rw [edgeSpace, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hz
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  change F z ∈ _
  refine map_mem_closure F.continuous hz ?_
  rintro _ ⟨x, hx, rfl⟩
  have e := hM.cut_identity huw x
  rw [show M x = 0 from hx, map_zero, zero_add] at e
  exact ⟨_, l2Select_mem_cutDomain_of_inter _ (le_cutDomain edge _ hx)
    (edgeCoords_inter_colCoords loc edge _), e⟩

end TreeAction.IsIncidenceOperator

end B0194
