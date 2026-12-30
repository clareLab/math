module

public import B0194.Analysis.Convolution
public import B0194.Groups.TreeFixedPoint
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public noncomputable section

namespace B0194

section Selection

variable {α : Type*}

def l2Select (S : Set α) : L2 α →L[ℂ] L2 α :=
  (l2Extend ((↑) : S → α) Subtype.val_injective).comp
    (l2Restrict ((↑) : S → α) Subtype.val_injective)

theorem l2Select_apply (S : Set α) (v : L2 α) (a : α) :
    (l2Select S v : α → ℂ) a = S.indicator (v : α → ℂ) a := by
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha, l2Select, ContinuousLinearMap.comp_apply]
    exact l2Extend_apply_self ((↑) : S → α) Subtype.val_injective _ ⟨a, ha⟩
  · rw [Set.indicator_of_notMem ha, l2Select, ContinuousLinearMap.comp_apply]
    exact l2Extend_apply_of_not_mem _ _ _ a fun b hb => ha (hb ▸ b.2)

theorem coe_l2Select (S : Set α) (v : L2 α) : (l2Select S v : α → ℂ) = S.indicator v :=
  funext (l2Select_apply S v)

theorem l2Select_l2Select (S S' : Set α) (v : L2 α) :
    l2Select S (l2Select S' v) = l2Select (S ∩ S') v :=
  lp.ext (by rw [coe_l2Select, coe_l2Select, coe_l2Select, Set.indicator_indicator])

theorem l2Select_eq_self {S : Set α} {v : L2 α} (hv : ∀ a, a ∉ S → (v : α → ℂ) a = 0) :
    l2Select S v = v := by
  refine lp.ext (funext fun a => ?_)
  rw [l2Select_apply]
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
  · rw [Set.indicator_of_notMem ha, hv a ha]

theorem l2Select_eq_zero {S : Set α} {v : L2 α} (hv : ∀ a, a ∈ S → (v : α → ℂ) a = 0) :
    l2Select S v = 0 := by
  refine lp.ext (funext fun a => ?_)
  rw [l2Select_apply, lp.coeFn_zero, Pi.zero_apply]
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha, hv a ha]
  · rw [Set.indicator_of_notMem ha]

theorem l2Select_add_l2Select_compl (S : Set α) (v : L2 α) :
    l2Select S v + l2Select Sᶜ v = v := by
  refine lp.ext (funext fun a => ?_)
  rw [lp.coeFn_add, Pi.add_apply, l2Select_apply, l2Select_apply]
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha, Set.indicator_of_notMem (Set.notMem_compl_iff.2 ha), add_zero]
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_mem (Set.mem_compl ha), zero_add]

end Selection

section TreeSide

variable {V : Type*} (Γ : SimpleGraph V)

def treeSide (u w : V) : Set V :=
  {y | (Γ.deleteEdges {s(u, w)}).Reachable y u}

theorem mem_treeSide_self (u w : V) : u ∈ treeSide Γ u w :=
  SimpleGraph.Reachable.refl u

variable {Γ}

theorem notMem_treeSide (hΓ : Γ.IsAcyclic) {u w : V} (h : Γ.Adj u w) : w ∉ treeSide Γ u w :=
  fun hw => SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hΓ h)
    hw.symm

theorem mem_treeSide_or_iff {u w a b : V} (h : Γ.Adj a b) :
    a ∈ treeSide Γ u w ∨ b ∈ treeSide Γ u w ↔
      a ∈ treeSide Γ u w ∨ (a = w ∧ s(a, b) = s(u, w)) := by
  constructor
  · rintro (ha | hb)
    · exact Or.inl ha
    · by_cases ha : a ∈ treeSide Γ u w
      · exact Or.inl ha
      · right
        by_cases he : s(a, b) = s(u, w)
        · refine ⟨?_, he⟩
          rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd (by rw [h1]; exact mem_treeSide_self Γ u w) ha
          · exact h1
        · have hab : (Γ.deleteEdges {s(u, w)}).Adj a b := by
            rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
            exact ⟨h, he⟩
          exact absurd (hab.reachable.trans hb) ha
  · rintro (ha | ⟨h1, he⟩)
    · exact Or.inl ha
    · right
      rcases Sym2.eq_iff.1 he with ⟨-, h3⟩ | ⟨-, h3⟩
      · exact absurd (h3.trans h1.symm) h.ne.symm
      · rw [h3]
        exact mem_treeSide_self Γ u w

end TreeSide

section Incidence

variable {G : Type*} [Group G] (T : TreeAction G) {ρ κ ε : Type*}

def IsIncidence (row : ρ → T.V) (loc : κ → T.V) (edge : ε → T.V × T.V)
    (M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)) : Prop :=
  (∀ j, T.graph.Adj (edge j).1 (edge j).2) ∧
    (∀ i j, ∀ h ∈ (M i (Sum.inl j)).coeff.support, h • loc j = row i) ∧
    ∀ i j, ∀ h ∈ (M i (Sum.inr j)).coeff.support, h • (edge j).1 = row i ∨ h • (edge j).2 = row i

def rowCoords (row : ρ → T.V) (S : Set T.V) : Set (ρ × G) :=
  {p | p.2⁻¹ • row p.1 ∈ S}

def colCoords (loc : κ → T.V) (edge : ε → T.V × T.V) (S : Set T.V) : Set ((κ ⊕ ε) × G) :=
  {p | Sum.elim (fun j => p.2⁻¹ • loc j ∈ S)
    (fun j => p.2⁻¹ • (edge j).1 ∈ S ∨ p.2⁻¹ • (edge j).2 ∈ S) p.1}

def edgeCoords (edge : ε → T.V × T.V) (f : Sym2 T.V) : Set ((κ ⊕ ε) × G) :=
  {p | Sum.elim (fun _ => False) (fun j => s(p.2⁻¹ • (edge j).1, p.2⁻¹ • (edge j).2) = f) p.1}

def localCoords : Set ((κ ⊕ ε) × G) :=
  {p | p.1.isLeft}

variable {T}

theorem mem_colCoords_iff {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V}
    {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)} (hM : IsIncidence T row loc edge M) {u w : T.V}
    (i : ρ) (j : κ ⊕ ε) (g h : G) (hh : h ∈ (M i j).coeff.support) :
    (j, h⁻¹ * g) ∈ colCoords T loc edge (treeSide T.graph u w) ↔
      g⁻¹ • row i ∈ treeSide T.graph u w ∨
        (g⁻¹ • row i = w ∧ (j, h⁻¹ * g) ∈ edgeCoords T (κ := κ) edge s(u, w)) := by
  rcases j with j | j
  · have h1 := hM.2.1 i j h hh
    simp only [colCoords, edgeCoords, Set.mem_ofPred_eq, Sum.elim_inl, mul_inv_rev, inv_inv,
      and_false, or_false, mul_smul, h1]
  · have hadj : T.graph.Adj ((h⁻¹ * g)⁻¹ • (edge j).1) ((h⁻¹ * g)⁻¹ • (edge j).2) :=
      T.adj_smul _ (hM.1 j)
    simp only [colCoords, edgeCoords, Set.mem_ofPred_eq, Sum.elim_inr]
    rcases hM.2.2 i j h hh with h1 | h1
    · have h2 : (h⁻¹ * g)⁻¹ • (edge j).1 = g⁻¹ • row i := by
        rw [mul_inv_rev, inv_inv, mul_smul, h1]
      rw [← h2]
      exact mem_treeSide_or_iff hadj
    · have h2 : (h⁻¹ * g)⁻¹ • (edge j).2 = g⁻¹ • row i := by
        rw [mul_inv_rev, inv_inv, mul_smul, h1]
      rw [← h2, or_comm, Sym2.eq_swap (a := (h⁻¹ * g)⁻¹ • (edge j).1)]
      exact mem_treeSide_or_iff hadj.symm

theorem convolve_indicator_treeSide [Fintype κ] [Fintype ε] {row : ρ → T.V} {loc : κ → T.V}
    {edge : ε → T.V × T.V} {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}
    (hM : IsIncidence T row loc edge M) {u w : T.V} (huw : T.graph.Adj u w)
    (x : (κ ⊕ ε) × G → ℂ) :
    convolve M ((colCoords T loc edge (treeSide T.graph u w)).indicator x) =
      (rowCoords T row (treeSide T.graph u w)).indicator (convolve M x) +
        (rowCoords T row {w}).indicator
          (convolve M ((edgeCoords T (κ := κ) edge s(u, w)).indicator x)) := by
  funext p
  obtain ⟨i, g⟩ := p
  rw [Pi.add_apply]
  have hcoord : ∀ (j : κ ⊕ ε) (h : G), h ∈ (M i j).coeff.support →
      ((j, h⁻¹ * g) ∈ colCoords T loc edge (treeSide T.graph u w) ↔
        g⁻¹ • row i ∈ treeSide T.graph u w ∨
          (g⁻¹ • row i = w ∧ (j, h⁻¹ * g) ∈ edgeCoords T (κ := κ) edge s(u, w))) :=
    fun j h hh => mem_colCoords_iff hM i j g h hh
  by_cases hy : g⁻¹ • row i ∈ treeSide T.graph u w
  · have hyw : (i, g) ∉ rowCoords T row {w} := fun h' =>
      notMem_treeSide T.isTree.isAcyclic huw ((Set.mem_singleton_iff.1 h') ▸ hy)
    rw [Set.indicator_of_mem (show (i, g) ∈ rowCoords T row (treeSide T.graph u w) from hy),
      Set.indicator_of_notMem hyw, add_zero]
    simp only [convolve, Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h hh => ?_
    rw [Set.indicator_of_mem ((hcoord j h hh).2 (Or.inl hy))]
  · rw [Set.indicator_of_notMem
      (show (i, g) ∉ rowCoords T row (treeSide T.graph u w) from hy), zero_add]
    by_cases hw : g⁻¹ • row i = w
    · rw [Set.indicator_of_mem (show (i, g) ∈ rowCoords T row {w} from hw)]
      simp only [convolve, Finsupp.sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h hh => ?_
      by_cases hc : (j, h⁻¹ * g) ∈ edgeCoords T (κ := κ) edge s(u, w)
      · rw [Set.indicator_of_mem hc, Set.indicator_of_mem ((hcoord j h hh).2 (Or.inr ⟨hw, hc⟩))]
      · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem fun hm => by
          rcases (hcoord j h hh).1 hm with h' | ⟨-, h'⟩
          · exact hy h'
          · exact hc h']
    · rw [Set.indicator_of_notMem (show (i, g) ∉ rowCoords T row {w} from hw)]
      simp only [convolve, Finsupp.sum]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun h hh => ?_
      rw [Set.indicator_of_notMem fun hm => by
        rcases (hcoord j h hh).1 hm with h' | ⟨h', -⟩
        · exact hy h'
        · exact hw h', mul_zero]

theorem convolveCLM_l2Select_treeSide [Fintype ρ] [Fintype κ] [Fintype ε] {row : ρ → T.V}
    {loc : κ → T.V} {edge : ε → T.V × T.V} {M : Matrix ρ (κ ⊕ ε) (MonoidAlgebra ℂ G)}
    (hM : IsIncidence T row loc edge M) {u w : T.V} (huw : T.graph.Adj u w)
    (x : L2 ((κ ⊕ ε) × G)) :
    convolveCLM M (l2Select (colCoords T loc edge (treeSide T.graph u w)) x) =
      l2Select (rowCoords T row (treeSide T.graph u w)) (convolveCLM M x) +
        l2Select (rowCoords T row {w})
          (convolveCLM M (l2Select (edgeCoords T (κ := κ) edge s(u, w)) x)) := by
  refine lp.ext ?_
  rw [lp.coeFn_add, convolveCLM_apply, coe_l2Select, coe_l2Select, coe_l2Select,
    convolveCLM_apply, convolveCLM_apply, coe_l2Select]
  exact convolve_indicator_treeSide hM huw x

end Incidence

end B0194
