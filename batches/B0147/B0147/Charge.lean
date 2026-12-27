module

public import B0147.Levels
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0147

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Downloads B0089 Finset

theorem sum_range_le_of_chain (f τ : Nat → Nat) (m : Nat) (G : Finset Nat) :
    (∀ j ∈ G, ∀ l ∈ G, j < l → τ j ≤ τ l ∧ m ≤ ∑ t ∈ Ico (τ j) (τ l), f t) →
      ∀ a ∈ G, (∀ x ∈ G, x ≤ a) → m * (G.card - 1) ≤ ∑ t ∈ range (τ a), f t := by
  induction G using Finset.induction_on_max with
  | empty =>
    intro _ a ha
    simp at ha
  | insert a S top ih =>
    intro hyp b hb hmax
    have ba : b = a := by
      rcases mem_insert.mp hb with e | e
      · exact e
      · have h₁ := top b e
        have h₂ := hmax a (mem_insert_self a S)
        omega
    rw [ba]
    have aS : a ∉ S := fun h => lt_irrefl a (top a h)
    rw [card_insert_of_notMem aS, Nat.add_sub_cancel]
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp
    have jS := max'_mem S ne
    have below := ih
      (fun j hj l hl jl => hyp j (mem_insert_of_mem hj) l (mem_insert_of_mem hl) jl)
      (S.max' ne) jS (fun x hx => le_max' S x hx)
    obtain ⟨mono, step⟩ := hyp (S.max' ne) (mem_insert_of_mem jS) a (mem_insert_self a S)
      (top _ jS)
    have tile := sum_range_add_sum_Ico f mono
    have e₁ := Nat.mul_sub_one m S.card
    have e₂ := Nat.le_mul_of_pos_right m ne.card_pos
    omega

theorem mul_card_sub_one_le (f τ : Nat → Nat) (m L : Nat) (G : Finset Nat)
    (bound : ∀ j ∈ G, τ j ≤ L)
    (hyp : ∀ j ∈ G, ∀ l ∈ G, j < l → τ j ≤ τ l ∧ m ≤ ∑ t ∈ Ico (τ j) (τ l), f t) :
    m * (G.card - 1) ≤ ∑ t ∈ range L, f t := by
  rcases G.eq_empty_or_nonempty with rfl | ne
  · simp
  have key := sum_range_le_of_chain f τ m G hyp (G.max' ne) (max'_mem G ne)
    (fun x hx => le_max' G x hx)
  exact key.trans (sum_le_sum_of_subset (range_subset_range.mpr (bound _ (max'_mem G ne))))

theorem chains_eq (p : Shape) :
    rectangle 0 (range p.r) p.b = (range p.r).biUnion fun c => rectangle 0 {c} p.b := by
  ext v
  simp [mem_rectangle]

theorem card_split {p : Shape} {Y : Finset Nat} (hY : Y ⊆ p.vertices) :
    Y.card = (Y ∩ pathVertices p).card + ∑ c ∈ range p.r, (Y ∩ rectangle 0 {c} p.b).card := by
  have hv : Y = Y ∩ ((range p.r).biUnion fun c => rectangle 0 {c} p.b) ∪
      Y ∩ pathVertices p := by
    rw [← inter_union_distrib_left, ← chains_eq]
    exact (inter_eq_left.mpr hY).symm
  have disj : Disjoint (Y ∩ ((range p.r).biUnion fun c => rectangle 0 {c} p.b))
      (Y ∩ pathVertices p) := by
    refine disjoint_left.mpr ?_
    intro v ha hb
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_inter.mp ha).2
    obtain ⟨i, _, j, _, rfl⟩ := mem_rectangle.mp hc
    obtain ⟨x, _, y, _, e⟩ := mem_rectangle.mp (mem_inter.mp hb).2
    simp [node, Nat.pair_eq_pair] at e
  have pd : ((range p.r : Finset Nat) : Set Nat).PairwiseDisjoint
      fun c => Y ∩ rectangle 0 {c} p.b := by
    intro c _ d _ ne
    refine disjoint_left.mpr ?_
    intro v hc hd
    obtain ⟨i, hi, j, _, rfl⟩ := mem_rectangle.mp (mem_inter.mp hc).2
    obtain ⟨x, hx, y, _, e⟩ := mem_rectangle.mp (mem_inter.mp hd).2
    have same := congrArg index e
    simp only [index_node] at same
    rw [mem_singleton] at hi hx
    exact ne (by omega)
  conv_lhs => rw [hv]
  rw [card_union_of_disjoint disj, inter_biUnion, card_biUnion pd, Nat.add_comm]

variable {p : Shape} {k s : Nat}
  {T : B0089.Statements.Refutation (problem p.graph k) k s Semantic}

theorem path_card_le (hk : 0 < k) :
    p.h * p.r ≤ ∑ t ∈ Ico 0 T.last, (stepSet T t ∩ pathVertices p).card := by
  have sub := pathVertices_subset hk (window_downloadSet (T := T) (Nat.zero_le _) le_rfl)
  have size : (pathVertices p).card = p.h * p.r := by
    unfold pathVertices
    rw [rect_card, card_range]
  have := card_le_sum_inter sub
  rwa [size] at this

theorem chain_charge (hk : 0 < k) {J : Finset Nat} (hJ : J ⊆ range (p.h + 1))
    (sep : ∀ j ∈ J, ∀ l ∈ J, j < l → levelRows T j + levelRows T l < l - j)
    {c : Nat} (hc : c < p.r) :
    p.b * ((J.filter fun j => c ∈ levelAbsent T j).card - 1) ≤
      ∑ t ∈ Ico 0 T.last, (stepSet T t ∩ rectangle 0 {c} p.b).card := by
  rw [Nat.Ico_zero_eq_range]
  apply mul_card_sub_one_le _ (levelTime T) _ _ _ (fun j _ => levelTime_le_last j)
  intro j hj l hl jl
  obtain ⟨jJ, cj⟩ := mem_filter.mp hj
  obtain ⟨lJ, cl⟩ := mem_filter.mp hl
  have hlh : l ≤ p.h := Nat.lt_succ_iff.mp (mem_range.mp (hJ lJ))
  refine ⟨levelTime_mono jl.le hlh, ?_⟩
  have sub := chain_subset_window hk jl hlh hc (sep j jJ l lJ jl) cj cl
  have := card_le_sum_inter sub
  rwa [rect_card, card_singleton, Nat.one_mul] at this

theorem downloads_ge (hk : 0 < k) {J : Finset Nat} (hJ : J ⊆ range (p.h + 1))
    (sep : ∀ j ∈ J, ∀ l ∈ J, j < l → levelRows T j + levelRows T l < l - j) :
    p.h * p.r + p.b * ∑ j ∈ J, (levelAbsent T j).card ≤ T.downloads T.last + p.b * p.r := by
  have total := sum_stepSet_le (T := T) (Nat.zero_le T.last) le_rfl
  rw [T.downloads_zero, Nat.sub_zero] at total
  have split : ∑ t ∈ Ico 0 T.last, (stepSet T t).card =
      ∑ t ∈ Ico 0 T.last, (stepSet T t ∩ pathVertices p).card +
        ∑ c ∈ range p.r, ∑ t ∈ Ico 0 T.last, (stepSet T t ∩ rectangle 0 {c} p.b).card := by
    rw [sum_comm, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => card_split (stepSet_subset t)
  have path := path_card_le (T := T) hk
  have chains : ∑ c ∈ range p.r, p.b * ((J.filter fun j => c ∈ levelAbsent T j).card - 1) ≤
      ∑ c ∈ range p.r, ∑ t ∈ Ico 0 T.last, (stepSet T t ∩ rectangle 0 {c} p.b).card :=
    sum_le_sum fun c hc => chain_charge hk hJ sep (mem_range.mp hc)
  have count : ∑ c ∈ range p.r, (J.filter fun j => c ∈ levelAbsent T j).card =
      ∑ j ∈ J, (levelAbsent T j).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have hsub : levelAbsent T j ⊆ range p.r := absentChains_subset p k _
    have := card_filter (fun c => c ∈ levelAbsent T j) (range p.r)
    rw [← this, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  have each : p.b * ∑ j ∈ J, (levelAbsent T j).card ≤
      p.b * p.r + ∑ c ∈ range p.r, p.b * ((J.filter fun j => c ∈ levelAbsent T j).card - 1) := by
    rw [← count, mul_sum]
    have pr : p.b * p.r = ∑ _c ∈ range p.r, p.b := by
      simp [Nat.mul_comm]
    rw [pr, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have := Nat.mul_sub_one p.b (J.filter fun j => c ∈ levelAbsent T j).card
    omega
  omega

end B0147
