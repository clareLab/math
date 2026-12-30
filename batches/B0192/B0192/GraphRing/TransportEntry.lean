module

public import B0192.GraphRing.StabilizerAction
public import B0192.GraphRing.IncidenceEntry

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G}

inductive IsTransportEntry (T : TreeAction G) (X : CrossedProduct K G)
    (x y : T.V) : X.R → Prop
  | zero : IsTransportEntry T X x y 0
  | add {a b} : IsTransportEntry T X x y a → IsTransportEntry T X x y b →
      IsTransportEntry T X x y (a + b)
  | unit (u : X.homogeneousUnits ⊤) (h : X.totalDegree u • y = x) :
      IsTransportEntry T X x y (X.homogeneousValue u)

variable {x y z : T.V} {a b : X.R}

theorem IsIncidenceEntry.transport {H : Subgroup (⊤ : Subgroup G)} {s : X.subgroupRing H}
    (h : X.IsIncidenceEntry H x y s) : IsTransportEntry T X x y s.val := by
  induction h with
  | zero => exact .zero
  | add _ _ h k => exact .add h k
  | unit u _ hu t ht => rw [ht]; exact .unit u hu

namespace IsTransportEntry

theorem mul (ha : IsTransportEntry T X x y a) (hb : IsTransportEntry T X y z b) :
    IsTransportEntry T X x z (a * b) := by
  induction ha with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ h k => rw [add_mul]; exact .add h k
  | unit u hu =>
    induction hb with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ h k => rw [mul_add]; exact .add h k
    | unit v hv =>
      rw [← X.homogeneousValue_mul]
      exact .unit _ (by rw [map_mul, mul_smul, hv, hu])

theorem sum {α : Type*} (s : Finset α) (f : α → X.R)
    (h : ∀ j ∈ s, IsTransportEntry T X x y (f j)) :
    IsTransportEntry T X x y (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun l hl => h _ (Finset.mem_insert_of_mem hl))

theorem of_sub {M : Subgroup G} (h : M ≤ stabilizer G x) (s : X.sub M) :
    IsTransportEntry T X x x s.val := by
  obtain ⟨p, hp⟩ := X.sub_subset_termSet _ s.2
  rw [← hp]
  refine sum _ _ fun g _ => ?_
  by_cases ha : p g = 0
  · simp only [ha, map_zero, zero_mul]; exact .zero
  apply unit (X.termUnit ⊤ _ ha (Subgroup.mem_top (g : G)))
  change (X.degree ⊤ _ : G) • x = x
  rw [X.degree_termUnit]
  exact h g.2

theorem mem_stabilizer (ha : IsTransportEntry T X x x a) : a ∈ X.sub (stabilizer G x) := by
  induction ha with
  | zero => exact zero_mem _
  | add _ _ h k => exact add_mem h k
  | unit u hu => exact (X.stabilizerElement T x u hu).2

theorem eq_zero (ha : IsTransportEntry T X x y a) (h : orbitRep G x ≠ orbitRep G y) :
    a = 0 := by
  induction ha with
  | zero => rfl
  | add _ _ h k => rw [h, k, zero_add]
  | unit u hu => exact (h (by rw [← hu, orbitRep_smul])).elim

end IsTransportEntry

end B0192.CrossedProduct
