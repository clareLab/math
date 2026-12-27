module

public import B0073.Statements.Main

@[expose] public section

namespace B0152

open B0073 Finset

variable (N : Network)

def orient : N.V → List N.E → List (N.E × Bool)
  | _, [] => []
  | u, e :: l =>
    if (N.ends e).1 = u then (e, true) :: orient (N.ends e).2 l
    else (e, false) :: orient (N.ends e).1 l

inductive IsEdgeWalk : N.V → List N.E → N.V → Prop
  | nil (u : N.V) : IsEdgeWalk u [] u
  | forward {u w : N.V} {e : N.E} {l : List N.E} :
      (N.ends e).1 = u → IsEdgeWalk (N.ends e).2 l w → IsEdgeWalk u (e :: l) w
  | backward {u w : N.V} {e : N.E} {l : List N.E} :
      (N.ends e).1 ≠ u → (N.ends e).2 = u → IsEdgeWalk (N.ends e).1 l w →
        IsEdgeWalk u (e :: l) w

def stepFlow (a : N.E × Bool) : N.E → Bool → ℝ :=
  fun e b => if a = (e, b) then 1 else 0

def walkFlow (l : List (N.E × Bool)) : N.E → Bool → ℝ :=
  fun e b => (l.map fun a => stepFlow N a e b).sum

theorem orient_nil (u : N.V) : orient N u [] = [] := rfl

theorem orient_cons_of_eq {u : N.V} {e : N.E} (l : List N.E) (h : (N.ends e).1 = u) :
    orient N u (e :: l) = (e, true) :: orient N (N.ends e).2 l := by
  simp [orient, h]

theorem orient_cons_of_ne {u : N.V} {e : N.E} (l : List N.E) (h : (N.ends e).1 ≠ u) :
    orient N u (e :: l) = (e, false) :: orient N (N.ends e).1 l := by
  simp [orient, h]

theorem map_fst_orient (u : N.V) (l : List N.E) : (orient N u l).map Prod.fst = l := by
  induction l generalizing u with
  | nil => rfl
  | cons e l ih =>
    by_cases h : (N.ends e).1 = u
    · rw [orient_cons_of_eq N l h, List.map_cons, ih]
    · rw [orient_cons_of_ne N l h, List.map_cons, ih]

theorem stepFlow_nonneg (a : N.E × Bool) (e : N.E) (b : Bool) : 0 ≤ stepFlow N a e b := by
  unfold stepFlow
  split_ifs <;> norm_num

theorem walkFlow_nonneg (l : List (N.E × Bool)) (e : N.E) (b : Bool) : 0 ≤ walkFlow N l e b :=
  List.sum_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact stepFlow_nonneg N a e b

theorem walkFlow_nil (e : N.E) (b : Bool) : walkFlow N [] e b = 0 := rfl

theorem walkFlow_cons (a : N.E × Bool) (l : List (N.E × Bool)) (e : N.E) (b : Bool) :
    walkFlow N (a :: l) e b = stepFlow N a e b + walkFlow N l e b := by
  simp [walkFlow]

theorem walkFlow_orient_add (u : N.V) (l : List N.E) (e : N.E) :
    walkFlow N (orient N u l) e true + walkFlow N (orient N u l) e false =
      ((l.countP fun f => f = e : ℕ) : ℝ) := by
  induction l generalizing u with
  | nil => simp [orient_nil, walkFlow_nil]
  | cons f l ih =>
    by_cases h : (N.ends f).1 = u
    · rw [orient_cons_of_eq N l h, walkFlow_cons, walkFlow_cons, List.countP_cons]
      have := ih (N.ends f).2
      by_cases hf : f = e
      · subst hf
        simp [stepFlow]
        linarith
      · simp [stepFlow, hf]
        linarith
    · rw [orient_cons_of_ne N l h, walkFlow_cons, walkFlow_cons, List.countP_cons]
      have := ih (N.ends f).1
      by_cases hf : f = e
      · subst hf
        simp [stepFlow]
        linarith
      · simp [stepFlow, hf]
        linarith

theorem netOutflow_add (f g : N.E → Bool → ℝ) (v : N.V) :
    N.netOutflow (fun e b => f e b + g e b) v = N.netOutflow f v + N.netOutflow g v := by
  unfold Network.netOutflow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => by ring

theorem netOutflow_zero (v : N.V) : N.netOutflow (fun _ _ => 0) v = 0 := by
  simp [Network.netOutflow]

theorem netOutflow_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → N.E → Bool → ℝ)
    (v : N.V) :
    N.netOutflow (fun e b => ∑ x ∈ s, c x * g x e b) v = ∑ x ∈ s, c x * N.netOutflow (g x) v := by
  unfold Network.netOutflow
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem netOutflow_stepFlow (a : N.E × Bool) (v : N.V) :
    N.netOutflow (stepFlow N a) v = (if a.2 then 1 else -1) *
      ((if v = (N.ends a.1).1 then 1 else 0) - (if v = (N.ends a.1).2 then 1 else 0)) := by
  obtain ⟨e₀, b₀⟩ := a
  unfold Network.netOutflow stepFlow
  have key : ∀ e : N.E, ((if (e₀, b₀) = (e, true) then (1 : ℝ) else 0) -
      (if (e₀, b₀) = (e, false) then 1 else 0)) *
      ((if (N.ends e).1 = v then 1 else 0) - (if (N.ends e).2 = v then 1 else 0)) =
      if e₀ = e then (if b₀ then 1 else -1) *
        ((if v = (N.ends e₀).1 then 1 else 0) - (if v = (N.ends e₀).2 then 1 else 0)) else 0 := by
    intro e
    by_cases he : e₀ = e
    · subst he
      cases b₀ <;> simp [eq_comm]
    · simp [he]
  simp_rw [key]
  rw [Finset.sum_ite_eq]
  simp

theorem netOutflow_walkFlow_cons (a : N.E × Bool) (l : List (N.E × Bool)) (v : N.V) :
    N.netOutflow (walkFlow N (a :: l)) v =
      N.netOutflow (stepFlow N a) v + N.netOutflow (walkFlow N l) v := by
  have : walkFlow N (a :: l) = fun e b => stepFlow N a e b + walkFlow N l e b := by
    funext e b
    exact walkFlow_cons N a l e b
  rw [this, netOutflow_add]

theorem netOutflow_walkFlow {u w : N.V} {l : List N.E} (h : IsEdgeWalk N u l w) (v : N.V) :
    N.netOutflow (walkFlow N (orient N u l)) v =
      (if v = u then 1 else 0) - (if v = w then 1 else 0) := by
  induction h with
  | nil u =>
    rw [orient_nil]
    have : walkFlow N [] = fun _ _ => 0 := rfl
    rw [this, netOutflow_zero]
    ring
  | @forward u w e l h1 _ ih =>
    rw [orient_cons_of_eq N l h1, netOutflow_walkFlow_cons, ih, netOutflow_stepFlow, h1]
    simp only [ite_true]
    ring
  | @backward u w e l h1 h2 _ ih =>
    rw [orient_cons_of_ne N l h1, netOutflow_walkFlow_cons, ih, netOutflow_stepFlow, h2]
    simp only [Bool.false_eq_true, ite_false]
    ring

end B0152
