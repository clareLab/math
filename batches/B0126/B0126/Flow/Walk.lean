module

public import B0073.Statements.Main

@[expose] public section

namespace B0126

open B0073 B0073.Network

namespace Network

variable (N : B0073.Network)

def tail (d : N.E × Bool) : N.V :=
  if d.2 then (N.ends d.1).1 else (N.ends d.1).2

def head (d : N.E × Bool) : N.V :=
  if d.2 then (N.ends d.1).2 else (N.ends d.1).1

def IsWalk : N.V → List (N.E × Bool) → N.V → Prop
  | u, [], w => u = w
  | u, d :: W, w => tail N d = u ∧ IsWalk (head N d) W w

variable {N}

theorem isWalk_nil {u w : N.V} : IsWalk N u [] w ↔ u = w := Iff.rfl

theorem isWalk_cons {u w : N.V} {d : N.E × Bool} {W : List (N.E × Bool)} :
    IsWalk N u (d :: W) w ↔ tail N d = u ∧ IsWalk N (head N d) W w := Iff.rfl

theorem IsWalk.append {u v w : N.V} {W W' : List (N.E × Bool)} (h : IsWalk N u W v)
    (h' : IsWalk N v W' w) : IsWalk N u (W ++ W') w := by
  induction W generalizing u with
  | nil =>
    rw [isWalk_nil] at h
    subst h
    exact h'
  | cons d W ih =>
    rw [isWalk_cons] at h
    exact ⟨h.1, ih h.2⟩

theorem isWalk_singleton (d : N.E × Bool) : IsWalk N (tail N d) [d] (head N d) :=
  ⟨rfl, rfl⟩

theorem netOutflow_add (f g : N.E → Bool → ℝ) (v : N.V) :
    N.netOutflow (fun e b => f e b + g e b) v = N.netOutflow f v + N.netOutflow g v := by
  unfold netOutflow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem netOutflow_sub_mul (f g : N.E → Bool → ℝ) (c : ℝ) (v : N.V) :
    N.netOutflow (fun e b => f e b - c * g e b) v = N.netOutflow f v - c * N.netOutflow g v := by
  unfold netOutflow
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem netOutflow_dart (d : N.E × Bool) (v : N.V) :
    N.netOutflow (fun e b => if d = (e, b) then (1 : ℝ) else 0) v =
      (if tail N d = v then 1 else 0) - (if head N d = v then 1 else 0) := by
  obtain ⟨e₀, b₀⟩ := d
  unfold netOutflow
  rw [Finset.sum_eq_single e₀ (fun e _ he => by simp [Ne.symm he]) (by simp)]
  cases b₀ <;> simp [tail, head]

theorem netOutflow_count {s t : N.V} {W : List (N.E × Bool)} (hW : IsWalk N s W t) (v : N.V) :
    N.netOutflow (fun e b => (W.count (e, b) : ℝ)) v =
      (if s = v then 1 else 0) - (if t = v then 1 else 0) := by
  induction W generalizing s with
  | nil =>
    rw [isWalk_nil] at hW
    subst hW
    simp [netOutflow]
  | cons d W ih =>
    rw [isWalk_cons] at hW
    have h : (fun e b => ((d :: W).count (e, b) : ℝ)) =
        fun e b => (W.count (e, b) : ℝ) + if d = (e, b) then 1 else 0 := by
      funext e b
      simp [List.count_cons]
    rw [h, netOutflow_add, ih hW.2, netOutflow_dart, hW.1]
    ring

end Network

end B0126
