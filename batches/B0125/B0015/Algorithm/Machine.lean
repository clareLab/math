module

public import B0015.Transcript.Trace

@[expose] public section

namespace B0015.Search

variable {n d : ℕ}

structure Run (n d : ℕ) where
  round : ℕ
  todo : List (Vec n)
  kept : List (Vec n)
  count : ℕ
  found : Option (Event n d)

def Run.start : Run n d := ⟨0, [], [fun _ => false], 0, none⟩

def place (pick : ℕ → Pruner n d) (goal : ℕ) (s : Run n d) (c : Vec n) : Run n d :=
  if full : (c :: s.kept).length = width d then
    { s with
      kept := ((each (tagIndex d)).erase (pick s.count (asTable _ full) s.round)).map
        (asTable _ full)
      count := s.count + 1
      found := if s.count = goal then some (asTable _ full, s.round) else s.found }
  else { s with kept := c :: s.kept }

def move (pick : ℕ → Pruner n d) (goal : ℕ) (s : Run n d) : Run n d :=
  match s.todo with
  | c :: todo => place pick goal { s with todo := todo } c
  | [] =>
    if s.round < n then
      { s with round := s.round + 1, todo := s.kept.flatMap (children s.round), kept := [] }
    else s

def steps (n d : ℕ) : ℕ := n * (2 * width d + 1)

def run (pick : ℕ → Pruner n d) (goal : ℕ) : Run n d :=
  (move pick goal)^[steps n d] Run.start

def pack (goal k : ℕ) (todo : List (Vec n)) (s : Trace n d) : Run n d :=
  ⟨k, todo, s.1, s.2.length, s.2[goal]?⟩

def Run.Bounded (s : Run n d) : Prop :=
  s.round ≤ n ∧ s.kept.length < width d ∧ s.todo.length ≤ 2 * width d ∧
    s.count + s.todo.length ≤ s.round * (2 * width d)

variable (pick : ℕ → Pruner n d) (goal : ℕ)

theorem get_concat {α : Type} (l : List α) (x : α) (j : ℕ) :
    (l ++ [x])[j]? = if l.length = j then some x else l[j]? := by
  rcases lt_trichotomy j l.length with h | h | h
  · rw [List.getElem?_append_left h, ite_eq_right (by omega)]
  · subst h
    simp
  · rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by omega)]

theorem place_pack (k : ℕ) (todo : List (Vec n)) (s : Trace n d) (c : Vec n) :
    place pick goal (pack goal k todo s) c = pack goal k todo (addLogged pick k s c) := by
  unfold place addLogged pack
  dsimp only
  split
  · simp only [List.length_append, List.length_singleton, get_concat]
  · rfl

theorem move_cons (k : ℕ) (c : Vec n) (todo : List (Vec n)) (s : Trace n d) :
    move pick goal (pack goal k (c :: todo) s) = pack goal k todo (addLogged pick k s c) := by
  rw [← place_pack]
  rfl

theorem move_fold (k : ℕ) (xs : List (Vec n)) (s : Trace n d) :
    (move pick goal)^[xs.length] (pack goal k xs s) =
      pack goal k [] (xs.foldl (addLogged pick k) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons c xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, move_cons, ih, List.foldl_cons]

theorem move_round {k : ℕ} (lt : k < n) :
    move pick goal (pack goal k [] (trace pick k)) =
      pack goal (k+1) ((trace pick k).1.flatMap (children k)) ([], (trace pick k).2) := by
  unfold move pack
  dsimp only
  rw [ite_eq_left lt]

theorem move_level {k : ℕ} (lt : k < n) :
    (move pick goal)^[2 * (trace pick k).1.length + 1] (pack goal k [] (trace pick k)) =
      pack goal (k+1) [] (trace pick (k+1)) := by
  have len : ((trace pick k).1.flatMap (children k)).length = 2 * (trace pick k).1.length := by
    simp only [List.length_flatMap, children, List.length_cons, List.length_nil,
      List.map_const', List.sum_replicate_nat]
    omega
  rw [Function.iterate_succ_apply, move_round pick goal lt, ← len, move_fold]
  rfl

theorem move_stop (s : Trace n d) :
    move pick goal (pack goal n [] s) = pack goal n [] s := by
  unfold move pack
  dsimp only
  rw [ite_eq_right (Nat.lt_irrefl n)]

theorem start_pack : (Run.start : Run n d) = pack goal 0 [] (trace pick 0) := by
  unfold Run.start pack trace
  simp

theorem move_reach {k : ℕ} (le : k ≤ n) :
    ∃ t ≤ k * (2 * width d + 1),
      (move pick goal)^[t] Run.start = pack goal k [] (trace pick k) := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _, start_pack pick goal⟩
  | succ k ih =>
    obtain ⟨t, ht, reach⟩ := ih (by omega)
    have small := (trace_bound pick k).1
    refine ⟨2 * (trace pick k).1.length + 1 + t, ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [Function.iterate_add_apply, reach, move_level pick goal (by omega)]

theorem run_pack : run pick goal = pack goal n [] (trace pick n) := by
  obtain ⟨t, ht, reach⟩ := move_reach pick goal (Nat.le_refl n)
  have split : steps n d = (steps n d - t) + t := by
    unfold steps
    omega
  rw [run, split, Function.iterate_add_apply, reach]
  exact Function.iterate_fixed (move_stop pick goal _) _

theorem run_kept : (run pick goal).kept = (trace pick n).1 := by
  rw [run_pack]
  rfl

theorem run_count : (run pick goal).count = (trace pick n).2.length := by
  rw [run_pack]
  rfl

theorem run_found : (run pick goal).found = (trace pick n).2[goal]? := by
  rw [run_pack]
  rfl

theorem start_bounded : Run.Bounded (Run.start : Run n d) := by
  unfold Run.Bounded Run.start
  have := width_two d
  simp only [List.length_cons, List.length_nil]
  omega

theorem place_bounded (s : Run n d) (c : Vec n) (small : s.kept.length < width d) :
    (place pick goal s c).round = s.round ∧ (place pick goal s c).todo = s.todo ∧
      (place pick goal s c).kept.length < width d ∧
      (place pick goal s c).count ≤ s.count + 1 := by
  by_cases full : (c :: s.kept).length = width d
  · rw [place, dite_eq_left full]
    refine ⟨rfl, rfl, ?_, Nat.le_refl _⟩
    simp only [List.length_map, List.length_erase_of_mem (mem_each ..), each_length]
    have := width_two d
    omega
  · rw [place, dite_eq_right full]
    simp only [List.length_cons] at full
    refine ⟨rfl, rfl, ?_, Nat.le_succ _⟩
    show (c :: s.kept).length < width d
    simp only [List.length_cons]
    omega

theorem move_bounded {s : Run n d} (h : Run.Bounded s) : Run.Bounded (move pick goal s) := by
  unfold Run.Bounded at h ⊢
  obtain ⟨hr, hk, ht, hc⟩ := h
  unfold move
  split
  · rename_i c todo eq
    obtain ⟨er, et, ek, ec⟩ := place_bounded pick goal { s with todo := todo } c hk
    generalize place pick goal { s with todo := todo } c = r at er et ek ec ⊢
    rw [eq, List.length_cons] at ht hc
    rw [er, et]
    dsimp only at ec ⊢
    exact ⟨hr, ek, by omega, by omega⟩
  · rename_i eq
    rw [eq, List.length_nil] at hc
    split
    · rename_i lt
      have len : (s.kept.flatMap (children s.round)).length = 2 * s.kept.length := by
        simp only [List.length_flatMap, children, List.length_cons, List.length_nil,
          List.map_const', List.sum_replicate_nat]
        omega
      have := width_two d
      dsimp only
      rw [len, List.length_nil, Nat.add_mul, Nat.one_mul]
      exact ⟨lt, by omega, by omega, by omega⟩
    · exact ⟨hr, hk, ht, by rw [eq, List.length_nil]; omega⟩

theorem reach_bounded (t : ℕ) : Run.Bounded ((move pick goal)^[t] (Run.start : Run n d)) := by
  induction t with
  | zero => exact start_bounded
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact move_bounded pick goal ih

end B0015.Search
