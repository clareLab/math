module

public import B0015.Concrete.Rows
public import B0015.Algorithm.Machine
public import B0015.Transcript.Replay

@[expose] public section

namespace B0015.Search

open B0015.Statements

variable {n d : ℕ}

structure Config where
  round : ℕ
  todo : List Word
  kept : List Word
  count : ℕ
  found : Option (List Word × ℕ)

def Config.start (n : ℕ) : Config := ⟨0, [], [List.replicate n false], 0, none⟩

def placeAt (n d : ℕ) (ys : List Word) (goal : ℕ) (s : Config) (c : Word) : Config :=
  if (c :: s.kept).length = width d then
    { s with
      kept := (c :: s.kept).eraseIdx (lowTagAt n d (wordBit (ys.getD s.count [])))
      count := s.count + 1
      found := if s.count = goal then some (c :: s.kept, s.round) else s.found }
  else { s with kept := c :: s.kept }

def moveAt (n d : ℕ) (ys : List Word) (goal : ℕ) (s : Config) : Config :=
  match s.todo with
  | c :: todo => placeAt n d ys goal { s with todo := todo } c
  | [] =>
    if s.round < n then
      { s with round := s.round + 1, todo := s.kept.flatMap (childrenAt s.round), kept := [] }
    else s

def cycleAt (n d : ℕ) (ys : List Word) (goal : ℕ) : Config :=
  (moveAt n d ys goal)^[steps n d] (Config.start n)

def Run.toConfig (s : Run n d) : Config :=
  ⟨s.round, s.todo.map List.ofFn, s.kept.map List.ofFn, s.count,
    s.found.map fun e => (tableRows e.1, e.2)⟩

def Run.Settled (s : Run n d) : Prop := ∀ e ∈ s.found, e.2 ≤ s.round

def Config.Fits (n d : ℕ) (s : Config) : Prop :=
  s.round ≤ n ∧ s.kept.length < width d ∧ s.todo.length ≤ 2 * width d ∧
    s.count + s.todo.length ≤ s.round * (2 * width d) ∧
    (∀ w ∈ s.todo, w.length = n) ∧ (∀ w ∈ s.kept, w.length = n) ∧
    ∀ e ∈ s.found, e.1.length = width d ∧ (∀ w ∈ e.1, w.length = n) ∧ e.2 ≤ n

theorem round_toConfig (s : Run n d) : s.toConfig.round = s.round := rfl

theorem todo_toConfig (s : Run n d) : s.toConfig.todo = s.todo.map List.ofFn := rfl

theorem kept_toConfig (s : Run n d) : s.toConfig.kept = s.kept.map List.ofFn := rfl

theorem count_toConfig (s : Run n d) : s.toConfig.count = s.count := rfl

theorem found_toConfig (s : Run n d) :
    s.toConfig.found = s.found.map fun e => (tableRows e.1, e.2) := rfl

theorem kept_rows (ys : List Word) (k r : ℕ) (xs : List (Vec n)) (full : xs.length = width d) :
    (((each (tagIndex d)).erase (answerPruner n d ys k (asTable xs full) r)).map
      (asTable xs full)).map List.ofFn =
      (xs.map List.ofFn).eraseIdx (lowTagAt n d (wordBit (ys.getD k []))) := by
  rw [erase_asTable, ← lowTag_index, List.eraseIdx_map]
  rfl

theorem place_toConfig (ys : List Word) (goal : ℕ) (s : Run n d) (c : Vec n) :
    placeAt n d ys goal s.toConfig (List.ofFn c) =
      (place (answerPruner n d ys) goal s c).toConfig := by
  obtain ⟨r, todo, kept, cnt, found⟩ := s
  by_cases full : (c :: kept).length = width d
  · have full' : (List.ofFn c :: kept.map List.ofFn).length = width d := by
      simpa using full
    unfold placeAt place Run.toConfig
    dsimp only
    rw [ite_eq_left full', dite_eq_left full]
    dsimp only
    congr 1
    · exact (kept_rows ys cnt r (c :: kept) full).symm
    · split_ifs
      · exact congrArg some (Prod.ext (tableRows_asTable (c :: kept) full).symm rfl)
      · rfl
  · have full' : ¬ (List.ofFn c :: kept.map List.ofFn).length = width d := by
      simpa using full
    unfold placeAt place Run.toConfig
    dsimp only
    rw [ite_eq_right full', dite_eq_right full]
    rfl

theorem move_toConfig (ys : List Word) (goal : ℕ) (s : Run n d) :
    moveAt n d ys goal s.toConfig = (move (answerPruner n d ys) goal s).toConfig := by
  obtain ⟨r, todo, kept, cnt, found⟩ := s
  cases todo with
  | cons c todo => exact place_toConfig ys goal ⟨r, todo, kept, cnt, found⟩ c
  | nil =>
    show (if r < n then _ else _) = Run.toConfig (if r < n then _ else _)
    split_ifs
    · show Config.mk (r + 1) ((kept.map List.ofFn).flatMap (childrenAt r)) [] cnt _ =
        Config.mk (r + 1) ((kept.flatMap (children r)).map List.ofFn) [] cnt _
      rw [flatMap_children]
      rfl
    · rfl

theorem iterate_toConfig (ys : List Word) (goal t : ℕ) (s : Run n d) :
    (moveAt n d ys goal)^[t] s.toConfig = ((move (answerPruner n d ys) goal)^[t] s).toConfig := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, move_toConfig, ih]

theorem start_toConfig : (Run.start : Run n d).toConfig = Config.start n := by
  show Config.mk 0 [] [List.ofFn (fun _ : Fin n => false)] 0 none = _
  rw [ofFn_false]
  rfl

theorem reachAt_eq (ys : List Word) (goal t : ℕ) :
    (moveAt n d ys goal)^[t] (Config.start n) =
      ((move (answerPruner n d ys) goal)^[t] Run.start).toConfig := by
  rw [← start_toConfig (d := d), iterate_toConfig]

theorem cycleAt_eq (ys : List Word) (goal : ℕ) :
    cycleAt n d ys goal = (run (answerPruner n d ys) goal).toConfig := by
  rw [cycleAt, run, reachAt_eq]

theorem cycleAt_kept (ys : List Word) (goal : ℕ) :
    (cycleAt n d ys goal).kept = (trace (answerPruner n d ys) n).1.map List.ofFn := by
  rw [cycleAt_eq, kept_toConfig, run_kept]

theorem cycleAt_count (ys : List Word) (goal : ℕ) :
    (cycleAt n d ys goal).count = (trace (answerPruner n d ys) n).2.length := by
  rw [cycleAt_eq, count_toConfig, run_count]

theorem cycleAt_found (ys : List Word) (goal : ℕ) :
    (cycleAt n d ys goal).found =
      ((trace (answerPruner n d ys) n).2[goal]?).map fun e => (tableRows e.1, e.2) := by
  rw [cycleAt_eq, found_toConfig, run_found]

theorem cycleAt_replay (ys : List Word) (goal : ℕ) :
    (cycleAt n d ys goal).kept = (replay n d ys).1.map List.ofFn ∧
      (cycleAt n d ys goal).found =
        ((replay n d ys).2[goal]?).map fun e => (tableRows e.1, e.2) :=
  ⟨cycleAt_kept ys goal, cycleAt_found ys goal⟩

variable (pick : ℕ → Pruner n d) (goal : ℕ)

theorem start_settled : (Run.start : Run n d).Settled := by
  intro e he
  cases he

theorem place_settled (s : Run n d) (c : Vec n) (h : s.Settled) :
    (place pick goal s c).Settled := by
  unfold Run.Settled at h ⊢
  intro e he
  by_cases full : (c :: s.kept).length = width d
  · rw [place, dite_eq_left full] at he ⊢
    dsimp only at he ⊢
    split_ifs at he
    · rw [Option.mem_def, Option.some_inj] at he
      rw [← he]
    · exact h e he
  · rw [place, dite_eq_right full] at he ⊢
    exact h e he

theorem move_settled {s : Run n d} (h : s.Settled) : (move pick goal s).Settled := by
  obtain ⟨r, todo, kept, cnt, found⟩ := s
  cases todo with
  | cons c todo => exact place_settled pick goal ⟨r, todo, kept, cnt, found⟩ c h
  | nil =>
    show Run.Settled (if r < n then _ else _)
    split_ifs
    · intro e he
      exact Nat.le_succ_of_le (h e he)
    · exact h

theorem reach_settled (t : ℕ) : ((move pick goal)^[t] (Run.start : Run n d)).Settled := by
  induction t with
  | zero => exact start_settled
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact move_settled pick goal ih

theorem toConfig_fits {s : Run n d} (h : s.Bounded) (h' : s.Settled) : s.toConfig.Fits n d := by
  obtain ⟨hr, hk, ht, hc⟩ := h
  have word {xs : List (Vec n)} {w : Word} (hw : w ∈ xs.map List.ofFn) : w.length = n := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact List.length_ofFn
  refine ⟨hr, ?_, ?_, ?_, fun w hw => word hw, fun w hw => word hw, ?_⟩
  · rw [kept_toConfig, List.length_map]
    exact hk
  · rw [todo_toConfig, List.length_map]
    exact ht
  · rw [todo_toConfig, List.length_map]
    exact hc
  · intro e he
    rw [found_toConfig] at he
    cases hf : s.found with
    | none =>
      rw [hf] at he
      cases he
    | some e' =>
      rw [hf] at he
      have he : some (tableRows e'.1, e'.2) = some e := he
      cases he
      exact ⟨tableRows_length _, fun w hw => tableRows_word hw, (h' e' hf).trans hr⟩

theorem reachAt_fits (ys : List Word) (t : ℕ) :
    ((moveAt n d ys goal)^[t] (Config.start n)).Fits n d := by
  rw [reachAt_eq]
  exact toConfig_fits (reach_bounded _ goal t) (reach_settled _ goal t)

theorem cycleAt_fits (ys : List Word) : (cycleAt n d ys goal).Fits n d :=
  reachAt_fits goal ys (steps n d)

end B0015.Search
