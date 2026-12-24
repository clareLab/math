module

public import B0015.Search.Frontier

@[expose] public section

namespace B0015.Search

variable {n d : ℕ}

abbrev Event (n d : ℕ) := Table n d × ℕ

abbrev Trace (n d : ℕ) := List (Vec n) × List (Event n d)

def addLogged (pick : ℕ → Pruner n d) (k : ℕ) (s : Trace n d) (c : Vec n) : Trace n d :=
  if full : (c :: s.1).length = width d then
    (((each (tagIndex d)).erase (pick s.2.length (asTable _ full) k)).map (asTable _ full),
      s.2 ++ [(asTable _ full, k)])
  else (c :: s.1, s.2)

def trace (pick : ℕ → Pruner n d) : ℕ → Trace n d
  | 0 => ([fun _ => false], [])
  | k + 1 =>
    let s := trace pick k
    (s.1.flatMap (children k)).foldl (addLogged pick (k+1)) ([], s.2)

def toState (s : Trace n d) : State n := (s.1, s.2.length)

def Sync (m : ℕ) (s s' : Trace n d) : Prop :=
  s = s' ∨ (m < s.2.length ∧ m < s'.2.length ∧ s.2.take (m+1) = s'.2.take (m+1))

theorem toState_addLogged (drop : Pruner n d) (k : ℕ) (s : Trace n d) (c : Vec n) :
    toState (addLogged (fun _ => drop) k s c) = addCandidate drop k (toState s) c := by
  unfold addLogged addCandidate toState
  dsimp only
  split_ifs <;> simp

theorem toState_fold (drop : Pruner n d) (k : ℕ) (xs : List (Vec n)) (s : Trace n d) :
    toState (xs.foldl (addLogged (fun _ => drop) k) s) =
      xs.foldl (addCandidate drop k) (toState s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons c xs ih => rw [List.foldl_cons, List.foldl_cons, ih, toState_addLogged]

theorem toState_trace (drop : Pruner n d) (k : ℕ) :
    toState (trace (fun _ => drop) k) = frontier drop k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [trace, frontier, ← ih]
    exact toState_fold drop (k+1) _ _

theorem trace_fst (drop : Pruner n d) (k : ℕ) :
    (trace (fun _ => drop) k).1 = (frontier drop k).1 :=
  congrArg Prod.fst (toState_trace drop k)

theorem trace_length (drop : Pruner n d) (k : ℕ) :
    (trace (fun _ => drop) k).2.length = (frontier drop k).2 :=
  congrArg Prod.snd (toState_trace drop k)

variable (pick : ℕ → Pruner n d)

theorem addLogged_log (k : ℕ) (s : Trace n d) (c : Vec n) : s.2 <+: (addLogged pick k s c).2 := by
  unfold addLogged
  split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

theorem fold_log (k : ℕ) (xs : List (Vec n)) (s : Trace n d) :
    s.2 <+: (xs.foldl (addLogged pick k) s).2 := by
  induction xs generalizing s with
  | nil => exact List.prefix_refl _
  | cons c xs ih => exact (addLogged_log pick k s c).trans (ih _)

theorem trace_step_log (k : ℕ) : (trace pick k).2 <+: (trace pick (k+1)).2 := by
  rw [trace]
  exact fold_log pick (k+1) _ ([], (trace pick k).2)

theorem trace_log {k k' : ℕ} (le : k ≤ k') : (trace pick k).2 <+: (trace pick k').2 := by
  induction k', le using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (trace_step_log pick k')

theorem addLogged_size (k : ℕ) (s : Trace n d) (c : Vec n) (small : s.1.length < width d) :
    (addLogged pick k s c).1.length < width d ∧
      (addLogged pick k s c).2.length ≤ s.2.length + 1 := by
  unfold addLogged
  split
  · simp only [List.length_map, List.length_erase_of_mem (mem_each ..), each_length,
      List.length_append, List.length_singleton]
    have := width_two d
    omega
  · rename_i h
    simp only [List.length_cons] at h ⊢
    omega

theorem fold_size (k : ℕ) (xs : List (Vec n)) (s : Trace n d) (small : s.1.length < width d) :
    (xs.foldl (addLogged pick k) s).1.length < width d ∧
      (xs.foldl (addLogged pick k) s).2.length ≤ s.2.length + xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨small, Nat.le_refl _⟩
  | cons c xs ih =>
    obtain ⟨ok, rate⟩ := addLogged_size pick k s c small
    obtain ⟨bound, cost⟩ := ih _ ok
    rw [List.foldl_cons, List.length_cons]
    exact ⟨bound, by omega⟩

theorem trace_bound (k : ℕ) :
    (trace pick k).1.length < width d ∧ (trace pick k).2.length ≤ k * (2 * width d) := by
  induction k with
  | zero => simp [trace]; have := width_two d; omega
  | succ k ih =>
    have len (xs : List (Vec n)) : (xs.flatMap (children k)).length = xs.length * 2 := by
      simp only [List.length_flatMap, children, List.length_cons, List.length_nil,
        List.map_const', List.sum_replicate_nat]
    obtain ⟨small, calls⟩ := fold_size pick (k+1) ((trace pick k).1.flatMap (children k))
      ([], (trace pick k).2) (by simp; have := width_two d; omega)
    rw [trace]
    rw [len] at calls
    dsimp only at calls
    exact ⟨small, by rw [Nat.succ_mul]; omega⟩

theorem prefix_get {α : Type} {a b : List α} (h : a <+: b) {j : ℕ} {e : α}
    (he : a[j]? = some e) : b[j]? = some e := by
  obtain ⟨t, rfl⟩ := h
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp he
  rw [List.getElem?_append_left hj]
  exact he

private theorem apart_extend {m : ℕ} {a b a' b' : List (Event n d)}
    (h : m < a.length ∧ m < b.length ∧ a.take (m+1) = b.take (m+1))
    (ha : a <+: a') (hb : b <+: b') :
    m < a'.length ∧ m < b'.length ∧ a'.take (m+1) = b'.take (m+1) := by
  obtain ⟨la, lb, same⟩ := h
  obtain ⟨t, rfl⟩ := ha
  obtain ⟨t', rfl⟩ := hb
  simp only [List.length_append]
  refine ⟨by omega, by omega, ?_⟩
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega), same]

private theorem addLogged_cases (pick' : ℕ → Pruner n d) (k : ℕ) (s : Trace n d) (c : Vec n) :
    addLogged pick k s c = addLogged pick' k s c ∨
      ∃ T, (addLogged pick k s c).2 = s.2 ++ [(T, k)] ∧
        (addLogged pick' k s c).2 = s.2 ++ [(T, k)] ∧
        pick s.2.length T k ≠ pick' s.2.length T k := by
  by_cases full : (c :: s.1).length = width d
  · rw [addLogged, addLogged, dite_eq_left full, dite_eq_left full]
    by_cases same : pick s.2.length (asTable _ full) k = pick' s.2.length (asTable _ full) k
    · left
      rw [same]
    · exact .inr ⟨_, rfl, rfl, same⟩
  · left
    rw [addLogged, addLogged, dite_eq_right full, dite_eq_right full]

theorem fold_sync (pick' : ℕ → Pruner n d) (m k : ℕ) (xs : List (Vec n)) (s : Trace n d)
    (agree : ∀ j < m, ∀ e, (xs.foldl (addLogged pick' k) s).2[j]? = some e →
      pick j e.1 e.2 = pick' j e.1 e.2) :
    Sync m (xs.foldl (addLogged pick k) s) (xs.foldl (addLogged pick' k) s) := by
  induction xs generalizing s with
  | nil => exact .inl rfl
  | cons c xs ih =>
    simp only [List.foldl_cons] at agree ⊢
    rcases addLogged_cases pick pick' k s c with same | ⟨T, hl, hl', ne⟩
    · rw [same]
      exact ih _ agree
    · have big : m ≤ s.2.length := by
        by_contra small
        apply ne
        apply agree _ (by omega) (T, k)
        apply prefix_get (fold_log pick' k xs _)
        rw [hl']
        simp
      right
      apply apart_extend _ (fold_log pick k xs _) (fold_log pick' k xs _)
      rw [hl, hl']
      refine ⟨?_, ?_, rfl⟩ <;> simp only [List.length_append, List.length_singleton] <;> omega

theorem trace_sync (pick' : ℕ → Pruner n d) (m k : ℕ)
    (agree : ∀ j < m, ∀ e, (trace pick' k).2[j]? = some e → pick j e.1 e.2 = pick' j e.1 e.2) :
    Sync m (trace pick k) (trace pick' k) := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih =>
    have low := ih fun j hj e he => agree j hj e (prefix_get (trace_step_log pick' k) he)
    rcases low with same | apart
    · rw [trace, trace, same]
      apply fold_sync pick pick' m (k+1)
      intro j hj e he
      apply agree j hj e
      rw [trace]
      exact he
    · right
      exact apart_extend apart (trace_step_log pick k) (trace_step_log pick' k)

theorem Sync.get {m : ℕ} {s s' : Trace n d} (h : Sync m s s') : s.2[m]? = s'.2[m]? := by
  rcases h with same | ⟨_, _, same⟩
  · rw [same]
  · have := congrArg (·[m]?) same
    simpa [List.getElem?_take] using this

theorem Sync.long {m : ℕ} {s s' : Trace n d} (h : Sync m s s') (long : m < s'.2.length) :
    m < s.2.length := by
  rcases h with same | ⟨big, _, _⟩
  · rw [same]
    exact long
  · exact big

theorem Sync.eq {m : ℕ} {s s' : Trace n d} (h : Sync m s s') (short : s'.2.length ≤ m) :
    s = s' :=
  h.resolve_right fun ⟨_, big, _⟩ => by omega

end B0015.Search
