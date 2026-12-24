module

public import B0015.Search.Layout

@[expose] public section

namespace B0015.Search

variable {n d : ℕ}

def Live (F : Formula (Fin n)) (k : ℕ) (c : Vec n) : Prop :=
  ∃ x, accepts F x = true ∧ matchesAt k x c

abbrev Pruner (n d : ℕ) := Table n d → ℕ → Tag d

def KeepsLive (F : Formula (Fin n)) (drop : Pruner n d) : Prop :=
  ∀ T k, (∃ t, Live F k (T t)) → ∃ t, t ≠ drop T k ∧ Live F k (T t)

abbrev State (n : ℕ) := List (Vec n) × ℕ

def asTable (xs : List (Vec n)) (full : xs.length = width d) : Table n d :=
  fun t => xs[(tagIndex d t).val]'(by rw [full]; exact (tagIndex d t).isLt)

def addCandidate (drop : Pruner n d) (k : ℕ) (s : State n) (c : Vec n) : State n :=
  let xs := c :: s.1
  if full : xs.length = width d then
    let T := asTable xs full
    let bad := drop T k
    (((each (tagIndex d)).erase bad).map T, s.2 + 1)
  else (xs, s.2)

def children (k : ℕ) (c : Vec n) : List (Vec n) :=
  [fun i => if i.val = k then false else c i, fun i => if i.val = k then true else c i]

def frontier (drop : Pruner n d) : ℕ → State n
  | 0 => ([fun _ => false], 0)
  | k + 1 =>
    let s := frontier drop k
    (s.1.flatMap (children k)).foldl (addCandidate drop (k+1)) ([], s.2)

def solve (F : Formula (Fin n)) (drop : Pruner n d) : Option (Vec n) :=
  (frontier drop n).1.find? (accepts F)

theorem width_two (d : ℕ) : 2 ≤ width d := by
  unfold width
  have one : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  exact Nat.mul_le_mul one (Nat.mul_le_mul_right 2 one)

private theorem asTable_surj {xs : List (Vec n)} (full : xs.length = width d)
    {c : Vec n} (hc : c ∈ xs) : ∃ t, asTable xs full t = c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  refine ⟨(tagIndex d).symm ⟨i, full ▸ hi⟩, ?_⟩
  simp [asTable]

variable (drop : Pruner n d)

private theorem addCandidate_size (k : ℕ) (s : State n) (c : Vec n) (small : s.1.length < width d) :
    (addCandidate drop k s c).1.length < width d ∧ (addCandidate drop k s c).2 ≤ s.2 + 1 := by
  unfold addCandidate
  dsimp only
  split
  · simp only [List.length_map, List.length_erase_of_mem (mem_each ..), each_length]
    have := width_two d
    omega
  · rename_i h
    simp only [List.length_cons] at h ⊢
    omega

private theorem load_size (k : ℕ) (xs : List (Vec n)) (s : State n)
    (small : s.1.length < width d) :
    (xs.foldl (addCandidate drop k) s).1.length < width d ∧
    (xs.foldl (addCandidate drop k) s).2 ≤ s.2 + xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨small, Nat.le_refl _⟩
  | cons c xs ih =>
    obtain ⟨ok, rate⟩ := addCandidate_size drop k s c small
    obtain ⟨bound, cost⟩ := ih _ ok
    rw [List.foldl_cons, List.length_cons]
    exact ⟨bound, by omega⟩

theorem frontier_bound (k : ℕ) :
    (frontier drop k).1.length < width d ∧ (frontier drop k).2 ≤ k * (2 * width d) := by
  induction k with
  | zero => simp [frontier]; have := width_two d; omega
  | succ k ih =>
    have len (xs : List (Vec n)) : (xs.flatMap (children k)).length = xs.length * 2 := by
      simp only [List.length_flatMap, children, List.length_cons, List.length_nil,
        List.map_const', List.sum_replicate_nat]
    obtain ⟨small, calls⟩ := load_size drop (k+1) ((frontier drop k).1.flatMap (children k))
      ([], (frontier drop k).2) (by simp; have := width_two d; omega)
    rw [frontier]
    rw [len] at calls
    exact ⟨small, by rw [Nat.succ_mul]; omega⟩

variable {drop} {F : Formula (Fin n)} {k : ℕ}

private theorem addCandidate_live (safe : KeepsLive F drop) {s : State n} {c : Vec n}
    (live : ∃ x ∈ c :: s.1, Live F k x) : ∃ x ∈ (addCandidate drop k s c).1, Live F k x := by
  unfold addCandidate
  dsimp only
  split
  · rename_i full
    obtain ⟨x, hx, ok⟩ := live
    obtain ⟨t, rfl⟩ := asTable_surj full hx
    obtain ⟨u, ne, good⟩ := safe (asTable _ full) k ⟨t, ok⟩
    exact ⟨_, List.mem_map_of_mem ((List.mem_erase_of_ne ne).mpr (mem_each ..)), good⟩
  · exact live

private theorem load_live (safe : KeepsLive F drop) (xs : List (Vec n)) (s : State n)
    (live : ∃ x ∈ s.1 ++ xs, Live F k x) :
    ∃ x ∈ (xs.foldl (addCandidate drop k) s).1, Live F k x := by
  induction xs generalizing s with
  | nil => simpa using live
  | cons c xs ih =>
    rw [List.foldl_cons]
    apply ih
    obtain ⟨x, hx, ok⟩ := live
    by_cases tail : x ∈ xs
    · exact ⟨_, List.mem_append_right _ tail, ok⟩
    have old : x ∈ c :: s.1 := by
      simpa only [List.mem_append, List.mem_cons, tail, or_false, false_or, or_comm] using hx
    obtain ⟨y, hy, good⟩ := addCandidate_live (s := s) safe ⟨x, old, ok⟩
    exact ⟨_, List.mem_append_left _ hy, good⟩

theorem frontier_live (safe : KeepsLive F drop) (sat : ∃ x, accepts F x = true)
    (le : k ≤ n) : ∃ c ∈ (frontier drop k).1, Live F k c := by
  induction k with
  | zero =>
    obtain ⟨x, good⟩ := sat
    exact ⟨_, .head _, x, good, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ k ih =>
    obtain ⟨c, hc, x, good, agree⟩ := ih (by omega)
    let b := x ⟨k, le⟩
    let y : Vec n := fun i => if i.val = k then b else c i
    have mem : y ∈ children k c := by
      cases eq : b <;> simp [y, eq, children]
    rw [frontier]
    apply load_live safe
    refine ⟨y, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, mem⟩), x, good, ?_⟩
    intro i hi
    by_cases eq : i.val = k
    · exact (congrArg x (Fin.ext eq : i = ⟨k,le⟩)).trans (ite_eq_left eq).symm
    · exact (agree i (by omega)).trans (ite_eq_right eq).symm

theorem solve_sound {x : Vec n} (h : solve F drop = some x) : accepts F x = true :=
  List.find?_some h

theorem solve_iff (safe : KeepsLive F drop) :
    (solve F drop).isSome = true ↔ ∃ x, accepts F x = true := by
  rw [solve, List.find?_isSome]
  refine ⟨fun ⟨x, _, good⟩ => ⟨x, good⟩, fun sat => ?_⟩
  obtain ⟨c, hc, x, good, same⟩ := frontier_live safe sat (Nat.le_refl n)
  have eq : x = c := funext fun i => same i i.isLt
  exact ⟨c, hc, eq ▸ good⟩

end B0015.Search
