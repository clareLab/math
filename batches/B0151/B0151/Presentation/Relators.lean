module

public import B0151.Presentation.Homomorphisms
public import B0151.Representation.Relations
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0151

open RepresentationSpace

inductive LetterRelationIndex (K : ℕ) : Type
  | letters (t t' : Fin 4) (n n' : Fin K)
  | flags (e e' : Fin (K + 1))
  | flagLetter (e : Fin (K + 1)) (t : Fin 4) (n : Fin K)
  deriving Fintype

inductive StateRelationIndex (K N : ℕ) : Type
  | stateLetter (i : Fin (N + 1)) (β : Finset (Fin (K + 1))) (t : Fin 4) (n : Fin K)
  | stateFlag (i : Fin (N + 1)) (β : Finset (Fin (K + 1))) (e : Fin (K + 1))
  | conjugateB (i : Fin (N + 1)) (β : Finset (Fin (K + 1))) (n : Fin K)
  | conjugateFlag (i : Fin (N + 1)) (β : Finset (Fin (K + 1))) (e : Fin (K + 1))
  | conjugateD (i : Fin (N + 1)) (β : Finset (Fin (K + 1))) (n : Fin K)
  | conjugateC (i : Fin (N + 1)) (β : Finset (Fin (K + 1))) (n : Fin K)
  deriving Fintype

inductive StatePairRelationIndex (K N : ℕ) : Type
  | box (i : Fin (N + 1)) (β : Finset (Fin (K + 1))) (i' : Fin (N + 1))
      (β' : Finset (Fin (K + 1))) (ε : Finset (Fin K))
  | layers (i : Fin (N + 1)) (β : Finset (Fin (K + 1))) (i' : Fin (N + 1))
      (β' : Finset (Fin (K + 1)))
  deriving Fintype

inductive RelationIndex (K N m : ℕ) : Type
  | letter (ι : LetterRelationIndex K)
  | state (ι : StateRelationIndex K N)
  | statePair (ι : StatePairRelationIndex K N)
  | command (j : Fin m)
  | stop
  deriving Fintype

variable {G : Type*} [Group G] {K N : ℕ}

def relationPair (x : ℕ → Finset (Fin (K + 1)) → G) (a b c d : Fin K → G)
    (A : Fin (K + 1) → G) (M : List (CounterCommand K)) :
    RelationIndex K N M.length → G × G
  | .letter (.letters t t' n n') =>
    (![a, b, c, d] t n * ![a, b, c, d] t' n', ![a, b, c, d] t' n' * ![a, b, c, d] t n)
  | .letter (.flags e e') => (A e * A e', A e' * A e)
  | .letter (.flagLetter e t n) =>
    if e ≠ letterFlag t n then (A e * ![a, b, c, d] t n, ![a, b, c, d] t n * A e) else (1, 1)
  | .state (.stateLetter i β t n) =>
    if letterFlag t n ∈ β then (x i β * ![a, b, c, d] t n, ![a, b, c, d] t n * x i β)
    else (1, 1)
  | .state (.stateFlag i β e) => if e ∈ β then (x i β * A e, A e * x i β) else (1, 1)
  | .state (.conjugateB i β n) =>
    if n.succ ∉ β then (conjugate (x i β) (b n), conjugate (x i β) (a n) * (x i β)⁻¹)
    else (1, 1)
  | .state (.conjugateFlag i β e) =>
    if e ∉ β then (conjugate (x i β) (A e), x i β * x i (insert e β)) else (1, 1)
  | .state (.conjugateD i β n) =>
    if 0 ∉ β then (conjugate (x i β) (d n), conjugate (x i β) (c n) * (x i β)⁻¹) else (1, 1)
  | .state (.conjugateC i β n) =>
    if 0 ∉ β ∧ n.succ ∉ β then (conjugate (x i β) (c n), conjugate (x i β) (a n)) else (1, 1)
  | .statePair (.box i β i' β' ε) =>
    if 0 ∉ β ∧ 0 ∉ β' then
      (conjugate (x i β) (zpowProd c fun n => if n ∈ ε then 1 else 0) * x i' β',
        x i' β' * conjugate (x i β) (zpowProd c fun n => if n ∈ ε then 1 else 0))
    else (1, 1)
  | .statePair (.layers i β i' β') =>
    if 0 ∈ β ∧ 0 ∉ β' then (x i β * x i' β', x i' β' * x i β) else (1, 1)
  | .command j =>
    (composeList (starOp a b) (sortedList (M.get j).decrement)
        (x (M.get j).source (flagSet (M.get j).zeroTest)),
      composeList (starOp a b) (sortedList (M.get j).increment)
        (x (M.get j).target (flagSet (M.get j).zeroTest)))
  | .stop => (x 0 {0}, 1)

omit [Group G] in
theorem letter_mem_ranges (a b c d : Fin K → G) (t : Fin 4) (n : Fin K) :
    ![a, b, c, d] t n ∈ Set.range a ∪ Set.range b ∪ Set.range c ∪ Set.range d := by
  fin_cases t
  · exact Or.inl (Or.inl (Or.inl ⟨n, rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨n, rfl⟩))
  · exact Or.inl (Or.inr ⟨n, rfl⟩)
  · exact Or.inr ⟨n, rfl⟩

omit [Group G] in
theorem exists_letter_of_mem_ranges {a b c d : Fin K → G} {u : G}
    (h : u ∈ Set.range a ∪ Set.range b ∪ Set.range c ∪ Set.range d) :
    ∃ t n, u = ![a, b, c, d] t n := by
  rcases h with ((⟨n, rfl⟩ | ⟨n, rfl⟩) | ⟨n, rfl⟩) | ⟨n, rfl⟩
  exacts [⟨0, n, rfl⟩, ⟨1, n, rfl⟩, ⟨2, n, rfl⟩, ⟨3, n, rfl⟩]

theorem pair_of_ite {c : Prop} [Decidable c] {p : G × G} (hc : c)
    (h : (if c then p else (1, 1)).1 = (if c then p else (1, 1)).2) : p.1 = p.2 := by
  rwa [ite_eq_left hc] at h

variable {x : ℕ → Finset (Fin (K + 1)) → G} {a b c d : Fin K → G} {A : Fin (K + 1) → G}
  {M : List (CounterCommand K)}

theorem relationPair_holds (R : ModuleRelations x a b c d A) (hM : MachineRelations x a b M)
    (ι : RelationIndex K N M.length) :
    (relationPair x a b c d A M ι).1 = (relationPair x a b c d A M ι).2 := by
  match ι with
  | .letter (.letters t t' n n') =>
    exact (R.letters_comm _ (letter_mem_ranges a b c d t n) _
      (letter_mem_ranges a b c d t' n')).eq
  | .letter (.flags e e') => exact (R.comm_A_A e e').eq
  | .letter (.flagLetter e t n) =>
    simp only [relationPair]
    split_ifs with h
    · rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨m, rfl⟩ <;> fin_cases t
      · exact (R.comm_A_zero_a n).eq
      · exact (R.comm_A_zero_b n).eq
      · exact absurd rfl h
      · exact absurd rfl h
      · exact (R.comm_A_a m n fun e => h (by rw [e]; rfl)).eq
      · exact (R.comm_A_b m n fun e => h (by rw [e]; rfl)).eq
      · exact (R.comm_A_c m n).eq
      · exact (R.comm_A_d m n).eq
    · rfl
  | .state (.stateLetter i β t n) =>
    simp only [relationPair]
    split_ifs with h
    · fin_cases t
      · exact (R.comm_x_a i β n h).eq
      · exact (R.comm_x_b i β n h).eq
      · exact (R.comm_x_c i β n h).eq
      · exact (R.comm_x_d i β n h).eq
    · rfl
  | .state (.stateFlag i β e) =>
    simp only [relationPair]
    split_ifs with h
    · exact (R.comm_x_A i β e h).eq
    · rfl
  | .state (.conjugateB i β n) =>
    simp only [relationPair]
    split_ifs with h
    · rfl
    · exact R.conj_b i β n h
  | .state (.conjugateFlag i β e) =>
    simp only [relationPair]
    split_ifs with h
    · rfl
    · exact R.conj_A i β e h
  | .state (.conjugateD i β n) =>
    simp only [relationPair]
    split_ifs with h
    · rfl
    · exact R.conj_d i β n h
  | .state (.conjugateC i β n) =>
    simp only [relationPair]
    split_ifs with h
    · exact R.conj_c i β n h.1 h.2
    · rfl
  | .statePair (.box i β i' β' ε) =>
    simp only [relationPair]
    split_ifs with h
    · exact (R.comm_box i β i' β' h.1 h.2 (fun n => if n ∈ ε then 1 else 0)
        fun n => by split_ifs <;> omega).eq
    · rfl
  | .statePair (.layers i β i' β') =>
    simp only [relationPair]
    split_ifs with h
    · exact (R.comm_layers i β i' β' h.1 h.2).eq
    · rfl
  | .command j => exact hM.1 (M.get j) (List.get_mem M j)
  | .stop => exact hM.2

theorem relations_of_relationPair (hx : ∀ i, N < i → ∀ β, x i β = 1)
    (h : ∀ ι : RelationIndex K N M.length,
      (relationPair x a b c d A M ι).1 = (relationPair x a b c d A M ι).2) :
    ModuleRelations x a b c d A ∧ MachineRelations x a b M := by
  refine ⟨⟨fun u hu v hv => ?_, fun e e' => h (.letter (.flags e e')), fun n m hnm => ?_,
    fun n m hnm => ?_,
    fun n m => ?_, fun n m => ?_, fun m => ?_, fun m => ?_, fun i β n hn => ?_, fun i β n hn => ?_,
    fun i β e he => ?_, fun i β n hn => ?_, fun i β n hn => ?_, fun i β n hn => ?_,
    fun i β e he => ?_, fun i β n hn => ?_, fun i β n h0 hn => ?_,
    fun i β i' β' h0 h0' ε hε => ?_, fun i β i' β' h0 h0' => ?_⟩, fun θ hθ => ?_, h .stop⟩
  · obtain ⟨t, n, rfl⟩ := exists_letter_of_mem_ranges hu
    obtain ⟨t', n', rfl⟩ := exists_letter_of_mem_ranges hv
    exact h (.letter (.letters t t' n n'))
  · exact pair_of_ite (c := n.succ ≠ letterFlag 0 m)
      (fun e => hnm (Fin.succ_injective _ e).symm) (h (.letter (.flagLetter n.succ 0 m)))
  · exact pair_of_ite (c := n.succ ≠ letterFlag 1 m)
      (fun e => hnm (Fin.succ_injective _ e).symm) (h (.letter (.flagLetter n.succ 1 m)))
  · exact pair_of_ite (c := n.succ ≠ letterFlag 2 m) (Fin.succ_ne_zero n)
      (h (.letter (.flagLetter n.succ 2 m)))
  · exact pair_of_ite (c := n.succ ≠ letterFlag 3 m) (Fin.succ_ne_zero n)
      (h (.letter (.flagLetter n.succ 3 m)))
  · exact pair_of_ite (c := (0 : Fin (K + 1)) ≠ letterFlag 0 m) (Fin.succ_ne_zero m).symm
      (h (.letter (.flagLetter 0 0 m)))
  · exact pair_of_ite (c := (0 : Fin (K + 1)) ≠ letterFlag 1 m) (Fin.succ_ne_zero m).symm
      (h (.letter (.flagLetter 0 1 m)))
  · by_cases hi : i ≤ N
    · exact pair_of_ite (c := letterFlag 0 n ∈ β) hn (h (.state (.stateLetter ⟨i, by omega⟩ β 0 n)))
    · rw [hx i (by omega) β]
      exact Commute.one_left _
  · by_cases hi : i ≤ N
    · exact pair_of_ite (c := letterFlag 1 n ∈ β) hn (h (.state (.stateLetter ⟨i, by omega⟩ β 1 n)))
    · rw [hx i (by omega) β]
      exact Commute.one_left _
  · by_cases hi : i ≤ N
    · exact pair_of_ite (c := e ∈ β) he (h (.state (.stateFlag ⟨i, by omega⟩ β e)))
    · rw [hx i (by omega) β]
      exact Commute.one_left _
  · by_cases hi : i ≤ N
    · exact pair_of_ite (c := letterFlag 2 n ∈ β) hn (h (.state (.stateLetter ⟨i, by omega⟩ β 2 n)))
    · rw [hx i (by omega) β]
      exact Commute.one_left _
  · by_cases hi : i ≤ N
    · exact pair_of_ite (c := letterFlag 3 n ∈ β) hn (h (.state (.stateLetter ⟨i, by omega⟩ β 3 n)))
    · rw [hx i (by omega) β]
      exact Commute.one_left _
  · by_cases hi : i ≤ N
    · exact pair_of_ite (c := n.succ ∉ β) hn (h (.state (.conjugateB ⟨i, by omega⟩ β n)))
    · rw [hx i (by omega) β, one_conjugate, one_conjugate, inv_one, mul_one]
  · by_cases hi : i ≤ N
    · exact pair_of_ite (c := e ∉ β) he (h (.state (.conjugateFlag ⟨i, by omega⟩ β e)))
    · rw [hx i (by omega) β, hx i (by omega) (insert e β), one_conjugate, mul_one]
  · by_cases hi : i ≤ N
    · exact pair_of_ite (c := 0 ∉ β) hn (h (.state (.conjugateD ⟨i, by omega⟩ β n)))
    · rw [hx i (by omega) β, one_conjugate, one_conjugate, inv_one, mul_one]
  · by_cases hi : i ≤ N
    · exact pair_of_ite (c := 0 ∉ β ∧ n.succ ∉ β) ⟨h0, hn⟩
        (h (.state (.conjugateC ⟨i, by omega⟩ β n)))
    · rw [hx i (by omega) β, one_conjugate, one_conjugate]
  · by_cases hi : i ≤ N
    · by_cases hi' : i' ≤ N
      · let ε' : Finset (Fin K) := Finset.univ.filter fun n => ε n = 1
        have e : (fun n => if n ∈ ε' then (1 : ℤ) else 0) = ε := funext fun n => by
          simp only [ε', Finset.mem_filter, Finset.mem_univ, true_and]
          have := hε n
          split_ifs <;> omega
        have := pair_of_ite (c := 0 ∉ β ∧ 0 ∉ β') ⟨h0, h0'⟩
          (h (.statePair (.box ⟨i, by omega⟩ β ⟨i', by omega⟩ β' ε')))
        rw [e] at this
        exact this
      · rw [hx i' (by omega) β']
        exact Commute.one_right _
    · rw [hx i (by omega) β, one_conjugate]
      exact Commute.one_left _
  · by_cases hi : i ≤ N
    · by_cases hi' : i' ≤ N
      · exact pair_of_ite (c := 0 ∈ β ∧ 0 ∉ β') ⟨h0, h0'⟩
          (h (.statePair (.layers ⟨i, by omega⟩ β ⟨i', by omega⟩ β')))
      · rw [hx i' (by omega) β']
        exact Commute.one_right _
    · rw [hx i (by omega) β]
      exact Commute.one_left _
  · obtain ⟨j, rfl⟩ := List.get_of_mem hθ
    exact h (.command j)

theorem relationPair_map {H : Type*} [Group H] (φ : G →* H) (ι : RelationIndex K N M.length) :
    relationPair (fun i β => φ (x i β)) (fun m => φ (a m)) (fun m => φ (b m))
      (fun m => φ (c m)) (fun m => φ (d m)) (fun e => φ (A e)) M ι =
      Prod.map φ φ (relationPair x a b c d A M ι) := by
  have hL : ∀ t n, ![fun m => φ (a m), fun m => φ (b m), fun m => φ (c m),
      fun m => φ (d m)] t n = φ (![a, b, c, d] t n) := fun t n => by
    fin_cases t <;> rfl
  match ι with
  | .letter (.letters t t' n n') => simp only [relationPair, hL, Prod.map, map_mul]
  | .letter (.flags e e') => simp only [relationPair, Prod.map, map_mul]
  | .letter (.flagLetter e t n) =>
    simp only [relationPair, hL]
    split_ifs <;> simp only [Prod.map, map_mul, map_one]
  | .state (.stateLetter i β t n) =>
    simp only [relationPair, hL]
    split_ifs <;> simp only [Prod.map, map_mul, map_one]
  | .state (.stateFlag i β e) =>
    simp only [relationPair]
    split_ifs <;> simp only [Prod.map, map_mul, map_one]
  | .state (.conjugateB i β n) =>
    simp only [relationPair]
    split_ifs <;> simp only [Prod.map, map_mul, map_one, map_inv, map_conjugate]
  | .state (.conjugateFlag i β e) =>
    simp only [relationPair]
    split_ifs <;> simp only [Prod.map, map_mul, map_one, map_conjugate]
  | .state (.conjugateD i β n) =>
    simp only [relationPair]
    split_ifs <;> simp only [Prod.map, map_mul, map_one, map_inv, map_conjugate]
  | .state (.conjugateC i β n) =>
    simp only [relationPair]
    split_ifs <;> simp only [Prod.map, map_one, map_conjugate]
  | .statePair (.box i β i' β' ε) =>
    simp only [relationPair]
    split_ifs <;> simp only [Prod.map, map_mul, map_one, map_conjugate, map_zpowProd]
  | .statePair (.layers i β i' β') =>
    simp only [relationPair]
    split_ifs <;> simp only [Prod.map, map_mul, map_one]
  | .command j =>
    simp only [relationPair, Prod.map, map_composeList φ (fun n f => map_starOp φ a b n f)]
  | .stop => simp only [relationPair, Prod.map, map_one]

end B0151
