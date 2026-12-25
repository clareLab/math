module

public import B0015.Search.Frontier
public import B0015.Pruning.Recovery
public import B0125.Statements.Main
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0125

open B0015.Search B0015.Statements B0125.Statements

variable {n d : ℕ}

theorem addCandidate_step (pruner : Pruner n d) (k : ℕ) (s : State n) (c : Vec n) :
    (s.1.length + 1 = width d → (addCandidate pruner k s c).1.length = width d - 1 ∧
      (addCandidate pruner k s c).2 = s.2 + 1) ∧
    (s.1.length + 1 ≠ width d → (addCandidate pruner k s c).1.length = s.1.length + 1 ∧
      (addCandidate pruner k s c).2 = s.2) := by
  unfold addCandidate
  dsimp only
  split
  · rename_i full
    simp only [List.length_cons] at full
    refine ⟨fun _ => ⟨?_, rfl⟩, fun h => absurd full h⟩
    simp only [List.length_map, List.length_erase_of_mem (mem_each ..), each_length]
  · rename_i h
    simp only [List.length_cons] at h
    exact ⟨fun e => absurd e h, fun _ => ⟨rfl, rfl⟩⟩

theorem foldl_addCandidate (pruner : Pruner n d) (k : ℕ) (xs : List (Vec n)) (s : State n)
    (small : s.1.length < width d) :
    (s.1.length + xs.length < width d →
      (xs.foldl (addCandidate pruner k) s).1.length = s.1.length + xs.length ∧
      (xs.foldl (addCandidate pruner k) s).2 = s.2) ∧
    (width d ≤ s.1.length + xs.length →
      (xs.foldl (addCandidate pruner k) s).1.length = width d - 1 ∧
      (xs.foldl (addCandidate pruner k) s).2 = s.2 + (s.1.length + xs.length - (width d - 1))) := by
  induction xs generalizing s with
  | nil =>
    exact ⟨fun _ => ⟨rfl, rfl⟩,
      fun h => absurd h (by simp only [List.length_nil, Nat.add_zero]; omega)⟩
  | cons c xs ih =>
    rw [List.foldl_cons, List.length_cons]
    have two := width_two d
    have step := addCandidate_step pruner k s c
    by_cases full : s.1.length + 1 = width d
    · obtain ⟨len, cnt⟩ := step.1 full
      have next := ih (addCandidate pruner k s c) (by omega)
      refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      by_cases e : xs.length = 0
      · obtain ⟨l1, l2⟩ := next.1 (by omega)
        exact ⟨by omega, by omega⟩
      · obtain ⟨l1, l2⟩ := next.2 (by omega)
        exact ⟨l1, by omega⟩
    · obtain ⟨len, cnt⟩ := step.2 full
      have next := ih (addCandidate pruner k s c) (by omega)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨l1, l2⟩ := next.1 (by omega)
        exact ⟨by omega, by omega⟩
      · obtain ⟨l1, l2⟩ := next.2 (by omega)
        exact ⟨l1, by omega⟩

theorem width_eq (d : ℕ) : width d = 2 ^ (2 * d + 1) := by
  unfold width
  rw [pow_succ, two_mul, pow_add]
  ring

theorem flatMap_children_length (k : ℕ) (xs : List (Vec n)) :
    (xs.flatMap (children k)).length = xs.length * 2 := by
  simp only [List.length_flatMap, children, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate_nat]

theorem frontier_succ (pruner : Pruner n d) (k : ℕ) :
    frontier pruner (k + 1) = ((frontier pruner k).1.flatMap (children k)).foldl
      (addCandidate pruner (k + 1)) ([], (frontier pruner k).2) := rfl

theorem frontier_level (pruner : Pruner n d) (k : ℕ) :
    ((frontier pruner k).1.length * 2 < width d →
      (frontier pruner (k + 1)).1.length = (frontier pruner k).1.length * 2 ∧
      (frontier pruner (k + 1)).2 = (frontier pruner k).2) ∧
    (width d ≤ (frontier pruner k).1.length * 2 →
      (frontier pruner (k + 1)).1.length = width d - 1 ∧
      (frontier pruner (k + 1)).2 =
        (frontier pruner k).2 + ((frontier pruner k).1.length * 2 - (width d - 1))) := by
  have two := width_two d
  have fold := foldl_addCandidate pruner (k + 1) ((frontier pruner k).1.flatMap (children k))
    ([], (frontier pruner k).2) (by simp only [List.length_nil]; omega)
  rw [flatMap_children_length] at fold
  simp only [List.length_nil, Nat.zero_add] at fold
  rw [frontier_succ pruner k]
  exact fold

theorem frontier_small (pruner : Pruner n d) {k : ℕ} (hk : k ≤ 2 * d) :
    (frontier pruner k).1.length = 2 ^ k ∧ (frontier pruner k).2 = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨len, cnt⟩ := ih (by omega)
    have lt : 2 ^ (k + 1) < width d := by
      rw [width_eq]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [pow_succ] at lt ⊢
    obtain ⟨l1, l2⟩ := (frontier_level pruner k).1 (by rw [len]; exact lt)
    exact ⟨l1.trans (by rw [len]), l2.trans cnt⟩

theorem frontier_large (pruner : Pruner n d) {k : ℕ} (hk : 2 * d + 1 ≤ k) :
    (frontier pruner k).1.length = width d - 1 ∧
      (frontier pruner k).2 = 1 + (k - 2 * d - 1) * (width d - 1) := by
  have two := width_two d
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨len, cnt⟩ := frontier_small pruner (k := 2 * d) le_rfl
    have w : width d = 2 ^ (2 * d) * 2 := by rw [width_eq, pow_succ]
    obtain ⟨l1, l2⟩ := (frontier_level pruner (2 * d)).2 (by rw [len]; exact w.le)
    refine ⟨l1, ?_⟩
    rw [l2, cnt, len, ← w, show 2 * d + 1 - 2 * d - 1 = 0 by omega, Nat.zero_mul]
    omega
  | succ k hk ih =>
    obtain ⟨len, cnt⟩ := ih
    obtain ⟨l1, l2⟩ := (frontier_level pruner k).2 (by rw [len]; omega)
    refine ⟨l1, ?_⟩
    rw [l2, cnt, len, show k + 1 - 2 * d - 1 = (k - 2 * d - 1) + 1 by omega, Nat.add_mul,
      Nat.one_mul]
    generalize (k - 2 * d - 1) * (width d - 1) = p
    omega

theorem width_depth (n : ℕ) : width (depth n) = 2 * powTwoAbove n ^ 2 := by
  unfold width powTwoAbove depth
  ring

theorem frontier_count (pruner : Pruner n (depth n)) : (frontier pruner n).2 = queryCount n := by
  unfold queryCount
  split_ifs with h
  · exact (frontier_small pruner h).2
  · rw [(frontier_large pruner (by unfold depth; omega)).2, width_depth]
    exact Nat.add_comm _ _

end B0125
