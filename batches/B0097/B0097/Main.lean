module

public import B0097.Splitting
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0097

open Finset Statements

variable {α : Type} [DecidableEq α]

theorem nonempty_zero_blocks (A : Fin 0 → Finset α) (B : Finset α) :
    Nonempty (IntervalPartition (fun S => S ⊆ Ground A B ∧ Meets A B S) B.card) := by
  have hG : Ground A B = B := by simp [Ground]
  refine ⟨(IntervalPartition.cube B).congr fun S => ?_⟩
  rw [hG]
  exact ⟨fun h => ⟨h, Or.inr fun i => i.elim0⟩, fun h => h.1⟩

theorem nonempty_one_block (A : Fin 1 → Finset α) (B : Finset α) (hB : Disjoint (A 0) B) :
    Nonempty (IntervalPartition (fun S => S ⊆ Ground A B ∧ Meets A B S)
      (((A 0).card + B.card + 1) / 2)) := by
  have hG : Ground A B = A 0 ∪ B := by
    ext x
    simp [Ground]
  rw [← card_union_of_disjoint hB]
  refine ⟨(nonemptySubsets (A 0 ∪ B)).congr fun S => ?_⟩
  rw [hG]
  simp only [Meets, Fin.forall_fin_one]
  constructor
  · rintro ⟨hS, x, hx⟩
    refine ⟨hS, ?_⟩
    rcases mem_union.1 (hS hx) with h | h
    · exact Or.inr ⟨x, mem_inter.2 ⟨hx, h⟩⟩
    · exact Or.inl ⟨x, mem_inter.2 ⟨hx, h⟩⟩
  · rintro ⟨hS, h | h⟩
    · exact ⟨hS, h.mono inter_subset_left⟩
    · exact ⟨hS, h.mono inter_subset_left⟩

theorem sum_le_sum_halves {k : ℕ} (f : Fin k → ℕ) (i₀ : Fin k) :
    ∑ i, (f i + 1) / 2 + f i₀ / 2 ≤ ∑ i, f i := by
  have e : ∑ i, f i = ∑ i, (f i + 1) / 2 + ∑ i, f i / 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by omega
  have h : f i₀ / 2 ≤ ∑ i, f i / 2 :=
    single_le_sum (f := fun i => f i / 2) (fun i _ => Nat.zero_le _) (mem_univ i₀)
  omega

omit [DecidableEq α] in
theorem pairwise_succAbove {k : ℕ} {A : Fin (k + 1) → Finset α}
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (j : Fin (k + 1)) :
    Pairwise fun i i' => Disjoint (A (j.succAbove i)) (A (j.succAbove i')) :=
  fun _ _ h => hA (Fin.succAbove_right_injective.ne h)

theorem card_biUnion_succAbove {k : ℕ} {A : Fin (k + 1) → Finset α}
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (j : Fin (k + 1)) :
    (univ.biUnion fun i => A (j.succAbove i)).card = ∑ i, (A (j.succAbove i)).card :=
  card_biUnion fun _ _ _ _ h => pairwise_succAbove hA j h

theorem half_total (k : ℕ) (A : Fin k → Finset α) (B : Finset α)
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (hB : ∀ i, Disjoint (A i) B) :
    Nonempty (IntervalPartition (fun S => S ⊆ Ground A B ∧ Meets A B S)
      ((∑ i, (A i).card + B.card + 1) / 2)) := by
  induction k with
  | zero =>
    obtain ⟨C⟩ := nonempty_zero_blocks A B
    exact ⟨C.mono (by simp only [univ_eq_empty, sum_empty]; omega)⟩
  | succ k ih =>
    rcases k with _ | k
    · obtain ⟨C⟩ := nonempty_one_block A B (hB 0)
      exact ⟨C.mono (by rw [Fin.sum_univ_one])⟩
    obtain ⟨j, -, hj⟩ := exists_min_image univ (fun i => (A i).card) univ_nonempty
    have hsum : ∑ i, (A i).card = (A j).card + ∑ i, (A (j.succAbove i)).card :=
      Fin.sum_univ_succAbove _ j
    have hC := card_biUnion_succAbove hA j
    have hle : (A j).card ≤ ∑ i, (A (j.succAbove i)).card :=
      (hj (j.succAbove 0) (mem_univ _)).trans
        (single_le_sum (f := fun i => (A (j.succAbove i)).card) (fun i _ => Nat.zero_le _)
          (mem_univ 0))
    refine nonempty_of_split A B j hA hB _ (fun _ => by rw [hC]; omega) fun _ => ?_
    obtain ⟨C⟩ := ih (fun i => A (j.succAbove i)) (pairwise_succAbove hA j) fun i => hB _
    exact ⟨C.mono (by omega)⟩

theorem sum_halves (k : ℕ) (A : Fin (k + 1) → Finset α) (B : Finset α)
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (hB : ∀ i, Disjoint (A i) B) :
    Nonempty (IntervalPartition (fun S => S ⊆ Ground A B ∧ Meets A B S)
      (∑ i, ((A i).card + 1) / 2 + ((B.card + 1) / 2 - 1))) := by
  induction k with
  | zero =>
    obtain ⟨C⟩ := nonempty_one_block A B (hB 0)
    exact ⟨C.mono (by rw [Fin.sum_univ_one]; omega)⟩
  | succ k ih =>
    obtain ⟨j, -, hj⟩ := exists_min_image univ (fun i => (A i).card) univ_nonempty
    have hsum : ∑ i, ((A i).card + 1) / 2 =
        ((A j).card + 1) / 2 + ∑ i, ((A (j.succAbove i)).card + 1) / 2 :=
      Fin.sum_univ_succAbove (fun i => ((A i).card + 1) / 2) j
    have hC := card_biUnion_succAbove hA j
    have hle := sum_le_sum_halves (fun i => (A (j.succAbove i)).card) 0
    have hj₀ : (A j).card ≤ (A (j.succAbove 0)).card := hj _ (mem_univ _)
    refine nonempty_of_split A B j hA hB _ (fun hBn => by have := hBn.card_pos; rw [hC]; omega)
      fun _ => ?_
    obtain ⟨C⟩ := ih (fun i => A (j.succAbove i)) (pairwise_succAbove hA j) fun i => hB _
    exact ⟨C.mono (by omega)⟩

theorem intervalPartitionBounds : Statements.IntervalPartitionBounds := by
  intro α _ k A B hA hB
  refine ⟨?_, ?_⟩
  · obtain ⟨C⟩ := half_total k A B hA hB
    exact C.exists_partition (Ground A B) (Meets A B) fun S => Iff.rfl
  · rcases k with _ | k
    · obtain ⟨C⟩ := half_total 0 A B hA hB
      exact (C.mono (by simp only [univ_eq_empty, sum_empty]; omega)).exists_partition
        (Ground A B) (Meets A B) fun S => Iff.rfl
    obtain ⟨C⟩ := sum_halves k A B hA hB
    exact C.exists_partition (Ground A B) (Meets A B) fun S => Iff.rfl

end B0097
