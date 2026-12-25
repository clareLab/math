module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0118

open Finset

noncomputable section

variable {n : ℕ}

def positiveNeighbours (w : Fin n → Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => w i j ≠ 0

theorem exists_heaviest_neighbours (w : Fin n → Fin n → ℝ) (K : ℕ) (i : Fin n) :
    ∃ N : Finset (Fin n), N ⊆ positiveNeighbours w i ∧ N.card ≤ K ∧
      ∀ j ∈ positiveNeighbours w i, j ∉ N → N.card = K ∧ ∀ k ∈ N, w i j ≤ w i k := by
  set P := positiveNeighbours w i
  by_cases hP : P.card ≤ K
  · exact ⟨P, subset_refl _, hP, fun j hj hjN => absurd hj hjN⟩
  push Not at hP
  obtain ⟨N, hN, hmax⟩ := Finset.exists_max_image (P.powersetCard K)
    (fun S => ∑ k ∈ S, w i k) (Finset.powersetCard_nonempty.2 hP.le)
  obtain ⟨hNP, hNK⟩ := Finset.mem_powersetCard.1 hN
  refine ⟨N, hNP, hNK.le, fun j hj hjN => ⟨hNK, fun k hk => ?_⟩⟩
  by_contra hlt
  push Not at hlt
  have hjS : j ∉ N.erase k := fun h => hjN (Finset.mem_of_mem_erase h)
  have hS : insert j (N.erase k) ∈ P.powersetCard K := by
    refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
    · exact Finset.insert_subset hj ((Finset.erase_subset k N).trans hNP)
    · have hpos : 0 < N.card := Finset.card_pos.2 ⟨k, hk⟩
      rw [Finset.card_insert_of_notMem hjS, Finset.card_erase_of_mem hk]
      omega
  have hsum : ∑ l ∈ insert j (N.erase k), w i l = ∑ l ∈ N, w i l - w i k + w i j := by
    rw [Finset.sum_insert hjS, ← Finset.add_sum_erase N (fun l => w i l) hk]
    ring
  have := hmax _ hS
  linarith

theorem card_filter_mem_le (N : Fin n → Finset (Fin n)) {K : ℕ} (hN : ∀ i, (N i).card ≤ K) :
    (univ.filter fun e : Fin n × Fin n => e.2 ∈ N e.1).card ≤ n * K := by
  have hsub : (univ.filter fun e : Fin n × Fin n => e.2 ∈ N e.1) ⊆
      univ.biUnion fun i => (N i).image fun j => (i, j) := by
    intro e he
    rw [mem_filter] at he
    rw [mem_biUnion]
    exact ⟨e.1, mem_univ _, mem_image.2 ⟨e.2, he.2, rfl⟩⟩
  calc _ ≤ (univ.biUnion fun i => (N i).image fun j => (i, j)).card := card_le_card hsub
    _ ≤ ∑ i, ((N i).image fun j => (i, j)).card := card_biUnion_le
    _ ≤ ∑ _i : Fin n, K := Finset.sum_le_sum fun i _ => card_image_le.trans (hN i)
    _ = n * K := by simp

theorem card_filter_mem_le' (N : Fin n → Finset (Fin n)) {K : ℕ} (hN : ∀ i, (N i).card ≤ K) :
    (univ.filter fun e : Fin n × Fin n => e.1 ∈ N e.2).card ≤ n * K := by
  have hsub : (univ.filter fun e : Fin n × Fin n => e.1 ∈ N e.2) ⊆
      univ.biUnion fun j => (N j).image fun i => (i, j) := by
    intro e he
    rw [mem_filter] at he
    rw [mem_biUnion]
    exact ⟨e.2, mem_univ _, mem_image.2 ⟨e.1, he.2, rfl⟩⟩
  calc _ ≤ (univ.biUnion fun j => (N j).image fun i => (i, j)).card := card_le_card hsub
    _ ≤ ∑ j, ((N j).image fun i => (i, j)).card := card_biUnion_le
    _ ≤ ∑ _j : Fin n, K := Finset.sum_le_sum fun j _ => card_image_le.trans (hN j)
    _ = n * K := by simp

end

end B0118
