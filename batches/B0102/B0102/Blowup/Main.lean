module

public import B0102.Blowup.Cost
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset

namespace B0102.Blowup

open B0035.Statements

theorem triangle_adj (i j : Fin 4) :
    triangleWithIsolatedVertex.Adj i j ↔ i ≠ j ∧ i.val < 3 ∧ j.val < 3 := Iff.rfl

theorem edges_adj (u v : Fin 4) : twoDisjointEdges.Adj u v ↔ u ≠ v ∧ u.val / 2 = v.val / 2 :=
  Iff.rfl

theorem sum_adj_triangle :
    ∑ i, ∑ j, triangleWithIsolatedVertex.adjMatrix ℝ i j = 6 := by
  simp (config := {decide := true}) only [Fin.sum_univ_four, SimpleGraph.adjMatrix_apply,
    triangle_adj]
  norm_num

theorem sum_adj_edges : ∑ u, ∑ v, twoDisjointEdges.adjMatrix ℝ u v = 4 := by
  simp (config := {decide := true}) only [Fin.sum_univ_four, SimpleGraph.adjMatrix_apply,
    edges_adj]
  norm_num

theorem commonPairs_eq (N : Fin 4 → Fin 4 → ℝ) :
    commonPairs triangleWithIsolatedVertex twoDisjointEdges N +
        2 * (N 0 0 * N 0 1 + N 1 0 * N 1 1 + N 2 0 * N 2 1 + N 0 2 * N 0 3 + N 1 2 * N 1 3 +
          N 2 2 * N 2 3) =
      2 * ((N 0 0 + N 1 0 + N 2 0) * (N 0 1 + N 1 1 + N 2 1) +
        (N 0 2 + N 1 2 + N 2 2) * (N 0 3 + N 1 3 + N 2 3)) := by
  unfold commonPairs
  simp (config := {decide := true}) only [Fin.sum_univ_four, SimpleGraph.adjMatrix_apply,
    triangle_adj, edges_adj]
  simp only [ite_true, ite_false]
  ring

theorem commonPairs_le (N : Fin 4 → Fin 4 → ℝ) (hN : ∀ i u, 0 ≤ N i u) :
    commonPairs triangleWithIsolatedVertex twoDisjointEdges N ≤
      2 * ((N 0 0 + N 1 0 + N 2 0) * (N 0 1 + N 1 1 + N 2 1) +
        (N 0 2 + N 1 2 + N 2 2) * (N 0 3 + N 1 3 + N 2 3)) := by
  have h := commonPairs_eq N
  have := mul_nonneg (hN 0 0) (hN 0 1)
  have := mul_nonneg (hN 1 0) (hN 1 1)
  have := mul_nonneg (hN 2 0) (hN 2 1)
  have := mul_nonneg (hN 0 2) (hN 0 3)
  have := mul_nonneg (hN 1 2) (hN 1 3)
  have := mul_nonneg (hN 2 2) (hN 2 3)
  linarith

theorem commonPairs_bound (N : Fin 4 → Fin 4 → ℝ) (c : ℝ) (hN : ∀ i u, 0 ≤ N i u)
    (hr : ∀ i, ∑ u, N i u = c) (hc : ∀ u, ∑ i, N i u = c) :
    commonPairs triangleWithIsolatedVertex twoDisjointEdges N ≤ 5 / 2 * c ^ 2 := by
  have h := commonPairs_le N hN
  have hr' : ∀ i, N i 0 + N i 1 + N i 2 + N i 3 = c := fun i => by
    rw [← hr i, Fin.sum_univ_four]
  have hc' : ∀ u, N 0 u + N 1 u + N 2 u + N 3 u = c := fun u => by
    rw [← hc u, Fin.sum_univ_four]
  have hp := four_products (r0 := N 0 0 + N 1 0 + N 2 0) (r1 := N 0 1 + N 1 1 + N 2 1)
    (r2 := N 0 2 + N 1 2 + N 2 2) (r3 := N 0 3 + N 1 3 + N 2 3) (c := c)
    (by linarith [hN 0 0, hN 1 0, hN 2 0]) (by linarith [hN 0 1, hN 1 1, hN 2 1])
    (by linarith [hN 0 2, hN 1 2, hN 2 2]) (by linarith [hN 0 3, hN 1 3, hN 2 3])
    (by linarith [hc' 0, hN 3 0]) (by linarith [hc' 1, hN 3 1]) (by linarith [hc' 2, hN 3 2])
    (by linarith [hc' 3, hN 3 3]) (by linarith [hr' 0, hr' 1, hr' 2])
  linarith

theorem cost_lower (b : ℕ) (σ : (Fin 4 × Fin b) ≃ (Fin 4 × Fin b)) :
    6 * (b : ℝ) ^ 2 - 4 * ((b ^ 2 / 4 : ℕ) : ℝ) ≤
      costPerm (blowup triangleWithIsolatedVertex b) (blowup twoDisjointEdges b) σ := by
  rw [costPerm_blowup, sum_adj_triangle, sum_adj_edges]
  have hr : ∀ i,
      fiberCount σ i 0 + fiberCount σ i 1 + fiberCount σ i 2 + fiberCount σ i 3 = b := fun i => by
    have h := sum_fiberCount_row σ i
    rw [Fin.sum_univ_four] at h
    exact h
  have hc : ∀ u,
      fiberCount σ 0 u + fiberCount σ 1 u + fiberCount σ 2 u + fiberCount σ 3 u = b := fun u => by
    have h := sum_fiberCount_col σ u
    rw [Fin.sum_univ_four] at h
    exact_mod_cast h
  have h0 := hr 0
  have h1 := hr 1
  have h2 := hr 2
  have hp := four_products (r0 := (fiberCount σ 0 0 + fiberCount σ 1 0 + fiberCount σ 2 0 : ℝ))
    (r1 := (fiberCount σ 0 1 + fiberCount σ 1 1 + fiberCount σ 2 1 : ℝ))
    (r2 := (fiberCount σ 0 2 + fiberCount σ 1 2 + fiberCount σ 2 2 : ℝ))
    (r3 := (fiberCount σ 0 3 + fiberCount σ 1 3 + fiberCount σ 2 3 : ℝ)) (c := b)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast (show fiberCount σ 0 0 + fiberCount σ 1 0 + fiberCount σ 2 0 ≤ b by
      have := hc 0; omega))
    (by exact_mod_cast (show fiberCount σ 0 1 + fiberCount σ 1 1 + fiberCount σ 2 1 ≤ b by
      have := hc 1; omega))
    (by exact_mod_cast (show fiberCount σ 0 2 + fiberCount σ 1 2 + fiberCount σ 2 2 ≤ b by
      have := hc 2; omega))
    (by exact_mod_cast (show fiberCount σ 0 3 + fiberCount σ 1 3 + fiberCount σ 2 3 ≤ b by
      have := hc 3; omega))
    (by exact_mod_cast (show fiberCount σ 0 0 + fiberCount σ 1 0 + fiberCount σ 2 0 +
      (fiberCount σ 0 1 + fiberCount σ 1 1 + fiberCount σ 2 1) +
      (fiberCount σ 0 2 + fiberCount σ 1 2 + fiberCount σ 2 2) +
      (fiberCount σ 0 3 + fiberCount σ 1 3 + fiberCount σ 2 3) = 3 * b by omega))
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = (fiberCount σ 0 0 + fiberCount σ 1 0 + fiberCount σ 2 0) *
      (fiberCount σ 0 1 + fiberCount σ 1 1 + fiberCount σ 2 1) +
      (fiberCount σ 0 2 + fiberCount σ 1 2 + fiberCount σ 2 2) *
      (fiberCount σ 0 3 + fiberCount σ 1 3 + fiberCount σ 2 3) := ⟨_, rfl⟩
  have hXr : (X : ℝ) = (fiberCount σ 0 0 + fiberCount σ 1 0 + fiberCount σ 2 0 : ℝ) *
      (fiberCount σ 0 1 + fiberCount σ 1 1 + fiberCount σ 2 1) +
      (fiberCount σ 0 2 + fiberCount σ 1 2 + fiberCount σ 2 2) *
      (fiberCount σ 0 3 + fiberCount σ 1 3 + fiberCount σ 2 3) := by
    rw [hX]
    push_cast
    ring
  have hX4 : 4 * X ≤ 5 * b ^ 2 := by
    have : (4 * X : ℝ) ≤ 5 * (b : ℝ) ^ 2 := by
      rw [hXr]
      linarith
    exact_mod_cast this
  have hXle : X ≤ b ^ 2 + b ^ 2 / 4 := by
    generalize b ^ 2 = B2 at hX4 ⊢
    omega
  have hXle' : (X : ℝ) ≤ (b : ℝ) ^ 2 + ((b ^ 2 / 4 : ℕ) : ℝ) := by
    exact_mod_cast hXle
  have hcp := commonPairs_le (fun i u => (fiberCount σ i u : ℝ)) fun _ _ => Nat.cast_nonneg _
  linarith

theorem quarter_square (b : ℕ) : b / 2 * (b - b / 2) = b ^ 2 / 4 := by
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k) ^ 2 = 4 * (k * k) := by ring
    rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num), show k + k - k = k by omega]
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    rw [h1, h2, show 2 * k + 1 - k = k + 1 by omega]
    have : (4 * (k * k + k) + 1) / 4 = k * k + k := by omega
    rw [this]
    ring

def countMatrix (b : ℕ) : Fin 4 → Fin 4 → ℕ :=
  ![![b, 0, 0, 0], ![0, b / 2, b - b / 2, 0], ![0, b - b / 2, 0, b / 2],
    ![0, 0, b / 2, b - b / 2]]

theorem cost_attained (b : ℕ) : ∃ σ : (Fin 4 × Fin b) ≃ (Fin 4 × Fin b),
    costPerm (blowup triangleWithIsolatedVertex b) (blowup twoDisjointEdges b) σ =
      6 * (b : ℝ) ^ 2 - 4 * ((b ^ 2 / 4 : ℕ) : ℝ) := by
  have hk : b / 2 ≤ b := Nat.div_le_self b 2
  obtain ⟨σ, hσ⟩ := exists_perm_of_fiberCount (b := b) (countMatrix b)
    (fun i => by fin_cases i <;> simp [countMatrix, Fin.sum_univ_four] <;> omega)
    (fun u => by fin_cases u <;> simp [countMatrix, Fin.sum_univ_four] <;> omega)
  refine ⟨σ, ?_⟩
  rw [costPerm_blowup, sum_adj_triangle, sum_adj_edges]
  have h := commonPairs_eq fun i u => (fiberCount σ i u : ℝ)
  simp only [show fiberCount σ 0 0 = b from hσ 0 0, show fiberCount σ 0 1 = 0 from hσ 0 1,
    show fiberCount σ 0 2 = 0 from hσ 0 2, show fiberCount σ 0 3 = 0 from hσ 0 3,
    show fiberCount σ 1 0 = 0 from hσ 1 0, show fiberCount σ 1 1 = b / 2 from hσ 1 1,
    show fiberCount σ 1 2 = b - b / 2 from hσ 1 2, show fiberCount σ 1 3 = 0 from hσ 1 3,
    show fiberCount σ 2 0 = 0 from hσ 2 0, show fiberCount σ 2 1 = b - b / 2 from hσ 2 1,
    show fiberCount σ 2 2 = 0 from hσ 2 2, show fiberCount σ 2 3 = b / 2 from hσ 2 3] at h
  have hq : ((b ^ 2 / 4 : ℕ) : ℝ) = (b / 2 : ℕ) * ((b - b / 2 : ℕ) : ℝ) := by
    rw [← quarter_square b]
    push_cast
    ring
  rw [hq]
  rw [Nat.cast_sub hk] at h ⊢
  push_cast at h
  linear_combination (-2 : ℝ) * h

theorem iInf_costPerm (b : ℕ) :
    (⨅ π : (Fin 4 × Fin b) ≃ (Fin 4 × Fin b),
        costPerm (blowup triangleWithIsolatedVertex b) (blowup twoDisjointEdges b) π) =
      6 * (b : ℝ) ^ 2 - 4 * ((b ^ 2 / 4 : ℕ) : ℝ) := by
  have : Nonempty ((Fin 4 × Fin b) ≃ (Fin 4 × Fin b)) := ⟨Equiv.refl _⟩
  obtain ⟨σ, hσ⟩ := cost_attained b
  refine le_antisymm ?_ (le_ciInf fun π => cost_lower b π)
  rw [← hσ]
  exact ciInf_le (Set.finite_range _).bddBelow σ

theorem edit_distance_of_blowups : ∀ b : ℕ, 1 ≤ b →
    (⨅ π : (Fin 4 × Fin b) ≃ (Fin 4 × Fin b),
        costPerm (blowup triangleWithIsolatedVertex b) (blowup twoDisjointEdges b) π) =
        6 * (b : ℝ) ^ 2 - 4 * ((b ^ 2 / 4 : ℕ) : ℝ) ∧
      deltaEd (blowup triangleWithIsolatedVertex b) (blowup twoDisjointEdges b) =
        5 / 16 + eta b ^ 2 / 16 := by
  intro b hb
  refine ⟨iInf_costPerm b, ?_⟩
  unfold deltaEd
  rw [iInf_costPerm b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  unfold eta
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hne : ¬ Odd (k + k) := Nat.not_odd_iff_even.2 ⟨k, rfl⟩
    have h1 : (k + k) ^ 2 / 4 = k * k := by
      rw [show (k + k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [ite_eq_right hne, h1]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    push_cast at hb' ⊢
    field_simp
    ring
  · have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    have h1 : (2 * k + 1) ^ 2 / 4 = k * k + k := by
      rw [show (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 by ring]
      omega
    rw [ite_eq_left ho, h1]
    push_cast at hb' ⊢
    field_simp
    ring

end B0102.Blowup
