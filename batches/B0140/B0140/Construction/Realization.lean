module

public import B0140.Family.Basic
public import B0047.Five.Star
public import B0140.Quantum.Stars

@[expose] public section

namespace B0140

open B0047

variable {V : Type} [Fintype V] [DecidableEq V]

def starCut (w : V → ℕ) (X : Finset V) : ℝ :=
  min (∑ x ∈ X, (w x : ℝ)) (∑ x ∈ Xᶜ, (w x : ℝ))

theorem isMinCutTable_starCut (w : V → ℕ) : IsMinCutTable (starCut w) :=
  isMinCutTable_star _ fun _ => Nat.cast_nonneg _

theorem starCut_nonneg (w : V → ℕ) (X : Finset V) : 0 ≤ starCut w X :=
  le_min (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

theorem fullGhzTable_nonneg (X : Finset V) : 0 ≤ fullGhzTable X := by
  unfold fullGhzTable
  split_ifs <;> norm_num

theorem doubled_block (A B : ℕ) :
    ((min (2 * A) (A + B) : ℕ) : ℝ) + ((min (2 * B) (A + B) : ℕ) : ℝ) - ((A + B : ℕ) : ℝ) =
      2 * min (A : ℝ) B := by
  rcases le_total A B with h | h
  · rw [min_eq_left (by omega : 2 * A ≤ A + B), min_eq_right (by omega : A + B ≤ 2 * B),
      min_eq_left (by exact_mod_cast h : (A : ℝ) ≤ B)]
    push_cast
    ring
  · rw [min_eq_right (by omega : A + B ≤ 2 * A), min_eq_left (by omega : 2 * B ≤ A + B),
      min_eq_right (by exact_mod_cast h : (B : ℝ) ≤ A)]
    push_cast
    ring

theorem single_block (A B : ℕ) (h : 0 < A + B) :
    ((min A 1 : ℕ) : ℝ) + ((min B 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) =
      if 0 < A ∧ 0 < B then 1 else 0 := by
  rcases Nat.eq_zero_or_pos A with rfl | hA <;> rcases Nat.eq_zero_or_pos B with rfl | hB
  · omega
  · simp [Nat.min_eq_right hB]
  · simp [Nat.min_eq_right hA]
  · simp [Nat.min_eq_right hA, Nat.min_eq_right hB, hA, hB]

theorem sum_add_sum_compl_nat (w : V → ℕ) (X : Finset V) :
    ∑ x ∈ X, w x + ∑ x ∈ Xᶜ, w x = ∑ x, w x :=
  Finset.sum_add_sum_compl X w

theorem doubled_block_starCut (w : V → ℕ) (X : Finset V) :
    ((min (∑ x ∈ X, 2 * w x) (∑ x, w x) : ℕ) : ℝ) +
        ((min (∑ x ∈ Xᶜ, 2 * w x) (∑ x, w x) : ℕ) : ℝ) - ((∑ x, w x : ℕ) : ℝ) =
      2 * starCut w X := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← sum_add_sum_compl_nat w X, doubled_block, starCut,
    Nat.cast_sum, Nat.cast_sum]

theorem single_block_fullGhzTable [Nonempty V] (X : Finset V) :
    ((min (∑ _ ∈ X, 1) 1 : ℕ) : ℝ) + ((min (∑ _ ∈ Xᶜ, 1) 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) =
      fullGhzTable X := by
  have hpos : 0 < ∑ x ∈ X, 1 + ∑ x ∈ Xᶜ, 1 := by
    rw [Finset.sum_add_sum_compl X fun _ => 1]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    exact Fintype.card_pos
  rw [single_block _ _ hpos, fullGhzTable]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  by_cases h : X.Nonempty ∧ Xᶜ.Nonempty
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.card_pos, h.2.card_pos⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨Finset.card_pos.mp h'.1, Finset.card_pos.mp h'.2⟩]

end B0140
