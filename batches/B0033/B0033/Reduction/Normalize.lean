module

public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.LinearMap

@[expose] public section

namespace B0033

noncomputable section

universe u v w

variable {k : Type u} [Field k] {L : Type v} {M : Type w} [AddCommGroup L] [Module k L]
  [AddCommGroup M] [Module k M]

theorem lin_rank_neg (g : L →ₗ[k] M) : (-g).rank = g.rank := by
  unfold LinearMap.rank
  rw [LinearMap.range_neg]

theorem lin_rank_sub_le (f g : L →ₗ[k] M) : (f - g).rank ≤ f.rank + g.rank := by
  rw [sub_eq_add_neg]
  exact (LinearMap.rank_add_le f (-g)).trans (by rw [lin_rank_neg])

theorem defect_sub_smul_eq (f : ℤ → L →ₗ[k] M) (a b : ℤ) :
    (f (a + b) - (a + b) • f 1) - (f a - a • f 1) - (f b - b • f 1) =
      f (a + b) - f a - f b := by
  rw [add_smul]
  abel

variable {r : ℕ} {h : ℤ → L →ₗ[k] M}

theorem rank_at_zero_le (hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r) : (h 0).rank ≤ r := by
  have e : h 0 = -(h (0 + 0) - h 0 - h 0) := by
    rw [add_zero]
    abel
  rw [e, lin_rank_neg]
  exact hd 0 0

theorem rank_le_rank_succ_add (h1 : h 1 = 0) (hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r)
    (j : ℤ) : (h j).rank ≤ (h (j + 1)).rank + r := by
  have e : h j = h (j + 1) - (h (j + 1) - h j - h 1) := by
    rw [h1]
    abel
  calc (h j).rank = (h (j + 1) - (h (j + 1) - h j - h 1)).rank := by rw [← e]
    _ ≤ (h (j + 1)).rank + (h (j + 1) - h j - h 1).rank := lin_rank_sub_le _ _
    _ ≤ (h (j + 1)).rank + r := add_le_add le_rfl (hd j 1)

theorem rank_succ_le_rank_add (h1 : h 1 = 0) (hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r)
    (j : ℤ) : (h (j + 1)).rank ≤ (h j).rank + r := by
  have e : h (j + 1) = h j + (h (j + 1) - h j - h 1) := by
    rw [h1]
    abel
  calc (h (j + 1)).rank = (h j + (h (j + 1) - h j - h 1)).rank := by rw [← e]
    _ ≤ (h j).rank + (h (j + 1) - h j - h 1).rank := LinearMap.rank_add_le _ _
    _ ≤ (h j).rank + r := add_le_add le_rfl (hd j 1)

theorem rank_le_rank_neg_add (hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r) (j : ℤ) :
    (h j).rank ≤ (h (-j)).rank + ((2 * r : ℕ) : Cardinal) := by
  have e : h j = h 0 - h (-j) - (h (j + -j) - h j - h (-j)) := by
    rw [add_neg_cancel]
    abel
  calc (h j).rank = (h 0 - h (-j) - (h (j + -j) - h j - h (-j))).rank := by rw [← e]
    _ ≤ (h 0 - h (-j)).rank + (h (j + -j) - h j - h (-j)).rank := lin_rank_sub_le _ _
    _ ≤ ((h 0).rank + (h (-j)).rank) + r := add_le_add (lin_rank_sub_le _ _) (hd j (-j))
    _ ≤ (r + (h (-j)).rank) + r := add_le_add (add_le_add (rank_at_zero_le hd) le_rfl) le_rfl
    _ = (h (-j)).rank + ((2 * r : ℕ) : Cardinal) := by
        push_cast
        ring

theorem rank_natCast_le (h1 : h 1 = 0) (hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r) :
    ∀ N : ℕ, (h N).rank ≤ (((N + 1) * r : ℕ) : Cardinal)
  | 0 => by simpa using rank_at_zero_le hd
  | N + 1 => by
      have ih := rank_natCast_le h1 hd N
      have hs := rank_succ_le_rank_add h1 hd N
      push_cast at ih hs ⊢
      calc (h ((N : ℤ) + 1)).rank ≤ (h N).rank + r := hs
        _ ≤ (N + 1) * r + r := add_le_add ih le_rfl
        _ = (N + 1 + 1) * r := by ring

theorem exists_odd_rank_le (h1 : h 1 = 0) (hd : ∀ a b, (h (a + b) - h a - h b).rank ≤ r)
    (j : ℤ) : ∃ N : ℕ, Odd N ∧ (h j).rank ≤ (h N).rank + ((3 * r : ℕ) : Cardinal) := by
  have key : ∀ m : ℕ, ∃ N : ℕ, Odd N ∧ (h m).rank ≤ (h N).rank + r := by
    intro m
    rcases Nat.even_or_odd m with hm | hm
    · refine ⟨m + 1, hm.add_one, ?_⟩
      have := rank_le_rank_succ_add h1 hd m
      push_cast
      exact this
    · exact ⟨m, hm, le_self_add⟩
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg j
  · subst hm
    obtain ⟨N, hN, hle⟩ := key m
    refine ⟨N, hN, hle.trans (add_le_add le_rfl ?_)⟩
    exact_mod_cast (by omega : r ≤ 3 * r)
  · subst hm
    have hneg := rank_le_rank_neg_add hd (-(m : ℤ))
    rw [neg_neg] at hneg
    obtain ⟨N, hN, hle⟩ := key m
    refine ⟨N, hN, hneg.trans ?_⟩
    calc (h m).rank + ((2 * r : ℕ) : Cardinal) ≤ ((h N).rank + r) + ((2 * r : ℕ) : Cardinal) :=
          add_le_add hle le_rfl
      _ = (h N).rank + ((3 * r : ℕ) : Cardinal) := by
          push_cast
          ring

end

end B0033
