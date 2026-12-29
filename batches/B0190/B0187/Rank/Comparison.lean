module

public import B0187.Rank.Blocks
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.BigOperators

@[expose] public section

namespace B0187

noncomputable section

open Statements

variable {R : Type*} [Ring R]

theorem exists_nat_between_multiples {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ m n : ℕ, (m : ℝ) * x < n ∧ n < (m : ℝ) * y := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (y - x))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hm
  refine ⟨m, ⌊m * x⌋₊ + 1, ?_, ?_⟩
  · push_cast
    exact Nat.lt_floor_add_one _
  · push_cast
    linarith [Nat.floor_le (show 0 ≤ (m : ℝ) * x by positivity)]

variable {r : RankFunction R} (hr : IsSylvesterRank r) (hc : StrictRankComparison r)
include hr hc

theorem isUnique_of_strictRankComparison : r.IsUnique := by
  refine ⟨hr, fun s hs => ?_⟩
  have hm {a b c d : ℕ} (X : Matrix (Fin a) (Fin b) R) (Y : Matrix (Fin c) (Fin d) R)
      (h : r a b X < r c d Y) : s a b X ≤ s c d Y := by
    obtain ⟨P, Q, rfl⟩ := hc X Y h
    exact (hs.mul_le_left _ _ _ _ _).trans (hs.mul_le_right _ _ _ _ _)
  funext a b X
  let D := fun m => blockExpand (X.map fun x => Matrix.diagonal fun _ : Fin m => x)
  have he (m : ℕ) : r (a * m) (b * m) (D m) = m * r a b X :=
    hr.rank_blockExpand_diagonal X
  have he' (m : ℕ) : s (a * m) (b * m) (D m) = m * s a b X :=
    hs.rank_blockExpand_diagonal X
  rcases lt_trichotomy (s a b X) (r a b X) with h | h | h
  · obtain ⟨m, n, h₁, h₂⟩ := exists_nat_between_multiples (hs.nonneg _ _ _) h
    have hh := hm (1 : Matrix (Fin n) (Fin n) R) (D m) (by rwa [hr.rank_one_eq, he])
    rw [hs.rank_one_eq, he'] at hh
    exact (not_lt.mpr hh h₁).elim
  · exact h
  · obtain ⟨m, n, h₁, h₂⟩ := exists_nat_between_multiples (hr.nonneg _ _ _) h
    have hh := hm (D m) (1 : Matrix (Fin n) (Fin n) R) (by rwa [hr.rank_one_eq, he])
    rw [hs.rank_one_eq, he'] at hh
    exact (not_lt.mpr hh h₂).elim

theorem isSimpleRing_of_strictRankComparison (hf : r.IsFaithful) : IsSimpleRing R := by
  have h01 : (0 : R) ≠ 1 := by
    intro he
    have hz : (1 : Matrix (Fin 1) (Fin 1) R) = 0 := by
      ext i j
      simp [Matrix.one_apply, ← he]
    have h := hr.one
    rw [hz, hr.zero] at h
    exact zero_ne_one h
  let : Nontrivial R := ⟨0, 1, h01⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : ∀ x ∈ I, x = 0
  · exact Or.inl (le_bot_iff.mp fun x hx => (TwoSidedIdeal.mem_bot _).mpr (hI x hx))
  right
  push Not at hI
  obtain ⟨x, hx, hn⟩ := hI
  let X : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ => x
  have hpos : 0 < r 1 1 X := lt_of_le_of_ne (hr.nonneg _ _ _) fun he => hn (hf x he.symm)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / r 1 1 X)
  rw [div_lt_iff₀ hpos] at hm
  let D := blockExpand (X.map fun z => Matrix.diagonal fun _ : Fin m => z)
  have he : r _ _ D = m * r 1 1 X := hr.rank_blockExpand_diagonal X
  obtain ⟨P, Q, hPQ⟩ := hc (1 : Matrix (Fin 1) (Fin 1) R) D (by rwa [hr.one, he])
  have hd (i j) : D i j ∈ I := by
    simp only [D, blockExpand, Matrix.of_apply, Matrix.map_apply, Matrix.diagonal_apply, X]
    split
    · exact hx
    · exact zero_mem _
  apply (TwoSidedIdeal.one_mem_iff I).mp
  have hpq : (P * D * Q) 0 0 ∈ I := by
    rw [Matrix.mul_apply]
    refine sum_mem fun i _ => I.mul_mem_right _ _ ?_
    rw [Matrix.mul_apply]
    exact sum_mem fun j _ => I.mul_mem_left _ _ (hd j i)
  simpa [hPQ] using hpq

end

end B0187
