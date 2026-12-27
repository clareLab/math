module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0147

open Finset

theorem exists_separated (w : Nat → Nat) (S : Finset Nat) :
    ∃ J ⊆ S, (∀ j ∈ J, ∀ l ∈ J, j < l → w j + w l < l - j) ∧
      S.card ≤ ∑ j ∈ J, (4 * w j + 1) := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  obtain ⟨m, hm, big⟩ := exists_max_image S w ne
  let R := S.filter fun j => j ≤ m + (w m + w j) ∧ m ≤ j + (w m + w j)
  have mR : m ∈ R := mem_filter.mpr ⟨hm, by omega, by omega⟩
  have RS : R ⊆ S := filter_subset _ _
  obtain ⟨J, JS, sep, cov⟩ := ih (S \ R) (sdiff_ssubset RS ⟨m, mR⟩)
  have mJ : m ∉ J := fun h => (mem_sdiff.mp (JS h)).2 mR
  have far : ∀ l ∈ J, (m < l → w m + w l < l - m) ∧ (l < m → w l + w m < m - l) := by
    intro l hl
    obtain ⟨lS, lR⟩ := mem_sdiff.mp (JS hl)
    have nr : ¬(l ≤ m + (w m + w l) ∧ m ≤ l + (w m + w l)) :=
      fun h => lR (mem_filter.mpr ⟨lS, h⟩)
    rw [not_and_or, not_le, not_le] at nr
    omega
  refine ⟨insert m J, insert_subset hm (JS.trans sdiff_subset), ?_, ?_⟩
  · intro j hj l hl jl
    rcases mem_insert.mp hj with e | hj <;> rcases mem_insert.mp hl with f | hl
    · omega
    · rw [e] at jl ⊢
      exact (far l hl).1 jl
    · rw [f] at jl ⊢
      exact (far j hj).2 jl
    · exact sep j hj l hl jl
  have Rsub : R ⊆ Icc (m - 2 * w m) (m + 2 * w m) := by
    intro j hj
    obtain ⟨jS, h₁, h₂⟩ := mem_filter.mp hj
    have := big j jS
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have Rcard : R.card ≤ 4 * w m + 1 := by
    have := card_le_card Rsub
    rw [Nat.card_Icc] at this
    omega
  have split := card_sdiff_add_card_eq_card RS
  rw [sum_insert mJ]
  omega

end B0147
