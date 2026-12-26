module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.SupIndep

@[expose] public section

namespace B0134

open Module

universe u

variable {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finrank_biSup_eq_sum {ι : Type*} [DecidableEq ι] {X : ι → Submodule K V}
    (h : iSupIndep X) (s : Finset ι) :
    finrank K ↥(⨆ i ∈ s, X i) = ∑ i ∈ s, finrank K ↥(X i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih]
    have hd : Disjoint (X a) (⨆ i ∈ s, X i) := by
      simpa using h.disjoint_biSup (y := (s : Set ι)) (by simpa using ha)
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (X a) (⨆ i ∈ s, X i)
    rw [disjoint_iff.1 hd, finrank_bot] at h₁
    omega

theorem finrank_iSup_eq_sum {ι : Type*} [Fintype ι] {W X : ι → Submodule K V}
    (h : iSupIndep W) (hX : ∀ i, X i ≤ W i) :
    finrank K ↥(⨆ i, X i) = ∑ i, finrank K ↥(X i) := by
  classical
  have h' : iSupIndep X := h.mono hX
  have := finrank_biSup_eq_sum h' Finset.univ
  rwa [show (⨆ i ∈ (Finset.univ : Finset ι), X i) = ⨆ i, X i from
    iSup_congr fun i => iSup_pos (Finset.mem_univ i)] at this

theorem sum_finrank_le {ι : Type*} [Fintype ι] {W X : ι → Submodule K V} (Z : Submodule K V)
    (h : iSupIndep W) (hX : ∀ i, X i ≤ W i) (hZ : ∀ i, X i ≤ Z) :
    ∑ i, finrank K ↥(X i) ≤ finrank K Z := by
  rw [← finrank_iSup_eq_sum h hX]
  exact Submodule.finrank_mono (iSup_le hZ)

theorem finrank_biSup_le_sum {ι : Type*} [DecidableEq ι] (X : ι → Submodule K V)
    (s : Finset ι) : finrank K ↥(⨆ i ∈ s, X i) ≤ ∑ i ∈ s, finrank K ↥(X i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem finrank_iSup_le_sum {ι : Type*} [Fintype ι] (X : ι → Submodule K V) :
    finrank K ↥(⨆ i, X i) ≤ ∑ i, finrank K ↥(X i) := by
  classical
  have := finrank_biSup_le_sum X Finset.univ
  rwa [show (⨆ i ∈ (Finset.univ : Finset ι), X i) = ⨆ i, X i from
    iSup_congr fun i => iSup_pos (Finset.mem_univ i)] at this

end B0134
