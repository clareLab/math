module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Algebra.Group.Basic

@[expose] public section

namespace B0181

variable {ι K : Type} [DecidableEq ι] [AddCommGroup K] [Infinite K]

theorem exists_separating_subsetSums (s : Finset ι) (D : Set K) (hD : D.Finite) :
    ∃ x : ι → K, ∀ A ⊆ s, ∀ B ⊆ s, ∀ a ∈ D, ∀ b ∈ D,
      (∑ i ∈ A, x i) + a = (∑ i ∈ B, x i) + b → A = B ∧ a = b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := ih
    let T := (fun A : Finset ι => ∑ j ∈ A, x j) '' (s.powerset : Set (Finset ι))
    have ht : T.Finite := (Finset.finite_toSet _).image _
    let : Finite T := ht
    let : Finite D := hD
    let U := Set.range (fun z : T × D => z.1.val + z.2.val)
    have hu : Finite U := Set.finite_range _
    obtain ⟨y, hy⟩ := (Set.finite_range (fun z : U × U => z.1.val - z.2.val)).exists_notMem
    let f := Function.update x i y
    have H (A : Finset ι) (hA : A ⊆ insert i s) (a : K) (ha : a ∈ D) :
        A.erase i ⊆ s ∧ (∑ j ∈ A.erase i, x j) + a ∈ U ∧
        (∑ j ∈ A, f j) + a =
          (if i ∈ A then y else 0) + ((∑ j ∈ A.erase i, x j) + a) := by
      have hs : A.erase i ⊆ s := by
        intro j hj
        exact (Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase hj))).resolve_left
          (Finset.mem_erase.mp hj).1
      refine ⟨hs, ⟨(⟨_, ⟨A.erase i, Finset.mem_powerset.mpr hs, rfl⟩⟩, ⟨a, ha⟩), rfl⟩, ?_⟩
      have he : ∑ j ∈ A.erase i, x j = ∑ j ∈ A.erase i, f j :=
        Finset.sum_congr rfl fun j hj => (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _).symm
      rw [he, ← add_assoc]
      by_cases h : i ∈ A
      · rw [ite_eq_left h, ← Finset.add_sum_erase A f h]
        simp [f]
      · simp [h]
    refine ⟨f, fun A hA B hB a ha b hb he => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := H A hA a ha
    obtain ⟨h₄, h₅, h₆⟩ := H B hB b hb
    rw [h₃, h₆] at he
    have hmem : i ∈ A ↔ i ∈ B := by
      constructor
      · intro h
        by_contra hn
        rw [ite_eq_left h, ite_eq_right hn, zero_add] at he
        exact hy ⟨(⟨_, h₅⟩, ⟨_, h₂⟩), (eq_sub_of_add_eq he).symm⟩
      · intro h
        by_contra hn
        rw [ite_eq_right hn, ite_eq_left h, zero_add] at he
        exact hy ⟨(⟨_, h₂⟩, ⟨_, h₅⟩), (eq_sub_of_add_eq he.symm).symm⟩
    simp only [hmem, add_right_inj] at he
    obtain ⟨heq, rfl⟩ := hx _ h₁ _ h₄ _ ha _ hb he
    refine ⟨?_, rfl⟩
    ext j
    by_cases hj : j = i
    · exact hj.symm ▸ hmem
    · simpa [hj] using (show j ∈ A.erase i ↔ j ∈ B.erase i from heq ▸ Iff.rfl)

end B0181
