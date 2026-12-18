module

public import B0017.Statements.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel

@[expose] public section

namespace B0017.Torsion
open B0017.Statements
open Finset

variable {I M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
variable {m : ℕ} (a l : I)

variable (count : Fintype.card I = m + 1)
include count

omit [DecidableEq I] in
theorem omitSum_zero :
    sumValues (omitSum (M := M) (I := I)) = ↑(nsmulKernel m : AddSubgroup M) := by
  ext g
  change (∃ x : I → M, omitSum x = 0 ∧ ∑ i, x i = g) ↔ m • g = 0
  have eq : (∑ _ : I, g) = m • g + g := by rw [sum_const, card_univ, count, succ_nsmul]
  constructor
  · rintro ⟨x, hx, total⟩
    have same (i : I) : x i = g := by
      have h := congrFun hx i
      simpa [omitSum, total, sub_eq_zero, eq_comm] using h
    rw [sum_congr rfl (fun i _ => same i), eq] at total
    exact add_right_cancel (total.trans (zero_add g).symm)
  · intro h
    rw [h, zero_add] at eq
    exact ⟨fun _ => g, by funext i; simp [omitSum, eq], eq⟩

private theorem param (x : I → M) (zero : differences a l m x = 0) :
    ∑ i, x i = m • x a + x l := by
  have h : ∑ i ∈ univ.erase l, x i = ∑ _ ∈ univ.erase l, x a := by
    refine sum_congr rfl fun i hi => ?_
    have e := congrFun (congrArg Prod.fst zero) i
    simpa [differences, (mem_erase.mp hi).1, sub_eq_zero] using e
  rw [sum_const, card_erase_of_mem (mem_univ l), card_univ, count, Nat.add_sub_cancel] at h
  exact (sum_erase_add _ _ (mem_univ l)).symm.trans (congrArg (· + x l) h)

private theorem construct (ne : a ≠ l) (y z : M) (hz : m • z = 0) :
    ∃ x : I → M, differences a l m x = 0 ∧ x l = z ∧ ∑ i, x i = m • y + z := by
  let x (i : I) := if i = l then z else y
  have zero : differences a l m x = 0 := by
    apply Prod.ext
    · funext i
      by_cases eq : i = l <;> simp [differences, x, ne, eq]
    · simp [differences, x, hz]
  exact ⟨x, zero, by simp [x], by simpa [x, ne] using param a l count x zero⟩

theorem differences_zero (ne : a ≠ l) :
    sumValues (differences (M := M) a l m) = ↑((nsmulRange m : AddSubgroup M) ⊔ nsmulKernel m) := by
  ext g
  change (∃ x, differences a l m x = 0 ∧ ∑ i, x i = g) ↔ g ∈ nsmulRange m ⊔ nsmulKernel m
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨m • x a, ⟨x a, rfl⟩, x l, congrArg Prod.snd hx, (param a l count x hx).symm⟩
  · rintro ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩
    obtain ⟨x, hx, _, eq⟩ := construct a l count ne y z hz
    exact ⟨x, hx, eq⟩

theorem joint_zero (ne : a ≠ l) :
    sumValues (fun x : I → M => (differences a l m x, x l)) = ↑(nsmulRange m : AddSubgroup M) := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x a, ?_⟩
    have h : x l = 0 := congrArg Prod.snd hx
    rw [param a l count x (congrArg Prod.fst hx), h, add_zero]
    rfl
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx, hl, eq⟩ := construct a l count ne y 0 (by simp)
    exact ⟨x, Prod.ext hx hl, eq.trans (add_zero _)⟩

end B0017.Torsion
