module

public import B0013.Radii
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0013.Register
open Statements Finset

variable {F : Type} [Field F] [Algebra (ZMod 2) F]

def mix (a : F) {s : Nat} (v : Fin s → ZMod 2) := ∑ i, v i • a^i.val

def AlgDegreeLE (a : F) (s : Nat) := ∃ v : Fin s → ZMod 2, a^s = mix a v

theorem AlgDegreeLE.next {a : F} {s : Nat} (h : AlgDegreeLE a s) : AlgDegreeLE a (s+1) := by
  obtain ⟨v, eq⟩ := h
  refine ⟨Fin.cons 0 v, ?_⟩
  rw [pow_succ, eq, mix, mix, Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Fin.cons_succ, Fin.val_succ, pow_succ, smul_mul_assoc]

private theorem last {a : F} {s : Nat} (no : ¬ AlgDegreeLE a s)
    (u v : Fin (s+1) → ZMod 2) (eq : mix a u = mix a v) :
    u (Fin.last s) = v (Fin.last s) := by
  have unequal (x y : Fin (s+1) → ZMod 2)
      (zero : x (Fin.last s) = 0) (one : y (Fin.last s) = 1)
      (same : mix a x = mix a y) : False := by
    apply no
    refine ⟨fun i => x i.castSucc - y i.castSucc, ?_⟩
    rw [mix, mix, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.val_last,
      zero, one, zero_smul, one_smul, add_zero] at same
    simp only [mix, sub_smul, sum_sub_distrib]
    exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact same.symm))
  have binary : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have same := eq
  rcases binary (u (Fin.last s)) with x|x <;> rcases binary (v (Fin.last s)) with y|y
  · exact x.trans y.symm
  · exact (unequal u v x y same).elim
  · exact (unequal v u y x same.symm).elim
  exact x.trans y.symm

private theorem many {a : F} (s : Nat) (no : ¬ AlgDegreeLE a s) :
    Function.Injective (mix a (s := s+1)) := by
  induction s with
  | zero =>
    intro u v eq
    funext j
    rw [show j = Fin.last 0 from Fin.ext (by simp)]
    exact last no u v eq
  | succ s ih =>
    intro u v eq
    have same := last no u v eq
    rw [mix, mix, Fin.sum_univ_castSucc (n := s+1), Fin.sum_univ_castSucc (n := s+1), same] at eq
    have prev := ih (fun h => no h.next) (a₁ := fun i => u i.castSucc)
      (a₂ := fun i => v i.castSucc) (by exact add_right_cancel eq)
    funext j
    refine Fin.lastCases same (fun i => congrFun prev i) j

theorem recurrence [Fintype F] (a : F) (s : Nat) (card : Fintype.card F = 2^s) :
    AlgDegreeLE a s := by
  by_contra no
  have le := Fintype.card_le_of_injective _ (many s no)
  rw [card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at le
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self s))) le

end B0013.Register
