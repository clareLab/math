module

public import B0017.MixedCone
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0017.Witness
open B0017.Statements
open Finset
noncomputable section

abbrev Out := Fin 4 × Fin 4

theorem additive (i : Fin 8) (x y : Cube) :
    witnessVar i (x+y) = witnessVar i x + witnessVar i y := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨d, e, f⟩
  fin_cases i <;> simp [witnessVar, Prod.mk_add_mk]
  case «7» => constructor <;> abel
  all_goals abel

def joint (s : Subsets) : Cube →+ (Fin 8 → Out) where
  toFun x i := if i ∈ s then witnessVar i x else 0
  map_zero' := by
    funext i
    have z : witnessVar i 0 = 0 := by
      have h := additive i 0 0
      simpa using h.symm
    simp [z]
  map_add' x y := by funext i; simp [additive, ite_add_ite]

def size (s : Subsets) :=
  (univ.filter fun x : Cube => ∀ i ∈ s, witnessVar i x = 0).card

def bits (s : Subsets) : ℤ := 6 - (size s).log2

theorem ker_iff (s : Subsets) (x : Cube) :
    joint s x = 0 ↔ ∀ i ∈ s, witnessVar i x = 0 := by
  simp [funext_iff, joint]

theorem size_pow (s : Subsets) : ∃ k ≤ 6, size s = 2^k := by
  classical
  have eq : Nat.card (joint s).ker = size s := by
    rw [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype]
    unfold size
    congr 1
    exact filter_congr fun x _ => AddMonoidHom.mem_ker.trans (ker_iff s x)
  apply (Nat.dvd_prime_pow Nat.prime_two).mp
  rw [← eq, show 2^6 = Nat.card Cube by simp [Nat.card_eq_fintype_card, Cube]]
  exact (joint s).ker.card_addSubgroup_dvd_card

theorem prob (s : Subsets) (x : Cube) :
    ((univ.filter fun y => joint s y = joint s x).card : ℝ) / Fintype.card Cube =
      size s / (64 : ℝ) := by
  have card : (univ.filter fun y => joint s y = joint s x).card = size s := by
    apply card_equiv (Equiv.subRight x)
    intro y
    simp [← ker_iff, map_sub, sub_eq_zero]
  rw [card, show Fintype.card Cube = 64 by simp [Cube]]
  norm_num

theorem witnessEntropy_eq (s : Subsets) : witnessEntropy s = (bits s : ℝ) := by
  have step (x : Cube) :
      -Real.log (((univ.filter fun y => joint s y = joint s x).card : ℝ) / Fintype.card Cube) /
        Real.log 2 = (bits s : ℝ) := by
    obtain ⟨k, _, eq⟩ := size_pow s
    rw [prob, bits, eq, Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2),
      Nat.cast_pow, Nat.cast_ofNat, show (64 : ℝ) = 2 ^ 6 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast
    field_simp
    ring
  change ∑ x : Cube, (1 / Fintype.card Cube : ℝ) *
    (-Real.log (((univ.filter fun y => joint s y = joint s x).card : ℝ) / Fintype.card Cube) /
      Real.log 2) = _
  simp only [step, sum_const, card_univ, nsmul_eq_mul]
  rw [show Fintype.card Cube = 64 by simp [Cube]]
  push_cast
  ring

end
end B0017.Witness
