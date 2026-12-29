module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0041

open Finset

variable {d : ℕ}

def l1 (v : Fin d → ℤ) : ℕ := ∑ k, (v k).natAbs

def nrm (v : Fin d → ℤ) : ℕ := univ.sup fun k => (v k).natAbs

theorem natAbs_le_nrm (v : Fin d → ℤ) (k : Fin d) : (v k).natAbs ≤ nrm v :=
  le_sup (f := fun k => (v k).natAbs) (mem_univ k)

theorem nrm_le_iff {v : Fin d → ℤ} {R : ℕ} : nrm v ≤ R ↔ ∀ k, (v k).natAbs ≤ R := by
  simp [nrm, Finset.sup_le_iff]

theorem natAbs_le_l1 (v : Fin d → ℤ) (k : Fin d) : (v k).natAbs ≤ l1 v :=
  single_le_sum (f := fun k => (v k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ k)

theorem nrm_le_l1 (v : Fin d → ℤ) : nrm v ≤ l1 v :=
  nrm_le_iff.2 fun k => natAbs_le_l1 v k

theorem l1_le_mul_nrm (v : Fin d → ℤ) : l1 v ≤ d * nrm v := by
  calc l1 v = ∑ k, (v k).natAbs := rfl
    _ ≤ ∑ _k : Fin d, nrm v := sum_le_sum fun k _ => natAbs_le_nrm v k
    _ = d * nrm v := by simp

@[simp] theorem l1_zero : l1 (0 : Fin d → ℤ) = 0 := by simp [l1]

@[simp] theorem nrm_zero : nrm (0 : Fin d → ℤ) = 0 :=
  Nat.le_zero.1 (nrm_le_iff.2 fun k => by simp)

theorem l1_add_le (u v : Fin d → ℤ) : l1 (u + v) ≤ l1 u + l1 v := by
  unfold l1
  rw [← sum_add_distrib]
  exact sum_le_sum fun k _ => Int.natAbs_add_le _ _

@[simp] theorem l1_neg (v : Fin d → ℤ) : l1 (-v) = l1 v := by simp [l1]

theorem l1_sub_le (u v : Fin d → ℤ) : l1 (u - v) ≤ l1 u + l1 v := by
  rw [sub_eq_add_neg]
  exact (l1_add_le _ _).trans (by rw [l1_neg])

theorem nrm_add_le (u v : Fin d → ℤ) : nrm (u + v) ≤ nrm u + nrm v :=
  nrm_le_iff.2 fun k => (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (natAbs_le_nrm u k) (natAbs_le_nrm v k))

@[simp] theorem nrm_neg (v : Fin d → ℤ) : nrm (-v) = nrm v := by simp [nrm]

theorem nrm_sub_le (u v : Fin d → ℤ) : nrm (u - v) ≤ nrm u + nrm v := by
  rw [sub_eq_add_neg]
  exact (nrm_add_le _ _).trans (by rw [nrm_neg])

theorem nrm_single_le (k : Fin d) (m : ℤ) : nrm (Pi.single k m) ≤ m.natAbs :=
  nrm_le_iff.2 fun j => by
    by_cases h : j = k
    · subst h; simp
    · simp [h]

theorem l1_single (k : Fin d) (m : ℤ) : l1 (Pi.single k m) = m.natAbs := by
  unfold l1
  rw [sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

def box (R : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Icc (-(R : ℤ)) R

theorem mem_box {R : ℕ} {v : Fin d → ℤ} : v ∈ box R ↔ nrm v ≤ R := by
  rw [box, Fintype.mem_piFinset, nrm_le_iff]
  refine forall_congr' fun k => ?_
  rw [mem_Icc]
  omega

theorem card_box (R : ℕ) : (box R : Finset (Fin d → ℤ)).card = (2 * R + 1) ^ d := by
  rw [box, Fintype.card_piFinset, Int.card_Icc]
  simp only [prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

end B0041
