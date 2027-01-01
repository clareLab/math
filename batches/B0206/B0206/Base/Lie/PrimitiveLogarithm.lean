module

public import B0206.Base.Lie.DynkinSpechtWever

@[expose] public section

namespace B0206.Base

open Finset
open scoped Nat

noncomputable def expProductSubOne (s : ℕ) : FreeAlgebra ℝ (Fin 2) :=
  ∑ pq : Fin (s + 1) × Fin (s + 1),
    if 0 < (pq.1 : ℕ) + pq.2 then
      (((pq.1 : ℕ) ! : ℝ)⁻¹ * ((pq.2 : ℕ) ! : ℝ)⁻¹) •
        (FreeAlgebra.ι ℝ 0 ^ (pq.1 : ℕ) * FreeAlgebra.ι ℝ 1 ^ (pq.2 : ℕ))
    else 0

noncomputable def logExpProduct (s : ℕ) : FreeAlgebra ℝ (Fin 2) :=
  ∑ n ∈ range s, ((-1 : ℝ) ^ n / (n + 1)) • expProductSubOne s ^ (n + 1)

theorem sum_fin_prod_eq_add {M : Type*} [AddCommMonoid M] (s : ℕ)
    (t : Fin (s + 1) × Fin (s + 1) → M) :
    ∑ pq, t pq = t (0, 0) + ∑ pq, if 0 < (pq.1 : ℕ) + pq.2 then t pq else 0 := by
  rw [Fintype.sum_eq_add_sum_compl (0, 0) t, ← Finset.sum_filter]
  congr 2
  ext pq
  simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.ext_iff, Fin.ext_iff, Fin.val_zero]
  omega

theorem nilpotentExp_eq_sum_fin {A : Type*} [Ring A] [Algebra ℝ A] {a : A} {s : ℕ}
    (h : a ^ (s + 1) = 0) :
    nilpotentExp a = ∑ i : Fin (s + 1), (((i : ℕ) ! : ℝ)⁻¹) • a ^ (i : ℕ) := by
  rw [nilpotentExp_eq_sum h]
  exact (Fin.sum_univ_eq_sum_range (fun i => ((i ! : ℝ))⁻¹ • a ^ i) (s + 1)).symm

theorem nilpotentLog_eq_sum_succ {A : Type*} [Ring A] [Algebra ℝ A] {a : A} {s : ℕ}
    (h : a ^ (s + 1) = 0) :
    nilpotentLog a = ∑ n ∈ range s, ((-1 : ℝ) ^ n / (n + 1)) • a ^ (n + 1) := by
  rw [nilpotentLog_eq_sum h, Finset.sum_range_succ, h, smul_zero, add_zero]

theorem map_one_add_expProductSubOne {A : Type*} [Ring A] [Algebra ℝ A] (s : ℕ)
    (f : FreeAlgebra ℝ (Fin 2) →ₐ[ℝ] A) (h0 : f (FreeAlgebra.ι ℝ 0) ^ (s + 1) = 0)
    (h1 : f (FreeAlgebra.ι ℝ 1) ^ (s + 1) = 0) :
    f (1 + expProductSubOne s) =
      nilpotentExp (f (FreeAlgebra.ι ℝ 0)) * nilpotentExp (f (FreeAlgebra.ι ℝ 1)) := by
  rw [nilpotentExp_eq_sum_fin h0, nilpotentExp_eq_sum_fin h1, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type', sum_fin_prod_eq_add s (fun pq : Fin (s + 1) × Fin (s + 1) =>
      (((pq.1 : ℕ) ! : ℝ)⁻¹ • f (FreeAlgebra.ι ℝ 0) ^ (pq.1 : ℕ)) *
        (((pq.2 : ℕ) ! : ℝ)⁻¹ • f (FreeAlgebra.ι ℝ 1) ^ (pq.2 : ℕ))),
    map_add, map_one, expProductSubOne, map_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun pq _ => ?_
    split_ifs
    · rw [map_smul, map_mul, map_pow, map_pow, smul_mul_smul]
    · rw [map_zero]

theorem isLengthRaising_map_expProductSubOne (s : ℕ)
    (f : FreeAlgebra ℝ (Fin 2) →ₐ[ℝ] Module.End ℝ (List (Fin 2) × List (Fin 2) →₀ ℝ))
    (h0 : IsLengthRaising s (f (FreeAlgebra.ι ℝ 0)))
    (h1 : IsLengthRaising s (f (FreeAlgebra.ι ℝ 1))) :
    IsLengthRaising s (f (expProductSubOne s)) := by
  rw [expProductSubOne, map_sum]
  refine isLengthRaising_sum s _ fun pq _ => ?_
  split_ifs with h
  · rw [map_smul, map_mul, map_pow, map_pow]
    exact (isLengthRaising_pow_mul_pow h0 h1 h).smul _
  · rw [map_zero]
    exact isLengthRaising_zero s

theorem map_logExpProduct {A : Type*} [Ring A] [Algebra ℝ A] (s : ℕ)
    (f : FreeAlgebra ℝ (Fin 2) →ₐ[ℝ] A) (h : f (expProductSubOne s) ^ (s + 1) = 0) :
    f (logExpProduct s) = nilpotentLog (f (expProductSubOne s)) := by
  rw [nilpotentLog_eq_sum_succ h, logExpProduct, map_sum]
  simp only [map_smul, map_pow]

theorem coproductRep_logExpProduct (s : ℕ) :
    coproductRep s (logExpProduct s) =
      leftFactorRep s (logExpProduct s) + rightFactorRep s (logExpProduct s) := by
  have hl : ∀ i : Fin 2, leftFactorRep s (FreeAlgebra.ι ℝ i) = leftFactorMul s i :=
    fun i => FreeAlgebra.lift_ι_apply _ _
  have hr : ∀ i : Fin 2, rightFactorRep s (FreeAlgebra.ι ℝ i) = rightFactorMul s i :=
    fun i => FreeAlgebra.lift_ι_apply _ _
  have hd : ∀ i : Fin 2,
      coproductRep s (FreeAlgebra.ι ℝ i) = leftFactorMul s i + rightFactorMul s i :=
    fun i => FreeAlgebra.lift_ι_apply _ _
  have rl : ∀ i : Fin 2, IsLengthRaising s (leftFactorRep s (FreeAlgebra.ι ℝ i)) :=
    fun i => (hl i).symm ▸ isLengthRaising_leftFactorMul s i
  have rr : ∀ i : Fin 2, IsLengthRaising s (rightFactorRep s (FreeAlgebra.ι ℝ i)) :=
    fun i => (hr i).symm ▸ isLengthRaising_rightFactorMul s i
  have rd : ∀ i : Fin 2, IsLengthRaising s (coproductRep s (FreeAlgebra.ι ℝ i)) :=
    fun i => (hd i).symm ▸ (isLengthRaising_leftFactorMul s i).add
      (isLengthRaising_rightFactorMul s i)
  have El := isLengthRaising_map_expProductSubOne s (leftFactorRep s) (rl 0) (rl 1)
  have Er := isLengthRaising_map_expProductSubOne s (rightFactorRep s) (rr 0) (rr 1)
  have Ed := isLengthRaising_map_expProductSubOne s (coproductRep s) (rd 0) (rd 1)
  have hexp : ∀ i : Fin 2, nilpotentExp (coproductRep s (FreeAlgebra.ι ℝ i)) =
      nilpotentExp (leftFactorRep s (FreeAlgebra.ι ℝ i)) *
        nilpotentExp (rightFactorRep s (FreeAlgebra.ι ℝ i)) := by
    intro i
    rw [hd, hl, hr]
    exact nilpotentExp_add_of_commute (commute_leftFactorMul_rightFactorMul s i i)
      (isLengthRaising_leftFactorMul s i).isNilpotent
      (isLengthRaising_rightFactorMul s i).isNilpotent
  have hc : Commute (nilpotentExp (rightFactorRep s (FreeAlgebra.ι ℝ (0 : Fin 2))))
      (nilpotentExp (leftFactorRep s (FreeAlgebra.ι ℝ (1 : Fin 2)))) :=
    commute_nilpotentExp_left (commute_nilpotentExp_left
      (commute_leftFactorRep_rightFactorRep s _ _)).symm
  have hprod : 1 + coproductRep s (expProductSubOne s) =
      (1 + leftFactorRep s (expProductSubOne s)) *
        (1 + rightFactorRep s (expProductSubOne s)) := by
    have e1 : coproductRep s (1 + expProductSubOne s) =
        nilpotentExp (coproductRep s (FreeAlgebra.ι ℝ 0)) *
          nilpotentExp (coproductRep s (FreeAlgebra.ι ℝ 1)) :=
      map_one_add_expProductSubOne (A := Module.End ℝ (List (Fin 2) × List (Fin 2) →₀ ℝ)) s
        (coproductRep s) (rd 0).pow_eq_zero (rd 1).pow_eq_zero
    have e2 : leftFactorRep s (1 + expProductSubOne s) =
        nilpotentExp (leftFactorRep s (FreeAlgebra.ι ℝ 0)) *
          nilpotentExp (leftFactorRep s (FreeAlgebra.ι ℝ 1)) :=
      map_one_add_expProductSubOne (A := Module.End ℝ (List (Fin 2) × List (Fin 2) →₀ ℝ)) s
        (leftFactorRep s) (rl 0).pow_eq_zero (rl 1).pow_eq_zero
    have e3 : rightFactorRep s (1 + expProductSubOne s) =
        nilpotentExp (rightFactorRep s (FreeAlgebra.ι ℝ 0)) *
          nilpotentExp (rightFactorRep s (FreeAlgebra.ι ℝ 1)) :=
      map_one_add_expProductSubOne (A := Module.End ℝ (List (Fin 2) × List (Fin 2) →₀ ℝ)) s
        (rightFactorRep s) (rr 0).pow_eq_zero (rr 1).pow_eq_zero
    rw [map_add, map_one] at e1 e2 e3
    rw [e1, e2, e3, hexp, hexp]
    simp only [mul_assoc]
    rw [← mul_assoc (nilpotentExp (rightFactorRep s (FreeAlgebra.ι ℝ (0 : Fin 2)))), hc.eq,
      mul_assoc]
  have m1 : coproductRep s (logExpProduct s) = nilpotentLog (coproductRep s (expProductSubOne s)) :=
    map_logExpProduct (A := Module.End ℝ (List (Fin 2) × List (Fin 2) →₀ ℝ)) s _ Ed.pow_eq_zero
  have m2 : leftFactorRep s (logExpProduct s) =
      nilpotentLog (leftFactorRep s (expProductSubOne s)) :=
    map_logExpProduct (A := Module.End ℝ (List (Fin 2) × List (Fin 2) →₀ ℝ)) s _ El.pow_eq_zero
  have m3 : rightFactorRep s (logExpProduct s) =
      nilpotentLog (rightFactorRep s (expProductSubOne s)) :=
    map_logExpProduct (A := Module.End ℝ (List (Fin 2) × List (Fin 2) →₀ ℝ)) s _ Er.pow_eq_zero
  rw [m1, m2, m3,
    show coproductRep s (expProductSubOne s) =
      (1 + leftFactorRep s (expProductSubOne s)) *
        (1 + rightFactorRep s (expProductSubOne s)) - 1 by rw [← hprod]; abel]
  exact nilpotentLog_mul_sub_one (commute_leftFactorRep_rightFactorRep s _ _) El.isNilpotent
    Er.isNilpotent

theorem rightNormedBracketing_homogeneousComponent_logExpProduct {s k : ℕ} (hk : k ≤ s) :
    rightNormedBracketing (homogeneousComponent k (logExpProduct s)) =
      (k : ℝ) • homogeneousComponent k (logExpProduct s) :=
  rightNormedBracketing_homogeneousComponent_of_coproductRep hk (coproductRep_logExpProduct s)

end B0206.Base
