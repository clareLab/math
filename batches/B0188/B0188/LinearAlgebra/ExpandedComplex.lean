module

public import B0188.LinearAlgebra.ChainHomotopy

@[expose] public section

open B0176

noncomputable section

namespace B0188

open LinearMap

variable {k X Y Z : Type*} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

abbrev Expansion (n : ℕ) (X Y Z : Type*) := X × (Fin n → Y) × Z

namespace Expansion

variable {n : ℕ} [NeZero n] (d : Y →ₗ[k] X) (e : Z →ₗ[k] Y)

local notation "A" => Expansion n X Y Z

def differential (n : ℕ) [NeZero n] (d : Y →ₗ[k] X) (e : Z →ₗ[k] Y) :
    Module.End k (Expansion n X Y Z) where
  toFun x := (d (x.2.1 0), (fun i => if h : i.val + 1 < n then
    x.2.1 ⟨i.val + 1, h⟩ else e x.2.2), 0)
  map_add' x y := by
    refine Prod.ext (map_add d _ _) (Prod.ext (funext fun i => ?_) (add_zero _).symm)
    dsimp
    split <;> simp
  map_smul' a x := by
    refine Prod.ext (map_smul d _ _) (Prod.ext (funext fun i => ?_) (smul_zero _).symm)
    dsimp
    split <;> simp

theorem pow_last (x : A) (j : ℕ) :
    ((differential n d e ^ j) x).2.2 = if j = 0 then x.2.2 else 0 := by
  cases j with
  | zero => simp
  | succ j =>
    rw [pow_succ', mul_apply_eq_comp, ite_eq_right j.succ_ne_zero]
    rfl

theorem pow_middle (x : A) (j : ℕ) (i : Fin n) :
    ((differential n d e ^ j) x).2.1 i =
      if h : i.val + j < n then x.2.1 ⟨i.val + j, h⟩
      else if i.val + j = n then e x.2.2 else 0 := by
  induction j generalizing i with
  | zero => simp [i.isLt]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    let y := (differential n d e ^ j) x
    change (if h : i.val + 1 < n then y.2.1 ⟨i.val + 1, h⟩ else e y.2.2) = _
    by_cases h : i.val + 1 < n
    · rw [dite_eq_left h]
      unfold y
      rw [ih]
      simp only [show i.val + 1 + j = i.val + (j + 1) by omega]
    · rw [dite_eq_right h, dite_eq_right (by omega)]
      unfold y
      rw [pow_last]
      by_cases hj : j = 0
      · rw [ite_eq_left hj, ite_eq_left (by omega)]
      · rw [ite_eq_right hj, ite_eq_right (by omega), map_zero]

theorem pow_first (x : A) (j : ℕ) (hj : j < n) :
    ((differential n d e ^ (j + 1)) x).1 = d (x.2.1 ⟨j, hj⟩) := by
  rw [pow_succ', mul_apply_eq_comp]
  change d (((differential n d e ^ j) x).2.1 0) = _
  rw [pow_middle]
  simp [hj]

theorem pow_eq_zero (h : ∀ z, d (e z) = 0) :
    differential n d e ^ (n + 1) = 0 := by
  refine LinearMap.ext fun x => Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_)
  · rw [pow_succ', mul_apply_eq_comp]
    change d (((differential n d e ^ n) x).2.1 0) = 0
    rw [pow_middle]
    simp [h]
  · rw [pow_middle, dite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  · rw [pow_last, ite_eq_right n.succ_ne_zero]
    rfl

end Expansion

end B0188
