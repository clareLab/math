module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace B0174

open Finset Matrix Module

noncomputable section

theorem abs_det_le_of_abs_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (x : ℝ)
    (hx : ∀ i j, |A i j| ≤ x) : |A.det| ≤ r.factorial * x ^ r := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) hx
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem abs_repr_single_le {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (e : ι ≃ Fin r)
    (B : Basis ι ℝ (Fin r → ℝ)) (u : ι → Fin r → ℤ) (hu : ∀ k i, B k i = u k i) (β : ℕ)
    (hβ : 1 ≤ β) (hbd : ∀ k i, |u k i| ≤ β) (i : Fin r) (k : ι) :
    |B.repr (Pi.single i 1) k| ≤ r.factorial * (β : ℝ) ^ r := by
  set N : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i m => u (e.symm m) i with hN
  set Nr : Matrix (Fin r) (Fin r) ℝ := N.map (Int.castRingHom ℝ) with hNr
  have hmul : ∀ x : Fin r → ℝ, Nr *ᵥ (fun m => B.repr x (e.symm m)) = x := by
    intro x
    ext i
    have h := congrFun (B.sum_repr x) i
    rw [Finset.sum_apply] at h
    simp only [Matrix.mulVec, dotProduct]
    conv_rhs => rw [← h]
    rw [← e.symm.sum_comp]
    refine sum_congr rfl fun m _ => ?_
    simp only [hNr, hN, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom, Pi.smul_apply,
      smul_eq_mul, hu]
    ring
  have hunit : IsUnit Nr := by
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    exact fun x => ⟨_, hmul x⟩
  have hy : (fun m => B.repr (Pi.single i 1) (e.symm m)) = Nr⁻¹ *ᵥ Pi.single i 1 := by
    have h := hmul (Pi.single i 1)
    have hdet' := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    calc (fun m => B.repr (Pi.single i 1) (e.symm m))
        = (Nr⁻¹ * Nr) *ᵥ (fun m => B.repr (Pi.single i 1) (e.symm m)) := by
          rw [Matrix.nonsing_inv_mul _ hdet', Matrix.one_mulVec]
      _ = Nr⁻¹ *ᵥ (Nr *ᵥ (fun m => B.repr (Pi.single i 1) (e.symm m))) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = Nr⁻¹ *ᵥ Pi.single i 1 := by rw [h]
  have hk : B.repr (Pi.single i 1) k = (Nr⁻¹) (e k) i := by
    have := congrFun hy (e k)
    simp only [Equiv.symm_apply_apply] at this
    rw [this, Matrix.mulVec_single_one]
    rfl
  rw [hk, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul,
    Matrix.adjugate_apply]
  have hdet : Nr.det = (N.det : ℝ) := by
    have h := RingHom.map_det (Int.castRingHom ℝ) N
    rw [RingHom.mapMatrix_apply] at h
    rw [hNr, ← h]
    rfl
  have hdet0 : N.det ≠ 0 := by
    intro h0
    have := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [hdet, h0, Int.cast_zero] at this
    exact not_isUnit_zero this
  have hdet1 : 1 ≤ |(N.det : ℝ)| := by
    have : 1 ≤ |N.det| := Int.one_le_abs hdet0
    exact_mod_cast this
  have hadj : |(Nr.updateRow i (Pi.single (e k) 1)).det| ≤ r.factorial * (β : ℝ) ^ r := by
    refine abs_det_le_of_abs_le _ _ fun a b => ?_
    by_cases ha : a = i
    · subst ha
      rw [Matrix.updateRow_self, Pi.single_apply]
      split_ifs <;> simp; exact_mod_cast hβ
    · rw [Matrix.updateRow_ne ha]
      simp only [hNr, hN, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom]
      exact_mod_cast hbd _ _
  rw [hdet, abs_inv]
  calc |(N.det : ℝ)|⁻¹ * |(Nr.updateRow i (Pi.single (e k) 1)).det|
      ≤ 1 * |(Nr.updateRow i (Pi.single (e k) 1)).det| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact inv_le_one_of_one_le₀ hdet1
    _ ≤ r.factorial * (β : ℝ) ^ r := by rw [one_mul]; exact hadj

end

end B0174
