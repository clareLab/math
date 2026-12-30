module

public import B0190.Pictures.CoordinateMatrices

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical
open Matrix Statements.Diagram

variable {V X Y k : Type*} [Field k] [Fintype V] [DecidableEq V]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {D : ℕ}

def replaceCoordinate (e : Fin D ≃ V × X) (x : Fin D) (v : V) := e.symm (v, (e x).2)

omit [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] in
theorem replace_value (e : Fin D ≃ V × X) (x : Fin D) (v : V) :
    e (replaceCoordinate e x v) = (v, (e x).2) := e.apply_symm_apply _

theorem amplification_entry (e : Fin D ≃ V × X) (A : GL V k) (x y : Fin D) :
    (amplification e A).val y x =
      if y = replaceCoordinate e x (e y).1 then A.val (e y).1 (e x).1 else 0 := by
  rw [amplification_apply]
  have hh : y = replaceCoordinate e x (e y).1 ↔ (e y).2 = (e x).2 := by
    rw [← e.injective.eq_iff, replace_value]
    exact ⟨congrArg Prod.snd, fun h => Prod.ext rfl h⟩
  simp only [hh]

theorem amplification_transport (e : Fin D ≃ V × X) (g : Fin D ≃ V × Y)
    (A : GL V k) (σ : Equiv.Perm (Fin D)) (x : Fin D)
    (he : (g (σ x)).1 = (e x).1)
    (hr : ∀ v, σ (replaceCoordinate e x v) = replaceCoordinate g (σ x) v) (y : Fin D) :
    (amplification e A).val y x = (amplification g A).val (σ y) (σ x) := by
  rw [amplification_entry, amplification_entry, he]
  by_cases h : y = replaceCoordinate e x (e y).1
  · have hh : σ y = replaceCoordinate g (σ x) (e y).1 := (congrArg σ h).trans (hr _)
    have hg : (g (σ y)).1 = (e y).1 := by rw [hh, replace_value]
    rw [hg, ite_eq_left h, ite_eq_left hh]
  · have hn : σ y ≠ replaceCoordinate g (σ x) (g (σ y)).1 := by
      intro hh
      have hy : y = replaceCoordinate e x (g (σ y)).1 := σ.injective (hh.trans (hr _).symm)
      have hg : (e y).1 = (g (σ y)).1 := congrArg Prod.fst
        ((congrArg e hy).trans (replace_value _ _ _))
      exact h (by rw [hg]; exact hy)
    rw [ite_eq_right h, ite_eq_right hn]

theorem permutation_conjugate_entry (σ : Equiv.Perm (Fin D)) (A : GL (Fin D) k)
    (x y : Fin D) :
    ((pmatHom k).toHomUnits σ⁻¹ * A * (pmatHom k).toHomUnits σ).val y x = A.val (σ y) (σ x) := by
  change (B0062.pmat k σ⁻¹ * A.val * B0062.pmat k σ) y x = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
  · rw [B0062.pmat_apply, ite_eq_left rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single (σ y)]
    · simp [B0062.pmat_apply]
    · intro z _ hz
      have hh : σ⁻¹ z ≠ y := fun h => hz (σ.symm_apply_eq.mp h)
      rw [B0062.pmat_apply, ite_eq_right hh, zero_mul]
    · simp
  · intro z _ hz
    rw [B0062.pmat_apply, ite_eq_right (Ne.symm hz), mul_zero]
  · simp

theorem rankDistance_transport (e : Fin D ≃ V × X) (g : Fin D ≃ V × Y) (A : GL V k)
    (σ : Equiv.Perm (Fin D)) (E : Finset (Fin D))
    (h : ∀ x ∉ E, (g (σ x)).1 = (e x).1 ∧
      ∀ v, σ (replaceCoordinate e x v) = replaceCoordinate g (σ x) v) :
    rankDistance (amplification e A)
      ((pmatHom k).toHomUnits σ⁻¹ * amplification g A * (pmatHom k).toHomUnits σ) ≤ E.card := by
  apply Nat.cast_le.mpr
  apply rank_sub_le_of_columns _ _ E
  intro x hx y
  rw [permutation_conjugate_entry]
  exact (amplification_transport e g A σ x (h x hx).1 (h x hx).2 y).symm

end

end B0190
