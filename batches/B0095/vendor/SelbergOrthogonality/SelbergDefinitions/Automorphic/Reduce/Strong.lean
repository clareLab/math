module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import SelbergDefinitions.Automorphic.Reduce.Local

@[expose] public section

noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Set Matrix
open scoped RestrictedProduct Topology

namespace Selberg.Automorphic.Reduce
open Selberg

variable {n : ℕ}

def Kf (n : ℕ) : Subgroup (GL (Fin n) FiniteAdeles) := by
  have loc_mul {n : ℕ} (v : Place) (A B : Matrix (Fin n) (Fin n) FiniteAdeles) :
      loc v (A * B) = loc v A * loc v B := Matrix.map_mul
  have loc_one {n : ℕ} (v : Place) : loc v (1 : Matrix (Fin n) (Fin n) FiniteAdeles) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have isIntMat_one {n : ℕ} (v : Place) : IsIntMat (1 : Matrix (Fin n) (Fin n) (Loc v)) := by
    intro i j
    by_cases h : i = j
    · subst h; simp [one_mem]
    · simp [Matrix.one_apply_ne h, zero_mem]
  have mulIntMat {n : ℕ} {v : Place} {A B : Matrix (Fin n) (Fin n) (Loc v)} (hA : IsIntMat A)
      (hB : IsIntMat B) : IsIntMat (A * B) := fun i j => by
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)
  exact {
    carrier := {g | ∀ v, IsIntMat (loc v (g : Matrix (Fin n) (Fin n) FiniteAdeles)) ∧
      IsIntMat (loc v ((g⁻¹ : GL (Fin n) FiniteAdeles) : Matrix (Fin n) (Fin n) FiniteAdeles))}
    mul_mem' {g h} hg hh v := by
      refine ⟨?_, ?_⟩
      · rw [Units.val_mul, loc_mul]; exact mulIntMat (hg v).1 (hh v).1
      · rw [_root_.mul_inv_rev, Units.val_mul, loc_mul]; exact mulIntMat (hh v).2 (hg v).2
    one_mem' v := by simp [loc_one, isIntMat_one]
    inv_mem' {g} hg v := by simpa using (hg v).symm }

end Selberg.Automorphic.Reduce
