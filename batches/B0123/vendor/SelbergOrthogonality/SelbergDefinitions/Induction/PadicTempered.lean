module

public import SelbergDefinitions.Induction.PadicHaar

@[expose] public section

noncomputable section
open Matrix Finset Filter Topology MeasureTheory MeasureTheory.Measure
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce Selberg.Automorphic.RS Selberg.Automorphic.Local

namespace Selberg.Induction.PadicModel
variable {p n : ℕ} [Fact p.Prime]

def trivNorm (p n : ℕ) : Fin n → ℂ := normChar (fun _ => fun _ => (1 : ℂ)) p

def XiPadic (p n : ℕ) [Fact p.Prime] (g : G p n) : ℝ :=
  (avg (fun k : K p n => vector (p := p) (trivNorm p n) (k.val * g))).re

def scalarGL (z : ℚ_[p]ˣ) : G p n where
  val := z.val • (1 : Mat p n)
  inv := z⁻¹.val • (1 : Mat p n)
  val_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Units.mul_inv, one_smul]
  inv_val := by rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Units.inv_mul, one_smul]

def Z (p n : ℕ) [Fact p.Prime] : Subgroup (G p n) := by
  have scalarGL_val (z : ℚ_[p]ˣ) : (scalarGL (p := p) (n := n) z).val = z.val • (1 : Mat p n) :=
    rfl
  have scalarGL_mul (z w : ℚ_[p]ˣ) :
      scalarGL (p := p) (n := n) (z * w) = scalarGL z * scalarGL w := by
    apply Units.ext
    rw [Units.val_mul, scalarGL_val, scalarGL_val, scalarGL_val, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, smul_smul, Units.val_mul]
  have scalarGL_one : scalarGL (p := p) (n := n) 1 = 1 := by
    apply Units.ext
    simp [scalarGL_val]
  exact {
    carrier := Set.range (scalarGL (p := p) (n := n))
    one_mem' := ⟨1, scalarGL_one⟩
    mul_mem' := by
      rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
      exact ⟨z * w, scalarGL_mul z w⟩
    inv_mem' := by
      rintro _ ⟨z, rfl⟩
      refine ⟨z⁻¹, ?_⟩
      exact (inv_eq_of_mul_eq_one_right (by rw [← scalarGL_mul, mul_inv_cancel, scalarGL_one])).symm }

instance Z_normal : (Z p n).Normal := by
  have scalarGL_val (z : ℚ_[p]ˣ) : (scalarGL (p := p) (n := n) z).val = z.val • (1 : Mat p n) :=
    rfl
  have scalarGL_comm (z : ℚ_[p]ˣ) (g : G p n) :
      scalarGL z * g = g * scalarGL z := by
    apply Units.ext
    simp [scalarGL_val]
  exact {
    conj_mem := by
      rintro _ ⟨z, rfl⟩ g
      refine ⟨z, ?_⟩
      rw [← scalarGL_comm, mul_inv_cancel_right] }

end Selberg.Induction.PadicModel
