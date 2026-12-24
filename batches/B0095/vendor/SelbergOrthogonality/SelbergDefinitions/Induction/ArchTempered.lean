module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Algebra.Group.Quotient
public import SelbergDefinitions.Induction.ArchIwasawa

@[expose] public section

noncomputable section
open MeasureTheory Measure Topology ENNReal Matrix Set Finset Filter
open scoped NNReal
open Selberg.Automorphic.Measure

namespace Selberg.Induction.ArchModel
variable {n : ℕ}

def XiR (n : ℕ) (g : GL (Fin n) ℝ) : ℝ :=
  ∫ k : Ksub n, Real.sqrt (modCharR n (tri ((k : GL (Fin n) ℝ) * g))) ∂haarK n

def blockEquiv {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) :
    (r : Fin m) × Fin (d r) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr hd)

def blockOffset {m : ℕ} (d : Fin m → ℕ) (r : Fin m) : ℕ :=
  ∑ q ∈ Finset.Iio r, d q

def blockIdx {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) (a : Fin n) : Fin m :=
  ((blockEquiv d hd).symm a).1

abbrev LeviG {m : ℕ} (d : Fin m → ℕ) := ∀ r : Fin m, GL (Fin (d r)) ℝ

def Psub {m : ℕ} (d : Fin m → ℕ) (hd : ∑ r : Fin m, d r = n) : Subgroup (GL (Fin n) ℝ) where
  carrier := {p | (p : Mat n).BlockTriangular (blockIdx hd)}
  one_mem' := by
    show ((1 : GL (Fin n) ℝ) : Mat n).BlockTriangular (blockIdx hd)
    rw [Units.val_one]
    exact blockTriangular_one
  mul_mem' {p q} hp hq := by
    show ((p * q : GL (Fin n) ℝ) : Mat n).BlockTriangular (blockIdx hd)
    rw [Units.val_mul]
    exact hp.mul hq
  inv_mem' {p} hp := by
    show ((p⁻¹ : GL (Fin n) ℝ) : Mat n).BlockTriangular (blockIdx hd)
    let _ := Units.invertible p
    rw [Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hp

def leviBlock {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) (A : Mat n) (r : Fin m) :
    Mat (d r) :=
  fun i j => A (blockEquiv d hd ⟨r, i⟩) (blockEquiv d hd ⟨r, j⟩)

def leviProj {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) :
    Psub d hd →* LeviG d := by
  have blockIdx_apply {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n)
      (r : Fin m) (i : Fin (d r)) : blockIdx hd (blockEquiv d hd ⟨r, i⟩) = r := by
    simp [blockIdx]
  have leviBlock_one {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) (r : Fin m) :
      leviBlock hd (1 : Mat n) r = 1 := by
    ext i j
    simp only [leviBlock, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : blockEquiv d hd ⟨r, i⟩ ≠ blockEquiv d hd ⟨r, j⟩ := fun he =>
        h (by simpa using (blockEquiv d hd).injective he)
      simp [h, hne]
  have leviBlock_mul {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) {A B : Mat n}
      (hA : A.BlockTriangular (blockIdx hd)) (hB : B.BlockTriangular (blockIdx hd)) (r : Fin m) :
      leviBlock hd (A * B) r = leviBlock hd A r * leviBlock hd B r := by
    ext i j
    simp only [leviBlock, Matrix.mul_apply]
    rw [← (blockEquiv d hd).sum_comp, Fintype.sum_sigma, Finset.sum_eq_single r]
    · intro q _ hqr
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases lt_or_gt_of_ne hqr with hlt | hgt
      · have h1 : blockIdx hd (blockEquiv d hd ⟨q, k⟩) < blockIdx hd (blockEquiv d hd ⟨r, i⟩) := by
          simpa [blockIdx_apply] using hlt
        rw [hA h1, zero_mul]
      · have h2 : blockIdx hd (blockEquiv d hd ⟨r, j⟩) < blockIdx hd (blockEquiv d hd ⟨q, k⟩) := by
          simpa [blockIdx_apply] using hgt
        rw [hB h2, mul_zero]
    · simp
  exact {
    toFun p r :=
      { val := leviBlock hd (p.1 : Mat n) r
        inv := leviBlock hd ((p.1⁻¹ : GL (Fin n) ℝ) : Mat n) r
        val_inv := by
          rw [← leviBlock_mul hd p.2 ((Psub d hd).inv_mem p.2), ← Units.val_mul, mul_inv_cancel,
            Units.val_one, leviBlock_one]
        inv_val := by
          rw [← leviBlock_mul hd ((Psub d hd).inv_mem p.2) p.2, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, leviBlock_one] }
    map_one' := funext fun r => Units.ext (leviBlock_one hd r)
    map_mul' p q := funext fun r => Units.ext (by
      change leviBlock hd ((p.1 * q.1 : GL (Fin n) ℝ) : Mat n) r =
        leviBlock hd (p.1 : Mat n) r * leviBlock hd (q.1 : Mat n) r
      rw [Units.val_mul, leviBlock_mul hd p.2 q.2]) }

def blockExp {m : ℕ} (d : Fin m → ℕ) (n : ℕ) (r : Fin m) : ℝ :=
  (n : ℝ) - (d r : ℝ) - 2 * (blockOffset d r : ℝ)

def modCharP {m : ℕ} {d : Fin m → ℕ} (hd : ∑ r : Fin m, d r = n) (p : Psub d hd) : ℝ :=
  ∏ r : Fin m, |((leviProj hd p r : GL (Fin (d r)) ℝ) : Mat (d r)).det| ^ blockExp d n r

def centerGL (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {z : GL (Fin n) ℝ | ∃ a : ℝ, a ≠ 0 ∧ (z : Mat n) = a • (1 : Mat n)}
  mul_mem' := by
    rintro z₁ z₂ ⟨a, ha, hz₁⟩ ⟨b, hb, hz₂⟩
    exact ⟨a * b, mul_ne_zero ha hb, by
      rw [Units.val_mul, hz₁, hz₂, smul_mul_smul_comm, Matrix.mul_one]⟩
  one_mem' := ⟨1, one_ne_zero, by rw [Units.val_one, one_smul]⟩
  inv_mem' := by
    rintro z ⟨a, ha, hz⟩
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    have hmul : (z : Mat n) * ((z⁻¹ : GL (Fin n) ℝ) : Mat n) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hz, Matrix.smul_mul, Matrix.one_mul] at hmul
    calc ((z⁻¹ : GL (Fin n) ℝ) : Mat n) = a⁻¹ • (a • ((z⁻¹ : GL (Fin n) ℝ) : Mat n)) := by
          rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = a⁻¹ • (1 : Mat n) := by rw [hmul]

instance normal_centerGL : (centerGL n).Normal := by
  have scal_comm {a : ℝ} {z : GL (Fin n) ℝ} (hz : (z : Mat n) = a • 1) (g : GL (Fin n) ℝ) :
      z * g = g * z := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hz, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
  exact {
    conj_mem z hz g := by
      obtain ⟨a, ha, hza⟩ := hz
      rw [← scal_comm hza g, mul_inv_cancel_right]
      exact ⟨a, ha, hza⟩ }

end Selberg.Induction.ArchModel
