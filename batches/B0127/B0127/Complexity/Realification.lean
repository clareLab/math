module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Composition
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0127

open Polynomial
open scoped Matrix

noncomputable def complexBlock : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem complexBlock_star (z : ℂ) : complexBlock (star z) = (complexBlock z)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexBlock]

theorem eq_zero_of_complexBlock {z : ℂ} (h : complexBlock z = 0) : z = 0 := by
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 1) 0
  simp [complexBlock] at h1 h2
  exact Complex.ext h1 h2

noncomputable def realify (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin (n * 2)) (Fin (n * 2)) ℝ :=
  ((Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv).toRingEquiv.toRingHom).comp
    (((Matrix.compRingEquiv (Fin n) (Fin 2) ℝ).toRingHom).comp complexBlock.mapMatrix)

theorem realify_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (k l : Fin 2) :
    realify n A (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) = complexBlock (A i j) k l := by
  simp [realify]

theorem realify_conjTranspose (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    realify n Aᴴ = (realify n A)ᵀ := by
  ext p q
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [Matrix.transpose_apply, realify_apply, realify_apply, Matrix.conjTranspose_apply,
    complexBlock_star, Matrix.transpose_apply]

theorem eq_zero_of_realify {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : realify n A = 0) :
    A = 0 := by
  ext i j
  refine eq_zero_of_complexBlock ?_
  ext k l
  have h1 := congrFun (congrFun h (finProdFinEquiv (i, k))) (finProdFinEquiv (j, l))
  rw [realify_apply] at h1
  exact h1

theorem exists_nat_mul_lifts {ι : Type*} (s : Finset ι) (q : ι → ℚ[X]) :
    ∃ k : ℕ, 0 < k ∧ ∀ i ∈ s, ∃ q' : ℤ[X], q'.map (Int.castRingHom ℚ) = (k : ℚ[X]) * q i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨k, hk, hks⟩ := ih
    obtain ⟨b, hb, hbq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (q a)
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    refine ⟨k * b.natAbs, Nat.mul_pos hk (Int.natAbs_pos.mpr hb0), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · refine ⟨C ((k : ℤ) * b.sign) * IsLocalization.integerNormalization (nonZeroDivisors ℤ) (q i),
        ?_⟩
      have h1 : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (q i)).map
          (Int.castRingHom ℚ) = (b : ℚ[X]) * q i := by
        rw [← algebraMap_int_eq, hbq, Algebra.smul_def, eq_intCast]
      have h2 : ((k : ℤ) * b.sign * b : ℤ) = ((k * b.natAbs : ℕ) : ℤ) := by
        rw [mul_assoc, Int.sign_mul_self_eq_natAbs]
        push_cast
        ring
      rw [Polynomial.map_mul, h1, map_C, eq_intCast, C_eq_intCast, ← mul_assoc, ← Int.cast_mul,
        h2, Int.cast_natCast]
    · obtain ⟨q', hq'⟩ := hks i hi
      refine ⟨C (b.natAbs : ℤ) * q', ?_⟩
      rw [Polynomial.map_mul, hq', map_C, eq_intCast, Int.cast_natCast, C_eq_natCast]
      push_cast
      ring

end B0127
