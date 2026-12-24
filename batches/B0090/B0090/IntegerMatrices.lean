module

public import B0090.Selection
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0090

variable {K : Type*} [Field K] {M : Type*} [Fintype M]

def intMulVec {p : ℕ} (A : Matrix (Fin p) M ℤ) : (M → K) →ₗ[K] (Fin p → K) :=
  Matrix.mulVecLin (A.map Int.cast)

def intMulMulTranspose {p p' : ℕ} (A : Matrix (Fin p) M ℤ) (A' : Matrix (Fin p') M ℤ) :
    (M → M → K) →ₗ[K] (Fin p → Fin p' → K) where
  toFun y j k := ∑ u, ∑ v, (A j u : K) * (A' k v : K) * y u v
  map_add' y y' := by
    funext j k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    funext j k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

theorem intMulVec_apply {p : ℕ} (A : Matrix (Fin p) M ℤ) (y : M → K) (j : Fin p) :
    intMulVec A y j = ∑ u, (A j u : K) * y u :=
  rfl

theorem intMulMulTranspose_apply {p p' : ℕ} (A : Matrix (Fin p) M ℤ) (A' : Matrix (Fin p') M ℤ)
    (y : M → M → K) (j : Fin p) (k : Fin p') :
    intMulMulTranspose A A' y j k = ∑ u, ∑ v, (A j u : K) * (A' k v : K) * y u v :=
  rfl

variable [DecidableEq M]

def selectionMatrix {p : ℕ} (σ : Fin p → M) : Matrix (Fin p) M ℤ :=
  fun j u => if σ j = u then 1 else 0

theorem intMulVec_selectionMatrix {p : ℕ} (σ : Fin p → M) (y : M → K) (j : Fin p) :
    intMulVec (selectionMatrix σ) y j = y (σ j) := by
  simp [intMulVec_apply, selectionMatrix]

theorem intMulMulTranspose_selectionMatrix {p p' : ℕ} (σ : Fin p → M) (A' : Matrix (Fin p') M ℤ)
    (y : M → M → K) (j : Fin p) :
    intMulMulTranspose (selectionMatrix σ) A' y j = intMulVec A' (y (σ j)) := by
  funext k
  rw [intMulMulTranspose_apply, intMulVec_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [selectionMatrix]

omit [DecidableEq M] in
theorem isPolynomialPathConnected_intMulVec (p : ℕ) :
    IsPolynomialPathConnected (fun A : Matrix (Fin p) M ℤ => intMulVec (K := K) A) := by
  intro A B
  refine ⟨fun n => A + (n : ℤ) • (B - A), by simp, by simp, ?_⟩
  refine isPolynomialFamily_of_quadratic fun y =>
    ⟨intMulVec A y, intMulVec (B - A) y, 0, fun n => ?_⟩
  funext j
  simp only [intMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_zero, add_zero,
    Pi.zero_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Int.cast_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by ring

omit [DecidableEq M] in
theorem isPolynomialPathConnected_intMulMulTranspose (p p' : ℕ) :
    IsPolynomialPathConnected (fun A : Matrix (Fin p) M ℤ × Matrix (Fin p') M ℤ =>
      intMulMulTranspose (K := K) A.1 A.2) := by
  intro A B
  refine ⟨fun n => (A.1 + (n : ℤ) • (B.1 - A.1), A.2 + (n : ℤ) • (B.2 - A.2)), by simp,
    by simp, ?_⟩
  refine isPolynomialFamily_of_quadratic fun y => ⟨intMulMulTranspose A.1 A.2 y,
    intMulMulTranspose (B.1 - A.1) A.2 y + intMulMulTranspose A.1 (B.2 - A.2) y,
    intMulMulTranspose (B.1 - A.1) (B.2 - A.2) y, fun n => ?_⟩
  funext j k
  simp only [intMulMulTranspose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_sub, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

end B0090
