module

public import B0077.Statements.Main
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace B0077

open Finset
open scoped ComplexOrder

section Matricization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

def matricization (ψ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    Matrix (∀ i : {i // i ∈ A}, Fin (D i)) (∀ i : {i // i ∉ A}, Fin (D i)) ℂ :=
  fun y z => ψ ((Equiv.piEquivPiSubtypeProd (· ∈ A) (fun i => Fin (D i))).symm (y, z))

theorem reducedState_eq_mul_conjTranspose (ψ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    reducedState ψ A = matricization ψ A * (matricization ψ A).conjTranspose := by
  ext x y
  simp [reducedState, matricization, Matrix.mul_apply]

theorem posSemidef_reducedState (ψ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    (reducedState ψ A).PosSemidef := by
  rw [reducedState_eq_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem trace_reducedState (ψ : (∀ i, Fin (D i)) → ℂ) (A : Finset ι) :
    (reducedState ψ A).trace = star ψ ⬝ᵥ ψ := by
  rw [Matrix.trace, dotProduct,
    ← (Equiv.piEquivPiSubtypeProd (· ∈ A) (fun i => Fin (D i))).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [reducedState, Matrix.diag_apply, Pi.star_apply]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

end Matricization

section Orthonormal

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem sum_norm_sq_inner_eq (u : κ → κ → ℂ)
    (hu : ∀ x y, star (u x) ⬝ᵥ u y = if x = y then 1 else 0) (ψ : κ → ℂ) :
    ∑ x, ((‖star (u x) ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) = star ψ ⬝ᵥ ψ := by
  let U : Matrix κ κ ℂ := Matrix.of fun w x => u x w
  have h1 : U.conjTranspose * U = 1 := by
    ext x y
    simpa [U, Matrix.mul_apply, dotProduct, Matrix.one_apply] using hu x y
  have h2 : U * U.conjTranspose = 1 := mul_eq_one_comm.mp h1
  have h3 : ∀ w w', ∑ x, u x w * star (u x w') = if w = w' then 1 else 0 := by
    intro w w'
    have := congrFun (congrFun h2 w) w'
    simpa [U, Matrix.mul_apply, Matrix.one_apply] using this
  calc ∑ x, ((‖star (u x) ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ)
      = ∑ x, star (star (u x) ⬝ᵥ ψ) * (star (u x) ⬝ᵥ ψ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.ofReal_pow]
        exact (Complex.conj_mul' _).symm
    _ = ∑ w, ∑ w', star (ψ w') * ψ w * ∑ x, u x w' * star (u x w) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = star ψ ⬝ᵥ ψ := by
        simp only [h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, dotProduct, Pi.star_apply]

end Orthonormal

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}

theorem dotProduct_productVector (u v : ∀ i, Fin (D i) → ℂ) :
    star (productVector u) ⬝ᵥ productVector v = ∏ i, star (u i) ⬝ᵥ v i := by
  simp only [dotProduct, productVector, Pi.star_apply, star_prod]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, ← Finset.prod_mul_distrib]

theorem norm_sq_dotProduct_productVector (u : ∀ i, Fin (D i) → ℂ) :
    star (productVector u) ⬝ᵥ productVector u = ((∏ i, ∑ k, ‖u i k‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_productVector]
  push_cast
  refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.star_apply]
  exact Complex.conj_mul' _

end Product

end B0077
