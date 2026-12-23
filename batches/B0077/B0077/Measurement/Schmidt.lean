module

public import B0077.States.Site
public import B0077.Measurement.Pair
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace B0077

open Matrix
open scoped ComplexOrder

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

theorem conjTranspose_mul_mul_eigenvectorUnitary (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A * (hA.eigenvectorUnitary : Matrix n n ℂ) =
      diagonal (fun k => (hA.eigenvalues k : ℂ)) := by
  have hVV := eigenvectorUnitary_conjTranspose_mul hA
  calc (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * A * (hA.eigenvectorUnitary : Matrix n n ℂ)
      = (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * hA.cfc (fun x => x) *
        (hA.eigenvectorUnitary : Matrix n n ℂ) := by rw [cfc_id_eq hA]
    _ = ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ)) *
        diagonal (fun k => (hA.eigenvalues k : ℂ)) *
        ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
          (hA.eigenvectorUnitary : Matrix n n ℂ)) := by
        rw [cfc_eq_conj]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hVV, Matrix.one_mul, Matrix.mul_one]

theorem star_dotProduct_mulVec_eigenvectorUnitary (hA : A.IsHermitian) (j k : n) :
    star (fun x => (hA.eigenvectorUnitary : Matrix n n ℂ) x k) ⬝ᵥ
        (A *ᵥ fun x => (hA.eigenvectorUnitary : Matrix n n ℂ) x j) =
      if k = j then (hA.eigenvalues k : ℂ) else 0 := by
  have h := congrFun (congrFun (conjTranspose_mul_mul_eigenvectorUnitary hA) k) j
  rw [diagonal_apply] at h
  rw [← h]
  simp only [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

noncomputable def sortPerm (hA : A.IsHermitian) {d : ℕ} (e : n ≃ Fin d) : Equiv.Perm (Fin d) :=
  Tuple.sort (fun j => -hA.eigenvalues (e.symm j))

theorem antitone_eigenvalues_sortPerm (hA : A.IsHermitian) {d : ℕ} (e : n ≃ Fin d) :
    Antitone (fun j => hA.eigenvalues (e.symm (sortPerm hA e j))) := by
  intro i j hij
  have h := Tuple.monotone_sort (fun j => -hA.eigenvalues (e.symm j)) hij
  simp only [Function.comp_apply, neg_le_neg_iff] at h
  exact h

end Diagonal

variable {m : ℕ} {D : Fin (m + 1) → ℕ}

def siteMatrix (ψ : (∀ i, Fin (D i)) → ℂ) :
    Matrix (Fin (D 0)) (∀ i : Fin m, Fin (D i.succ)) ℂ :=
  Matrix.of fun x w => ψ (Fin.cons x w)

noncomputable def siteMarginal (ψ : (∀ i, Fin (D i)) → ℂ) : Matrix (Fin (D 0)) (Fin (D 0)) ℂ :=
  siteMatrix ψ * (siteMatrix ψ)ᴴ

theorem posSemidef_siteMarginal (ψ : (∀ i, Fin (D i)) → ℂ) : (siteMarginal ψ).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

noncomputable def measurementVector (ψ : (∀ i, Fin (D i)) → ℂ) (b : Fin (D 0) → ℂ) :
    (∀ i : Fin m, Fin (D i.succ)) → ℂ :=
  star b ᵥ* siteMatrix ψ

theorem postMeasurementVector_eq (ψ : (∀ i, Fin (D i)) → ℂ)
    (B : Matrix (Fin (D 0)) (Fin (D 0)) ℂ) (z : Fin (D 0)) :
    postMeasurementVector ψ B z = measurementVector ψ (fun x => B x z) :=
  rfl

theorem measurementVector_sum {κ : Type*} [Fintype κ] (ψ : (∀ i, Fin (D i)) → ℂ)
    (b : κ → Fin (D 0) → ℂ) (α : κ → ℂ) :
    measurementVector ψ (fun x => ∑ c, b c x * α c) =
      ∑ c, star (α c) • measurementVector ψ (b c) := by
  ext w
  simp only [measurementVector, vecMul, dotProduct, siteMatrix, Matrix.of_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem star_measurementVector_dotProduct (ψ : (∀ i, Fin (D i)) → ℂ) (b c : Fin (D 0) → ℂ) :
    star (measurementVector ψ b) ⬝ᵥ measurementVector ψ c = star c ⬝ᵥ (siteMarginal ψ *ᵥ b) := by
  rw [measurementVector, measurementVector, star_vecMul, star_star, dotProduct_comm,
    ← dotProduct_mulVec, mulVec_mulVec, siteMarginal]

theorem trace_siteMarginal (ψ : (∀ i, Fin (D i)) → ℂ) :
    (siteMarginal ψ).trace = star ψ ⬝ᵥ ψ := by
  rw [siteMarginal, trace, dotProduct, ← (Fin.consEquiv (fun i => Fin (D i))).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, siteMatrix, Matrix.of_apply,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end B0077
