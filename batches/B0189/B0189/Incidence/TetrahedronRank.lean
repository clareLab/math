module

public import B0189.Incidence.Resolution

@[expose] public section

noncomputable section

namespace B0189.Incidence

open Matrix Length

variable {R : Type} [Ring R] [Algebra ℂ R] {K E M X : R}

theorem tetrahedron_product (w r s t u v : Fin 4 → R)
    (he : (∑ i, w i * ∑ j, inverseGram i j • r j) + E = 1)
    (hx : X * X = X) (hz : X * E = 0)
    (hs : ∀ i j, s i * t j = (tetrahedronMatrix ℂ * (tetrahedronMatrix ℂ)ᵀ) i j • M)
    (hu : ∀ i, X * w i = u i * s i) (hv : ∀ j, r j * X = t j * v j) :
    X = (∑ i, u i) * M * (((128 : ℂ)⁻¹ * 3) • ∑ j, v j) := by
  calc
    X = X * ((∑ i, w i * ∑ j, inverseGram i j • r j) + E) * X := by
      rw [he, mul_one, hx]
    _ = _ := by
      rw [mul_add, hz, add_zero, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc X, hu, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, smul_mul_assoc, hv, mul_smul_comm, ← mul_assoc, mul_assoc (u i), hs,
        mul_smul_comm, smul_mul_assoc, smul_smul, inverseGram_pairing, mul_smul_comm]

theorem tetrahedron_rank_bound (d : IdempotentDimension R)
    (left : ∀ a b, d.dim (a * b) ≤ d.dim a) (right : ∀ a b, d.dim (a * b) ≤ d.dim b)
    (w r s t : Fin 4 → R)
    (hw : ∀ i, w i * K = w i)
    (h : ∀ i j, r i * w j = constantOffDiagonal (20 : ℂ) (-12) i j • K)
    (he : E * E = E) (hl : ∀ i, E * w i = 0) (hr : ∀ i, r i * E = 0)
    (hd : d.dim 1 = 4 * d.dim K + d.dim E)
    (hx : X * X = X) (hz : X * E = 0)
    (hs : ∀ i j, s i * t j = (tetrahedronMatrix ℂ * (tetrahedronMatrix ℂ)ᵀ) i j • M)
    (hu : ∀ i, ∃ u, X * w i = u * s i) (hv : ∀ j, ∃ v, r j * X = t j * v) :
    d.dim X ≤ d.dim M := by
  choose u hu using hu
  choose v hv using hv
  have ha := gram_resolution d w r hw h he hl hr hd
  rw [tetrahedron_product w r s t u v ha hx hz hs hu hv]
  exact (left _ _).trans (right _ _)

end B0189.Incidence

end
