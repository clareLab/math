module

public import B0194.Rank.DivisionCoefficient
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public noncomputable section

namespace B0194

open Matrix hiding single
open MonoidAlgebra
open scoped Classical Kronecker

universe u v w

variable {G : Type u} [Group G] {k : Type v} [Field k] {D : Type w} [DivisionRing D]
  {m n N : ℕ}

theorem rowRank_kronecker_one (A : Mat k m n) (hN : 0 < N) :
    rowRank (A ⊗ₖ (1 : Mat k N N)) = N * rowRank A := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let ψ : k →+* Mat k N N := Matrix.scalar (Fin N)
  have he : representationMatrix ψ A = A ⊗ₖ (1 : Mat k N N) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    change diagonal (fun _ => A i j) x y = A i j * (1 : Mat k N N) x y
    by_cases h : x = y <;> simp [h, Matrix.one_apply]
  have h := (representationRank ψ).rank_eq_rowRank A
  change (rowRank (representationMatrix ψ A) : ℝ) / Fintype.card (Fin N) = _ at h
  rw [he, Fintype.card_fin, div_eq_iff (by positivity), mul_comm] at h
  exact_mod_cast h

theorem rowRank_kronecker_ge (A : Mat k m n) {B : Mat k N N} (hb : IsUnit B) (hN : 0 < N) :
    N * rowRank A ≤ rowRank (A ⊗ₖ B) := by
  obtain ⟨C, hc, _⟩ := isUnit_iff_exists.mp hb
  have h := (rowRank_mul_le (A ⊗ₖ B) ((1 : Mat k n n) ⊗ₖ C)).1
  rwa [← mul_kronecker_mul, Matrix.mul_one, hc, rowRank_kronecker_one _ hN] at h

def twistedDivisionSum (φ : MonoidAlgebra k G →+* D) (T : Finset G) (A : G → Mat k m n)
    (σ : G → Mat k N N) : Matrix (Fin m × Fin N) (Fin n × Fin N) D :=
  fun p q => ∑ g ∈ T, φ (single g (A g p.1 q.1 * σ g p.2 q.2))

theorem LocallyIndicable.exists_model_coefficient (hl : LocallyIndicable G)
    (T : Finset G) (ht : T.Nonempty) :
    ∃ g ∈ T, ∀ (k : Type v) (D : Type w) [Field k] [DivisionRing D]
      (φ : MonoidAlgebra k G →+* D), IsHughesFree k G D φ →
      ∀ m n (A : G → Mat k m n), rowRank (A g) ≤ rowRank (divisionSum φ T A) ∧
      ∀ N (σ : G → Mat k N N), 0 < N → IsUnit (σ g) →
        N * rowRank (A g) ≤ rowRank (twistedDivisionSum φ T A σ) := by
  obtain ⟨g, hg, he⟩ := LocallyIndicable.exists_coefficient.{u, v, w} hl T ht
  refine ⟨g, hg, ?_⟩
  intro k D _ _ φ hf m n A
  refine ⟨he k D φ hf m n A, ?_⟩
  intro N σ hN hu
  let e : Fin (m * N) ≃ Fin m × Fin N := finProdFinEquiv.symm
  let f : Fin (n * N) ≃ Fin n × Fin N := finProdFinEquiv.symm
  let B := fun a => (A a ⊗ₖ σ a).submatrix e f
  have h := he k D φ hf _ _ B
  have hh : divisionSum φ T B = (twistedDivisionSum φ T A σ).submatrix e f := rfl
  rw [hh, rowRank_submatrix_equiv, rowRank_submatrix_equiv] at h
  exact (rowRank_kronecker_ge _ hu hN).trans h

end B0194
