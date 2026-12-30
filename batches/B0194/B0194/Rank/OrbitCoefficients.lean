module

public import B0194.Rank.OrbitMatrix
public import B0194.Rank.ElementaryAbelianCenter
public import B0194.Rank.SchurComplement

@[expose] public noncomputable section

namespace B0194.OrbitCoordinates

open Matrix MonoidAlgebra
open scoped Classical

variable {G V V' ι ρ : Type*} [Group G] [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  [Fintype ι] [Fintype ρ] (M : Matrix ρ ι (MonoidAlgebra ℂ G))

def orbitMatrix : Matrix (Σ b, R.J b) (Σ a, C.J a) (MonoidAlgebra ℂ G) :=
  diagonal (fun q : Σ b, R.J b => MonoidAlgebra.single (R.t q.1 q.2)⁻¹ (1 : ℂ)) *
    M.submatrix R.e C.e *
    diagonal (fun q : Σ a, C.J a => MonoidAlgebra.single (C.t q.1 q.2) (1 : ℂ))

theorem rankOf_orbitMatrix (p : SylvesterRank (MonoidAlgebra ℂ G)) :
    p.rankOf (C.orbitMatrix R M) = p.rankOf M := by
  let L : Matrix (Σ b, R.J b) (Σ b, R.J b) (MonoidAlgebra ℂ G) :=
    diagonal (fun q => single (R.t q.1 q.2) 1)
  let U : Matrix (Σ a, C.J a) (Σ a, C.J a) (MonoidAlgebra ℂ G) :=
    diagonal (fun q => single (C.t q.1 q.2)⁻¹ 1)
  unfold orbitMatrix
  rw [p.rankOf_mul_cancel _ L _ _ U, p.rankOf_submatrix_equiv]
  · simp [L, diagonal_mul_diagonal, single_mul_single, ← MonoidAlgebra.one_def]
  · simp [U, diagonal_mul_diagonal, single_mul_single, ← MonoidAlgebra.one_def]

theorem coeff_orbitMatrix (a : C.A) (b : R.A) (u : G)
    (N : Matrix (R.J b) (C.J a) (MonoidAlgebra ℂ (R.H b)))
    (he : C.block R (convolveCLM M) a b u = convolveCLM N)
    (i : R.J b) (j : C.J a) (h : R.H b) :
    (N i j).coeff h = (C.orbitMatrix R M ⟨b, i⟩ ⟨a, j⟩).coeff (h.val * u⁻¹) := by
  rw [← convolveCLM_single_one, ← he]
  unfold block blockExtension
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, l2Extend_single]
  let q := C.e ⟨a, j⟩
  let t := C.t a j * u
  have ht : C.blockEmbedding a u (R.H b) (j, 1) = (q, t) := by
    simp [blockEmbedding, t, q]
  have hs : lp.single 2 (q, t) (1 : ℂ) = rightTranslate t⁻¹ (lp.single 2 (q, 1) (1 : ℂ)) := by
    rw [rightTranslate_single, inv_inv, one_mul]
  rw [ht, hs, convolveCLM_commutes]
  change (rightTranslate t⁻¹ (convolveCLM M (lp.single 2 (q, 1) 1)) : ρ × G → ℂ)
    (R.e ⟨b, i⟩, R.t b i * h.val) = _
  rw [rightTranslate_apply, convolveCLM_single_one, orbitMatrix, mul_diagonal, diagonal_mul,
    Matrix.submatrix_apply, coeff_mul_single_apply, mul_one, coeff_single_mul, inv_inv]
  simp only [t, q, _root_.mul_inv_rev, mul_assoc]

end B0194.OrbitCoordinates
