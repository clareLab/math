module

public import B0169.GenericRankSpecialisation

@[expose] public section

namespace B0169

open MvPolynomial Finset Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

theorem rank_map_ringHom {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (A : Matrix m n K) :
    (A.map φ).rank = A.rank := by
  classical
  have key : ∀ {t : ℕ} (r : Fin t → m) (c : Fin t → n),
      ((A.map φ).submatrix r c).det = φ (A.submatrix r c).det := by
    intro t r c
    rw [RingHom.map_det]
    rfl
  apply le_antisymm
  · obtain ⟨r, c, h⟩ := exists_submatrix_det_ne_zero (A.map φ)
    rw [key] at h
    exact le_rank_of_submatrix_det_ne_zero A r c fun h0 => h (by rw [h0, map_zero])
  · obtain ⟨r, c, h⟩ := exists_submatrix_det_ne_zero A
    refine le_rank_of_submatrix_det_ne_zero (A.map φ) r c ?_
    rw [key]
    exact (map_ne_zero φ).2 h

variable {E : Type*} [Field E] {k : ℕ} {E' : Type*} [Field E'] [Algebra E E']

omit [Fintype m] [Fintype n] in
theorem specialise_add (D : Fin k → Matrix m n E) (a b : Fin k → E') :
    specialise D (a + b) = specialise D a + specialise D b := by
  simp only [specialise, Pi.add_apply, add_smul, Finset.sum_add_distrib]

omit [Fintype m] [Fintype n] in
theorem specialise_mul_left (D : Fin k → Matrix m n E) (c : E') (a : Fin k → E') :
    specialise D (fun l => c * a l) = c • specialise D a := by
  simp only [specialise, Finset.smul_sum, mul_smul]

theorem specialise_mul_mul {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (D : Fin k → Matrix m n E)
    (P₁ : Matrix m d₁ E) (P₂ : Matrix n d₂ E) (a : Fin k → E') :
    specialise (fun l => P₁ᵀ * D l * P₂) a =
      (P₁.map (algebraMap E E'))ᵀ * specialise D a * P₂.map (algebraMap E E') := by
  simp only [specialise, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.map_mul, Matrix.transpose_map]

omit [Fintype m] [Fintype n] in
theorem specialise_map {E'' : Type*} [Field E''] [Algebra E E''] (ψ : E' →+* E'')
    (hψ : ∀ e, ψ (algebraMap E E' e) = algebraMap E E'' e) (D : Fin k → Matrix m n E)
    (a : Fin k → E') :
    specialise D (fun l => ψ (a l)) = (specialise D a).map ψ := by
  ext i j
  simp only [specialise, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    map_sum, map_mul, hψ]

theorem genericRank_le_rank_specialise (D : Fin k → Matrix m n E) (x : Fin k → E')
    (hx : Function.Injective (aeval x : MvPolynomial (Fin k) E →ₐ[E] E')) :
    genericRank D ≤ (specialise D x).rank := by
  classical
  obtain ⟨r, c, h⟩ := hasNonzeroMinor_genericRank D
  refine le_rank_of_submatrix_det_ne_zero _ r c ?_
  have e : (specialise D x).submatrix r c =
      (aeval x).mapMatrix ((genericRectMatrix D).submatrix r c) := by
    ext i j
    exact (congrFun (congrFun (map_aeval_genericRectMatrix D x) (r i)) (c j)).symm
  rw [e, ← AlgHom.map_det]
  exact fun h0 => h (hx (h0.trans (map_zero _).symm))

end B0169
