module

public import B0139.Commutant.Unitary
public import B0034.Height.CauchyBinet

@[expose] public section

namespace B0139

open Module Finset Matrix
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

noncomputable def gramMatrix {m : ℕ} (v : Fin m → V) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => inner ℂ (v a) (v b)

noncomputable def gramDeterminant {m : ℕ} (v : Fin m → V) : ℝ := (gramMatrix v).det.re

noncomputable def coordinateMatrix {N m : ℕ} (φ : Fin N → V) (v : Fin m → V) :
    Matrix (Fin N) (Fin m) ℂ :=
  Matrix.of fun i a => inner ℂ (φ i) (v a)

noncomputable def weightedMinorSum {N m : ℕ} (M : Matrix (Fin N) (Fin m) ℂ) (d : Fin N → ℝ) :
    ℝ :=
  ∑ T : Finset (Fin N), if hT : T.card = m then
    (∏ i ∈ T, d i) * ‖(M.submatrix (T.orderEmbOfFin hT) id).det‖ ^ 2 else 0

theorem complex_star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

theorem prod_orderEmbOfFin {N m : ℕ} (T : Finset (Fin N)) (hT : T.card = m) (f : Fin N → ℂ) :
    ∏ k, f (T.orderEmbOfFin hT k) = ∏ i ∈ T, f i := by
  refine Finset.prod_nbij (T.orderEmbOfFin hT) (fun k _ => T.orderEmbOfFin_mem hT k)
    (fun a _ b _ h => (T.orderEmbOfFin hT).injective h) ?_ (fun _ _ => rfl)
  intro i hi
  have : i ∈ Set.range (T.orderEmbOfFin hT) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨k, rfl⟩ := this
  exact ⟨k, Finset.mem_coe.2 (Finset.mem_univ k), rfl⟩

theorem det_conjTranspose_diagonal_mul {N m : ℕ} (M : Matrix (Fin N) (Fin m) ℂ)
    (d : Fin N → ℝ) :
    (Mᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * M).det = (weightedMinorSum M d : ℂ) := by
  rw [Matrix.mul_assoc, B0034.det_mul_eq_sum, weightedMinorSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs with hT
  · have e1 : (Mᴴ.submatrix id (T.orderEmbOfFin hT)) =
        (M.submatrix (T.orderEmbOfFin hT) id)ᴴ := by
      rw [Matrix.conjTranspose_submatrix]
    have e2 : ((Matrix.diagonal (fun i => (d i : ℂ)) * M).submatrix (T.orderEmbOfFin hT) id) =
        Matrix.diagonal (fun k => (d (T.orderEmbOfFin hT k) : ℂ)) *
          M.submatrix (T.orderEmbOfFin hT) id := by
      ext k a
      simp [Matrix.diagonal_mul]
    rw [e1, e2, Matrix.det_conjTranspose, Matrix.det_mul, Matrix.det_diagonal,
      prod_orderEmbOfFin T hT (fun i => (d i : ℂ))]
    rw [mul_left_comm, complex_star_mul_self_eq]
    push_cast
    ring
  · rfl

omit [FiniteDimensional ℂ V] in
theorem gramMatrix_eq_of_inner {N : ℕ} (φ : Fin N → V) (d : Fin N → ℝ) {m : ℕ}
    (v u : Fin m → V)
    (hv : ∀ a b, inner ℂ (v a) (v b) =
      ∑ i, (d i : ℂ) * (conj (inner ℂ (φ i) (u a)) * inner ℂ (φ i) (u b))) :
    gramMatrix v =
      (coordinateMatrix φ u)ᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * coordinateMatrix φ u := by
  ext a b
  simp only [gramMatrix, Matrix.of_apply, hv, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
    coordinateMatrix, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [FiniteDimensional ℂ V] in
theorem gramDeterminant_eq_weightedMinorSum {N : ℕ} (φ : Fin N → V) (d : Fin N → ℝ)
    {m : ℕ} (v u : Fin m → V)
    (hv : ∀ a b, inner ℂ (v a) (v b) =
      ∑ i, (d i : ℂ) * (conj (inner ℂ (φ i) (u a)) * inner ℂ (φ i) (u b))) :
    gramDeterminant v = weightedMinorSum (coordinateMatrix φ u) d := by
  rw [gramDeterminant, gramMatrix_eq_of_inner φ d v u hv,
    det_conjTranspose_diagonal_mul, Complex.ofReal_re]

omit [FiniteDimensional ℂ V] in
theorem inner_eq_sum_orthonormalBasis {N : ℕ} (φ : OrthonormalBasis (Fin N) ℂ V) (x y : V) :
    inner ℂ x y = ∑ i, ((1 : ℝ) : ℂ) * (conj (inner ℂ (φ i) x) * inner ℂ (φ i) y) := by
  rw [← φ.sum_inner_mul_inner x y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_conj_symm]
  push_cast
  ring

omit [FiniteDimensional ℂ V] in
theorem gramDeterminant_eq_minorSum {N m : ℕ} (φ : OrthonormalBasis (Fin N) ℂ V)
    (v : Fin m → V) :
    gramDeterminant v = weightedMinorSum (coordinateMatrix φ v) (fun _ => 1) :=
  gramDeterminant_eq_weightedMinorSum φ (fun _ => 1) v v
    (fun a b => inner_eq_sum_orthonormalBasis φ (v a) (v b))

theorem det_conjTranspose_diagonal_mul_square {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (d : Fin N → ℝ) :
    (Mᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * M).det =
      ((∏ i, d i) * ‖M.det‖ ^ 2 : ℝ) := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_conjTranspose]
  rw [mul_right_comm, complex_star_mul_self_eq]
  push_cast
  ring

omit [FiniteDimensional ℂ V] in
theorem gramDeterminant_eq_prod_mul {N : ℕ} (φ : Fin N → V) (d : Fin N → ℝ)
    (v u : Fin N → V)
    (hv : ∀ a b, inner ℂ (v a) (v b) =
      ∑ i, (d i : ℂ) * (conj (inner ℂ (φ i) (u a)) * inner ℂ (φ i) (u b))) :
    gramDeterminant v = (∏ i, d i) * ‖(coordinateMatrix φ u).det‖ ^ 2 := by
  rw [gramDeterminant, gramMatrix_eq_of_inner φ d v u hv,
    det_conjTranspose_diagonal_mul_square, Complex.ofReal_re]

omit [FiniteDimensional ℂ V] in
theorem gramMatrix_orthonormal {m : ℕ} {v : Fin m → V} (hv : Orthonormal ℂ v) :
    gramMatrix v = 1 := by
  ext a b
  rw [gramMatrix, Matrix.of_apply, orthonormal_iff_ite.1 hv a b, Matrix.one_apply]

omit [FiniteDimensional ℂ V] in
theorem gramDeterminant_orthonormal {m : ℕ} {v : Fin m → V} (hv : Orthonormal ℂ v) :
    gramDeterminant v = 1 := by
  rw [gramDeterminant, gramMatrix_orthonormal hv, Matrix.det_one, Complex.one_re]

omit [FiniteDimensional ℂ V] in
theorem gramMatrix_combination {m : ℕ} (v : Fin m → V) (A : Matrix (Fin m) (Fin m) ℂ) :
    gramMatrix (fun a => ∑ b, A b a • v b) = Aᴴ * gramMatrix v * A := by
  ext a c
  simp only [gramMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.star_def, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

omit [FiniteDimensional ℂ V] in
theorem gramDeterminant_combination {m : ℕ} (v : Fin m → V) (A : Matrix (Fin m) (Fin m) ℂ) :
    gramDeterminant (fun a => ∑ b, A b a • v b) = ‖A.det‖ ^ 2 * gramDeterminant v := by
  rw [gramDeterminant, gramMatrix_combination, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, gramDeterminant, mul_comm (star A.det * _) A.det, ← mul_assoc,
    mul_comm A.det, complex_star_mul_self_eq, Complex.re_ofReal_mul]

omit [FiniteDimensional ℂ V] in
theorem gramDeterminant_nonneg {N m : ℕ} (φ : OrthonormalBasis (Fin N) ℂ V) (v : Fin m → V) :
    0 ≤ gramDeterminant v := by
  rw [gramDeterminant_eq_minorSum φ]
  refine Finset.sum_nonneg fun T _ => ?_
  split_ifs
  · simp only [Finset.prod_const_one, one_mul]
    positivity
  · exact le_refl 0

end B0139
