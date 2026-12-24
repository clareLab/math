module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

namespace B0091

open Matrix

variable {ι μ ν κ : Type*} [Fintype ι] [DecidableEq ι]

theorem det_one_add_eq_prod {X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    (1 + X).det = ∏ i, (1 + hX.eigenvalues i) := by
  have h := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hU : (hX.eigenvectorUnitary : Matrix ι ι ℝ) * star (hX.eigenvectorUnitary : Matrix ι ι ℝ) =
      1 := Unitary.coe_mul_star_self _
  have hU' : star (hX.eigenvectorUnitary : Matrix ι ι ℝ) * (hX.eigenvectorUnitary : Matrix ι ι ℝ) =
      1 := Unitary.coe_star_mul_self _
  have e : 1 + X = (hX.eigenvectorUnitary : Matrix ι ι ℝ) *
      (1 + diagonal (RCLike.ofReal ∘ hX.eigenvalues)) *
        star (hX.eigenvectorUnitary : Matrix ι ι ℝ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, ← h]
  rw [e, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, hU', det_one, one_mul,
    ← diagonal_one, diagonal_add, det_diagonal]
  simp

theorem one_le_det_one_add {X : Matrix ι ι ℝ} (hX : X.PosSemidef) : 1 ≤ (1 + X).det := by
  rw [det_one_add_eq_prod hX.1]
  calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
      fun i _ => by linarith [hX.eigenvalues_nonneg i]

theorem det_le_det_one_add {X : Matrix ι ι ℝ} (hX : X.PosSemidef) : X.det ≤ (1 + X).det := by
  rw [det_one_add_eq_prod hX.1, hX.1.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  exact Finset.prod_le_prod₀ (fun i _ => hX.eigenvalues_nonneg i) fun i _ => by linarith

theorem exists_eq_mul_conjTranspose {X : Matrix ι ι ℝ} (hX : X.PosSemidef) :
    ∃ B : Matrix ι ι ℝ, X = B * Bᴴ := by
  have h := hX.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  refine ⟨(hX.1.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal fun i => √(hX.1.eigenvalues i), ?_⟩
  have hd : diagonal (RCLike.ofReal ∘ hX.1.eigenvalues) =
      diagonal (fun i => √(hX.1.eigenvalues i)) * (diagonal fun i => √(hX.1.eigenvalues i))ᴴ := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
  conv_lhs => rw [h, hd]
  rw [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

theorem det_le_det_add {P R : Matrix ι ι ℝ} (hP : P.PosDef) (hR : R.PosSemidef) :
    P.det ≤ (P + R).det := by
  obtain ⟨B, rfl⟩ := exists_eq_mul_conjTranspose hR
  have hu : IsUnit P.det := hP.det_pos.ne'.isUnit
  rw [det_add_mul B Bᴴ hu]
  have h1 : 1 ≤ (1 + Bᴴ * P⁻¹ * B).det :=
    one_le_det_one_add (hP.inv.posSemidef.conjTranspose_mul_mul_same B)
  exact le_mul_of_one_le_right hP.det_pos.le h1

theorem det_one_add_le {Y R : Matrix ι ι ℝ} (hY : Y.PosSemidef) (hR : R.PosSemidef) :
    (1 + Y).det ≤ (1 + (Y + R)).det := by
  rw [← add_assoc]
  exact det_le_det_add (PosDef.one.add_posSemidef hY) hR

theorem posSemidef_one_sub_inv {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (1 - (1 + S)⁻¹).PosSemidef := by
  have hP : (1 + S).PosDef := PosDef.one.add_posSemidef hS
  have hu : IsUnit (1 + S).det := hP.det_pos.ne'.isUnit
  have h1 : (1 + S)⁻¹ * (1 + S) = 1 := nonsing_inv_mul _ hu
  have h2 : (1 + S) * (1 + S)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hQ : (S + Sᴴ * S).PosSemidef := hS.add (posSemidef_conjTranspose_mul_self S)
  have key : 1 - (1 + S)⁻¹ = (1 + S)⁻¹ * (S + Sᴴ * S) * ((1 + S)⁻¹)ᴴ := by
    rw [conjTranspose_nonsing_inv, hP.1.eq, hS.1.eq]
    have e : S + S * S = (1 + S) * (1 + S) - (1 + S) := by noncomm_ring
    rw [e]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1, h2, Matrix.mul_one,
      Matrix.one_mul]
  rw [key]
  exact hQ.mul_mul_conjTranspose_same _

theorem det_one_add_add_le {S R : Matrix ι ι ℝ} (hS : S.PosSemidef) (hR : R.PosSemidef) :
    (1 + (S + R)).det ≤ (1 + S).det * (1 + R).det := by
  obtain ⟨B, rfl⟩ := exists_eq_mul_conjTranspose hR
  have hP : (1 + S).PosDef := PosDef.one.add_posSemidef hS
  have hu : IsUnit (1 + S).det := hP.det_pos.ne'.isUnit
  rw [← add_assoc, det_add_mul B Bᴴ hu, det_one_add_mul_comm B Bᴴ]
  refine mul_le_mul_of_nonneg_left ?_ hP.det_pos.le
  have hA : (Bᴴ * (1 + S)⁻¹ * B).PosSemidef := hP.inv.posSemidef.conjTranspose_mul_mul_same B
  have hD : (Bᴴ * (1 - (1 + S)⁻¹) * B).PosSemidef :=
    (posSemidef_one_sub_inv hS).conjTranspose_mul_mul_same B
  have e : Bᴴ * B = Bᴴ * (1 + S)⁻¹ * B + Bᴴ * (1 - (1 + S)⁻¹) * B := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rw [e]
  exact det_one_add_le hA hD

theorem det_one_add_three_le {X : Matrix ι ι ℝ} (hX : X.PosSemidef) :
    (1 + (X + X + X)).det ≤ (1 + X).det ^ 3 := by
  have hX2 : (X * X).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self X
    rwa [hX.1.eq] at h
  have hX3 : (X * X * X).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same X
    rwa [hX.1.eq] at h
  have hR : (X * X + X * X + X * X + X * X * X).PosSemidef :=
    ((hX2.add hX2).add hX2).add hX3
  have hP : (1 + (X + X + X)).PosDef := PosDef.one.add_posSemidef ((hX.add hX).add hX)
  calc (1 + (X + X + X)).det ≤ (1 + (X + X + X) + (X * X + X * X + X * X + X * X * X)).det :=
        det_le_det_add hP hR
    _ = ((1 + X) ^ 3).det := by congr 1; noncomm_ring
    _ = (1 + X).det ^ 3 := det_pow _ _

theorem conjTranspose_mul_self_eq_add [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype κ]
    (T : Matrix μ ν ℝ)
    {e : κ → μ} (he : Function.Injective e) :
    Tᴴ * T = (T.submatrix e id)ᴴ * T.submatrix e id +
      (T.submatrix (Subtype.val : {r // r ∉ Set.range e} → μ) id)ᴴ *
        T.submatrix (Subtype.val : {r // r ∉ Set.range e} → μ) id := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun r => r ∈ Set.range e)
    (fun r => star (T r i) * T r j)]
  congr 1
  convert (Fintype.sum_equiv (Equiv.ofInjective e he) (fun a => star (T (e a) i) * T (e a) j)
    (fun r : Set.range e => star (T r i) * T r j) fun _ => rfl).symm

theorem mul_conjTranspose_self_eq_add [Fintype μ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (T : Matrix μ ν ℝ)
    {f : κ → ν} (hf : Function.Injective f) :
    T * Tᴴ = T.submatrix id f * (T.submatrix id f)ᴴ +
      T.submatrix id (Subtype.val : {c // c ∉ Set.range f} → ν) *
        (T.submatrix id (Subtype.val : {c // c ∉ Set.range f} → ν))ᴴ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c => c ∈ Set.range f)
    (fun c => T i c * star (T j c))]
  congr 1
  convert (Fintype.sum_equiv (Equiv.ofInjective f hf) (fun a => T i (f a) * star (T j (f a)))
    (fun c : Set.range f => T i c * star (T j c)) fun _ => rfl).symm

theorem sq_det_submatrix_le [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] {t : ℕ}
    (T : Matrix μ ν ℝ) {e : Fin t → μ} {f : Fin t → ν} (he : Function.Injective e)
    (hf : Function.Injective f) : (T.submatrix e f).det ^ 2 ≤ (1 + Tᴴ * T).det := by
  have h1 := conjTranspose_mul_self_eq_add (T.submatrix id f) he
  have h2 := mul_conjTranspose_self_eq_add T hf
  calc (T.submatrix e f).det ^ 2 = ((T.submatrix e f)ᴴ * T.submatrix e f).det := by
        rw [det_mul, det_conjTranspose, star_trivial, sq]
    _ ≤ (1 + (T.submatrix e f)ᴴ * T.submatrix e f).det :=
        det_le_det_one_add (posSemidef_conjTranspose_mul_self _)
    _ ≤ (1 + (T.submatrix id f)ᴴ * T.submatrix id f).det := by
        rw [h1]
        exact det_one_add_le (posSemidef_conjTranspose_mul_self _)
          (posSemidef_conjTranspose_mul_self _)
    _ = (1 + T.submatrix id f * (T.submatrix id f)ᴴ).det := det_one_add_mul_comm _ _
    _ ≤ (1 + T * Tᴴ).det := by
        rw [h2]
        exact det_one_add_le (posSemidef_self_mul_conjTranspose _)
          (posSemidef_self_mul_conjTranspose _)
    _ = (1 + Tᴴ * T).det := det_one_add_mul_comm _ _
  exact le_rfl

theorem det_one_add_sub_sub_le [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (A B C : Matrix μ ν ℝ) :
    (1 + (A - B - C)ᴴ * (A - B - C)).det ≤
      (1 + Aᴴ * A).det ^ 3 * (1 + Bᴴ * B).det ^ 3 * (1 + Cᴴ * C).det ^ 3 := by
  have hA := posSemidef_self_mul_conjTranspose A
  have hB := posSemidef_self_mul_conjTranspose B
  have hC := posSemidef_self_mul_conjTranspose C
  have hA3 := (hA.add hA).add hA
  have hB3 := (hB.add hB).add hB
  have hC3 := (hC.add hC).add hC
  have hG : ((A + B) * (A + B)ᴴ + (A + C) * (A + C)ᴴ + (B - C) * (B - C)ᴴ).PosSemidef :=
    ((posSemidef_self_mul_conjTranspose _).add (posSemidef_self_mul_conjTranspose _)).add
      (posSemidef_self_mul_conjTranspose _)
  have gram : (A * Aᴴ + A * Aᴴ + A * Aᴴ) + ((B * Bᴴ + B * Bᴴ + B * Bᴴ) +
      (C * Cᴴ + C * Cᴴ + C * Cᴴ)) = (A - B - C) * (A - B - C)ᴴ +
        ((A + B) * (A + B)ᴴ + (A + C) * (A + C)ᴴ + (B - C) * (B - C)ᴴ) := by
    simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    abel
  have dA := one_le_det_one_add hA
  have dB := one_le_det_one_add hB
  have dC := one_le_det_one_add hC
  have dA3 := one_le_det_one_add hA3
  have dB3 := one_le_det_one_add hB3
  have dC3 := one_le_det_one_add hC3
  have dBC := one_le_det_one_add (hB3.add hC3)
  have s1 : (1 + (A - B - C) * (A - B - C)ᴴ).det ≤
      (1 + ((A * Aᴴ + A * Aᴴ + A * Aᴴ) + ((B * Bᴴ + B * Bᴴ + B * Bᴴ) +
        (C * Cᴴ + C * Cᴴ + C * Cᴴ)))).det := by
    rw [gram]
    exact det_one_add_le (posSemidef_self_mul_conjTranspose _) hG
  have s2 := det_one_add_add_le hA3 (hB3.add hC3)
  have s3 := det_one_add_add_le hB3 hC3
  have tA := det_one_add_three_le hA
  have tB := det_one_add_three_le hB
  have tC := det_one_add_three_le hC
  rw [det_one_add_mul_comm (A - B - C)ᴴ, det_one_add_mul_comm Aᴴ, det_one_add_mul_comm Bᴴ,
    det_one_add_mul_comm Cᴴ]
  have inner : (1 + (B * Bᴴ + B * Bᴴ + B * Bᴴ)).det * (1 + (C * Cᴴ + C * Cᴴ + C * Cᴴ)).det ≤
      (1 + B * Bᴴ).det ^ 3 * (1 + C * Cᴴ).det ^ 3 :=
    mul_le_mul tB tC (by linarith) (pow_nonneg (by linarith) 3)
  calc _ ≤ _ := s1
    _ ≤ _ := s2
    _ ≤ (1 + (A * Aᴴ + A * Aᴴ + A * Aᴴ)).det * ((1 + (B * Bᴴ + B * Bᴴ + B * Bᴴ)).det *
          (1 + (C * Cᴴ + C * Cᴴ + C * Cᴴ)).det) :=
        mul_le_mul_of_nonneg_left s3 (by linarith)
    _ ≤ (1 + A * Aᴴ).det ^ 3 * ((1 + B * Bᴴ).det ^ 3 * (1 + C * Cᴴ).det ^ 3) :=
        mul_le_mul tA inner (mul_nonneg (by linarith) (by linarith)) (pow_nonneg (by linarith) 3)
    _ = _ := by ring

end B0091
