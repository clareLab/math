module

public import B0156.Concentration.MatrixExponential
public import B0156.Structure.Range

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

def biasedVector (α β : ℝ) : Fin 2 × Fin 2 → ℂ := fun x =>
  if x = (1, 0) then (α : ℂ) else if x = (0, 1) then -(β : ℂ) else 0

lemma exchangeVector_eq_biasedVector {n : ℕ} (s : Fin n → ℝ) (i j : Fin n) :
    exchangeVector s i j = biasedVector (s i) (s j) := rfl

lemma vecMulVec_mulVec_star (A : TwoQubitMatrix) (y : Fin 2 × Fin 2 → ℂ) :
    vecMulVec (A *ᵥ y) (star (A *ᵥ y)) = A * vecMulVec y (star y) * star A := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec, star_eq_conjTranspose]

lemma exists_scale_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ σ α β : ℝ, 0 < σ ∧ 1 ≤ α ∧ 1 ≤ β ∧ σ * α = a ∧ σ * β = b := by
  rcases le_total a b with h | h
  · exact ⟨a, 1, b / a, ha, le_rfl, (one_le_div ha).mpr h, mul_one a,
      mul_div_cancel₀ b ha.ne'⟩
  · exact ⟨b, a / b, 1, hb, (one_le_div hb).mpr h, le_rfl, mul_div_cancel₀ a hb.ne',
      mul_one b⟩

lemma toSquare_injective : Function.Injective toSquare := fun x y h => by
  ext ⟨a, b⟩
  exact congrFun (congrFun h a) b

theorem exists_frame (u : Fin 2 × Fin 2 → ℂ) (hu : (toSquare u).det ≠ 0) :
    ∃ (V W : Matrix (Fin 2) (Fin 2) ℂ) (σ α β : ℝ), V * star V = 1 ∧ W * star W = 1 ∧
      0 < σ ∧ 1 ≤ α ∧ 1 ≤ β ∧ (V ⊗ₖ W) *ᵥ ((σ : ℂ) • biasedVector α β) = u := by
  set X := toSquare u
  have hH : (X * Xᴴ).IsHermitian := isHermitian_mul_conjTranspose_self X
  set P := (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  set lam := hH.eigenvalues
  have hP : P * star P = 1 := (unitary_mul_star hH)
  have hP' : star P * P = 1 := (star_mul_unitary hH)
  have hXe : X * Xᴴ = P * diagonal (fun a => (lam a : ℂ)) * star P := (eq_conj_diagonal hH)
  have hnn : ∀ a, 0 ≤ lam a := fun a =>
    (posSemidef_self_mul_conjTranspose X).eigenvalues_nonneg a
  have hne : ∀ a, lam a ≠ 0 := by
    have hd : (X * Xᴴ).det ≠ 0 := by
      rw [det_mul, det_conjTranspose]
      exact mul_ne_zero hu (star_ne_zero.mpr hu)
    rw [hH.det_eq_prod_eigenvalues] at hd
    intro a ha
    exact hd (prod_eq_zero (mem_univ a) (by rw [show hH.eigenvalues a = 0 from ha]; simp))
  have hpos : ∀ a, 0 < lam a := fun a => lt_of_le_of_ne (hnn a) (hne a).symm
  set σ : Fin 2 → ℝ := fun a => Real.sqrt (lam a)
  have hσ : ∀ a, 0 < σ a := fun a => Real.sqrt_pos.mpr (hpos a)
  have hσc : ∀ a, (σ a : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.mpr (hσ a).ne'
  have hσσ : ∀ a, (σ a : ℂ) * (σ a : ℂ) = (lam a : ℂ) := fun a => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn a)]
  set Dinv := diagonal (fun a => ((σ a : ℂ))⁻¹)
  set Dσ := diagonal (fun a => (σ a : ℂ))
  have hDinv : star Dinv = Dinv := by
    simp only [Dinv, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext a
    simp
  set Q := Dinv * star P * X
  have hQ : Q * star Q = 1 := by
    calc Q * star Q = Dinv * (star P * (X * star X) * P) * Dinv := by
          simp only [Q, star_mul, star_star, hDinv, Matrix.mul_assoc]
      _ = Dinv * (star P * P) * diagonal (fun a => (lam a : ℂ)) * (star P * P) * Dinv := by
          rw [show X * star X = X * Xᴴ from rfl, hXe]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hP', Matrix.mul_one, Matrix.mul_one]
          simp only [Dinv]
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal,
            ← diagonal_one]
          congr 1
          funext a
          rw [← hσσ a]
          field_simp [hσc a]
  have hX : P * Dσ * Q = X := by
    have hdd : Dσ * Dinv = 1 := by
      simp only [Dσ, Dinv]
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext a
      exact mul_inv_cancel₀ (hσc a)
    calc P * Dσ * Q = P * (Dσ * Dinv) * star P * X := by simp only [Q, Matrix.mul_assoc]
      _ = X := by rw [hdd, Matrix.mul_one, hP, Matrix.one_mul]
  obtain ⟨s, α, β, hs, hα, hβ, hsα, hsβ⟩ := exists_scale_of_pos (hσ 0) (hσ 1)
  set E : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  set F : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hE : E * star E = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
  have hFF : F * star F = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [F, Matrix.mul_apply, Fin.sum_univ_two]
  have hFt : Fᵀ = F := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [F]
  have hY : E * toSquare ((s : ℂ) • biasedVector α β) * F = Dσ := by
    have h0 : (s : ℂ) * α = σ 0 := by rw [← Complex.ofReal_mul, hsα]
    have h1 : (s : ℂ) * β = σ 1 := by rw [← Complex.ofReal_mul, hsβ]
    have hT : toSquare ((s : ℂ) • biasedVector α β) = !![0, -((s : ℂ) * β); (s : ℂ) * α, 0] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [toSquare, biasedVector]
    rw [hT]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [E, F, Dσ, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
  have hQ' : star Q * Q = 1 := mul_eq_one_comm.mp hQ
  refine ⟨P * E, (F * Q)ᵀ, s, α, β, ?_, ?_, hs, hα, hβ, ?_⟩
  · calc P * E * star (P * E) = P * (E * star E) * star P := by
          simp only [star_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hE, Matrix.mul_one, hP]
  · have h1 : star (F * Q)ᵀ = (star (F * Q))ᵀ := Matrix.ext fun a b => rfl
    calc (F * Q)ᵀ * star (F * Q)ᵀ = (star (F * Q) * (F * Q))ᵀ := by rw [h1, ← transpose_mul]
      _ = 1 := by
          rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star F), mul_eq_one_comm.mp hFF,
            Matrix.one_mul, hQ', transpose_one]
  · apply toSquare_injective
    rw [toSquare_kronecker_mulVec, transpose_transpose]
    calc P * E * toSquare ((s : ℂ) • biasedVector α β) * (F * Q)
        = P * (E * toSquare ((s : ℂ) • biasedVector α β) * F) * Q := by
          simp only [Matrix.mul_assoc]
      _ = P * Dσ * Q := by rw [hY]
      _ = toSquare u := hX

end B0156
