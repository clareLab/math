module

public import B0169.PencilReduction

@[expose] public section

namespace B0169

open Matrix Module Finset

variable {E : Type*} [Field E]

theorem eq_zero_of_rank_eq_zero {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n E)
    (h : A.rank = 0) : A = 0 := by
  classical
  ext i j
  by_contra hij
  have := le_rank_of_submatrix_det_ne_zero A (fun _ : Fin 1 => i) (fun _ => j)
    (by simpa [Matrix.det_unique] using hij)
  omega

theorem linearIndependent_col_mul {m d d' : Type*} [Fintype m] [Fintype d] [Fintype d']
    (P : Matrix m d E) (Q : Matrix d d' E) (hP : LinearIndependent E P.col)
    (hQ : LinearIndependent E Q.col) : LinearIndependent E (P * Q).col := by
  have e : (P * Q).col = (Qᵀ * Pᵀ).row := by
    rw [← Matrix.transpose_mul]
    rfl
  rw [e, ← Matrix.vecMul_injective_iff]
  rw [show P.col = Pᵀ.row from rfl, ← Matrix.vecMul_injective_iff] at hP
  rw [show Q.col = Qᵀ.row from rfl, ← Matrix.vecMul_injective_iff] at hQ
  intro x y hxy
  have h : x ᵥ* Qᵀ ᵥ* Pᵀ = y ᵥ* Qᵀ ᵥ* Pᵀ := by
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
    exact hxy
  exact hQ (hP h)

theorem specialise_single {m n : Type*} {k : ℕ} (D : Fin k → Matrix m n E) (l : Fin k) :
    specialise D (Pi.single l (1 : E)) = D l := by
  simp [specialise, Pi.single_apply, Finset.sum_ite_eq']

theorem specialise_mul_mul_self {m n d₁ d₂ : Type*} [Fintype m] [Fintype n] [Fintype d₁]
    [Fintype d₂] {k : ℕ} (D : Fin k → Matrix m n E) (P₁ : Matrix m d₁ E) (P₂ : Matrix n d₂ E)
    (b : Fin k → E) :
    specialise (fun l => P₁ᵀ * D l * P₂) b = P₁ᵀ * specialise D b * P₂ := by
  rw [specialise_mul_mul]
  congr 2

theorem exists_vanishing_restriction [Fintype E] {E₃ : Type*} [Field E₃] [Fintype E₃]
    [Algebra E E₃] (hE₃ : finrank E E₃ = 3) :
    ∀ (v : ℕ) {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {k : ℕ}
      (D : Fin k → Matrix m n E), (∀ b : Fin k → E, (specialise D b).rank ≤ v) →
      ∃ (d₁ d₂ : ℕ) (P₁ : Matrix m (Fin d₁) E) (P₂ : Matrix n (Fin d₂) E),
        LinearIndependent E P₁.col ∧ LinearIndependent E P₂.col ∧
        Fintype.card m ≤ d₁ + 4 * v ∧ Fintype.card n ≤ d₂ + 4 * v ∧
        ∀ l, P₁ᵀ * D l * P₂ = 0 := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro m n _ _ _ _ k D hv
  obtain ⟨d₁, d₂, P₁, P₂, h1, h2, hc1, hc2, hr⟩ := exists_pencil_reduction hE₃ D v hv
  have hv'' : ∀ b : Fin k → E, (specialise (fun l => P₁ᵀ * D l * P₂) b).rank ≤ v / 4 := by
    intro b
    have := hr b
    rw [specialise_mul_mul_self]
    omega
  rcases Nat.eq_zero_or_pos v with hv0 | hvpos
  · refine ⟨d₁, d₂, P₁, P₂, h1, h2, by omega, by omega, fun l => ?_⟩
    have h := hv'' (Pi.single l 1)
    rw [hv0, specialise_single] at h
    exact eq_zero_of_rank_eq_zero _ (Nat.le_zero.1 h)
  · obtain ⟨e₁, e₂, R₁, R₂, g1, g2, gc1, gc2, gr⟩ :=
      ih (v / 4) (by omega) (fun l => P₁ᵀ * D l * P₂) hv''
    rw [Fintype.card_fin] at gc1 gc2
    refine ⟨e₁, e₂, P₁ * R₁, P₂ * R₂, linearIndependent_col_mul _ _ h1 g1,
      linearIndependent_col_mul _ _ h2 g2, by omega, by omega, fun l => ?_⟩
    have h := gr l
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc] at h ⊢
    exact h

end B0169
