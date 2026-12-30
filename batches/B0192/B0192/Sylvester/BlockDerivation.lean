module

public import B0192.Sylvester.BlockVariation

public section

namespace B0192

open Matrix

variable {R S : Type*} [Ring R] [Ring S] {I : Type*} [DecidableEq I]
  {ι κ E : I → Type*} [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)]
  [Fintype I] [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, Ring (E i)] {μ : Type*}

theorem diagonal_commute_blockDiagonal' (g : R →+* S) (f : ∀ i, E i →+* R)
    (W : ∀ i, Matrix (ι i) (κ i) (E i)) (c : I → S)
    (hc : ∀ i a, c i * g (f i a) = g (f i a) * c i) :
    let Y := blockDiagonal' fun i => (W i).map (f i)
    diagonal (fun a : Σ i, ι i => c a.1) * Y.map g =
      Y.map g * diagonal (fun b : Σ i, κ i => c b.1) := by
  intro Y
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
  unfold Y
  by_cases h : i = j
  · subst j
    rw [blockDiagonal'_apply_eq]
    exact hc i _
  · rw [blockDiagonal'_apply_ne _ _ _ h, map_zero, zero_mul, mul_zero]

theorem derivation_blockDiagonal' (g : R →+* S) (δ : R →+ S) (f : ∀ i, E i →+* R)
    (W : ∀ i, Matrix (ι i) (κ i) (E i)) (q : I → S)
    (hq : ∀ i a, δ (f i a) = q i * g (f i a) - g (f i a) * q i) :
    let Y := blockDiagonal' fun i => (W i).map (f i)
    Y.map δ = diagonal (fun a : Σ i, ι i => q a.1) * Y.map g -
      Y.map g * diagonal (fun b : Σ i, κ i => q b.1) := by
  intro Y
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply,
    Matrix.map_apply]
  unfold Y
  by_cases h : i = j
  · subst j
    rw [blockDiagonal'_apply_eq]
    exact hq i _
  · rw [blockDiagonal'_apply_ne _ _ _ h, map_zero, map_zero, zero_mul, mul_zero, sub_zero]

theorem derivation_mul_blockDiagonal' [Fintype μ] (g : R →+* S) (δ : R →+ S)
    (hd : ∀ a b, δ (a * b) = δ a * g b + g a * δ b)
    (f : ∀ i, E i →+* R) (W : ∀ i, Matrix (ι i) (κ i) (E i))
    (c q : I → S) (hc : ∀ i a, c i * g (f i a) = g (f i a) * c i)
    (hq : ∀ i a, δ (f i a) = q i * g (f i a) - g (f i a) * q i)
    (A B : Matrix μ (Σ i, ι i) R) (P : Matrix μ μ S)
    (ha : A.map δ = B.map g * diagonal (fun a : Σ i, ι i => c a.1) +
      P * A.map g - A.map g * diagonal (fun a : Σ i, ι i => q a.1)) :
    let Y := blockDiagonal' fun i => (W i).map (f i)
    (A * Y).map δ = (B * Y).map g * diagonal (fun b : Σ i, κ i => c b.1) +
      P * (A * Y).map g + (A * Y).map g * (-diagonal (fun b : Σ i, κ i => q b.1)) := by
  intro Y
  have he := derivation_blockDiagonal' g δ f W q hq
  have hc' := diagonal_commute_blockDiagonal' g f W c hc
  dsimp only at he hc'
  unfold Y
  rw [map_matrix_mul_of_leibniz g δ hd, he, ha, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.mul_assoc (B.map g), hc',
    Matrix.map_mul, Matrix.map_mul, Matrix.mul_neg]
  simp only [Matrix.mul_assoc, sub_eq_add_neg, add_assoc, neg_add_cancel_left]

end B0192
