module

public import B0118.Laplacian.Reduction

@[expose] public section

namespace B0118

open Finset

noncomputable section

variable {n : ℕ}

def dirichletForm (w : Matrix (Fin n) (Fin n) ℝ) (f g : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, w i j * (f i - f j) * (g i - g j)) / 2

theorem dirichletForm_self (w : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) :
    dirichletForm w f f = dirichletEnergy w f := by
  unfold dirichletForm dirichletEnergy
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem dirichletEnergy_add_mul (w : Matrix (Fin n) (Fin n) ℝ) (f g : Fin n → ℝ) (t : ℝ) :
    dirichletEnergy w (fun i => f i + t * g i) =
      dirichletEnergy w f + 2 * t * dirichletForm w f g + t ^ 2 * dirichletEnergy w g := by
  have e : ∑ i, ∑ j, w i j * (f i + t * g i - (f j + t * g j)) ^ 2 =
      ∑ i, ∑ j, w i j * (f i - f j) ^ 2 +
        2 * t * ∑ i, ∑ j, w i j * (f i - f j) * (g i - g j) +
          t ^ 2 * ∑ i, ∑ j, w i j * (g i - g j) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [dirichletEnergy, dirichletForm]
  rw [e]
  ring

theorem sq_le_of_forall_two_mul_le {β P Q δ : ℝ} (hδQ : 0 ≤ δ * Q)
    (h : ∀ t : ℝ, 2 * t * β ≤ δ * (P + t ^ 2 * Q)) : β ^ 2 ≤ δ ^ 2 * P * Q := by
  rcases hδQ.eq_or_lt with h0 | hpos
  · have hβ : β = 0 := by
      by_contra hβ
      have ht := h ((δ * P + 1) / (2 * β))
      have e1 : 2 * ((δ * P + 1) / (2 * β)) * β = δ * P + 1 := by
        field_simp
      have e2 : δ * (P + ((δ * P + 1) / (2 * β)) ^ 2 * Q) =
          δ * P + ((δ * P + 1) / (2 * β)) ^ 2 * (δ * Q) := by ring
      rw [e1, e2, ← h0, mul_zero, add_zero] at ht
      linarith
    have e : δ ^ 2 * P * Q = δ * P * (δ * Q) := by ring
    rw [hβ, e, ← h0]
    simp
  · have hδ : δ ≠ 0 := by
      rintro rfl
      simp at hpos
    have hQ : Q ≠ 0 := by
      rintro rfl
      simp at hpos
    have ht := h (β / (δ * Q))
    have e1 : 2 * (β / (δ * Q)) * β = 2 * (β ^ 2 / (δ * Q)) := by ring
    have e2 : δ * (P + (β / (δ * Q)) ^ 2 * Q) = δ * P + β ^ 2 / (δ * Q) := by
      field_simp
    rw [e1, e2] at ht
    have h3 : β ^ 2 / (δ * Q) ≤ δ * P := by linarith
    rw [div_le_iff₀ hpos] at h3
    calc β ^ 2 ≤ δ * P * (δ * Q) := h3
      _ = δ ^ 2 * P * Q := by ring

theorem sq_dirichletForm_le {h a : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ f, 0 ≤ dirichletEnergy a f)
    (hb : ∀ f, |dirichletEnergy h f| ≤ δ * dirichletEnergy a f) (f g : Fin n → ℝ) :
    dirichletForm h f g ^ 2 ≤ δ ^ 2 * dirichletEnergy a f * dirichletEnergy a g := by
  apply sq_le_of_forall_two_mul_le (mul_nonneg hδ (ha g))
  intro t
  have h1 := (abs_le.1 (hb (fun i => f i + t * g i))).2
  have h2 := (abs_le.1 (hb (fun i => f i + (-t) * g i))).1
  simp only [dirichletEnergy_add_mul] at h1 h2
  linarith

end

end B0118
