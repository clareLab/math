module

public import B0163.Projective.Averages

@[expose] public section

namespace B0163

open Matrix Statements

theorem nullityAddCorank_mul_le {N₂ N₁ n : ℕ} (A : Matrix (Fin N₂) (Fin N₁) ℂ)
    (B : Matrix (Fin N₁) (Fin n) ℂ) :
    nullityAddCorank (A * B) ≤ nullityAddCorank A + nullityAddCorank B := by
  have h1 := Matrix.rank_mul_ge A B
  rw [Fintype.card_fin] at h1
  have h2 := Matrix.rank_mul_le_left A B
  have h3 := Matrix.rank_mul_le_right A B
  have h4 := Matrix.rank_le_width A
  have h5 := Matrix.rank_le_height A
  have h6 := Matrix.rank_le_width B
  have h7 := Matrix.rank_le_height B
  unfold nullityAddCorank
  omega

theorem rank_intertwining_mul_le {N₂ N₁ n : ℕ} (C : Matrix (Fin N₂) (Fin N₂) ℂ)
    (A : Matrix (Fin N₂) (Fin N₁) ℂ) (D : Matrix (Fin N₁) (Fin N₁) ℂ)
    (B : Matrix (Fin N₁) (Fin n) ℂ) (F : Matrix (Fin n) (Fin n) ℂ) :
    (C * (A * B) - A * B * F).rank ≤ (C * A - A * D).rank + (D * B - B * F).rank := by
  have e : C * (A * B) - A * B * F = (C * A - A * D) * B + A * (D * B - B * F) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [e]
  exact (rank_add_le _ _).trans (Nat.add_le_add (Matrix.rank_mul_le_left _ _)
    (Matrix.rank_mul_le_right _ _))

end B0163
