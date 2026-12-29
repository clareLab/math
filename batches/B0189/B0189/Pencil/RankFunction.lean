module

public import B0189.Pencil.Triangular

@[expose] public section

namespace B0189.Pencil

open Matrix LinearPencil

namespace PencilRank

variable {s : ℕ} (f : PencilRank s)

variable {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [DecidableEq m]
  [DecidableEq n] [DecidableEq m'] [DecidableEq n']

theorem kernel_triangular_ge (D₁ : Matrix m n ℂ) (Δ : Matrix m n' ℂ) (D₂ : Matrix m' n' ℂ)
    (N₁ : Fin s → Matrix m n ℂ) (N₃ : Fin s → Matrix m n' ℂ) (N₂ : Fin s → Matrix m' n' ℂ)
    (h₁ : D₁ * generalizedInverse D₁ * Δ = 0) (h₂ : Δ * generalizedInverse D₂ * D₂ = 0) :
    (D₁.rank : ℝ) + f.kappa * f.kernelPart D₁ N₁ + (D₂.rank + f.kappa * f.kernelPart D₂ N₂) ≤
      (Matrix.fromBlocks D₁ Δ 0 D₂).rank + f.kappa * f.kernelPart (Matrix.fromBlocks D₁ Δ 0 D₂)
        (fun a => Matrix.fromBlocks (N₁ a) (N₃ a) 0 (N₂ a)) := by
  obtain ⟨E₁, hE₁d⟩ : ∃ E, E = generalizedInverse D₁ := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂d⟩ : ∃ E, E = generalizedInverse D₂ := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F, F = generalizedInverse Δ := ⟨_, rfl⟩
  have hE₁ : D₁ * E₁ * D₁ = D₁ := hE₁d ▸ mul_generalizedInverse_mul D₁
  have hE₂ : D₂ * E₂ * D₂ = D₂ := hE₂d ▸ mul_generalizedInverse_mul D₂
  have hF : Δ * F * Δ = Δ := hFd ▸ mul_generalizedInverse_mul Δ
  rw [← hE₁d] at h₁
  rw [← hE₂d] at h₂
  have hrank := rank_triangular_ge D₁ Δ D₂ E₁ E₂ hE₁ hE₂ h₁ h₂
  have hΔ₁ : (1 - D₁ * E₁) * Δ = Δ := by rw [Matrix.sub_mul, Matrix.one_mul, h₁, sub_zero]
  have hΔ₂ : Δ * (1 - E₂ * D₂) = Δ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h₂, sub_zero]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (m ⊕ m') (m ⊕ m') ℂ,
      Y = Matrix.fromBlocks ((1 - Δ * F) * (1 - D₁ * E₁)) 0 0 (1 - D₂ * E₂) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (n ⊕ n') (n ⊕ n') ℂ,
      Z = Matrix.fromBlocks (1 - E₁ * D₁) 0 0 ((1 - E₂ * D₂) * (1 - F * Δ)) := ⟨_, rfl⟩
  have hYD : Y * Matrix.fromBlocks D₁ Δ 0 D₂ = 0 := by
    rw [hY, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero]
    congr 1
    · rw [Matrix.zero_mul, add_zero, Matrix.mul_assoc, one_sub_mul_mul_self hE₁, Matrix.mul_zero]
    · rw [Matrix.zero_mul, add_zero, Matrix.mul_assoc, hΔ₁, one_sub_mul_mul_self hF]
    · rw [Matrix.zero_mul, Matrix.mul_zero, add_zero]
    · rw [Matrix.zero_mul, zero_add, one_sub_mul_mul_self hE₂]
  have hDZ : Matrix.fromBlocks D₁ Δ 0 D₂ * Z = 0 := by
    rw [hZ, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero]
    congr 1
    · rw [Matrix.mul_zero, add_zero, mul_one_sub_mul_self hE₁]
    · rw [Matrix.mul_zero, zero_add, ← Matrix.mul_assoc, hΔ₂, mul_one_sub_mul_self hF]
    · rw [Matrix.zero_mul, Matrix.mul_zero, add_zero]
    · rw [Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, mul_one_sub_mul_self hE₂,
        Matrix.zero_mul]
  have hYNZ : (fun a => Y * Matrix.fromBlocks (N₁ a) (N₃ a) 0 (N₂ a) * Z) = fun a =>
      Matrix.fromBlocks ((1 - Δ * F) * ((1 - D₁ * E₁) * N₁ a * (1 - E₁ * D₁)))
        ((1 - Δ * F) * (1 - D₁ * E₁) * N₃ a * ((1 - E₂ * D₂) * (1 - F * Δ))) 0
        ((1 - D₂ * E₂) * N₂ a * (1 - E₂ * D₂) * (1 - F * Δ)) := by
    funext a
    rw [hY, hZ]
    simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_assoc]
  have hle := f.toFun_le_kernelPart (Matrix.fromBlocks D₁ Δ 0 D₂)
    (fun a => Matrix.fromBlocks (N₁ a) (N₃ a) 0 (N₂ a)) Y Z hYD hDZ
  rw [hYNZ] at hle
  have htri := f.le_triangular
    (fun a => (1 - Δ * F) * ((1 - D₁ * E₁) * N₁ a * (1 - E₁ * D₁)))
    (fun a => (1 - Δ * F) * (1 - D₁ * E₁) * N₃ a * ((1 - E₂ * D₂) * (1 - F * Δ)))
    (fun a => (1 - D₂ * E₂) * N₂ a * (1 - E₂ * D₂) * (1 - F * Δ))
  have hsum₁ : (fun a => (1 - D₁ * E₁) * N₁ a * (1 - E₁ * D₁)) = fun a =>
      (1 - Δ * F) * ((1 - D₁ * E₁) * N₁ a * (1 - E₁ * D₁)) +
        Δ * F * ((1 - D₁ * E₁) * N₁ a * (1 - E₁ * D₁)) := by
    funext a
    rw [← Matrix.add_mul, sub_add_cancel, Matrix.one_mul]
  have hsum₂ : (fun a => (1 - D₂ * E₂) * N₂ a * (1 - E₂ * D₂)) = fun a =>
      (1 - D₂ * E₂) * N₂ a * (1 - E₂ * D₂) * (1 - F * Δ) +
        (1 - D₂ * E₂) * N₂ a * (1 - E₂ * D₂) * (F * Δ) := by
    funext a
    rw [← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
  have hk₁ : f.kernelPart D₁ N₁ ≤
      f.toFun (fun a => (1 - Δ * F) * ((1 - D₁ * E₁) * N₁ a * (1 - E₁ * D₁))) +
        (Δ * F).rank * f.toFun (rowPencil s) := by
    rw [kernelPart, ← hE₁d, hsum₁]
    exact (f.add_le _ _).trans (add_le_add le_rfl (f.le_rank_mul _ _))
  have hk₂ : f.kernelPart D₂ N₂ ≤
      f.toFun (fun a => (1 - D₂ * E₂) * N₂ a * (1 - E₂ * D₂) * (1 - F * Δ)) +
        (F * Δ).rank * f.toFun (colPencil s) := by
    rw [kernelPart, ← hE₂d, hsum₂]
    exact (f.add_le _ _).trans (add_le_add le_rfl (f.le_mul_rank _ _))
  have hr₁ : ((Δ * F).rank : ℝ) ≤ Δ.rank := Nat.cast_le.mpr (Matrix.rank_mul_le_left Δ F)
  have hr₂ : ((F * Δ).rank : ℝ) ≤ Δ.rank := Nat.cast_le.mpr (Matrix.rank_mul_le_right F Δ)
  have hrank' : (D₁.rank : ℝ) + (Δ.rank + D₂.rank) ≤ (Matrix.fromBlocks D₁ Δ 0 D₂).rank := by
    exact_mod_cast hrank
  have hk := f.kappa_pos
  have hkk := f.kappa_mul_add_le_one
  have hKr := f.nonneg (rowPencil s)
  have hKc := f.nonneg (colPencil s)
  have hΔ : (0 : ℝ) ≤ Δ.rank := Nat.cast_nonneg _
  have h₃ : f.kappa * (f.kernelPart D₁ N₁ + f.kernelPart D₂ N₂) ≤
      f.kappa * f.kernelPart (Matrix.fromBlocks D₁ Δ 0 D₂)
        (fun a => Matrix.fromBlocks (N₁ a) (N₃ a) 0 (N₂ a)) +
      f.kappa * (Δ.rank * (f.toFun (rowPencil s) + f.toFun (colPencil s))) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    have e₁ : ((Δ * F).rank : ℝ) * f.toFun (rowPencil s) ≤ Δ.rank * f.toFun (rowPencil s) :=
      mul_le_mul_of_nonneg_right hr₁ hKr
    have e₂ : ((F * Δ).rank : ℝ) * f.toFun (colPencil s) ≤ Δ.rank * f.toFun (colPencil s) :=
      mul_le_mul_of_nonneg_right hr₂ hKc
    have e₃ : (Δ.rank : ℝ) * (f.toFun (rowPencil s) + f.toFun (colPencil s)) =
        Δ.rank * f.toFun (rowPencil s) + Δ.rank * f.toFun (colPencil s) := by ring
    linarith
  have h₄ : f.kappa * (Δ.rank * (f.toFun (rowPencil s) + f.toFun (colPencil s))) ≤ Δ.rank := by
    calc f.kappa * (Δ.rank * (f.toFun (rowPencil s) + f.toFun (colPencil s))) =
        Δ.rank * (f.kappa * (f.toFun (rowPencil s) + f.toFun (colPencil s))) := by ring
      _ ≤ Δ.rank * 1 := mul_le_mul_of_nonneg_left hkk hΔ
      _ = Δ.rank := mul_one _
  rw [mul_add] at h₃
  linarith

theorem rankValue_le_triangular_of_reduced (A : Matrix m n (SquareZeroAlgebra s))
    (B : Matrix m' n' (SquareZeroAlgebra s)) (C : Matrix m n' (SquareZeroAlgebra s))
    (h₁ : constMatrix A * generalizedInverse (constMatrix A) * constMatrix C = 0)
    (h₂ : constMatrix C * generalizedInverse (constMatrix B) * constMatrix B = 0) :
    f.rankValue A + f.rankValue B ≤ f.rankValue (Matrix.fromBlocks A C 0 B) := by
  unfold rankValue
  have hlin : linMatrix (Matrix.fromBlocks A C 0 B) =
      fun a => Matrix.fromBlocks (linMatrix A a) (linMatrix C a) 0 (linMatrix B a) := by
    funext a
    rw [linMatrix_fromBlocks, linMatrix_zero]
  rw [constMatrix_fromBlocks, constMatrix_zero, hlin]
  exact f.kernel_triangular_ge _ _ _ _ _ _ h₁ h₂

theorem rankValue_le_triangular (A : Matrix m n (SquareZeroAlgebra s))
    (B : Matrix m' n' (SquareZeroAlgebra s)) (C : Matrix m n' (SquareZeroAlgebra s)) :
    f.rankValue A + f.rankValue B ≤ f.rankValue (Matrix.fromBlocks A C 0 B) := by
  obtain ⟨D₁, hD₁⟩ : ∃ D, D = constMatrix A := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D, D = constMatrix B := ⟨_, rfl⟩
  obtain ⟨D₃, hD₃⟩ : ∃ D, D = constMatrix C := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁d⟩ : ∃ E, E = generalizedInverse D₁ := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂d⟩ : ∃ E, E = generalizedInverse D₂ := ⟨_, rfl⟩
  have hE₁ : D₁ * E₁ * D₁ = D₁ := hE₁d ▸ mul_generalizedInverse_mul D₁
  have hE₂ : D₂ * E₂ * D₂ = D₂ := hE₂d ▸ mul_generalizedInverse_mul D₂
  obtain ⟨X, hX⟩ : ∃ X : Matrix m m' (SquareZeroAlgebra s),
      X = ((1 - D₁ * E₁) * D₃ * E₂).map (algebraMap ℂ (SquareZeroAlgebra s)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix n n' (SquareZeroAlgebra s),
      Y = (E₁ * D₃).map (algebraMap ℂ (SquareZeroAlgebra s)) := ⟨_, rfl⟩
  have hM : Matrix.fromBlocks 1 (-X) 0 1 * Matrix.fromBlocks A C 0 B *
      Matrix.fromBlocks 1 (-Y) 0 1 = Matrix.fromBlocks A (C - X * B - A * Y) 0 B := by
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_zero]
    congr 1
    abel
  have hle : f.rankValue (Matrix.fromBlocks A (C - X * B - A * Y) 0 B) ≤
      f.rankValue (Matrix.fromBlocks A C 0 B) := by
    rw [← hM]
    exact (f.rankValue_mul_le_left _ _).trans (f.rankValue_mul_le_right _ _)
  have hconst : constMatrix (C - X * B - A * Y) = (1 - D₁ * E₁) * D₃ * (1 - E₂ * D₂) := by
    rw [constMatrix_sub, constMatrix_sub, constMatrix_mul, constMatrix_mul, hX, hY,
      constMatrix_scalar, constMatrix_scalar, ← hD₁, ← hD₂, ← hD₃]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hP : D₁ * E₁ * (1 - D₁ * E₁) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (D₁ * E₁) D₁ E₁, hE₁, sub_self]
  have hQ : (1 - E₂ * D₂) * (E₂ * D₂) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc E₂ D₂, ← Matrix.mul_assoc D₂ E₂ D₂, hE₂,
      sub_self]
  refine le_trans ?_ hle
  refine f.rankValue_le_triangular_of_reduced A B _ ?_ ?_
  · rw [hconst, ← hD₁, ← hE₁d]
    simp only [← Matrix.mul_assoc]
    rw [hP, Matrix.zero_mul, Matrix.zero_mul]
  · rw [hconst, ← hD₂, ← hE₂d]
    simp only [Matrix.mul_assoc]
    rw [hQ, Matrix.mul_zero, Matrix.mul_zero]

theorem rankValue_zero : f.rankValue (0 : Matrix m n (SquareZeroAlgebra s)) = 0 := by
  unfold rankValue
  have hlin : linMatrix (0 : Matrix m n (SquareZeroAlgebra s)) = fun _ => 0 :=
    funext fun a => linMatrix_zero a
  rw [constMatrix_zero, hlin, kernelPart_zero_right, Matrix.rank_zero]
  simp

theorem rankValue_one : f.rankValue (1 : Matrix m m (SquareZeroAlgebra s)) = Fintype.card m := by
  unfold rankValue
  have hlin : linMatrix (1 : Matrix m m (SquareZeroAlgebra s)) = fun _ => 0 :=
    funext fun a => linMatrix_one a
  rw [constMatrix_one, hlin, kernelPart_zero_right, Matrix.rank_one]
  simp

theorem rankValue_pencilMatrix (P : Fin s → Matrix m n ℂ) :
    f.rankValue (pencilMatrix P) = f.kappa * f.toFun P := by
  unfold rankValue
  rw [constMatrix_pencilMatrix, linMatrix_pencilMatrix, Matrix.rank_zero, Nat.cast_zero,
    zero_add, kernelPart]
  simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, Matrix.one_mul, Matrix.mul_one]

noncomputable def sylvester : SylvesterRankFunction (SquareZeroAlgebra s) where
  toFun _ _ A := f.rankValue A
  map_zero _ _ := f.rankValue_zero
  map_one := by
    rw [f.rankValue_one, Fintype.card_fin, Nat.cast_one]
  mul_le_left A B := f.rankValue_mul_le_left A B
  mul_le_right A B := f.rankValue_mul_le_right A B
  map_blockDiagonal A B := by
    rw [Matrix.reindex_apply, f.rankValue_submatrix_equiv, f.rankValue_fromBlocks]
  le_blockTriangular A B C := by
    rw [Matrix.reindex_apply, f.rankValue_submatrix_equiv]
    exact f.rankValue_le_triangular A B C

theorem sylvester_pencilMatrix {p q : ℕ} (P : Fin s → Matrix (Fin p) (Fin q) ℂ) :
    f.sylvester.toFun p q (pencilMatrix P) = f.kappa * f.toFun P :=
  f.rankValue_pencilMatrix P

end PencilRank

end B0189.Pencil
