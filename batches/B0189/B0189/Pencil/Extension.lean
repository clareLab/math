module

public import B0189.Pencil.Functional
public import B0189.Pencil.SquareZero

@[expose] public section

namespace B0189.Pencil

open Matrix LinearPencil

section Parts

variable {s : ℕ}

theorem linPart_zero (a : Fin s) : linPart a (0 : SquareZeroAlgebra s) = 0 := by
  simp [linPart]

theorem linPart_one (a : Fin s) : linPart a (1 : SquareZeroAlgebra s) = 0 := by
  simp [linPart]

theorem linPart_sub (a : Fin s) (x y : SquareZeroAlgebra s) :
    linPart a (x - y) = linPart a x - linPart a y := by
  simp [linPart]

theorem linPart_neg (a : Fin s) (x : SquareZeroAlgebra s) : linPart a (-x) = -linPart a x := by
  simp [linPart]

variable {l m n m' n' : Type*}

theorem constMatrix_zero : constMatrix (0 : Matrix m n (SquareZeroAlgebra s)) = 0 := by
  ext i j
  simp [constMatrix]

theorem linMatrix_zero (a : Fin s) : linMatrix (0 : Matrix m n (SquareZeroAlgebra s)) a = 0 := by
  ext i j
  simp [linMatrix, linPart_zero]

theorem constMatrix_one [DecidableEq m] :
    constMatrix (1 : Matrix m m (SquareZeroAlgebra s)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [constMatrix, Matrix.one_apply, h]

theorem linMatrix_one [DecidableEq m] (a : Fin s) :
    linMatrix (1 : Matrix m m (SquareZeroAlgebra s)) a = 0 := by
  ext i j
  by_cases h : i = j <;> simp [linMatrix, h, linPart_one, linPart_zero]

theorem constMatrix_sub (A B : Matrix m n (SquareZeroAlgebra s)) :
    constMatrix (A - B) = constMatrix A - constMatrix B := by
  ext i j
  simp [constMatrix]

theorem linMatrix_sub (A B : Matrix m n (SquareZeroAlgebra s)) (a : Fin s) :
    linMatrix (A - B) a = linMatrix A a - linMatrix B a := by
  ext i j
  simp [linMatrix, linPart_sub]

theorem constMatrix_neg (A : Matrix m n (SquareZeroAlgebra s)) :
    constMatrix (-A) = -constMatrix A := by
  ext i j
  simp [constMatrix]

theorem constMatrix_add (A B : Matrix m n (SquareZeroAlgebra s)) :
    constMatrix (A + B) = constMatrix A + constMatrix B := by
  ext i j
  simp [constMatrix]

theorem constMatrix_transpose (A : Matrix m n (SquareZeroAlgebra s)) :
    constMatrix Aᵀ = (constMatrix A)ᵀ := rfl

theorem linMatrix_transpose (A : Matrix m n (SquareZeroAlgebra s)) (a : Fin s) :
    linMatrix Aᵀ a = (linMatrix A a)ᵀ := rfl

theorem constMatrix_submatrix (A : Matrix m n (SquareZeroAlgebra s)) (e : m' → m) (e' : n' → n) :
    constMatrix (A.submatrix e e') = (constMatrix A).submatrix e e' := rfl

theorem linMatrix_submatrix (A : Matrix m n (SquareZeroAlgebra s)) (e : m' → m) (e' : n' → n)
    (a : Fin s) : linMatrix (A.submatrix e e') a = (linMatrix A a).submatrix e e' := rfl

theorem constMatrix_fromBlocks (A : Matrix m n (SquareZeroAlgebra s))
    (B : Matrix m n' (SquareZeroAlgebra s)) (C : Matrix m' n (SquareZeroAlgebra s))
    (D : Matrix m' n' (SquareZeroAlgebra s)) :
    constMatrix (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (constMatrix A) (constMatrix B) (constMatrix C) (constMatrix D) :=
  Matrix.fromBlocks_map _ _ _ _ _

theorem linMatrix_fromBlocks (A : Matrix m n (SquareZeroAlgebra s))
    (B : Matrix m n' (SquareZeroAlgebra s)) (C : Matrix m' n (SquareZeroAlgebra s))
    (D : Matrix m' n' (SquareZeroAlgebra s)) (a : Fin s) :
    linMatrix (Matrix.fromBlocks A B C D) a =
      Matrix.fromBlocks (linMatrix A a) (linMatrix B a) (linMatrix C a) (linMatrix D a) :=
  Matrix.fromBlocks_map _ _ _ _ _

theorem constMatrix_scalar (X : Matrix m n ℂ) :
    constMatrix (X.map (algebraMap ℂ (SquareZeroAlgebra s))) = X := by
  ext i j
  simp [constMatrix, constPart_algebraMap]

theorem linMatrix_scalar (X : Matrix m n ℂ) (a : Fin s) :
    linMatrix (X.map (algebraMap ℂ (SquareZeroAlgebra s))) a = 0 := by
  ext i j
  simp [linMatrix, linPart_algebraMap]

end Parts

section Inverse

variable {k m n : Type*} [Fintype m] [Fintype n]

noncomputable def generalizedInverse [DecidableEq m] [DecidableEq n] (D : Matrix m n ℂ) :
    Matrix n m ℂ :=
  Classical.choose (exists_mul_mul_self D)

theorem mul_generalizedInverse_mul [DecidableEq m] [DecidableEq n] (D : Matrix m n ℂ) :
    D * generalizedInverse D * D = D :=
  Classical.choose_spec (exists_mul_mul_self D)

theorem mul_one_sub_mul_eq [DecidableEq m] (Y : Matrix k m ℂ) (D : Matrix m n ℂ)
    (E : Matrix n m ℂ) (h : Y * D = 0) : Y * (1 - D * E) = Y := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.zero_mul, sub_zero]

theorem one_sub_mul_mul_eq [Fintype k] [DecidableEq n] (Z : Matrix n k ℂ) (D : Matrix m n ℂ)
    (E : Matrix n m ℂ) (h : D * Z = 0) : (1 - E * D) * Z = Z := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_zero, sub_zero]

theorem one_sub_mul_mul_self [DecidableEq m] {D : Matrix m n ℂ} {E : Matrix n m ℂ}
    (hE : D * E * D = D) : (1 - D * E) * D = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, hE, sub_self]

theorem mul_one_sub_mul_self [DecidableEq n] {D : Matrix m n ℂ} {E : Matrix n m ℂ}
    (hE : D * E * D = D) : D * (1 - E * D) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hE, sub_self]

theorem transpose_mul_mul_self {D : Matrix m n ℂ} {E : Matrix n m ℂ} (hE : D * E * D = D) :
    Dᵀ * Eᵀ * Dᵀ = Dᵀ := by
  rw [Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.transpose_mul, hE]

end Inverse

namespace PencilRank

variable {s : ℕ} (f : PencilRank s)

section Kernel

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

noncomputable def kernelPart (D : Matrix m n ℂ) (N : Fin s → Matrix m n ℂ) : ℝ :=
  f.toFun fun a => (1 - D * generalizedInverse D) * N a * (1 - generalizedInverse D * D)

theorem toFun_le_of_mul_eq_zero {m' n' : Type} [Fintype m'] [Fintype n'] (D : Matrix m n ℂ)
    (E : Matrix n m ℂ) (N : Fin s → Matrix m n ℂ) (Y : Matrix m' m ℂ) (Z : Matrix n n' ℂ)
    (hY : Y * D = 0) (hZ : D * Z = 0) :
    f.toFun (fun a => Y * N a * Z) ≤ f.toFun fun a => (1 - D * E) * N a * (1 - E * D) := by
  have e : (fun a => Y * N a * Z) = fun a => Y * ((1 - D * E) * N a * (1 - E * D)) * Z := by
    funext a
    have h₁ := one_sub_mul_mul_eq Z D E hZ
    have h₂ := mul_one_sub_mul_eq Y D E hY
    calc Y * N a * Z = (Y * (1 - D * E)) * N a * ((1 - E * D) * Z) := by rw [h₁, h₂]
      _ = Y * ((1 - D * E) * N a * (1 - E * D)) * Z := by simp only [Matrix.mul_assoc]
  rw [e]
  exact f.restrict_le _ Y Z

theorem toFun_le_kernelPart {m' n' : Type} [Fintype m'] [Fintype n'] (D : Matrix m n ℂ)
    (N : Fin s → Matrix m n ℂ) (Y : Matrix m' m ℂ) (Z : Matrix n n' ℂ) (hY : Y * D = 0)
    (hZ : D * Z = 0) : f.toFun (fun a => Y * N a * Z) ≤ f.kernelPart D N :=
  f.toFun_le_of_mul_eq_zero D _ N Y Z hY hZ

theorem kernelPart_eq (D : Matrix m n ℂ) (E : Matrix n m ℂ) (hE : D * E * D = D)
    (N : Fin s → Matrix m n ℂ) :
    f.kernelPart D N = f.toFun fun a => (1 - D * E) * N a * (1 - E * D) :=
  le_antisymm (f.toFun_le_of_mul_eq_zero D E N _ _
      (one_sub_mul_mul_self (mul_generalizedInverse_mul D))
      (mul_one_sub_mul_self (mul_generalizedInverse_mul D)))
    (f.toFun_le_kernelPart D N _ _ (one_sub_mul_mul_self hE) (mul_one_sub_mul_self hE))

theorem kernelPart_nonneg (D : Matrix m n ℂ) (N : Fin s → Matrix m n ℂ) :
    0 ≤ f.kernelPart D N :=
  f.nonneg _

end Kernel

noncomputable def kappa : ℝ := 1 / (1 + f.toFun (rowPencil s) + f.toFun (colPencil s))

theorem kappa_pos : 0 < f.kappa := by
  have h₁ := f.nonneg (rowPencil s)
  have h₂ := f.nonneg (colPencil s)
  unfold kappa
  positivity

theorem kappa_mul_add_le_one :
    f.kappa * (f.toFun (rowPencil s) + f.toFun (colPencil s)) ≤ 1 := by
  have h₁ := f.nonneg (rowPencil s)
  have h₂ := f.nonneg (colPencil s)
  unfold kappa
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  linarith

theorem kappa_mul_row_le_one : f.kappa * f.toFun (rowPencil s) ≤ 1 := by
  have h := f.kappa_mul_add_le_one
  have h₂ := f.nonneg (colPencil s)
  have h₃ := f.kappa_pos
  nlinarith

theorem kappa_transpose : f.transpose.kappa = f.kappa := by
  unfold kappa
  rw [transpose_rowPencil, transpose_colPencil, add_assoc, add_assoc, add_comm (f.toFun _)]

section Value

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq n]
  [DecidableEq k]

noncomputable def rankValue (A : Matrix m n (SquareZeroAlgebra s)) : ℝ :=
  (constMatrix A).rank + f.kappa * f.kernelPart (constMatrix A) (linMatrix A)

theorem kernel_mul_le (D : Matrix m n ℂ) (D' : Matrix n k ℂ) (N : Fin s → Matrix m n ℂ)
    (N' : Fin s → Matrix n k ℂ) :
    ((D * D').rank : ℝ) + f.kappa * f.kernelPart (D * D') (fun a => D * N' a + N a * D') ≤
      D.rank + f.kappa * f.kernelPart D N := by
  obtain ⟨E, hEd⟩ : ∃ E, E = generalizedInverse D := ⟨_, rfl⟩
  have hE : D * E * D = D := hEd ▸ mul_generalizedInverse_mul D
  obtain ⟨F, hFd⟩ : ∃ F, F = generalizedInverse (D * D') := ⟨_, rfl⟩
  have hF : D * D' * F * (D * D') = D * D' := hFd ▸ mul_generalizedInverse_mul (D * D')
  obtain ⟨C, hC⟩ : ∃ C : Matrix m m ℂ, C = 1 - D * D' * F := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Matrix k k ℂ, K = 1 - F * (D * D') := ⟨_, rfl⟩
  have hCG : C * D * D' = 0 := by
    rw [Matrix.mul_assoc, hC]
    exact one_sub_mul_mul_self hF
  have hDK : D * (D' * K) = 0 := by
    rw [← Matrix.mul_assoc, hK]
    exact mul_one_sub_mul_self hF
  have hsplit : (fun a => C * (D * N' a + N a * D') * K) = fun a =>
      C * ((1 - D * E) * N a * (1 - E * D)) * (D' * K) +
        C * D * (N' a * K + E * N a * D' * K) := by
    funext a
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, hDK, Matrix.mul_zero, sub_zero]
    abel
  have hker : f.kernelPart (D * D') (fun a => D * N' a + N a * D') =
      f.toFun fun a => C * (D * N' a + N a * D') * K := by
    rw [kernelPart, ← hFd, ← hC, ← hK]
  have hkerD : f.kernelPart D N = f.toFun fun a => (1 - D * E) * N a * (1 - E * D) := by
    rw [kernelPart, ← hEd]
  have h₁ := f.add_le (fun a => C * ((1 - D * E) * N a * (1 - E * D)) * (D' * K))
    (fun a => C * D * (N' a * K + E * N a * D' * K))
  have h₂ := f.restrict_le (fun a => (1 - D * E) * N a * (1 - E * D)) C (D' * K)
  have h₃ := f.le_rank_mul (C * D) (fun a => N' a * K + E * N a * D' * K)
  have h₄ : ((C * D).rank : ℝ) + (D * D').rank ≤ D.rank := by
    exact_mod_cast rank_mul_add_rank_mul_le C D D' hCG
  rw [hker, hsplit, hkerD]
  have hk := f.kappa_pos
  have hkr := f.kappa_mul_row_le_one
  have hr : (0 : ℝ) ≤ (C * D).rank := Nat.cast_nonneg _
  have h₅ : f.kappa * ((C * D).rank * f.toFun (rowPencil s)) ≤ (C * D).rank := by
    calc f.kappa * ((C * D).rank * f.toFun (rowPencil s)) =
        (C * D).rank * (f.kappa * f.toFun (rowPencil s)) := by ring
      _ ≤ (C * D).rank * 1 := mul_le_mul_of_nonneg_left hkr hr
      _ = (C * D).rank := mul_one _
  have h₆ : f.kappa * f.toFun (fun a => C * ((1 - D * E) * N a * (1 - E * D)) * (D' * K) +
      C * D * (N' a * K + E * N a * D' * K)) ≤
      f.kappa * (f.toFun (fun a => (1 - D * E) * N a * (1 - E * D)) +
        (C * D).rank * f.toFun (rowPencil s)) :=
    mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) hk.le
  rw [mul_add] at h₆
  linarith

theorem rankValue_mul_le_left (A : Matrix m n (SquareZeroAlgebra s))
    (B : Matrix n k (SquareZeroAlgebra s)) : f.rankValue (A * B) ≤ f.rankValue A := by
  unfold rankValue
  have hlin : linMatrix (A * B) =
      fun a => constMatrix A * linMatrix B a + linMatrix A a * constMatrix B :=
    funext (linMatrix_mul A B)
  rw [constMatrix_mul, hlin]
  exact f.kernel_mul_le _ _ _ _

theorem rankValue_transpose (A : Matrix m n (SquareZeroAlgebra s)) :
    f.rankValue Aᵀ = f.transpose.rankValue A := by
  unfold rankValue
  rw [constMatrix_transpose, Matrix.rank_transpose, kappa_transpose]
  congr 2
  have hE := mul_generalizedInverse_mul (constMatrix A)
  rw [f.kernelPart_eq _ _ (transpose_mul_mul_self hE), kernelPart, transpose_toFun]
  congr 1
  funext a
  rw [linMatrix_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_assoc]

theorem rankValue_mul_le_right (A : Matrix m n (SquareZeroAlgebra s))
    (B : Matrix n k (SquareZeroAlgebra s)) : f.rankValue (A * B) ≤ f.rankValue B := by
  have h := f.transpose.rankValue_mul_le_left Bᵀ Aᵀ
  rw [← Matrix.transpose_mul, ← rankValue_transpose, ← rankValue_transpose,
    Matrix.transpose_transpose, Matrix.transpose_transpose] at h
  exact h

end Value

end PencilRank

end B0189.Pencil
