module

public import B0189.Pencil.Sylvester
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Matrix.Diagonal

@[expose] public section

namespace B0189.Pencil

open Matrix Polynomial LinearPencil

variable {α β γ : Type*}

noncomputable def toeplitz (N : ℕ) (W : Matrix α β ℂ[X]) : Matrix (α × Fin N) (β × Fin N) ℂ :=
  fun i j => if j.2 ≤ i.2 then (W i.1 j.1).coeff ((i.2 : ℕ) - j.2) else 0

theorem convolution_nat (f g : ℕ → ℂ) {P Q N : ℕ} (hP : P < N) :
    (if Q ≤ P then ∑ x ∈ Finset.antidiagonal (P - Q), f x.1 * g x.2 else 0) =
      ∑ r ∈ Finset.range N, if Q ≤ r ∧ r ≤ P then f (P - r) * g (r - Q) else 0 := by
  rw [← Finset.sum_filter]
  have hs : (Finset.range N).filter (fun r => Q ≤ r ∧ r ≤ P) = Finset.Ico Q (P + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hs]
  split_ifs with h
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_Ico_eq_sum_range,
      ← Finset.sum_range_reflect]
    have hn : P + 1 - Q = (P - Q).succ := by omega
    rw [hn]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have e₁ : P - Q + 1 - 1 - j = P - (Q + j) := by omega
    have e₂ : P - Q - (P - (Q + j)) = Q + j - Q := by omega
    rw [e₁, e₂]
  · have he : Finset.Ico Q (P + 1) = ∅ := by
      ext r
      simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
      omega
    rw [he, Finset.sum_empty]

theorem convolution_fin {N : ℕ} (f g : ℕ → ℂ) (p q : Fin N) :
    (if q ≤ p then ∑ x ∈ Finset.antidiagonal ((p : ℕ) - q), f x.1 * g x.2 else 0) =
      ∑ r : Fin N, (if r ≤ p then f ((p : ℕ) - r) else 0) *
        (if q ≤ r then g ((r : ℕ) - q) else 0) := by
  have hr : ∀ r : Fin N, (if r ≤ p then f ((p : ℕ) - r) else 0) *
      (if q ≤ r then g ((r : ℕ) - q) else 0) =
      (fun r : ℕ => if (q : ℕ) ≤ r ∧ r ≤ p then f (p - r) * g (r - q) else 0) r := by
    intro r
    simp only [Fin.le_iff_val_le_val]
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  rw [Fintype.sum_congr _ _ hr, Fin.sum_univ_eq_sum_range
    (fun r : ℕ => if (q : ℕ) ≤ r ∧ r ≤ p then f (p - r) * g (r - q) else 0) N,
    ← convolution_nat f g p.isLt]
  simp only [Fin.le_iff_val_le_val]

theorem toeplitz_mul [Fintype β] (N : ℕ) (W : Matrix α β ℂ[X]) (W' : Matrix β γ ℂ[X]) :
    toeplitz N (W * W') = toeplitz N W * toeplitz N W' := by
  ext ⟨i, p⟩ ⟨k, q⟩
  simp only [toeplitz, Matrix.mul_apply, Fintype.sum_prod_type, Polynomial.finsetSum_coeff]
  rw [show (if q ≤ p then ∑ j, (W i j * W' j k).coeff ((p : ℕ) - q) else 0) =
      ∑ j, (if q ≤ p then (W i j * W' j k).coeff ((p : ℕ) - q) else 0) by
    split_ifs <;> simp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_mul]
  exact convolution_fin (fun u => (W i j).coeff u) (fun v => (W' j k).coeff v) p q

theorem toeplitz_C [DecidableEq α] (N : ℕ) (A : Matrix α β ℂ) :
    toeplitz N (A.map Polynomial.C) = Matrix.blockDiagonal fun _ => A := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [toeplitz, Matrix.map_apply, Polynomial.coeff_C, Matrix.blockDiagonal_apply]
  simp only [Fin.ext_iff, Fin.le_iff_val_le_val]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem toeplitz_degeneration_lt (N h : ℕ) (Q : Matrix α β ℂ) (R : Matrix α β ℂ[X]) (i : α)
    (j : β) (p q : Fin N) (hpq : (p : ℕ) < q + h) :
    toeplitz N ((X : ℂ[X]) ^ h • (Q.map Polynomial.C + (X : ℂ[X]) • R)) (i, p) (j, q) = 0 := by
  simp only [toeplitz, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
  split_ifs
  · rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]
  · rfl

theorem toeplitz_degeneration_eq (N h : ℕ) (Q : Matrix α β ℂ) (R : Matrix α β ℂ[X]) (i : α)
    (j : β) (p q : Fin N) (hpq : (p : ℕ) = q + h) :
    toeplitz N ((X : ℂ[X]) ^ h • (Q.map Polynomial.C + (X : ℂ[X]) • R)) (i, p) (j, q) =
      Q i j := by
  simp only [toeplitz, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul]
  rw [ite_eq_left (by rw [Fin.le_iff_val_le_val]; omega), Polynomial.coeff_X_pow_mul',
    ite_eq_left (by omega)]
  have e : (p : ℕ) - q - h = 0 := by omega
  rw [e, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero]

def shiftRow (h L : ℕ) (p : α × Fin L) : α × Fin (L + h) :=
  (p.1, ⟨(p.2 : ℕ) + h, by have := p.2.isLt; omega⟩)

def castCol (h L : ℕ) (q : β × Fin L) : β × Fin (L + h) :=
  (q.1, ⟨q.2, by have := q.2.isLt; omega⟩)

section Evaluation

variable {R : Type*} [Ring R] [Algebra ℂ R] {s : ℕ}

def ev (x : Fin s → R) {m n : Type*} (P : Fin s → Matrix m n ℂ) : Matrix m n R :=
  fun i j => ∑ a, algebraMap ℂ R (P a i j) * x a

variable {m n m' n' : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
theorem ev_eq_sum [DecidableEq n] (x : Fin s → R) (P : Fin s → Matrix m n ℂ) :
    ev x P = ∑ a, (P a).map (algebraMap ℂ R) * Matrix.diagonal fun _ => x a := by
  ext i j
  simp [ev, Matrix.sum_apply, Matrix.mul_diagonal]

theorem diagonal_mul_map [DecidableEq m'] [DecidableEq n'] [Fintype m'] [Fintype n'] (c : R)
    (B : Matrix m' n' ℂ) :
    (Matrix.diagonal fun _ : m' => c) * B.map (algebraMap ℂ R) =
      B.map (algebraMap ℂ R) * Matrix.diagonal fun _ : n' => c := by
  ext i j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Algebra.commutes]

theorem ev_mul [DecidableEq n] [DecidableEq n'] [Fintype m'] [Fintype n'] (x : Fin s → R)
    (A : Matrix m' m ℂ)
    (P : Fin s → Matrix m n ℂ) (B : Matrix n n' ℂ) :
    A.map (algebraMap ℂ R) * ev x P * B.map (algebraMap ℂ R) = ev x fun a => A * P a * B := by
  rw [ev_eq_sum, ev_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul_map, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.map_mul, Matrix.map_mul]

omit [Fintype m] [Fintype n] in
theorem blockDiagonal_ev [DecidableEq m] (N : ℕ) (x : Fin s → R) (P : Fin s → Matrix m n ℂ) :
    (Matrix.blockDiagonal fun _ : Fin N => ev x P) =
      ev x fun a => Matrix.blockDiagonal fun _ : Fin N => P a := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [ev, Matrix.blockDiagonal_apply]
  split_ifs <;> simp

variable (ρ : SylvesterRankFunction R)

theorem rankOf_ev_le_of_degenerates [Fintype m'] [Fintype n'] [DecidableEq m] [DecidableEq n]
    [DecidableEq n'] (x : Fin s → R) {P : Fin s → Matrix m n ℂ} {Q : Fin s → Matrix m' n' ℂ}
    (hPQ : Degenerates P Q) : rankOf ρ (ev x Q) ≤ rankOf ρ (ev x P) := by
  obtain ⟨h, U, V, Rm, hUV⟩ := hPQ
  have key : ∀ L : ℕ, (L : ℝ) * rankOf ρ (ev x Q) ≤ ((L + h : ℕ) : ℝ) * rankOf ρ (ev x P) := by
    intro L
    have hT : (toeplitz (L + h) U).map (algebraMap ℂ R) *
        (Matrix.blockDiagonal fun _ : Fin (L + h) => ev x P) *
        (toeplitz (L + h) V).map (algebraMap ℂ R) =
        ev x fun a => toeplitz (L + h) (U * (P a).map Polynomial.C * V) := by
      rw [blockDiagonal_ev, ev_mul]
      congr 1
      funext a
      rw [toeplitz_mul, toeplitz_mul, toeplitz_C]
    have h₁ := (rankOf_mul_mul_le ρ ((toeplitz (L + h) U).map (algebraMap ℂ R))
      (Matrix.blockDiagonal fun _ : Fin (L + h) => ev x P)
      ((toeplitz (L + h) V).map (algebraMap ℂ R))).trans_eq (rankOf_blockDiagonal ρ _ _)
    rw [hT] at h₁
    obtain ⟨S, hS⟩ : ∃ S, S = (ev x fun a => toeplitz (L + h) (U * (P a).map C * V)).submatrix
        (shiftRow h L) (castCol h L) := ⟨_, rfl⟩
    have h₂ : rankOf ρ S ≤ rankOf ρ (ev x fun a => toeplitz (L + h) (U * (P a).map C * V)) :=
      hS ▸ rankOf_submatrix_le ρ _ _ _
    have hz : ∀ i j r r', r < r' → S (i, r) (j, r') = 0 := by
      intro i j r r' hr
      have hr' := Fin.lt_def.mp hr
      rw [hS]
      simp only [Matrix.submatrix_apply, ev, hUV, shiftRow, castCol]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [toeplitz_degeneration_lt _ _ _ _ _ _ _ _ (by show (r : ℕ) + h < r' + h; omega),
        map_zero, zero_mul]
    have hd : ∀ i j r, S (i, r) (j, r) = ev x Q i j := by
      intro i j r
      rw [hS]
      simp only [Matrix.submatrix_apply, ev, hUV, shiftRow, castCol]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [toeplitz_degeneration_eq _ _ _ _ _ _ _ _ rfl]
    have h₃ := le_rankOf_of_lower ρ S (ev x Q) hz hd
    linarith
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨L, hL⟩ := exists_nat_gt ((h : ℝ) * rankOf ρ (ev x P) /
    (rankOf ρ (ev x Q) - rankOf ρ (ev x P)))
  rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hL
  have hk := key L
  push_cast at hk
  have e₁ : ((L : ℝ) + h) * rankOf ρ (ev x P) = L * rankOf ρ (ev x P) + h * rankOf ρ (ev x P) := by
    ring
  have e₂ : (L : ℝ) * (rankOf ρ (ev x Q) - rankOf ρ (ev x P)) =
      L * rankOf ρ (ev x Q) - L * rankOf ρ (ev x P) := by ring
  linarith

end Evaluation

end B0189.Pencil
