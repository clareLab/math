module

public import B0177.Comparison.Basic
public import B0177.Comparison.PowerSeries
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

@[expose] public section

namespace B0177

open Matrix PowerSeries

universe u

variable {R : Type u} [Ring R]

def Degenerates (Q P : FinMat R) : Prop :=
  ∃ (c : ℕ) (U : Matrix P.rows Q.rows R⟦X⟧) (V : Matrix Q.cols P.cols R⟦X⟧),
    ∀ k ≤ c, (U * Q.mat.map C * V).map (coeff k) = if k = c then P.mat else 0

theorem map_coeff_C_mul {α β γ : Type} [Fintype β] (A : Matrix α β R) (W : Matrix β γ R⟦X⟧)
    (k : ℕ) : (A.map C * W).map (coeff k) = A * W.map (coeff k) := by
  ext i j
  simp [Matrix.mul_apply, map_sum, coeff_C_mul]

theorem map_coeff_mul_C {α β γ : Type} [Fintype β] (W : Matrix α β R⟦X⟧) (B : Matrix β γ R)
    (k : ℕ) : (W * B.map C).map (coeff k) = W.map (coeff k) * B := by
  ext i j
  simp [Matrix.mul_apply, map_sum, coeff_mul_C]

theorem degenerates_refl (Q : FinMat R) : Degenerates Q Q := by
  refine ⟨0, 1, 1, fun k hk => ?_⟩
  obtain rfl : k = 0 := by omega
  ext i j
  simp

theorem degenerates_mul {Q : FinMat R} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
    (L : Matrix ι' ι R) (B : Matrix ι κ R) (M : Matrix κ κ' R)
    (h : Degenerates Q ⟨ι, κ, B⟩) : Degenerates Q ⟨ι', κ', L * B * M⟩ := by
  obtain ⟨c, U, V, hUV⟩ := h
  refine ⟨c, L.map C * U, V * M.map C, fun k hk => ?_⟩
  have e : L.map C * U * Q.mat.map C * (V * M.map C) =
      L.map C * (U * Q.mat.map C * V) * M.map C := by
    simp only [Matrix.mul_assoc]
  rw [e, map_coeff_mul_C, map_coeff_C_mul, hUV k hk]
  split_ifs <;> simp

theorem degenerates_erase {Q : FinMat R} {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
    (A : Matrix ι κ R) (E : Matrix ι κ' R) (D : Matrix ι' κ' R)
    (h : Degenerates Q ⟨ι ⊕ ι', κ ⊕ κ', fromBlocks A E 0 D⟩) :
    Degenerates Q ⟨ι ⊕ ι', κ ⊕ κ', fromBlocks A 0 0 D⟩ := by
  obtain ⟨c, U, V, hUV⟩ := h
  let sa : ι ⊕ ι' → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
  let sb : κ ⊕ κ' → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  refine ⟨2 * c + 1, diagonal (fun a => X ^ sa a) * U.map doubling,
    V.map doubling * diagonal (fun b => X ^ sb b), fun k hk => ?_⟩
  have hQ : Q.mat.map C = (Q.mat.map C).map doubling := by
    ext i j
    simp [doubling_C]
  have e : diagonal (fun a => X ^ sa a) * U.map doubling * Q.mat.map C *
      (V.map doubling * diagonal (fun b => X ^ sb b)) =
      diagonal (fun a => X ^ sa a) * (U * Q.mat.map C * V).map doubling *
        diagonal (fun b => X ^ sb b) := by
    rw [Matrix.map_mul, Matrix.map_mul, ← hQ]
    simp only [Matrix.mul_assoc]
  rw [e]
  have hcoef : ∀ q ≤ c, ∀ a b, coeff q ((U * Q.mat.map C * V) a b) =
      if q = c then fromBlocks A E 0 D a b else 0 := by
    intro q hq a b
    have h₁ := congrFun (congrFun (hUV q hq) a) b
    simp only [Matrix.map_apply] at h₁
    rw [h₁]
    split_ifs <;> rfl
  have key : ∀ a b, coeff k (X ^ (sa a + sb b) * doubling ((U * Q.mat.map C * V) a b)) =
      if k = 2 * c + (sa a + sb b) then fromBlocks A E 0 D a b else 0 := by
    intro a b
    rw [coeff_X_pow_mul', coeff_doubling]
    by_cases h1 : sa a + sb b ≤ k
    · by_cases h2 : 2 ∣ k - (sa a + sb b)
      · rw [hcoef _ (by omega)]
        by_cases h3 : (k - (sa a + sb b)) / 2 = c
        · simp only [h1, h2, h3, ↓reduceIte]
          split_ifs <;> first | rfl | (exfalso; omega)
        · simp only [h1, h2, h3, ↓reduceIte]
          split_ifs <;> first | rfl | (exfalso; omega)
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> first | rfl | (exfalso; omega)
    · simp only [h1, ↓reduceIte]
      split_ifs <;> first | rfl | (exfalso; omega)
  ext a b
  rw [Matrix.map_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc,
    (commute_X_pow _ _).eq, ← mul_assoc, ← pow_add, Matrix.map_apply, key]
  by_cases hkc : k = 2 * c + 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hkc)]
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [sa, sb, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, add_zero, zero_add, Nat.reduceAdd] <;>
      split_ifs <;> first | rfl | (exfalso; omega) |
        exact (ite_eq_right_of_eq_false _ _ (eq_false (by omega))).trans rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hkc)]
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [sa, sb, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₂₁, Matrix.zero_apply,
        add_zero, zero_add, Nat.reduceAdd] <;>
      split_ifs <;> first | rfl | (exfalso; omega) |
        exact (ite_eq_right_of_eq_false _ _ (eq_false (by omega))).trans rfl

theorem degenerates_of_le {P Q : FinMat R} (h : MatrixLE P Q) : Degenerates Q P := by
  induction h with
  | refl => exact degenerates_refl Q
  | tail _ hs ih =>
    cases hs with
    | mul L B M => exact degenerates_mul L B M ih
    | erase A E D => exact degenerates_erase A E D ih

noncomputable def blockToeplitz (L : ℕ) {α β : Type} (M : Matrix α β R⟦X⟧) :
    Matrix (α × Fin L) (β × Fin L) R :=
  Matrix.comp α β (Fin L) (Fin L) R (M.map (toeplitz L))

theorem blockToeplitz_apply (L : ℕ) {α β : Type} (M : Matrix α β R⟦X⟧) (a : α) (b : β)
    (i j : Fin L) : blockToeplitz L M (a, i) (b, j) = toeplitz L (M a b) i j :=
  rfl

theorem blockToeplitz_mul (L : ℕ) {α β γ : Type} [Fintype β] (M : Matrix α β R⟦X⟧)
    (N : Matrix β γ R⟦X⟧) : blockToeplitz L (M * N) = blockToeplitz L M * blockToeplitz L N := by
  rw [blockToeplitz, blockToeplitz, blockToeplitz, Matrix.map_mul, comp_mul]

theorem blockToeplitz_map_C (L : ℕ) {α β : Type} (B : Matrix α β R) :
    blockToeplitz L (B.map C) = blockDiagonal (fun _ : Fin L => B) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [blockToeplitz_apply, Matrix.map_apply, toeplitz_C, blockDiagonal_apply]

theorem pow_apply_eq_zero_of_lower {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ}
    (N : Matrix (ι × Fin l) (ι × Fin l) R) (hN : ∀ x y, ¬ ((y.2 : ℕ) < x.2) → N x y = 0)
    (k : ℕ) : ∀ x y, ¬ ((y.2 : ℕ) + k ≤ x.2) → (N ^ k) x y = 0 := by
  induction k with
  | zero =>
    intro x y hxy
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl
    omega
  | succ k ih =>
    intro x y hxy
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : (z.2 : ℕ) + k ≤ x.2
    · rw [hN z y (by omega), mul_zero]
    · rw [ih x z hz, zero_mul]

theorem blockDiagonal_mul_mul_lower {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ}
    (e : Matrix ι ι R) (N : Matrix (ι × Fin l) (ι × Fin l) R)
    (hN : ∀ x y, ¬ ((y.2 : ℕ) < x.2) → N x y = 0) :
    ∀ x y : ι × Fin l, ¬ ((y.2 : ℕ) < x.2) →
      (blockDiagonal (fun _ : Fin l => e) * N * blockDiagonal (fun _ : Fin l => e)) x y = 0 := by
  intro x y hxy
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z.2 = y.2
  · rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : x.2 = w.2
    · rw [hN w z (by rw [hz, ← hw]; exact hxy), mul_zero, zero_mul]
    · simp only [blockDiagonal_apply, hw, ↓reduceIte, zero_mul]
  · simp only [blockDiagonal_apply, hz, ↓reduceIte, mul_zero]

theorem geom_sum_neg_mul {S : Type*} [Ring S] (f n : S) (hfn : n * f = n) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (-n) ^ i) * (f + n) = f - (-n) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hY : (-n) ^ (k + 1) * f = (-n) ^ (k + 1) := by
      rw [pow_succ, mul_assoc, neg_mul, hfn]
    rw [mul_add, hY, pow_succ (-n) (k + 1), mul_neg]
    abel

theorem exists_blockDiagonal_eq {ι : Type} [Fintype ι] [DecidableEq ι] (e : Matrix ι ι R)
    (he : e * e = e) (Q : FinMat R) (h : MatrixLE ⟨ι, ι, e⟩ Q) :
    ∃ c : ℕ, ∀ l : ℕ, ∃ (A : Matrix (ι × Fin (l + 1)) (Q.rows × Fin (l + 1 + c)) R)
      (B : Matrix (Q.cols × Fin (l + 1 + c)) (ι × Fin (l + 1)) R),
      blockDiagonal (fun _ : Fin (l + 1) => e) =
        A * blockDiagonal (fun _ : Fin (l + 1 + c) => Q.mat) * B := by
  obtain ⟨c, U, V, hUV⟩ := degenerates_of_le h
  refine ⟨c, fun l => ?_⟩
  let f : ι × Fin (l + 1) → ι × Fin (l + 1 + c) := fun x => (x.1, ⟨x.2 + c, by omega⟩)
  let g : ι × Fin (l + 1) → ι × Fin (l + 1 + c) := fun x => (x.1, ⟨x.2, by omega⟩)
  let W := U * Q.mat.map C * V
  let T := (blockToeplitz (l + 1 + c) W).submatrix f g
  let F := blockDiagonal (fun _ : Fin (l + 1) => e)
  have hT : T = (blockToeplitz (l + 1 + c) U).submatrix f id *
      blockDiagonal (fun _ : Fin (l + 1 + c) => Q.mat) *
      (blockToeplitz (l + 1 + c) V).submatrix id g := by
    simp only [T, W]
    rw [blockToeplitz_mul, blockToeplitz_mul, blockToeplitz_map_C]
    rfl
  have hW : ∀ q ≤ c, ∀ a b, coeff q (W a b) = if q = c then e a b else 0 := by
    intro q hq a b
    have h₁ := congrFun (congrFun (hUV q hq) a) b
    simp only [Matrix.map_apply] at h₁
    rw [h₁]
    split_ifs <;> rfl
  have hF : F * F = F := by
    simp only [F]
    rw [← blockDiagonal_mul, he]
  have hN : ∀ x y, ¬ ((y.2 : ℕ) < x.2) → (T - F) x y = 0 := by
    intro x y hxy
    simp only [T, F, Matrix.sub_apply, Matrix.submatrix_apply, f, g, blockToeplitz_apply,
      toeplitz_apply, blockDiagonal_apply]
    by_cases hv : (x.2 : ℕ) = y.2
    · have hx : x.2 = y.2 := Fin.ext hv
      rw [show (x.2 : ℕ) + c - y.2 = c by omega, hW c le_rfl]
      simp [hx]
    · have hx : x.2 ≠ y.2 := fun h' => hv (congrArg Fin.val h')
      simp only [hx, ↓reduceIte, sub_zero]
      split_ifs with h1
      · rw [hW _ (by omega), ite_eq_right_iff]
        intro h'
        omega
      · rfl
  let N' := F * (T - F) * F
  have hN' :∀ x y, ¬ ((y.2 : ℕ) < x.2) → (-N') x y = 0 := by
    intro x y hxy
    have h0 := blockDiagonal_mul_mul_lower e (T - F) hN x y hxy
    rw [Matrix.neg_apply, neg_eq_zero]
    exact h0
  have hpow : (-N') ^ (l + 1) = 0 := by
    ext x y
    rw [pow_apply_eq_zero_of_lower (-N') hN' (l + 1) x y (by omega)]
    rfl
  have hN'F : N' * F = N' := by
    simp only [N']
    rw [Matrix.mul_assoc, hF]
  have hgeom := geom_sum_neg_mul F N' hN'F l
  rw [hpow, sub_zero] at hgeom
  have hFTF : F * T * F = F + N' := by
    simp only [N']
    rw [Matrix.mul_sub, Matrix.sub_mul, hF, hF]
    abel
  refine ⟨(∑ i ∈ Finset.range (l + 1), (-N') ^ i) * F *
    (blockToeplitz (l + 1 + c) U).submatrix f id,
    (blockToeplitz (l + 1 + c) V).submatrix id g * F, ?_⟩
  calc F = (∑ i ∈ Finset.range (l + 1), (-N') ^ i) * (F + N') := hgeom.symm
    _ = (∑ i ∈ Finset.range (l + 1), (-N') ^ i) * (F * T * F) := by rw [hFTF]
    _ = _ := by
      rw [hT]
      simp only [Matrix.mul_assoc]

theorem card_le_of_mul_eq_one [RankCondition R] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β R) (B : Matrix β α R) (h : A * B = 1) :
    Fintype.card α ≤ Fintype.card β := by
  refine (rankCondition_iff_matrix.mp inferInstance) (Fintype.card β) (Fintype.card α)
    (B.submatrix (Fintype.equivFin β).symm (Fintype.equivFin α).symm)
    (A.submatrix (Fintype.equivFin α).symm (Fintype.equivFin β).symm) ?_
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

theorem le_of_matrixLE_one [RankCondition R] {m n : ℕ}
    (h : MatrixLE (⟨Fin m, Fin m, 1⟩ : FinMat R) ⟨Fin n, Fin n, 1⟩) : m ≤ n := by
  obtain ⟨c, hc⟩ := exists_blockDiagonal_eq (1 : Matrix (Fin m) (Fin m) R) (mul_one 1) _ h
  have key : ∀ l : ℕ, m * (l + 1) ≤ n * (l + 1 + c) := by
    intro l
    obtain ⟨A, B, hAB⟩ := hc l
    have h1 : blockDiagonal (fun _ : Fin (l + 1) => (1 : Matrix (Fin m) (Fin m) R)) = 1 :=
      blockDiagonal_one
    have h2 : blockDiagonal (fun _ : Fin (l + 1 + c) => (1 : Matrix (Fin n) (Fin n) R)) = 1 :=
      blockDiagonal_one
    rw [h1] at hAB
    change (1 : Matrix _ _ R) = A * blockDiagonal (fun _ => (1 : Matrix (Fin n) (Fin n) R)) * B
      at hAB
    rw [h2, Matrix.mul_one] at hAB
    have := card_le_of_mul_eq_one A B hAB.symm
    simpa [Fintype.card_prod] using this
  by_contra hmn
  have hmn' : n + 1 ≤ m := by omega
  have h0 := key (n * c)
  have h1 : (n + 1) * (n * c + 1) ≤ m * (n * c + 1) := Nat.mul_le_mul_right _ hmn'
  have h2 : (n + 1) * (n * c + 1) = n * (n * c + 1 + c) + 1 := by ring
  omega

end B0177
