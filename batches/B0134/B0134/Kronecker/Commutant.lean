module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import B0134.Statements.Main

@[expose] public section

namespace B0134

open Matrix

universe u

variable {K : Type u} [Field K]

def shiftMatrix (h : ℕ) : Matrix (Fin h) (Fin h) K :=
  Matrix.of fun i j => if (i : ℕ) = j + 1 then 1 else 0

theorem mul_shiftMatrix_apply {h : ℕ} (P : Matrix (Fin h) (Fin h) K) (i : Fin h) (c : ℕ)
    (hc : c + 1 < h) : (P * shiftMatrix (K := K) h) i ⟨c, by omega⟩ = P i ⟨c + 1, hc⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨c + 1, hc⟩]
  · simp [shiftMatrix]
  · intro k _ hk
    have hk' : (k : ℕ) ≠ c + 1 := fun h' => hk (Fin.ext h')
    simp [shiftMatrix, hk']
  · simp

theorem shiftMatrix_mul_apply_succ {h : ℕ} (P : Matrix (Fin h) (Fin h) K) (a : ℕ)
    (ha : a + 1 < h) (j : Fin h) :
    (shiftMatrix (K := K) h * P) ⟨a + 1, ha⟩ j = P ⟨a, by omega⟩ j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨a, by omega⟩]
  · simp [shiftMatrix]
  · intro l _ hl
    have hl' : a ≠ (l : ℕ) := fun h' => hl (Fin.ext h'.symm)
    simp [shiftMatrix, hl']
  · simp

theorem shiftMatrix_mul_apply_zero {h : ℕ} (P : Matrix (Fin h) (Fin h) K) (h0 : 0 < h)
    (j : Fin h) : (shiftMatrix (K := K) h * P) ⟨0, h0⟩ j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [shiftMatrix]

theorem eq_zero_of_commute_shiftMatrix {h : ℕ} {P : Matrix (Fin h) (Fin h) K}
    (hP : P * shiftMatrix h = shiftMatrix h * P) :
    ∀ (a b : ℕ) (ha : a < h) (hb : b < h), a < b → P ⟨a, ha⟩ ⟨b, hb⟩ = 0 := by
  intro a
  induction a with
  | zero =>
    intro b ha hb hab
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have e := congrFun (congrFun hP ⟨0, ha⟩) ⟨c, by omega⟩
    rw [mul_shiftMatrix_apply P _ c hb, shiftMatrix_mul_apply_zero] at e
    exact e
  | succ a ih =>
    intro b ha hb hab
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have e := congrFun (congrFun hP ⟨a + 1, ha⟩) ⟨c, by omega⟩
    rw [mul_shiftMatrix_apply P _ c hb, shiftMatrix_mul_apply_succ P a ha] at e
    exact e.trans (ih c (by omega) (by omega) (by omega))

theorem diag_eq_of_commute_shiftMatrix {h : ℕ} {P : Matrix (Fin h) (Fin h) K}
    (hP : P * shiftMatrix h = shiftMatrix h * P) (h0 : 0 < h) :
    ∀ (a : ℕ) (ha : a < h), P ⟨a, ha⟩ ⟨a, ha⟩ = P ⟨0, h0⟩ ⟨0, h0⟩ := by
  intro a
  induction a with
  | zero => intro ha; rfl
  | succ a ih =>
    intro ha
    have e := congrFun (congrFun hP ⟨a + 1, ha⟩) ⟨a, by omega⟩
    rw [mul_shiftMatrix_apply P _ a ha, shiftMatrix_mul_apply_succ P a ha] at e
    exact e.trans (ih (by omega))

theorem card_le_rank_sub_of_commute_shiftMatrix {h g : ℕ} (D P : Matrix (Fin h) (Fin h) K)
    (hD : ∀ i j, i ≠ j → D i j = 0) (hP : P * shiftMatrix h = shiftMatrix h * P) (h0 : 0 < h)
    (f : Fin g → Fin h) (hf : StrictMono f)
    (hdiag : ∀ a, D (f a) (f a) - P ⟨0, h0⟩ ⟨0, h0⟩ ≠ 0) : g ≤ (D - P).rank := by
  classical
  have hlow : ((D - P).submatrix f f).IsLowerTriangular := by
    intro a b hab
    have hab' : a < b := by simpa using hab
    have hfab : f a < f b := hf hab'
    have hne : f a ≠ f b := ne_of_lt hfab
    rw [submatrix_apply, Matrix.sub_apply, hD _ _ hne]
    have e : P (f a) (f b) = 0 := eq_zero_of_commute_shiftMatrix hP _ _ (f a).2 (f b).2 hfab
    rw [e, sub_zero]
  have hdet : ((D - P).submatrix f f).det ≠ 0 := by
    rw [hlow.det_ne_zero_iff]
    intro a
    rw [diag_apply, submatrix_apply, Matrix.sub_apply]
    have e : P (f a) (f a) = P ⟨0, h0⟩ ⟨0, h0⟩ := diag_eq_of_commute_shiftMatrix hP h0 _ (f a).2
    rw [e]
    exact hdiag a
  have h₁ := rank_of_det_ne_zero hdet
  rw [Fintype.card_fin] at h₁
  rw [← h₁]
  exact rank_submatrix_le _ _ _

theorem square_zero_commutant_distance : Statements.SquareZeroCommutantDistance.{u} := by
  intro K _ n hn h4
  classical
  obtain ⟨g, rfl⟩ := h4
  have hg : 0 < g := by omega
  let J : Matrix (Fin (2 * g)) (Fin (2 * g)) K := shiftMatrix (2 * g)
  let D : Matrix (Fin (2 * g)) (Fin (2 * g)) K :=
    diagonal fun i => if g ≤ (i : ℕ) then 1 else 0
  let y : Matrix (Fin (2 * g) ⊕ Fin (2 * g)) (Fin (2 * g) ⊕ Fin (2 * g)) K := fromBlocks 0 0 1 0
  let z : Matrix (Fin (2 * g) ⊕ Fin (2 * g)) (Fin (2 * g) ⊕ Fin (2 * g)) K := fromBlocks 0 0 J 0
  let X : Matrix (Fin (2 * g) ⊕ Fin (2 * g)) (Fin (2 * g) ⊕ Fin (2 * g)) K := fromBlocks D 0 0 D
  let e : Fin (2 * g) ⊕ Fin (2 * g) ≃ Fin (4 * g) :=
    finSumFinEquiv.trans (finCongr (by omega))
  obtain ⟨Φ, hrank⟩ : ∃ Φ : Matrix (Fin (2 * g) ⊕ Fin (2 * g)) (Fin (2 * g) ⊕ Fin (2 * g)) K ≃ₐ[K]
      Matrix (Fin (4 * g)) (Fin (4 * g)) K, ∀ M, (Φ M).rank = M.rank :=
    ⟨reindexAlgEquiv K K e, fun M => by rw [coe_reindexAlgEquiv, rank_reindex]⟩
  have hyz : y * z = 0 := by simp [y, z, fromBlocks_multiply]
  have hzy : z * y = 0 := by simp [y, z, fromBlocks_multiply]
  have hyy : y * y = 0 := by simp [y, fromBlocks_multiply]
  have hzz : z * z = 0 := by simp [z, fromBlocks_multiply]
  have hXy : X * y = y * X := by simp [X, y, fromBlocks_multiply]
  have hentry : ∀ i j : Fin (2 * g), (D * J - J * D) i j =
      if (i : ℕ) = g ∧ (j : ℕ) + 1 = g then 1 else 0 := by
    intro i j
    simp only [Matrix.sub_apply, D, J, diagonal_mul, mul_diagonal, shiftMatrix, of_apply]
    split_ifs <;> first | omega | norm_num
  have hcomm : X * z - z * X = vecMulVec (Pi.single (Sum.inr ⟨g, by omega⟩) 1)
      (Pi.single (Sum.inl ⟨g - 1, by omega⟩) 1) := by
    have h₁ : X * z - z * X = fromBlocks 0 0 (D * J - J * D) 0 := by
      simp only [X, z, fromBlocks_multiply]
      ext a b
      rcases a with i | i <;> rcases b with j | j <;> simp
    rw [h₁]
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp [vecMulVec_apply]
    · simp [vecMulVec_apply]
    · rw [fromBlocks_apply₂₁, hentry, vecMulVec_apply, Pi.single_apply, Pi.single_apply]
      simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · simp [vecMulVec_apply]
  have hrank1 : (X * z - z * X).rank = 1 := by
    refine le_antisymm (by rw [hcomm]; exact rank_vecMulVec_le _ _) ?_
    have h₁ : (X * z - z * X).submatrix (fun _ : Fin 1 => Sum.inr ⟨g, by omega⟩)
        (fun _ : Fin 1 => Sum.inl ⟨g - 1, by omega⟩) = 1 := by
      rw [hcomm]
      ext a b
      fin_cases a
      fin_cases b
      simp [vecMulVec_apply]
    have h₂ := rank_submatrix_le (X * z - z * X) (fun _ : Fin 1 => Sum.inr ⟨g, by omega⟩)
      (fun _ : Fin 1 => Sum.inl ⟨g - 1, by omega⟩)
    rw [h₁, rank_one, Fintype.card_fin] at h₂
    exact h₂
  refine ⟨Φ y, Φ z, Φ X, ?_, ?_, ?_, ?_, ?_, ?_, fun X' h₁ h₂ => ?_⟩
  · rw [← map_mul, ← map_mul, hyz, hzy]
  · rw [← map_mul, hyy, map_zero]
  · rw [← map_mul, hyz, map_zero]
  · rw [← map_mul, hzz, map_zero]
  · rw [← map_mul, ← map_mul, hXy]
  · rw [← map_mul, ← map_mul, ← map_sub, hrank, hrank1]
  · obtain ⟨Y, rfl⟩ := Φ.surjective X'
    rw [← map_mul, ← map_mul] at h₁ h₂
    have hY₁ := congrArg toBlocks₂₁ (Φ.injective h₁)
    have hY₂ := congrArg toBlocks₂₁ (Φ.injective h₂)
    rw [← fromBlocks_toBlocks Y] at hY₁ hY₂
    simp only [y, z, fromBlocks_multiply, toBlocks_fromBlocks₂₁, mul_zero, zero_mul, mul_one,
      one_mul, add_zero, zero_add] at hY₁ hY₂
    rw [hY₁] at hY₂
    have hP : Y.toBlocks₁₁ * J = J * Y.toBlocks₁₁ := hY₂
    have hD : ∀ i j, i ≠ j → D i j = 0 := fun i j hij => diagonal_apply_ne _ hij
    have h0 : 0 < 2 * g := by omega
    have hsub : (D - Y.toBlocks₁₁).rank ≤ (Φ X - Φ Y).rank := by
      rw [← map_sub, hrank]
      have e : D - Y.toBlocks₁₁ = (X - Y).submatrix Sum.inl Sum.inl := by
        ext i j
        simp [X, toBlocks₁₁]
      rw [e]
      exact rank_submatrix_le _ _ _
    have hle : g ≤ (D - Y.toBlocks₁₁).rank := by
      by_cases hc : Y.toBlocks₁₁ ⟨0, h0⟩ ⟨0, h0⟩ = 0
      · refine card_le_rank_sub_of_commute_shiftMatrix D _ hD hP h0
          (fun a => ⟨g + a, by omega⟩) (fun a b hab => ?_) fun a => ?_
        · show g + (a : ℕ) < g + (b : ℕ)
          have : (a : ℕ) < b := hab
          omega
        · rw [hc, sub_zero]
          simp [D]
      · refine card_le_rank_sub_of_commute_shiftMatrix D _ hD hP h0
          (fun a => ⟨a, by omega⟩) (fun a b hab => hab) fun a => ?_
        have ha : ¬ g ≤ (a : ℕ) := by omega
        simp [D, ha, hc]
    omega

end B0134
