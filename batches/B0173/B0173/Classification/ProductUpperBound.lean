module

public import B0173.Classification.SparsificationNumber
public import B0173.Qubit.RowOperator
public import B0173.Matrix.ExtremeEigenvalues

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

theorem posSemidef_sum_siteOperator_mul {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef)
    {X : Fin n → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hX : ∀ i, (X i).PosSemidef)
    (hc : ∀ i, CommutesAtSite i (X i)) : (∑ i, siteOperator P i * X i).PosSemidef :=
  posSemidef_sum _ fun i _ => posSemidef_siteOperator_mul hP i (hX i) (hc i)

theorem posSemidef_siteOperator_sub_smul_one {B : Matrix (Fin 2) (Fin 2) ℂ} {r : ℝ}
    (h : (B - (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef) (j : Fin n) :
    (siteOperator B j - (r : ℂ) • 1).PosSemidef := by
  rw [← siteOperator_one j, ← siteOperator_smul, ← siteOperator_sub]
  exact posSemidef_siteOperator h j

theorem posSemidef_smul_one_sub_siteOperator {B : Matrix (Fin 2) (Fin 2) ℂ} {r : ℝ}
    (h : ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B).PosSemidef) (j : Fin n) :
    ((r : ℂ) • 1 - siteOperator B j).PosSemidef := by
  rw [← siteOperator_one j, ← siteOperator_smul, ← siteOperator_sub]
  exact posSemidef_siteOperator h j

theorem posSemidef_rowOperator_sub_smul_one {B : Matrix (Fin 2) (Fin 2) ℂ} {r : ℝ}
    (h : (B - (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef) (i : Fin n)
    {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) :
    (rowOperator B i v - ((r * rowWeight i v : ℝ) : ℂ) • 1).PosSemidef := by
  rw [← rowOperator_smul_one, ← rowOperator_sub]
  exact posSemidef_rowOperator h i hv

theorem posSemidef_smul_one_sub_rowOperator {B : Matrix (Fin 2) (Fin 2) ℂ} {r : ℝ}
    (h : ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B).PosSemidef) (i : Fin n)
    {v : Fin n → ℝ} (hv : ∀ j, 0 ≤ v j) :
    (((r * rowWeight i v : ℝ) : ℂ) • 1 - rowOperator B i v).PosSemidef := by
  rw [← rowOperator_smul_one, ← rowOperator_sub]
  exact posSemidef_rowOperator h i hv

theorem exists_rowSelection (w : Matrix (Fin n) (Fin n) ℝ) :
    ∃ s : Fin n → Fin n, ∀ i, 0 < rowWeight i (w i) → i ≠ s i ∧ 0 < w i (s i) := by
  have h : ∀ i, ∃ j, 0 < rowWeight i (w i) → i ≠ j ∧ 0 < w i j := by
    intro i
    by_cases hi : 0 < rowWeight i (w i)
    · by_contra h
      push Not at h
      have h0 : rowWeight i (w i) ≤ 0 :=
        sum_nonpos fun j _ => by
          split_ifs with hij
          · exact (h j).2 hij
          · exact le_rfl
      linarith
    · exact ⟨i, fun h => absurd h hi⟩
  choose s hs using h
  exact ⟨s, hs⟩

def rowSelectionWeight (w : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → Fin n) (τ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j = s i ∧ 0 < rowWeight i (w i) then τ * rowWeight i (w i) else 0

theorem rowOperator_rowSelectionWeight (B : Matrix (Fin 2) (Fin 2) ℂ)
    (w : Matrix (Fin n) (Fin n) ℝ) {s : Fin n → Fin n}
    (hs : ∀ i, 0 < rowWeight i (w i) → i ≠ s i ∧ 0 < w i (s i)) (τ : ℝ) (i : Fin n) :
    rowOperator B i (rowSelectionWeight w s τ i) =
      if 0 < rowWeight i (w i) then ((τ * rowWeight i (w i) : ℝ) : ℂ) • siteOperator B (s i)
        else 0 := by
  split_ifs with hi
  · have e : rowSelectionWeight w s τ i =
        fun j => if j = s i then τ * rowWeight i (w i) else 0 := by
      funext j
      unfold rowSelectionWeight
      by_cases hj : j = s i
      · rw [ite_eq_left ⟨hj, hi⟩, ite_eq_left hj]
      · rw [ite_eq_right (fun h => hj h.1), ite_eq_right hj]
    rw [e, rowOperator_single B (hs i hi).1]
  · refine rowOperator_eq_zero i fun j _ => ?_
    unfold rowSelectionWeight
    rw [ite_eq_right (fun h => hi h.2)]

theorem supportCount_rowSelectionWeight_le (w : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → Fin n)
    (τ : ℝ) : supportCount (rowSelectionWeight w s τ) ≤ n := by
  unfold supportCount
  calc _ ≤ (univ.image fun i => (i, s i)).card := by
        refine card_le_card fun e he => ?_
        rw [mem_filter] at he
        rw [mem_image]
        refine ⟨e.1, mem_univ _, ?_⟩
        have h1 : e.2 = s e.1 := by
          by_contra h
          apply he.2.2
          unfold rowSelectionWeight
          rw [ite_eq_right (fun h' => h h'.1)]
        rw [← h1]
    _ ≤ (univ : Finset (Fin n)).card := card_image_le
    _ = n := by simp

theorem isSparsifier_rowSelectionWeight {P B : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hD : (1 - ε) * maxEigenvalue B ^ 2 - (1 + ε) * minEigenvalue B ^ 2 ≤ 0)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) {s : Fin n → Fin n}
    (hs : ∀ i, 0 < rowWeight i (w i) → i ≠ s i ∧ 0 < w i (s i)) :
    IsSparsifier (P ⊗ₖ B) ε w
      (rowSelectionWeight w s ((1 - ε) * maxEigenvalue B / minEigenvalue B)) := by
  set α := minEigenvalue B with hα
  set β := maxEigenvalue B with hβ
  have hα0 : 0 < α := minEigenvalue_pos hB
  have hβα : α ≤ β := minEigenvalue_le_maxEigenvalue hB.1
  set τ := (1 - ε) * β / α with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (mul_nonneg (by linarith) (hα0.le.trans hβα)) hα0.le
  have hτα : τ * α = (1 - ε) * β := by rw [hτ, div_mul_cancel₀ _ hα0.ne']
  have hτβ : τ * β ≤ (1 + ε) * α := by
    rw [hτ, div_mul_eq_mul_div, div_le_iff₀ hα0]
    nlinarith
  have hBlow := posSemidef_sub_minEigenvalue hB.1
  have hBup := posSemidef_maxEigenvalue_sub hB.1
  have hrow := rowOperator_rowSelectionWeight B w hs τ
  have hcomm : ∀ i (c d : ℂ), CommutesAtSite i
      (c • rowOperator B i (rowSelectionWeight w s τ i) + d • rowOperator B i (w i)) :=
    fun i c d => ((commutesAtSite_rowOperator B i _).smul c).add
      ((commutesAtSite_rowOperator B i _).smul d)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    unfold rowSelectionWeight
    split_ifs with h
    · exact mul_nonneg hτ0 h.2.le
    · exact le_rfl
  · intro i j _ hwij
    unfold rowSelectionWeight
    rw [ite_eq_right]
    rintro ⟨rfl, hi⟩
    exact (hs i hi).2.ne' hwij
  · have e : hamiltonian (P ⊗ₖ B) (rowSelectionWeight w s τ) -
        ((1 - ε : ℝ) : ℂ) • hamiltonian (P ⊗ₖ B) w =
        ∑ i, siteOperator P i * ((1 : ℂ) • rowOperator B i (rowSelectionWeight w s τ i) +
          (-((1 - ε : ℝ) : ℂ)) • rowOperator B i (w i)) := by
      rw [hamiltonian_kronecker_eq_sum, hamiltonian_kronecker_eq_sum, smul_sum,
        ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [one_smul, neg_smul, ← sub_eq_add_neg, mul_sub, mul_smul_comm]
    rw [e]
    refine posSemidef_sum_siteOperator_mul hP (fun i => ?_) (fun i => hcomm i _ _)
    rw [one_smul, neg_smul, ← sub_eq_add_neg, hrow i]
    split_ifs with hi
    · set W := rowWeight i (w i) with hW
      have hW0 : 0 ≤ W := rowWeight_nonneg i (hw i)
      have hX := posSemidef_siteOperator_sub_smul_one hBlow (s i)
      have hY := posSemidef_smul_one_sub_rowOperator hBup i (hw i)
      have e2 : ((τ * W : ℝ) : ℂ) • siteOperator B (s i) -
          ((1 - ε : ℝ) : ℂ) • rowOperator B i (w i) =
          ((τ * W : ℝ) : ℂ) • (siteOperator B (s i) - (α : ℂ) • 1) +
            ((1 - ε : ℝ) : ℂ) • (((β * W : ℝ) : ℂ) • 1 - rowOperator B i (w i)) := by
        have hc : ((τ * W : ℝ) : ℂ) * (α : ℂ) = ((1 - ε : ℝ) : ℂ) * ((β * W : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          rw [mul_comm τ, mul_assoc, hτα]
          ring
        rw [smul_sub, smul_sub, smul_smul, smul_smul, hc]
        abel
      rw [e2]
      exact (hX.smul (Complex.zero_le_real.2 (mul_nonneg hτ0 hW0))).add
        (hY.smul (Complex.zero_le_real.2 (by linarith)))
    · have h0 : rowOperator B i (w i) = 0 := by
        refine rowOperator_eq_zero i fun j hij => ?_
        have h1 : rowWeight i (w i) = 0 := le_antisymm (not_lt.1 hi) (rowWeight_nonneg i (hw i))
        have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => by
          split_ifs
          · exact hw i j
          · exact le_rfl).1 h1 j (mem_univ j)
        rwa [ite_eq_left hij] at h2
      rw [h0, smul_zero, sub_zero]
      exact PosSemidef.zero
  · have e : ((1 + ε : ℝ) : ℂ) • hamiltonian (P ⊗ₖ B) w -
        hamiltonian (P ⊗ₖ B) (rowSelectionWeight w s τ) =
        ∑ i, siteOperator P i * ((-1 : ℂ) • rowOperator B i (rowSelectionWeight w s τ i) +
          ((1 + ε : ℝ) : ℂ) • rowOperator B i (w i)) := by
      rw [hamiltonian_kronecker_eq_sum, hamiltonian_kronecker_eq_sum, smul_sum,
        ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [neg_smul, one_smul, neg_add_eq_sub, mul_sub, mul_smul_comm]
    rw [e]
    refine posSemidef_sum_siteOperator_mul hP (fun i => ?_) (fun i => hcomm i _ _)
    rw [neg_smul, one_smul, neg_add_eq_sub, hrow i]
    split_ifs with hi
    · set W := rowWeight i (w i) with hW
      have hW0 : 0 ≤ W := rowWeight_nonneg i (hw i)
      have hX := posSemidef_rowOperator_sub_smul_one hBlow i (hw i)
      have hY := posSemidef_smul_one_sub_siteOperator hBup (s i)
      have hc0 : 0 ≤ (1 + ε) * α * W - τ * W * β := by
        have : τ * W * β = τ * β * W := by ring
        rw [this, ← sub_mul]
        exact mul_nonneg (by linarith) hW0
      have e2 : ((1 + ε : ℝ) : ℂ) • rowOperator B i (w i) -
          ((τ * W : ℝ) : ℂ) • siteOperator B (s i) =
          ((1 + ε : ℝ) : ℂ) • (rowOperator B i (w i) - ((α * W : ℝ) : ℂ) • 1) +
            ((τ * W : ℝ) : ℂ) • ((β : ℂ) • 1 - siteOperator B (s i)) +
            (((1 + ε) * α * W - τ * W * β : ℝ) : ℂ) • 1 := by
        rw [smul_sub, smul_sub, smul_smul, smul_smul, Complex.ofReal_sub, sub_smul,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc (1 + ε) α W]
        abel
      rw [e2]
      exact ((hX.smul (Complex.zero_le_real.2 (by linarith))).add
        (hY.smul (Complex.zero_le_real.2 (mul_nonneg hτ0 hW0)))).add
        (PosSemidef.one.smul (Complex.zero_le_real.2 hc0))
    · have h0 : rowOperator B i (w i) = 0 := by
        refine rowOperator_eq_zero i fun j hij => ?_
        have h1 : rowWeight i (w i) = 0 := le_antisymm (not_lt.1 hi) (rowWeight_nonneg i (hw i))
        have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => by
          split_ifs
          · exact hw i j
          · exact le_rfl).1 h1 j (mem_univ j)
        rwa [ite_eq_left hij] at h2
      rw [h0, smul_zero, sub_zero]
      exact PosSemidef.zero

theorem sparsificationNumber_kronecker_le {P B : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hD : (1 - ε) * maxEigenvalue B ^ 2 - (1 + ε) * minEigenvalue B ^ 2 ≤ 0) :
    sparsificationNumber (P ⊗ₖ B) n ε ≤ n := by
  unfold sparsificationNumber
  refine csSup_le ⟨minSparsifierSize (P ⊗ₖ B) ε 0, 0, fun _ _ => le_rfl, rfl⟩ ?_
  rintro k ⟨w, hw, rfl⟩
  obtain ⟨s, hs⟩ := exists_rowSelection w
  refine (Nat.sInf_le ?_).trans (supportCount_rowSelectionWeight_le w s
    ((1 - ε) * maxEigenvalue B / minEigenvalue B))
  exact ⟨_, isSparsifier_rowSelectionWeight hP hB hε hε1 hD hw hs, rfl⟩

theorem supportCount_le_mul_pred (w : Matrix (Fin n) (Fin n) ℝ) :
    supportCount w ≤ n * (n - 1) := by
  unfold supportCount
  calc _ ≤ (univ : Finset (Fin n)).offDiag.card := card_le_card fun e he => by
          rw [mem_filter] at he
          rw [mem_offDiag]
          exact ⟨mem_univ _, mem_univ _, he.2.1⟩
    _ = n * (n - 1) := by rw [offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]

theorem sparsificationNumber_le_mul_pred (M : TwoQubitMatrix) (n : ℕ) (ε : ℝ) :
    sparsificationNumber M n ε ≤ n * (n - 1) := by
  unfold sparsificationNumber
  refine csSup_le ⟨minSparsifierSize M ε 0, 0, fun _ _ => le_rfl, rfl⟩ ?_
  rintro k ⟨w, -, rfl⟩
  unfold minSparsifierSize
  by_cases h : {k | ∃ w', IsSparsifier M ε w w' ∧ supportCount w' = k}.Nonempty
  · obtain ⟨k, w', hw', rfl⟩ := h
    refine (Nat.sInf_le ?_).trans (supportCount_le_mul_pred w')
    exact ⟨w', hw', rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 h, Nat.sInf_empty]
    exact Nat.zero_le _

end

end B0173
