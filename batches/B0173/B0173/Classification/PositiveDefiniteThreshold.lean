module

public import B0173.Classification.SparsificationNumber
public import B0173.Qubit.HamiltonianBounds
public import B0173.Matrix.ExtremeEigenvalues

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

theorem exists_pos_of_totalWeight_pos {w : Matrix (Fin n) (Fin n) ℝ}
    (h : 0 < totalWeight w) : ∃ i j, i ≠ j ∧ 0 < w i j := by
  by_contra h'
  push Not at h'
  have h0 : totalWeight w ≤ 0 :=
    sum_nonpos fun i _ => sum_nonpos fun j _ => by
      split_ifs with hij
      · exact h' i j hij
      · exact le_rfl
  linarith

theorem offDiag_eq_zero_of_totalWeight {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (h : totalWeight w = 0) : ∀ i j, i ≠ j → w i j = 0 := by
  intro i j hij
  have h1 : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ ∑ j, if i ≠ j then w i j else 0 :=
    fun i _ => sum_nonneg fun j _ => by
      split_ifs
      · exact hw i j
      · exact le_rfl
  have h2 := (sum_eq_zero_iff_of_nonneg h1).1 h i (mem_univ i)
  have h3 := (sum_eq_zero_iff_of_nonneg fun j _ => by
    split_ifs
    · exact hw i j
    · exact le_rfl).1 h2 j (mem_univ j)
  rwa [ite_eq_left hij] at h3

theorem isSparsifier_singleWeight_of_threshold_le {M : TwoQubitMatrix} (hM : M.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hD : (1 - ε) * maxEigenvalue M ^ 2 - (1 + ε) * minEigenvalue M ^ 2 ≤ 0)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀)
    (h₀ : 0 < w i₀ j₀) :
    IsSparsifier M ε w (singleWeight i₀ j₀
      ((1 - ε) * maxEigenvalue M / minEigenvalue M * totalWeight w)) := by
  set α := minEigenvalue M with hα
  set β := maxEigenvalue M with hβ
  set W := totalWeight w with hW
  have hα0 : 0 < α := minEigenvalue_pos hM
  have hW0 : 0 ≤ W := totalWeight_nonneg hw
  have hβα : α ≤ β := minEigenvalue_le_maxEigenvalue hM.1
  set τ := (1 - ε) * β / α with hτ
  have hτ0 : 0 ≤ τ := div_nonneg (mul_nonneg (by linarith) (hα0.le.trans hβα)) hα0.le
  have hτα : τ * α = (1 - ε) * β := by
    rw [hτ, div_mul_cancel₀ _ hα0.ne']
  have hτβ : τ * β ≤ (1 + ε) * α := by
    rw [hτ, div_mul_eq_mul_div, div_le_iff₀ hα0]
    nlinarith
  have hX := posSemidef_pairOperator_sub_smul_one (posSemidef_sub_minEigenvalue hM.1) hij
  have hY := posSemidef_maxEigenvalue_sub hM.1
  have hHlow := posSemidef_hamiltonian_sub_smul_one (posSemidef_sub_minEigenvalue hM.1) hw
  have hHup := posSemidef_smul_one_sub_hamiltonian (posSemidef_maxEigenvalue_sub hM.1) hw
  have hXu := posSemidef_smul_one_sub_pairOperator (posSemidef_maxEigenvalue_sub hM.1) hij
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    unfold singleWeight
    split_ifs
    · exact mul_nonneg hτ0 hW0
    · exact le_rfl
  · intro i j _ hwij
    unfold singleWeight
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h₀.ne' hwij
  · rw [hamiltonian_singleWeight M hij]
    have e : ((τ * W : ℝ) : ℂ) • pairOperator M i₀ j₀ - ((1 - ε : ℝ) : ℂ) • hamiltonian M w =
        ((τ * W : ℝ) : ℂ) • (pairOperator M i₀ j₀ - (α : ℂ) • 1) +
          ((1 - ε : ℝ) : ℂ) • (((β * W : ℝ) : ℂ) • 1 - hamiltonian M w) := by
      have hc : ((τ * W : ℝ) : ℂ) * (α : ℂ) = ((1 - ε : ℝ) : ℂ) * ((β * W : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        rw [mul_comm τ W, mul_assoc, hτα]
        ring
      rw [smul_sub, smul_sub, smul_smul, smul_smul, hc]
      abel
    rw [e]
    exact (hX.smul (Complex.zero_le_real.2 (mul_nonneg hτ0 hW0))).add
      (hHup.smul (Complex.zero_le_real.2 (by linarith)))
  · rw [hamiltonian_singleWeight M hij]
    have hc0 : 0 ≤ (1 + ε) * α * W - τ * W * β := by
      have : τ * W * β = τ * β * W := by ring
      rw [this, ← sub_mul]
      exact mul_nonneg (by linarith) hW0
    have e : ((1 + ε : ℝ) : ℂ) • hamiltonian M w - ((τ * W : ℝ) : ℂ) • pairOperator M i₀ j₀ =
        ((1 + ε : ℝ) : ℂ) • (hamiltonian M w - ((α * W : ℝ) : ℂ) • 1) +
          ((τ * W : ℝ) : ℂ) • ((β : ℂ) • 1 - pairOperator M i₀ j₀) +
          (((1 + ε) * α * W - τ * W * β : ℝ) : ℂ) • 1 := by
      rw [smul_sub, smul_sub, smul_smul, smul_smul, Complex.ofReal_sub, sub_smul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc (1 + ε) α W]
      abel
    rw [e]
    exact ((hHlow.smul (Complex.zero_le_real.2 (by linarith))).add
      (hXu.smul (Complex.zero_le_real.2 (mul_nonneg hτ0 hW0)))).add
      (PosSemidef.one.smul (Complex.zero_le_real.2 hc0))

theorem minSparsifierSize_le_one_of_threshold_le {M : TwoQubitMatrix} (hM : M.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hD : (1 - ε) * maxEigenvalue M ^ 2 - (1 + ε) * minEigenvalue M ^ 2 ≤ 0)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) : minSparsifierSize M ε w ≤ 1 := by
  rcases (totalWeight_nonneg hw).lt_or_eq with hW | hW
  · obtain ⟨i₀, j₀, hij, h₀⟩ := exists_pos_of_totalWeight_pos hW
    refine (Nat.sInf_le ?_).trans (supportCount_singleWeight_le i₀ j₀
      ((1 - ε) * maxEigenvalue M / minEigenvalue M * totalWeight w))
    exact ⟨_, isSparsifier_singleWeight_of_threshold_le hM hε hε1 hD hw hij h₀, rfl⟩
  · have h0 := offDiag_eq_zero_of_totalWeight hw hW.symm
    refine (Nat.sInf_le ?_).trans (Nat.zero_le 1)
    refine ⟨w, isSparsifier_self hM.posSemidef hε hw, ?_⟩
    exact (supportCount_eq_zero_iff w).2 h0

theorem one_le_supportCount_of_isSparsifier_posDef {M : TwoQubitMatrix} (hM : M.PosDef)
    {ε : ℝ} (hε1 : ε < 1) {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) {w' : Matrix (Fin n) (Fin n) ℝ}
    (hw' : IsSparsifier M ε (singleWeight i₀ j₀ 1) w') : 1 ≤ supportCount w' := by
  by_contra h
  have h0 : supportCount w' = 0 := by omega
  have h1 := hw'.2.2.1
  rw [hamiltonian_eq_zero_of_offDiag ((supportCount_eq_zero_iff w').1 h0),
    hamiltonian_singleWeight M hij, Complex.ofReal_one, one_smul, zero_sub] at h1
  have hX := posSemidef_pairOperator_sub_smul_one (posSemidef_sub_minEigenvalue hM.1) hij
  have h2 := h1.add (hX.smul (Complex.zero_le_real.2 (by linarith : (0 : ℝ) ≤ 1 - ε)))
  have e : -(((1 - ε : ℝ) : ℂ) • pairOperator M i₀ j₀) +
      ((1 - ε : ℝ) : ℂ) • (pairOperator M i₀ j₀ - (minEigenvalue M : ℂ) • 1) =
      -((((1 - ε) * minEigenvalue M : ℝ) : ℂ) •
        (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)) := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
    abel
  rw [e] at h2
  have : Nonempty (Fin n → Fin 2) := ⟨fun _ => 0⟩
  exact false_of_posSemidef_neg_smul_one
    (mul_pos (by linarith) (minEigenvalue_pos hM)) h2

theorem sparsificationNumber_le_of_forall {M : TwoQubitMatrix} {ε : ℝ} {m : ℕ}
    (h : ∀ w : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w i j) → minSparsifierSize M ε w ≤ m) :
    sparsificationNumber M n ε ≤ m := by
  unfold sparsificationNumber
  refine csSup_le ⟨minSparsifierSize M ε 0, 0, fun _ _ => le_rfl, rfl⟩ ?_
  rintro k ⟨w, hw, rfl⟩
  exact h w hw

theorem sparsificationNumber_eq_one_of_threshold_le {M : TwoQubitMatrix} (hM : M.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hD : (1 - ε) * maxEigenvalue M ^ 2 - (1 + ε) * minEigenvalue M ^ 2 ≤ 0) (hn : 2 ≤ n) :
    sparsificationNumber M n ε = 1 := by
  refine le_antisymm (sparsificationNumber_le_of_forall fun w hw =>
    minSparsifierSize_le_one_of_threshold_le hM hε hε1 hD hw) ?_
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  refine le_sparsificationNumber hM.posSemidef hε
    (w := singleWeight (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ 1) ?_
    fun w' hw' => one_le_supportCount_of_isSparsifier_posDef hM hε1 hij hw'
  intro i j
  unfold singleWeight
  split_ifs
  · exact zero_le_one
  · exact le_rfl

end

end B0173
