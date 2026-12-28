module

public import B0173.Qubit.PairOperator

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

theorem totalWeight_nonneg {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    0 ≤ totalWeight w :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split_ifs
    · exact hw i j
    · exact le_rfl

theorem pairOperator_add (A C : TwoQubitMatrix) (i j : Fin n) :
    pairOperator (A + C) i j = pairOperator A i j + pairOperator C i j := by
  funext c c'
  simp only [pairOperator, Matrix.add_apply]
  split_ifs <;> simp

theorem pairOperator_sub (A C : TwoQubitMatrix) (i j : Fin n) :
    pairOperator (A - C) i j = pairOperator A i j - pairOperator C i j := by
  funext c c'
  simp only [pairOperator, Matrix.sub_apply]
  split_ifs <;> simp

theorem pairOperator_smul (r : ℂ) (A : TwoQubitMatrix) (i j : Fin n) :
    pairOperator (r • A) i j = r • pairOperator A i j := by
  funext c c'
  simp only [pairOperator, Matrix.smul_apply]
  split_ifs <;> simp

theorem pairOperator_one {i j : Fin n} (_hij : i ≠ j) :
    pairOperator (1 : TwoQubitMatrix) i j = 1 := by
  funext c c'
  simp only [pairOperator, Matrix.one_apply]
  by_cases h : ∀ k, k ≠ i → k ≠ j → c k = c' k
  · rw [ite_eq_left h]
    by_cases hc : c = c'
    · rw [ite_eq_left hc, ite_eq_left (by rw [hc])]
    · rw [ite_eq_right hc, ite_eq_right]
      intro h'
      apply hc
      funext k
      by_cases hki : k = i
      · rw [hki]
        exact (Prod.mk.inj h').1
      · by_cases hkj : k = j
        · rw [hkj]
          exact (Prod.mk.inj h').2
        · exact h k hki hkj
  · have hc : c ≠ c' := by
      rintro rfl
      exact h fun _ _ _ => rfl
    rw [ite_eq_right h, ite_eq_right hc]

theorem hamiltonian_sub (A C : TwoQubitMatrix) (w : Matrix (Fin n) (Fin n) ℝ) :
    hamiltonian (A - C) w = hamiltonian A w - hamiltonian C w := by
  unfold hamiltonian
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [pairOperator_sub, smul_sub]
  · rw [sub_zero]

theorem hamiltonian_smul_one (r : ℝ) (w : Matrix (Fin n) (Fin n) ℝ) :
    hamiltonian ((r : ℂ) • (1 : TwoQubitMatrix)) w = ((r * totalWeight w : ℝ) : ℂ) • 1 := by
  unfold hamiltonian totalWeight
  rw [mul_sum, Complex.ofReal_sum, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, Complex.ofReal_sum, sum_smul]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [pairOperator_smul, pairOperator_one hij, smul_smul, Complex.ofReal_mul,
      mul_comm (w i j : ℂ)]
  · simp

theorem hamiltonian_zero_weight (M : TwoQubitMatrix) :
    hamiltonian M (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  unfold hamiltonian
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split_ifs <;> simp

theorem posSemidef_hamiltonian_sub_smul_one {M : TwoQubitMatrix} {r : ℝ}
    (h : (M - (r : ℂ) • (1 : TwoQubitMatrix)).PosSemidef) {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, 0 ≤ w i j) :
    (hamiltonian M w - ((r * totalWeight w : ℝ) : ℂ) • 1).PosSemidef := by
  rw [← hamiltonian_smul_one, ← hamiltonian_sub]
  exact posSemidef_hamiltonian h hw

theorem posSemidef_smul_one_sub_hamiltonian {M : TwoQubitMatrix} {r : ℝ}
    (h : ((r : ℂ) • (1 : TwoQubitMatrix) - M).PosSemidef) {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, 0 ≤ w i j) :
    (((r * totalWeight w : ℝ) : ℂ) • 1 - hamiltonian M w).PosSemidef := by
  rw [← hamiltonian_smul_one, ← hamiltonian_sub]
  exact posSemidef_hamiltonian h hw

theorem posSemidef_pairOperator_sub_smul_one {M : TwoQubitMatrix} {r : ℝ}
    (h : (M - (r : ℂ) • (1 : TwoQubitMatrix)).PosSemidef) {i j : Fin n} (hij : i ≠ j) :
    (pairOperator M i j - (r : ℂ) • 1).PosSemidef := by
  rw [← pairOperator_one hij, ← pairOperator_smul, ← pairOperator_sub]
  exact posSemidef_pairOperator h i j

theorem posSemidef_smul_one_sub_pairOperator {M : TwoQubitMatrix} {r : ℝ}
    (h : ((r : ℂ) • (1 : TwoQubitMatrix) - M).PosSemidef) {i j : Fin n} (hij : i ≠ j) :
    ((r : ℂ) • 1 - pairOperator M i j).PosSemidef := by
  rw [← pairOperator_one hij, ← pairOperator_smul, ← pairOperator_sub]
  exact posSemidef_pairOperator h i j

theorem hamiltonian_singleWeight (M : TwoQubitMatrix) {i₀ j₀ : Fin n} (hij : i₀ ≠ j₀) (t : ℝ) :
    hamiltonian M (singleWeight i₀ j₀ t) = (t : ℂ) • pairOperator M i₀ j₀ := by
  unfold hamiltonian singleWeight
  rw [sum_eq_single i₀, sum_eq_single j₀]
  · rw [ite_eq_left hij, ite_eq_left ⟨rfl, rfl⟩]
  · intro j _ hj
    split_ifs with h1 h2
    · exact absurd h2.2 hj
    · simp
    · rfl
  · simp
  · intro i _ hi
    refine sum_eq_zero fun j _ => ?_
    split_ifs with h1 h2
    · exact absurd h2.1 hi
    · simp
    · rfl
  · simp

theorem supportCount_singleWeight_le (i₀ j₀ : Fin n) (t : ℝ) :
    supportCount (singleWeight i₀ j₀ t) ≤ 1 := by
  unfold supportCount
  refine card_le_one.2 fun a ha b hb => ?_
  have ha2 := (mem_filter.1 ha).2.2
  have hb2 := (mem_filter.1 hb).2.2
  unfold singleWeight at ha2 hb2
  have ha' : a.1 = i₀ ∧ a.2 = j₀ := by
    by_contra h
    exact ha2 (ite_eq_right h)
  have hb' : b.1 = i₀ ∧ b.2 = j₀ := by
    by_contra h
    exact hb2 (ite_eq_right h)
  exact Prod.ext (ha'.1.trans hb'.1.symm) (ha'.2.trans hb'.2.symm)

theorem supportCount_eq_zero_iff (w : Matrix (Fin n) (Fin n) ℝ) :
    supportCount w = 0 ↔ ∀ i j, i ≠ j → w i j = 0 := by
  unfold supportCount
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h i j hij
    by_contra h'
    exact h (mem_univ (i, j)) ⟨hij, h'⟩
  · intro h e _ he
    exact he.2 (h e.1 e.2 he.1)

theorem hamiltonian_eq_zero_of_offDiag {M : TwoQubitMatrix} {w : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, i ≠ j → w i j = 0) : hamiltonian M w = 0 := by
  unfold hamiltonian
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split_ifs with hij
  · rw [h i j hij]
    simp
  · rfl

theorem false_of_posSemidef_neg_smul_one {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
    {r : ℝ} (hr : 0 < r) (h : (-((r : ℂ) • (1 : Matrix m m ℂ))).PosSemidef) : False := by
  obtain ⟨k⟩ := ‹Nonempty m›
  have h1 := h.diag_nonneg (i := k)
  rw [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    ← Complex.ofReal_neg, Complex.zero_le_real] at h1
  linarith

end

end B0173
