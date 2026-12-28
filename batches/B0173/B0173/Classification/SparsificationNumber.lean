module

public import B0173.Qubit.PairOperator

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

theorem supportCount_le (w : Matrix (Fin n) (Fin n) ℝ) : supportCount w ≤ n * n := by
  unfold supportCount
  exact (card_filter_le _ _).trans (by simp)

theorem minSparsifierSize_le (M : TwoQubitMatrix) (ε : ℝ) (w : Matrix (Fin n) (Fin n) ℝ) :
    minSparsifierSize M ε w ≤ n * n := by
  unfold minSparsifierSize
  by_cases h : {k | ∃ w', IsSparsifier M ε w w' ∧ supportCount w' = k}.Nonempty
  · obtain ⟨k, w', hw', rfl⟩ := h
    refine (Nat.sInf_le ?_).trans (supportCount_le w')
    exact ⟨w', hw', rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 h, Nat.sInf_empty]
    exact Nat.zero_le _

theorem bddAbove_minSparsifierSize (M : TwoQubitMatrix) (n : ℕ) (ε : ℝ) :
    BddAbove {k | ∃ w : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w i j) ∧
      minSparsifierSize M ε w = k} := by
  refine ⟨n * n, ?_⟩
  rintro k ⟨w, _, rfl⟩
  exact minSparsifierSize_le M ε w

theorem isSparsifier_self {M : TwoQubitMatrix} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) : IsSparsifier M ε w w := by
  have hH := (posSemidef_hamiltonian hM hw).smul (Complex.zero_le_real.2 hε)
  refine ⟨hw, fun _ _ _ h => h, ?_, ?_⟩
  · have h1 : hamiltonian M w - ((1 - ε : ℝ) : ℂ) • hamiltonian M w =
        ((ε : ℝ) : ℂ) • hamiltonian M w := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, sub_sub_cancel]
    rw [h1]
    exact hH
  · have h1 : ((1 + ε : ℝ) : ℂ) • hamiltonian M w - hamiltonian M w =
        ((ε : ℝ) : ℂ) • hamiltonian M w := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul, add_sub_cancel_left]
    rw [h1]
    exact hH

theorem le_sparsificationNumber {M : TwoQubitMatrix} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) {m : ℕ}
    (h : ∀ w', IsSparsifier M ε w w' → m ≤ supportCount w') :
    m ≤ sparsificationNumber M n ε := by
  have h1 : m ≤ minSparsifierSize M ε w := by
    refine le_csInf ⟨supportCount w, w, isSparsifier_self hM hε hw, rfl⟩ ?_
    rintro k ⟨w', hw', rfl⟩
    exact h w' hw'
  have h2 : minSparsifierSize M ε w ≤ sparsificationNumber M n ε :=
    le_csSup (bddAbove_minSparsifierSize M n ε) ⟨w, hw, rfl⟩
  exact h1.trans h2

theorem sparsifier_bounds {M : TwoQubitMatrix} {ε : ℝ} {w w' : Matrix (Fin n) (Fin n) ℝ}
    (h : IsSparsifier M ε w w') (ψ : (Fin n → Fin 2) → ℂ) {x x' : ℝ}
    (hx : star ψ ⬝ᵥ (hamiltonian M w *ᵥ ψ) = x)
    (hx' : star ψ ⬝ᵥ (hamiltonian M w' *ᵥ ψ) = x') :
    (1 - ε) * x ≤ x' ∧ x' ≤ (1 + ε) * x := by
  have h1 := h.2.2.1.dotProduct_mulVec_nonneg ψ
  have h2 := h.2.2.2.dotProduct_mulVec_nonneg ψ
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hx, hx', smul_eq_mul] at h1 h2
  have e1 : ((x' - (1 - ε) * x : ℝ) : ℂ) = (x' : ℂ) - ((1 - ε : ℝ) : ℂ) * (x : ℂ) := by
    push_cast
    ring
  have e2 : (((1 + ε) * x - x' : ℝ) : ℂ) = ((1 + ε : ℝ) : ℂ) * (x : ℂ) - (x' : ℂ) := by
    push_cast
    ring
  rw [← e1, Complex.zero_le_real] at h1
  rw [← e2, Complex.zero_le_real] at h2
  constructor <;> linarith

theorem mul_sub_half_eq (n : ℕ) : n / 2 * (n - n / 2) = n ^ 2 / 4 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : 2 * k / 2 = k := by omega
    have h2 : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [h1, h2, Nat.mul_div_cancel_left _ (by norm_num)]
    congr 1
    omega
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    rw [h1, h2]
    have h3 : (4 * (k * k + k) + 1) / 4 = k * k + k := by omega
    rw [h3, show 2 * k + 1 - k = k + 1 by omega]
    ring

end

end B0173
