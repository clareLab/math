module

public import B0077.Entropy.PureState
public import B0077.States.Complement
public import B0122.Statements.Main

@[expose] public section

namespace B0122

open B0077 hiding ampliation Configuration
open Matrix

variable {k : ℕ} {Λ : Finset Site}

theorem mem_qubitsOn {X : Finset Site} {q : Qubit k Λ} : q ∈ qubitsOn k Λ X ↔ q.1.1 ∈ X := by
  simp [qubitsOn]

theorem a1Defect_nonneg (ψ : Configuration k Λ → ℂ) {B C D : Finset Site}
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    0 ≤ a1Defect ψ B C D := by
  have hSSA := vonNeumannEntropy_union_add_inter_le (D := fun _ => 2) (fun _ => two_pos) ψ
    (qubitsOn k Λ (B ∪ C)) (qubitsOn k Λ (C ∪ D))ᶜ
  have h1 : qubitsOn k Λ (B ∪ C) ∪ (qubitsOn k Λ (C ∪ D))ᶜ = (qubitsOn k Λ D)ᶜ := by
    ext q
    simp only [Finset.mem_union, Finset.mem_compl, mem_qubitsOn]
    constructor
    · rintro (h | h) hD
      · rcases h with h | h
        · exact Finset.disjoint_left.mp hBD h hD
        · exact Finset.disjoint_left.mp hCD h hD
      · exact h (Or.inr hD)
    · intro hD
      by_cases hC : q.1.1 ∈ C
      · exact Or.inl (Or.inr hC)
      · exact Or.inr fun h => h.elim hC hD
  have h2 : qubitsOn k Λ (B ∪ C) ∩ (qubitsOn k Λ (C ∪ D))ᶜ = qubitsOn k Λ B := by
    ext q
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, mem_qubitsOn]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd (Or.inl h) h'
    · intro hB
      refine ⟨Or.inl hB, fun h => h.elim (Finset.disjoint_left.mp hBC hB)
        (Finset.disjoint_left.mp hBD hB)⟩
  rw [h1, h2, vonNeumannEntropy_reducedState_compl, vonNeumannEntropy_reducedState_compl] at hSSA
  unfold a1Defect siteEntropy siteReducedState
  linarith

theorem a1Defect_eq_zero_of_cover (ψ : Configuration k Λ → ℂ) {B C D : Finset Site}
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hcover : Λ \ (B ∪ C ∪ D) = ∅) :
    a1Defect ψ B C D = 0 := by
  have hq : ∀ q : Qubit k Λ, q.1.1 ∈ B ∨ q.1.1 ∈ C ∨ q.1.1 ∈ D := by
    intro q
    by_contra h
    have hm : q.1.1 ∈ Λ \ (B ∪ C ∪ D) := by
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨q.1.2, by tauto⟩
    rw [hcover] at hm
    exact Finset.notMem_empty _ hm
  have h1 : qubitsOn k Λ (C ∪ D) = (qubitsOn k Λ B)ᶜ := by
    ext q
    simp only [Finset.mem_union, Finset.mem_compl, mem_qubitsOn]
    constructor
    · rintro (h | h) hB
      · exact Finset.disjoint_left.mp hBC hB h
      · exact Finset.disjoint_left.mp hBD hB h
    · intro hB
      rcases hq q with h | h | h
      · exact absurd h hB
      · exact Or.inl h
      · exact Or.inr h
  have h2 : qubitsOn k Λ (B ∪ C) = (qubitsOn k Λ D)ᶜ := by
    ext q
    simp only [Finset.mem_union, Finset.mem_compl, mem_qubitsOn]
    constructor
    · rintro (h | h) hD
      · exact Finset.disjoint_left.mp hBD h hD
      · exact Finset.disjoint_left.mp hCD h hD
    · intro hD
      rcases hq q with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hD
  unfold a1Defect siteEntropy siteReducedState
  rw [h1, h2, vonNeumannEntropy_reducedState_compl, vonNeumannEntropy_reducedState_compl]
  ring

theorem a1Defect_eq_zero_of_empty (ψ : Configuration k Λ → ℂ) (B D : Finset Site) :
    a1Defect ψ B ∅ D = 0 := by
  unfold a1Defect
  rw [Finset.union_empty, Finset.empty_union]
  ring

theorem eigenvalue_sq_eq {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) {c : ℝ} (h : ρ * ρ = (c : ℂ) • ρ) (j : n) :
    hρ.eigenvalues j * hρ.eigenvalues j = c * hρ.eigenvalues j := by
  set v : n → ℂ := ⇑(hρ.eigenvectorBasis j) with hv
  have hev : ρ *ᵥ v = ((hρ.eigenvalues j : ℝ) : ℂ) • v := by
    rw [hv, hρ.mulVec_eigenvectorBasis j]
    ext i
    simp [Complex.real_smul]
  have hne : v ≠ 0 := by
    intro h0
    have h1 := (hρ.eigenvectorBasis).orthonormal.1 j
    have h2 : (hρ.eigenvectorBasis j).ofLp = 0 := h0
    have h3 : hρ.eigenvectorBasis j = 0 := by simpa using h2
    rw [h3, norm_zero] at h1
    exact zero_ne_one h1
  have e1 : (ρ * ρ) *ᵥ v = ((hρ.eigenvalues j * hρ.eigenvalues j : ℝ) : ℂ) • v := by
    rw [← mulVec_mulVec, hev, mulVec_smul, hev, smul_smul]
    push_cast
    rfl
  have e2 : (ρ * ρ) *ᵥ v = ((c * hρ.eigenvalues j : ℝ) : ℂ) • v := by
    rw [h, smul_mulVec, hev, smul_smul]
    push_cast
    rfl
  rw [e1] at e2
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have := congrFun e2 i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact_mod_cast mul_right_cancel₀ hi this

theorem vonNeumannEntropy_of_mul_self_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) {c : ℝ} (_hc : 0 < c) (h : ρ * ρ = (c : ℂ) • ρ)
    (htr : ρ.trace = 1) :
    vonNeumannEntropy ρ = -Real.log c / Real.log 2 := by
  rw [vonNeumannEntropy_eq hρ, ← Finset.sum_div]
  congr 1
  have hsum : ∑ j, hρ.eigenvalues j = 1 := by
    have h1 := congrArg Complex.re hρ.trace_eq_sum_eigenvalues
    rw [htr, Complex.re_sum] at h1
    simpa using h1.symm
  have hterm : ∀ j, Real.negMulLog (hρ.eigenvalues j) = hρ.eigenvalues j * -Real.log c := by
    intro j
    have hsq := eigenvalue_sq_eq hρ h j
    have hval : hρ.eigenvalues j = 0 ∨ hρ.eigenvalues j = c := by
      have : hρ.eigenvalues j * (hρ.eigenvalues j - c) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp this with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    rcases hval with h0 | h0
    · rw [h0, Real.negMulLog_zero, zero_mul]
    · rw [h0, Real.negMulLog]
      ring
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul, hsum, one_mul]

end B0122
