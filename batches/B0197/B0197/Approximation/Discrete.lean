module

public import B0197.Classes.Rescaling

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {l : ℕ}

theorem exists_discrete_approximant (hl : 0 < l) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {C : ℝ} (hC : ∀ R : ℕ, BallDistortionLE l X R C) {m : ℝ} (hm : 0 < m)
    (ρ : ℝ) : ∃ F : Heis l → X, F 1 = 0 ∧ ∀ γ γ' : lattice l,
      heisDist 1 (γ : Heis l) ≤ m * ρ → heisDist 1 (γ' : Heis l) ≤ m * ρ →
        heisDist (dilation m⁻¹ (γ : Heis l)) (dilation m⁻¹ γ') ≤
          ‖F (dilation m⁻¹ (γ : Heis l)) - F (dilation m⁻¹ (γ' : Heis l))‖ ∧
        ‖F (dilation m⁻¹ (γ : Heis l)) - F (dilation m⁻¹ (γ' : Heis l))‖ ≤
          max C 0 * (2 * l + 10) * heisDist (dilation m⁻¹ (γ : Heis l)) (dilation m⁻¹ γ') := by
  classical
  obtain ⟨φ, s, hs, hφ⟩ := hC ⌈(2 * l + 10) * (m * ρ)⌉₊
  set F : Heis l → X := fun q =>
    if h : dilation m q ∈ lattice l then (s * m)⁻¹ • (φ ⟨dilation m q, h⟩ - φ 1) else 0
  have hdil : ∀ γ : lattice l, dilation m (dilation m⁻¹ (γ : Heis l)) = γ := fun γ => by
    rw [dilation_dilation, mul_inv_cancel₀ hm.ne', dilation_one_left]
  have hF : ∀ γ : lattice l, F (dilation m⁻¹ (γ : Heis l)) = (s * m)⁻¹ • (φ γ - φ 1) := by
    intro γ
    have hmem : dilation m (dilation m⁻¹ (γ : Heis l)) ∈ lattice l := by
      rw [hdil γ]
      exact γ.2
    have hsub : (⟨dilation m (dilation m⁻¹ (γ : Heis l)), hmem⟩ : lattice l) = γ :=
      Subtype.ext (hdil γ)
    simp only [F, hmem, ↓reduceDIte, hsub]
  refine ⟨F, ?_, fun γ γ' hγ hγ' => ?_⟩
  · have h1 : dilation m⁻¹ ((1 : lattice l) : Heis l) = 1 := dilation_one _
    have h2 := hF 1
    rw [h1, sub_self, smul_zero] at h2
    exact h2
  have hK : (0 : ℝ) < 2 * l + 10 := by positivity
  have hball : ∀ g : lattice l, heisDist 1 (g : Heis l) ≤ m * ρ →
      wordDist 1 g ≤ ⌈(2 * l + 10) * (m * ρ)⌉₊ := fun g hg => by
    have h1 := wordDist_le_heisDist hl 1 g
    have h2 : heisDist ((1 : lattice l) : Heis l) g = heisDist 1 (g : Heis l) := rfl
    rw [h2] at h1
    have h3 : (wordDist 1 g : ℝ) ≤ (2 * l + 10) * (m * ρ) :=
      h1.trans (mul_le_mul_of_nonneg_left hg hK.le)
    exact_mod_cast h3.trans (Nat.le_ceil _)
  obtain ⟨h1, h2⟩ := hφ γ γ' (hball γ hγ) (hball γ' hγ')
  have e1 := heisDist_le_wordDist γ γ'
  have e2 := wordDist_le_heisDist hl γ γ'
  have hD : heisDist (dilation m⁻¹ (γ : Heis l)) (dilation m⁻¹ γ') =
      m⁻¹ * heisDist (γ : Heis l) γ' := heisDist_dilation hl (inv_pos.2 hm) _ _
  have hnorm : ‖F (dilation m⁻¹ (γ : Heis l)) - F (dilation m⁻¹ (γ' : Heis l))‖ =
      (s * m)⁻¹ * ‖φ γ - φ γ'‖ := by
    rw [hF γ, hF γ', ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (mul_pos hs hm))]
  rw [hnorm, hD]
  have hsm : 0 < s * m := mul_pos hs hm
  have hW := heisDist_nonneg (γ : Heis l) γ'
  refine ⟨?_, ?_⟩
  · rw [show m⁻¹ * heisDist (γ : Heis l) γ' = (s * m)⁻¹ * (s * heisDist (γ : Heis l) γ') by
      field_simp]
    exact mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left e1 hs.le) h1)
      (inv_pos.2 hsm).le
  · have h3 : ‖φ γ - φ γ'‖ ≤ max C 0 * s * (2 * l + 10) * heisDist (γ : Heis l) γ' := by
      refine h2.trans ?_
      have h4 : C * s * (wordDist γ γ' : ℝ) ≤ max C 0 * s * wordDist γ γ' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) hs.le)
          (Nat.cast_nonneg _)
      have h5 := mul_le_mul_of_nonneg_left e2 (mul_nonneg (le_max_right C 0) hs.le)
      linarith
    calc (s * m)⁻¹ * ‖φ γ - φ γ'‖ ≤
          (s * m)⁻¹ * (max C 0 * s * (2 * l + 10) * heisDist (γ : Heis l) γ') :=
          mul_le_mul_of_nonneg_left h3 (inv_pos.2 hsm).le
      _ = max C 0 * (2 * l + 10) * (m⁻¹ * heisDist (γ : Heis l) γ') := by
          field_simp

end

end B0197
