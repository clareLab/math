module

public import B0098.Parties.Filtering

@[expose] public section

namespace B0148

open Matrix B0098 B0098.Statements
open scoped ComplexOrder MatrixOrder

theorem re_trace_mul_polarization {m n : Type} [Fintype m] [Fintype n] {B : Matrix m m ℂ}
    (hB : B.PosSemidef) (Z Y : Matrix m n ℂ) :
    2 * (Zᴴ * B * Y).trace.re ≤ (Zᴴ * B * Z).trace.re + (Yᴴ * B * Y).trace.re := by
  have h := re_trace_nonneg (hB.conjTranspose_mul_mul_same (Z - Y))
  have e : (Yᴴ * B * Z).trace.re = (Zᴴ * B * Y).trace.re := by
    rw [show Yᴴ * B * Z = (Zᴴ * B * Y)ᴴ by simp [conjTranspose_mul, hB.1.eq, Matrix.mul_assoc],
      trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re] at h
  linarith

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (X : Λ → Type) [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

theorem filtering_overlap (ρ₀ : Matrix (Cfg X) (Cfg X) ℂ) (hρ₀ : ρ₀.PosSemidef)
    (Z : Matrix (Cfg X) (Cfg X) ℂ) (hZ : Z * Zᴴ = ρ₀) (a : Finset Λ → ℝ) (ha : ∀ S, 0 ≤ a S) :
    ∀ F : Finset (Finset Λ), Laminar F → ∀ Y : Matrix (Cfg X) (Cfg X) ℂ,
      (∀ S ∈ F, (marginal X S ρ₀ - marginal X S (Y * Yᴴ)).PosSemidef) →
      ∃ N : Matrix (Cfg X) (Cfg X) ℂ, (1 - Nᴴ * N).PosSemidef ∧
        (∀ S ∈ F, (a S • (1 : Matrix (CfgIn X S) (CfgIn X S) ℂ) -
          marginal X S (N * Y * (N * Y)ᴴ)).PosSemidef) ∧
        (∀ T : Finset Λ, ∀ c : ℝ, 0 ≤ c → (∀ S ∈ F, S ⊆ T ∨ Disjoint S T) →
          (c • (1 : Matrix (CfgIn X T) (CfgIn X T) ℂ) - marginal X T (Y * Yᴴ)).PosSemidef →
          (c • (1 : Matrix (CfgIn X T) (CfgIn X T) ℂ) -
            marginal X T (N * Y * (N * Y)ᴴ)).PosSemidef) ∧
        (Zᴴ * (Y - N * Y)).trace.re ≤
          ∑ S ∈ F, ∑ k, max ((posSemidef_marginal X S hρ₀).1.eigenvalues k - a S) 0 := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
  intro hF Y hYF
  rcases F.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, ?_, fun S hS => absurd hS (Finset.notMem_empty S), fun T c _ _ h => ?_, ?_⟩
    · rw [conjTranspose_one, Matrix.one_mul, sub_self]
      exact PosSemidef.zero
    · rwa [Matrix.one_mul]
    · rw [Matrix.one_mul, sub_self, Matrix.mul_zero, trace_zero, Finset.sum_empty,
        Complex.zero_re]
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image Finset.card hne
  have hω := posSemidef_marginal X S hρ₀
  obtain ⟨C, hCdef⟩ : ∃ C, C = hω.1.cfc (clip (a S)) := ⟨_, rfl⟩
  have hC : C.PosSemidef := hCdef ▸ posSemidef_cfc_clip hω.1 (a S)
  have hC1 : (1 - C).PosSemidef := hCdef ▸ posSemidef_one_sub_cfc_clip hω.1 (ha S)
  have hCh : Cᴴ = C := hC.1.eq
  have hCω : (a S • (1 : Matrix (CfgIn X S) (CfgIn X S) ℂ) -
      C * marginal X S ρ₀ * Cᴴ).PosSemidef := hCdef ▸ smul_one_sub_cfc_clip_mul_mul hω (ha S)
  have hωC : (marginal X S ρ₀ - C * marginal X S ρ₀ * Cᴴ).PosSemidef :=
    hCdef ▸ sub_cfc_clip_mul_mul hω (ha S)
  have hloss : ((1 - C) * marginal X S ρ₀).trace.re ≤
      ∑ k, max (hω.1.eigenvalues k - a S) 0 :=
    hCdef ▸ re_trace_one_sub_cfc_clip_mul_le hω (ha S)
  have hCC : (1 - Cᴴ * C).PosSemidef := by
    have h := posSemidef_one_sub_mul_conjTranspose hC hC1
    rw [hCh] at h ⊢
    exact h
  obtain ⟨N₁, hN₁⟩ : ∃ N, N = ampliation X S C := ⟨_, rfl⟩
  have hN₁c : (1 - N₁ᴴ * N₁).PosSemidef := hN₁ ▸ posSemidef_one_sub_ampliation X S hCC
  have hρ₁ : N₁ * Y * (N₁ * Y)ᴴ = N₁ * (Y * Yᴴ) * N₁ᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hζ : marginal X S (N₁ * Y * (N₁ * Y)ᴴ) = C * marginal X S (Y * Yᴴ) * Cᴴ := by
    rw [hρ₁, hN₁, marginal_ampliation_mul_mul]
  have hYY := posSemidef_self_mul_conjTranspose Y
  have hYS := hYF S hS
  have hstepS : (marginal X S ρ₀ - marginal X S (N₁ * Y * (N₁ * Y)ᴴ)).PosSemidef := by
    rw [hζ, show marginal X S ρ₀ - C * marginal X S (Y * Yᴴ) * Cᴴ =
      (marginal X S ρ₀ - C * marginal X S ρ₀ * Cᴴ) +
        (C * marginal X S ρ₀ * Cᴴ - C * marginal X S (Y * Yᴴ) * Cᴴ) by abel]
    exact hωC.add (posSemidef_sub_congr hYS C)
  have hbound : (a S • (1 : Matrix (CfgIn X S) (CfgIn X S) ℂ) -
      marginal X S (N₁ * Y * (N₁ * Y)ᴴ)).PosSemidef := by
    rw [hζ, show a S • (1 : Matrix (CfgIn X S) (CfgIn X S) ℂ) -
        C * marginal X S (Y * Yᴴ) * Cᴴ =
      (a S • 1 - C * marginal X S ρ₀ * Cᴴ) +
        (C * marginal X S ρ₀ * Cᴴ - C * marginal X S (Y * Yᴴ) * Cᴴ) by abel]
    exact hCω.add (posSemidef_sub_congr hYS C)
  have hrel : ∀ B ∈ F.erase S, B ⊆ S ∨ Disjoint B S := by
    intro B hB
    have hBF := Finset.mem_of_mem_erase hB
    have hBS := Finset.ne_of_mem_erase hB
    rcases hF S hS B hBF with h | h | h
    · exact absurd (Finset.eq_of_subset_of_card_le h (hmax B hBF)).symm hBS
    · exact Or.inl h
    · exact Or.inr h.symm
  have hY₁F : ∀ B ∈ F.erase S,
      (marginal X B ρ₀ - marginal X B (N₁ * Y * (N₁ * Y)ᴴ)).PosSemidef := by
    intro B hB
    rcases hrel B hB with h | h
    · exact marginal_le_of_subset X h (posSemidef_self_mul_conjTranspose (N₁ * Y)).1 hρ₀.1
        hstepS
    · have h1 := hYF B (Finset.mem_of_mem_erase hB)
      have h2 := marginal_sub_conj_of_disjoint X h.symm hCC hYY
      rw [hρ₁, hN₁, show marginal X B ρ₀ -
          marginal X B (ampliation X S C * (Y * Yᴴ) * (ampliation X S C)ᴴ) =
        (marginal X B ρ₀ - marginal X B (Y * Yᴴ)) + (marginal X B (Y * Yᴴ) -
          marginal X B (ampliation X S C * (Y * Yᴴ) * (ampliation X S C)ᴴ)) by abel]
      exact h1.add h2
  have hlam : Laminar (F.erase S) := fun A hA B hB =>
    hF A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB)
  obtain ⟨N', hN'c, hN'a, hN'T, hN'd⟩ :=
    ih (F.erase S) (Finset.erase_ssubset hS) hlam (N₁ * Y) hY₁F
  have hstep : (Zᴴ * (Y - N₁ * Y)).trace.re ≤ ∑ k, max (hω.1.eigenvalues k - a S) 0 := by
    have hB : (ampliation X S (1 - C)).PosSemidef := posSemidef_ampliation X S hC1
    have e1 : Zᴴ * (Y - N₁ * Y) = Zᴴ * ampliation X S (1 - C) * Y := by
      rw [hN₁, ampliation_sub, ampliation_one, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul]
    have hp := re_trace_mul_polarization hB Z Y
    have hZZ : (Zᴴ * ampliation X S (1 - C) * Z).trace.re =
        ((1 - C) * marginal X S ρ₀).trace.re := by
      rw [trace_mul_cycle, hZ, trace_mul_comm ρ₀, trace_ampliation_mul]
    have hYY' : (Yᴴ * ampliation X S (1 - C) * Y).trace.re =
        ((1 - C) * marginal X S (Y * Yᴴ)).trace.re := by
      rw [trace_mul_cycle, trace_mul_comm (Y * Yᴴ), trace_ampliation_mul]
    have h1 := re_trace_mul_nonneg hC1 hYS
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h1
    rw [e1]
    linarith
  refine ⟨N' * N₁, posSemidef_one_sub_mul hN'c hN₁c, ?_, ?_, ?_⟩
  · intro B hB
    rw [Matrix.mul_assoc N' N₁ Y]
    by_cases hBS : B = S
    · subst hBS
      exact hN'T B (a B) (ha B) hrel hbound
    · exact hN'a B (Finset.mem_erase.mpr ⟨hBS, hB⟩)
  · intro T c hc hT hTc
    rw [Matrix.mul_assoc N' N₁ Y]
    refine hN'T T c hc (fun B hB => hT B (Finset.mem_of_mem_erase hB)) ?_
    rcases hT S hS with h | h
    · rw [hρ₁, hN₁]
      exact smul_one_sub_marginal_conj_of_subset X h hC hC1 hc hTc
    · have h2 := marginal_sub_conj_of_disjoint X h hCC hYY
      rw [hρ₁, hN₁, show c • (1 : Matrix (CfgIn X T) (CfgIn X T) ℂ) -
          marginal X T (ampliation X S C * (Y * Yᴴ) * (ampliation X S C)ᴴ) =
        (c • 1 - marginal X T (Y * Yᴴ)) + (marginal X T (Y * Yᴴ) -
          marginal X T (ampliation X S C * (Y * Yᴴ) * (ampliation X S C)ᴴ)) by abel]
      exact hTc.add h2
  · rw [Matrix.mul_assoc N' N₁ Y, ← Finset.add_sum_erase F _ hS,
      show Y - N' * (N₁ * Y) = (Y - N₁ * Y) + (N₁ * Y - N' * (N₁ * Y)) by abel,
      Matrix.mul_add, trace_add, Complex.add_re]
    exact add_le_add hstep hN'd

end B0148
