module

public import B0138.Rank.Halving
public import B0138.Rank.System

@[expose] public section

namespace B0138

open Finset B0055

variable {K W : Type} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup W] [Module K W]
  [Fintype W]

theorem analyticRankLE_mono {T : (Fin 4 → W) →ₘₗ[K] K} {a b : ℝ} (hT : AnalyticRankLE T a)
    (hab : a ≤ b) : AnalyticRankLE T b := by
  unfold AnalyticRankLE at *
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  refine hT.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq hab) ?_)
  positivity

theorem exists_halving (C : ℕ) {n : ℕ}
    (hq : max 16 ((48 * C) ^ 2) ≤ Fintype.card K)
    (hsystem : ∀ (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (r : ℝ), 0 ≤ r → AnalyticRankLE T r →
      ∃ (Γ : MultilinearSystem K (Fin n → K) 2) (β : ℕ),
        ((Γ.size + β : ℕ) : ℝ) ≤ C * (r + 1) ∧ (0 : Fin 2 → Fin n → K) ∈ Γ.variety ∧
          ∀ x ∈ Γ.variety, (fibreMatrix T x).rank ≤ β)
    (hcorrection : ∀ (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (Γ : MultilinearSystem K (Fin n → K) 2)
      (β : ℕ), 3 ≤ Fintype.card K → (0 : Fin 2 → Fin n → K) ∈ Γ.variety →
      (∀ x ∈ Γ.variety, (fibreMatrix T x).rank ≤ β) →
      ∃ (Γ' : MultilinearSystem K (Fin n → K) 2) (S : (Fin 4 → Fin n → K) →ₘₗ[K] K),
        Γ'.size ≤ 3 * Γ.size ∧ (0 : Fin 2 → Fin n → K) ∈ Γ'.variety ∧
        Statements.PartitionRankLE ⇑(T - S) (4 * β) ∧
        ∀ x ∈ Γ'.variety, ((fibreMatrix S x).rank : ℝ) ≤ 4 * β / (Fintype.card K - 2))
    (helimination : ∀ (S : (Fin 4 → Fin n → K) →ₘₗ[K] K) (Γ : MultilinearSystem K (Fin n → K) 2)
      (t : ℝ) (m : ℕ), 2 ≤ m → m ≤ Fintype.card K → 0 ≤ t →
      (0 : Fin 2 → Fin n → K) ∈ Γ.variety →
      (∀ x ∈ Γ.variety, ((fibreMatrix S x).rank : ℝ) ≤ t) →
      ∃ T' : (Fin 4 → Fin n → K) →ₘₗ[K] K, Statements.PartitionRankLE ⇑(S - T') (2 * Γ.size) ∧
        AnalyticRankLE T' (Γ.size / (m - 1) + m * t))
    (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (r : ℝ) (hT : T ≠ 0) (hr : 0 ≤ r)
    (hTr : AnalyticRankLE T r) :
    ∃ T' : (Fin 4 → Fin n → K) →ₘₗ[K] K, AnalyticRankLE T' (r / 2) ∧
      Statements.PartitionRankLE ⇑(T - T') ⌊18 * C * r⌋₊ := by
  have hq16 : 16 ≤ Fintype.card K := (le_max_left _ _).trans hq
  have hqK : (48 * C) ^ 2 ≤ Fintype.card K := (le_max_right _ _).trans hq
  have hhalf := half_le_of_analyticRankLE (by omega) hT hTr
  obtain ⟨Γ, β, hsize, hΓ0, hrank⟩ := hsystem T r hr hTr
  obtain ⟨Γ', S, hsize', hΓ'0, hPR1, hrank'⟩ := hcorrection T Γ β (by omega) hΓ0 hrank
  set q : ℝ := (Fintype.card K : ℝ) with hqdef
  set σ : ℝ := Real.sqrt q with hσ
  have hq16' : (16 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast hq16
  have hσσ : σ * σ = q := Real.mul_self_sqrt (by linarith)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg q
  have hσ4 : 4 ≤ σ := by
    have h2 := Real.sqrt_le_sqrt hq16'
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
  have hσC : 48 * (C : ℝ) ≤ σ := by
    have h1 : ((48 * C : ℕ) : ℝ) ^ 2 ≤ q := by rw [hqdef]; exact_mod_cast hqK
    push_cast at h1
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  set m : ℕ := ⌊σ⌋₊ with hm
  have hmσ : (m : ℝ) ≤ σ := Nat.floor_le hσ0
  have hmσ' : σ - 1 < m := by
    have := Nat.lt_floor_add_one σ
    linarith
  have hm2 : 2 ≤ m := by
    have h3 : (1 : ℝ) < m := by linarith
    exact_mod_cast h3
  have hmq : m ≤ Fintype.card K := by
    have h3 : (m : ℝ) ≤ q := by nlinarith
    rw [hqdef] at h3
    exact_mod_cast h3
  obtain ⟨T', hPR2, hAR⟩ := helimination S Γ' _ m hm2 hmq
    (div_nonneg (by positivity) (by linarith)) hΓ'0 hrank'
  refine ⟨T', analyticRankLE_mono hAR ?_, ?_⟩
  · set A : ℝ := (Γ'.size : ℝ) / ((m : ℝ) - 1) with hA
    set B : ℝ := (m : ℝ) * (4 * β / (q - 2)) with hB
    have hm1 : σ / 2 ≤ (m : ℝ) - 1 := by linarith
    have hm1' : 0 < (m : ℝ) - 1 := by linarith
    have hq2 : 0 < q - 2 := by linarith
    have hA0 : 0 ≤ A := by positivity
    have hB0 : 0 ≤ B := by positivity
    have hAm : A * ((m : ℝ) - 1) = Γ'.size := div_mul_cancel₀ _ hm1'.ne'
    have hBq : B * (q - 2) = (m : ℝ) * (4 * β) := by
      rw [hB, mul_assoc, div_mul_cancel₀ _ hq2.ne']
    have hs' : (Γ'.size : ℝ) ≤ 3 * Γ.size := by exact_mod_cast hsize'
    have hsz : (Γ.size : ℝ) + β ≤ C * (r + 1) := by exact_mod_cast hsize
    have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg β
    have hAσ : A * σ ≤ 6 * Γ.size := by
      have : A * σ ≤ 2 * (A * ((m : ℝ) - 1)) := by
        have := mul_le_mul_of_nonneg_left hm1 hA0
        linarith
      linarith
    have hBσ : B * σ ≤ 8 * β := by
      have h1 : B * (σ * σ / 2) ≤ B * (q - 2) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        linarith
      have h2 : (m : ℝ) * (4 * β) ≤ σ * (4 * β) := by
        apply mul_le_mul_of_nonneg_right hmσ
        positivity
      have h3 : (σ / 2) * (B * σ) ≤ (σ / 2) * (8 * β) := by nlinarith
      exact le_of_mul_le_mul_left h3 (by linarith)
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    have htot : (A + B) * σ ≤ r / 2 * σ := by
      have hs0 : (0 : ℝ) ≤ Γ.size := Nat.cast_nonneg _
      have h1 : (A + B) * σ ≤ 8 * (C * (r + 1)) := by linarith
      have h2 : 8 * (C * (r + 1)) ≤ 24 * C * r := by
        have := mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ 2 * r - 1)
        linarith
      have h3 : 24 * C * r ≤ r / 2 * σ := by
        have := mul_nonneg hr (by linarith : (0 : ℝ) ≤ σ - 48 * C)
        linarith
      linarith
    exact le_of_mul_le_mul_right htot (by linarith)
  · have hsum := partitionRankLE_add (by norm_num) hPR1 hPR2
    have hsz : (Γ.size : ℝ) + β ≤ C * (r + 1) := by exact_mod_cast hsize
    refine partitionRankLE_mono (by norm_num) (partitionRankLE_congr hsum fun h => ?_) ?_
    · simp
    · refine Nat.le_floor ?_
      have hs' : (Γ'.size : ℝ) ≤ 3 * Γ.size := by exact_mod_cast hsize'
      have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      have hs0 : (0 : ℝ) ≤ Γ.size := Nat.cast_nonneg _
      have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg β
      have := mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ 2 * r - 1)
      push_cast
      linarith

end B0138
