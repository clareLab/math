module

public import B0154.General.Conditional
public import B0154.General.Reduction

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

set_option maxHeartbeats 4000000 in
theorem linear_deficit_finite (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ α γ b R₀ : ℝ, 0 < α ∧ γ = c ^ 2 / (512 * (C + 1) * (2 * C + 1)) ∧
      b = 16 * (C + 1) * (2 * C + 1) / c ∧ ∀ R ≥ R₀,
      ∀ {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] [Fintype S₁] [Fintype S₂] [Fintype S₃]
        [Fintype S₄] (μ : Ω → ℝ) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄),
        IsLaw μ → ErrorTermsLE μ U V A B C → c * R ≤ ingletonDeficit μ U V A B →
        condEntropy μ V U ≤ C * R →
        (∀ v, (((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card : ℝ) ≤ exp (C * R)) →
        ∃ N : ℕ, N = ⌈exp (b * R)⌉₊ ∧ b * R ≤ log N ∧ log N ≤ b * R + 1 ∧
          RuzsaSzemerediGraph N ((N : ℝ) ^ γ) (α * N) := by
  set C₁ := C + 1 with hC₁
  set ρ := c / 4 with hρ
  set βG := c / (2 * C₁) with hβG
  set B₀ := 16 * (C + 2) / βG with hB₀
  set B₁ := 8 * (2 * C + 1) / βG with hB₁
  set B₂ := 8 * C / βG with hB₂
  set n : ℕ := ⌊2 * B₂ / ρ⌋₊ + 1 with hn
  set β' := βG / 2 / n with hβ'
  set c₃ := (β' / 8) ^ 2 / (16 * (exp B₀ + exp (2 * B₀))) with hc₃
  set γ := ρ / (8 * B₁) with hγ
  have hC₁0 : 0 < C₁ := by rw [hC₁]; linarith
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hβG0 : 0 < βG := by rw [hβG]; positivity
  have hB₀0 : 0 < B₀ := by rw [hB₀]; positivity
  have hB₁0 : 0 < B₁ := by rw [hB₁]; positivity
  have hB₂0 : 0 < B₂ := by rw [hB₂]; positivity
  have hn0 : 0 < n := Nat.succ_pos _
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hβ'0 : 0 < β' := by rw [hβ']; positivity
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  refine ⟨c₃ / 2, γ, B₁, max (max 1 (log (4 * C₁ / c)))
    (max (4 / ρ * (8 * B₀ - log (β' ^ 2 / 8))) (8 / ρ * (γ - log (c₃ * β' / 32)))),
    by positivity, ?_, ?_, ?_⟩
  · rw [hγ, hρ, hB₁, hβG, hC₁]
    field_simp
    ring
  · rw [hB₁, hβG, hC₁]
    field_simp
    ring
  intro R hR Ω S₁ S₂ S₃ S₄ _ _ _ _ _ μ U V A B hμ hE hΔ hH hK
  have hR1 : 1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR2 : log (4 * C₁ / c) ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR3 : 4 / ρ * (8 * B₀ - log (β' ^ 2 / 8)) ≤ R :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR4 : 8 / ρ * (γ - log (c₃ * β' / 32)) ≤ R :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hR0 : 0 < R := by linarith
  have hHUV : condEntropy μ U V ≤ C * R :=
    (condEntropy_le_log_of_card_le μ U V hμ hK).trans (le_of_eq (log_exp _))
  have hcR : 0 ≤ c * R := by positivity
  have t1 : exp (C * R) * (C₁ * R * exp (-(C₁ * R))) = C₁ * R * exp (-R) := by
    have e : C * R + -(C₁ * R) = -R := by rw [hC₁]; ring
    rw [mul_left_comm, ← exp_add, e]
  have t2 : exp (-R) ≤ c / (4 * C₁) := by
    have e : -R ≤ log (c / (4 * C₁)) := by
      rw [log_div_rev]
      linarith
    calc exp (-R) ≤ exp (log (c / (4 * C₁))) := exp_le_exp.2 e
      _ = c / (4 * C₁) := exp_log (by positivity)
  have t3 : C₁ * R * exp (-R) ≤ c * R / 4 := by
    calc C₁ * R * exp (-R) ≤ C₁ * R * (c / (4 * C₁)) :=
          mul_le_mul_of_nonneg_left t2 (by positivity)
      _ = c * R / 4 := by field_simp
  have t4 : 4 * (C + 2) / B₀ = βG / 4 := by
    rw [hB₀]
    field_simp
    ring
  have t5 : (condEntropy μ U V + condEntropy μ V U - ingletonDeficit μ U V A B + 1) /
      (B₁ * R) ≤ βG / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have e : βG / 8 * (B₁ * R) = (2 * C + 1) * R := by
      rw [hB₁]
      field_simp
    rw [e]
    nlinarith
  have t6 : condEntropy μ V U / (B₂ * R) ≤ βG / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have e : βG / 8 * (B₂ * R) = C * R := by
      rw [hB₂]
      field_simp
    rw [e]
    exact hH
  have t7 : C₁ * R * (βG / 2 + 4 * (C + 2) / B₀ +
      (condEntropy μ U V + condEntropy μ V U - ingletonDeficit μ U V A B + 1) / (B₁ * R) +
        condEntropy μ V U / (B₂ * R)) ≤ C₁ * R * βG :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t8 : C₁ * R * βG = c * R / 2 := by
    rw [hβG]
    field_simp
  have t9 : ρ * R = c * R / 4 := by rw [hρ]; ring
  have hs : 1 ≤ C₁ * R := one_le_mul_of_one_le_of_one_le (by linarith) hR1
  have hmass := typical_mass_ge hμ U V A B (h := ρ * R) (r := B₀) (s₁ := B₁ * R)
    (s₂ := B₂ * R) (K := exp (C * R)) (s := C₁ * R) (β := βG / 2) hE (by positivity) hB₀0
    (by positivity) (by positivity) hs hK (by linarith)
  have hnlt : 2 * B₂ / ρ < (n : ℝ) := by
    rw [hn]
    push_cast
    exact Nat.lt_floor_add_one _
  have hs₂ : B₂ * R < n * (ρ * R / 2) := by
    have e : B₂ * R = 2 * B₂ / ρ * (ρ * R / 2) := by field_simp
    rw [e]
    exact mul_lt_mul_of_pos_right hnlt (by positivity)
  have hE3 : exp (8 * B₀ - ρ * R / 4) ≤ β' ^ 2 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hR3 (by positivity : (0 : ℝ) ≤ ρ / 4)
    have e : ρ / 4 * (4 / ρ * (8 * B₀ - log (β' ^ 2 / 8))) = 8 * B₀ - log (β' ^ 2 / 8) := by
      field_simp
    have h2 : 8 * B₀ - ρ * R / 4 ≤ log (β' ^ 2 / 8) := by linarith
    calc exp (8 * B₀ - ρ * R / 4) ≤ exp (log (β' ^ 2 / 8)) := exp_le_exp.2 h2
      _ = β' ^ 2 / 8 := exp_log (by positivity)
  set m : ℕ := ⌊exp (ρ * R / 4)⌋₊ with hm
  have hm0 : 0 < m := Nat.floor_pos.2 (one_le_exp (by positivity))
  have hmD : ((m : ℝ) - 1) * (2 / β' * exp (-(ρ * R) + ρ * R / 2 + 8 * B₀)) ≤ β' / 4 := by
    have hm_le : (m : ℝ) - 1 ≤ exp (ρ * R / 4) := by
      have := Nat.floor_le (exp_pos (ρ * R / 4)).le
      linarith
    have hX : 0 ≤ 2 / β' * exp (-(ρ * R) + ρ * R / 2 + 8 * B₀) := by positivity
    calc ((m : ℝ) - 1) * (2 / β' * exp (-(ρ * R) + ρ * R / 2 + 8 * B₀)) ≤
          exp (ρ * R / 4) * (2 / β' * exp (-(ρ * R) + ρ * R / 2 + 8 * B₀)) :=
          mul_le_mul_of_nonneg_right hm_le hX
      _ = 2 / β' * exp (8 * B₀ - ρ * R / 4) := by
          rw [mul_left_comm, ← exp_add,
            show ρ * R / 4 + (-(ρ * R) + ρ * R / 2 + 8 * B₀) = 8 * B₀ - ρ * R / 4 by ring]
      _ ≤ 2 / β' * (β' ^ 2 / 8) := mul_le_mul_of_nonneg_left hE3 (by positivity)
      _ = β' / 4 := by
          field_simp
          ring
  have H := hasInducedMatchings_of_typical_mass hμ U V A B (h := ρ * R) (r := B₀)
    (s₁ := B₁ * R) (s₂ := B₂ * R) (t := ρ * R / 2) (β := βG / 2) (n := n) (m := m)
    (by positivity) (by positivity) (by positivity) hn0 hm0 hs₂ hmass hmD
  set N := ⌈exp (B₁ * R)⌉₊ with hN
  have hN1 : exp (B₁ * R) ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < exp (B₁ * R) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (exp_pos _) hN1
  have hN3 : (N : ℝ) ≤ exp (B₁ * R + 1) := by
    rw [exp_add]
    have h1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have h2 : 1 ≤ exp (B₁ * R) := one_le_exp (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h1 (exp_pos (B₁ * R)).le
    linarith
  have hlog1 : B₁ * R ≤ log N := by
    have := log_le_log (exp_pos _) hN1
    rwa [log_exp] at this
  have hlog2 : log N ≤ B₁ * R + 1 := by
    have := log_le_log hNpos hN3
    rwa [log_exp] at this
  have hk : (N : ℝ) ^ γ ≤ c₃ / 2 * ((m : ℝ) * β' / 8) := by
    rw [rpow_def_of_pos hNpos]
    have hm2 : exp (ρ * R / 4) / 2 ≤ (m : ℝ) := nat_floor_ge_half (one_le_exp (by positivity))
    have hγB : B₁ * R * γ = ρ * R / 8 := by
      rw [hγ]
      field_simp
    have h4 := mul_le_mul_of_nonneg_left hR4 (by positivity : (0 : ℝ) ≤ ρ / 8)
    have e : ρ / 8 * (8 / ρ * (γ - log (c₃ * β' / 32))) = γ - log (c₃ * β' / 32) := by
      field_simp
    have h5 := mul_le_mul_of_nonneg_left hm2 (by positivity : (0 : ℝ) ≤ c₃ * β' / 16)
    calc exp (log N * γ) ≤ exp ((B₁ * R + 1) * γ) :=
          exp_le_exp.2 (mul_le_mul_of_nonneg_right hlog2 hγ0.le)
      _ ≤ exp (log (c₃ * β' / 32) + ρ * R / 4) := exp_le_exp.2 (by nlinarith)
      _ = c₃ * β' / 32 * exp (ρ * R / 4) := by rw [exp_add, exp_log (by positivity)]
      _ ≤ c₃ / 2 * ((m : ℝ) * β' / 8) := by nlinarith
  exact ⟨N, hN, hlog1, hlog2, ruzsaSzemerediGraph_of_hasInducedMatchings (H.mono hk le_rfl)
    (Fintype.card_fin N).le (Fintype.card_fin N).le⟩

theorem linear_deficit_quantitative : LinearDeficitForcesInducedMatchings := by
  intro C c hC hc
  obtain ⟨α, γ, b, R₀, hα, rfl, rfl, H⟩ := linear_deficit_finite C c hC hc
  refine ⟨α, R₀, hα, fun R hR hlaw => ?_⟩
  obtain ⟨Ω, _, μ, S₁, S₂, S₃, S₄, U, V, A, B, hμ, hE, hΔ, hH, hK⟩ := hlaw
  suffices h : ∃ N : ℕ, N = ⌈exp (16 * (C + 1) * (2 * C + 1) / c * R)⌉₊ ∧
      16 * (C + 1) * (2 * C + 1) / c * R ≤ log N ∧
      log N ≤ 16 * (C + 1) * (2 * C + 1) / c * R + 1 ∧
      RuzsaSzemerediGraph N ((N : ℝ) ^ (c ^ 2 / (512 * (C + 1) * (2 * C + 1)))) (α * N) by
    obtain ⟨N, rfl, -, -, hG⟩ := h
    exact hG
  refine H R hR μ (imageFactorization U) (imageFactorization V) (imageFactorization A)
    (imageFactorization B) hμ ?_ ?_ ?_ ?_
  · exact errorTermsLE_congr hμ.1 (imageFactorization_eq_iff U) (imageFactorization_eq_iff V)
      (imageFactorization_eq_iff A) (imageFactorization_eq_iff B) hE
  · rwa [← ingletonDeficit_congr hμ.1 (imageFactorization_eq_iff U)
      (imageFactorization_eq_iff V) (imageFactorization_eq_iff A)
      (imageFactorization_eq_iff B)]
  · rwa [← condEntropy_congr hμ.1 (imageFactorization_eq_iff V) (imageFactorization_eq_iff U)]
  · convert card_image_imageFactorization_le U V hK

open Classical in
def LinearDeficitLawTwoSided (C c R : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (S₁ S₂ S₃ S₄ : Type)
    (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄),
    IsLaw μ ∧ ErrorTermsLE μ U V A B C ∧ c * R ≤ ingletonDeficit μ U V A B ∧
      condEntropy μ U V ≤ C * R ∧ condEntropy μ V U ≤ C * R ∧
      ∀ v, (((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card : ℝ) ≤ exp (C * R)

theorem linear_deficit_forces_induced_matchings (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ α γ : ℝ, 0 < α ∧ 0 < γ ∧
      ((∀ R₀ : ℝ, ∃ R ≥ R₀, LinearDeficitLawTwoSided C c R) →
        ∀ N₀ : ℕ, ∃ N ≥ N₀, RuzsaSzemerediGraph N ((N : ℝ) ^ γ) (α * N)) := by
  obtain ⟨α, R₀, hα, H⟩ := linear_deficit_quantitative C c hC hc
  set b := 16 * (C + 1) * (2 * C + 1) / c with hbdef
  have hb : 0 < b := by rw [hbdef]; positivity
  refine ⟨α, c ^ 2 / (512 * (C + 1) * (2 * C + 1)), hα, by positivity, fun hlaw N₀ => ?_⟩
  obtain ⟨R, hR, Ω, hΩ, μ, S₁, S₂, S₃, S₄, U, V, A, B, hμ, hE, hΔ, -, hH, hK⟩ :=
    hlaw (max R₀ ((log N₀ + 1) / b))
  have h3 := H R (le_trans (le_max_left _ _) hR)
    ⟨Ω, hΩ, μ, S₁, S₂, S₃, S₄, U, V, A, B, hμ, hE, hΔ, hH, hK⟩
  set N := ⌈exp (b * R)⌉₊
  have h1 : b * R ≤ log N := by
    have := log_le_log (exp_pos _) (Nat.le_ceil (exp (b * R)))
    rwa [log_exp] at this
  refine ⟨N, ?_, h3⟩
  have hR' : (log N₀ + 1) / b ≤ R := le_trans (le_max_right _ _) hR
  have h4 : log N₀ + 1 ≤ log N := by
    have := (div_le_iff₀ hb).1 hR'
    linarith
  rcases Nat.eq_zero_or_pos N₀ with h0 | h0
  · rw [h0]
    exact Nat.zero_le _
  · have hN0 : (0 : ℝ) < N₀ := by exact_mod_cast h0
    have hN1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast h0
    have hNpos : (0 : ℝ) < N := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · rw [hN, Nat.cast_zero, log_zero] at h4
        have := log_nonneg hN1
        linarith
      · exact_mod_cast hN
    have := (log_lt_log_iff hN0 hNpos).1 (by linarith)
    exact_mod_cast this.le

end

end B0154
