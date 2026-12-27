module

public import SelbergOrthogonality.ZeroCount.RvM
public import SelbergOrthogonality.ZeroCount.RvMLocal

@[expose] public section

noncomputable section

open Complex Set

namespace Selberg.Explicit

lemma line_zeros_finite {Mz : ℂ → ℂ} (hMd : Differentiable ℂ Mz) (hMc : ∃ c, Mz c ≠ 0)
    (hMl : ∀ s, Mz s = 0 → s.re = 1 / 2) (t₀ U : ℝ) :
    {ρ : ℂ | Mz ρ = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U}.Finite := by
  obtain ⟨c, hc⟩ := hMc
  have hK : IsCompact (Icc (1 / 2 : ℝ) (1 / 2) ×ℂ Icc t₀ (t₀ + U)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  refine (ZeroCount.finite_zeros_compact hMd hc hK).subset fun ρ hρ => ⟨?_, hρ.1⟩
  have hre := hMl ρ hρ.1
  exact ⟨⟨hre.ge, hre.le⟩, hρ.2.1, hρ.2.2⟩

lemma zerosIn_eq_sum {g : ℂ → ℂ} {t₀ U : ℝ} {F : Finset ℂ}
    (hF : ∀ ρ, g ρ = 0 → t₀ ≤ ρ.im → ρ.im ≤ t₀ + U → analyticOrderNatAt g ρ ≠ 0 → ρ ∈ F) :
    zerosIn g t₀ U = ∑ ρ ∈ F, if g ρ = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U then
      (analyticOrderNatAt g ρ : ℝ) else 0 := by
  classical
  unfold zerosIn
  have e : ∀ ρ : ℂ, (∑ᶠ (_ : g ρ = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U), (analyticOrderNatAt g ρ : ℝ)) =
      if g ρ = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U then (analyticOrderNatAt g ρ : ℝ) else 0 :=
    fun ρ => finsum_eq_if
  simp_rw [e]
  refine finsum_eq_sum_of_support_subset _ fun ρ hρ => ?_
  rw [Function.mem_support] at hρ
  split_ifs at hρ with h
  · exact hF ρ h.1 h.2.1 h.2.2 (fun h0 => hρ (by rw [h0]; simp))
  · exact absurd rfl hρ

theorem zerosIn_le_of_ord {g Mz : ℂ → ℂ} (hMd : Differentiable ℂ Mz) (hMc : ∃ c, Mz c ≠ 0)
    (hMl : ∀ s, Mz s = 0 → s.re = 1 / 2) {t₀ U : ℝ}
    (hle : ∀ ρ, g ρ = 0 → t₀ ≤ ρ.im → ρ.im ≤ t₀ + U →
      analyticOrderNatAt g ρ ≤ analyticOrderNatAt Mz ρ) :
    zerosIn g t₀ U ≤ zerosIn Mz t₀ U := by
  classical
  set F := (line_zeros_finite hMd hMc hMl t₀ U).toFinset
  have hmem : ∀ ρ, Mz ρ = 0 → t₀ ≤ ρ.im → ρ.im ≤ t₀ + U → ρ ∈ F := fun ρ h1 h2 h3 => by
    simp only [F, Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨h1, h2, h3⟩
  have hM0 : ∀ ρ, analyticOrderNatAt Mz ρ ≠ 0 → Mz ρ = 0 := fun ρ h =>
    apply_eq_zero_of_analyticOrderNatAt_ne_zero h
  have hb : ∀ ρ, g ρ = 0 → t₀ ≤ ρ.im → ρ.im ≤ t₀ + U → analyticOrderNatAt g ρ ≠ 0 → ρ ∈ F :=
    fun ρ h1 h2 h3 h4 => hmem ρ (hM0 ρ (by have := hle ρ h1 h2 h3; omega)) h2 h3
  rw [zerosIn_eq_sum hb, zerosIn_eq_sum (fun ρ h1 h2 h3 _ => hmem ρ h1 h2 h3)]
  refine Finset.sum_le_sum fun ρ _ => ?_
  split_ifs with h1 h2 h2
  · exact_mod_cast hle ρ h1.1 h1.2.1 h1.2.2
  · by_cases h0 : analyticOrderNatAt g ρ = 0
    · rw [h0]; simp
    · exact absurd (hM0 ρ (by have := hle ρ h1.1 h1.2.1 h1.2.2; omega)) fun h => h2 ⟨h, h1.2⟩
  · exact Nat.cast_nonneg _
  · exact le_rfl

variable {b : Coeff} {Ab : Archimedean} {mb : ℕ} {gb : ℂ → ℂ}

theorem extra_zero (hb : Continuation b Ab mb gb) (hb1 : b 1 = 1) (hEb : GlobalEuler b)
    {Mz : ℂ → ℂ} (hMd : Differentiable ℂ Mz) (hMc : ∃ c, Mz c ≠ 0)
    (hMl : ∀ s, Mz s = 0 → s.re = 1 / 2) {dM C₀ T₁ : ℝ}
    (hMr : ∀ t₀ U, T₁ ≤ t₀ → 1 ≤ U → U ≤ t₀ →
      zerosIn Mz t₀ U ≤ dM / (2 * Real.pi) * U * Real.log t₀ + C₀ * (U + Real.log t₀))
    (hd : dM < Ab.degree) :
    ∃ T₀ : ℝ, ∀ t₀ U : ℝ, T₀ ≤ t₀ → Real.sqrt t₀ ≤ 4 * U → U ≤ t₀ →
      ∃ ρ, gb ρ = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U ∧
        analyticOrderNatAt Mz ρ < analyticOrderNatAt gb ρ := by
  obtain ⟨C, T₂, hC⟩ := Continuation.rvm hb hb1 hEb
  set δ := Ab.degree - dM with hδ
  have hδ0 : 0 < δ := by linarith
  have hpi := Real.pi_pos
  set K := 36 * Real.pi * (|C| + |C₀|) / δ with hK
  refine ⟨max (max T₁ T₂) (max 16 (Real.exp (K + 1))), fun t₀ U ht hU hUt => ?_⟩
  rw [max_le_iff, max_le_iff, max_le_iff] at ht
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ht
  by_contra hne
  push Not at hne
  have hsq1 : 4 ≤ Real.sqrt t₀ := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h3
  have hU1 : 1 ≤ U := by linarith
  have hle := zerosIn_le_of_ord (g := gb) hMd hMc hMl (t₀ := t₀) (U := U) fun ρ h1 h2 h3 =>
    hne ρ h1 h2 h3
  have hb' := (abs_le.mp (hC t₀ U h2 hU1 hUt)).1
  have hM' := hMr t₀ U h1 hU1 hUt
  have hlog : Real.log t₀ ≤ 8 * U := by
    have := Real.log_le_rpow_div (x := t₀) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have hK' : K + 1 ≤ Real.log t₀ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact h4
  have hL0 : 0 ≤ U + Real.log t₀ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ t₀ by linarith)
    linarith
  have key : δ / (2 * Real.pi) * U * Real.log t₀ ≤ (|C| + |C₀|) * (U + Real.log t₀) := by
    have e : δ / (2 * Real.pi) * U * Real.log t₀ =
        Ab.degree / (2 * Real.pi) * U * Real.log t₀ - dM / (2 * Real.pi) * U * Real.log t₀ := by
      rw [hδ]; ring
    have a1 : C * (U + Real.log t₀) ≤ |C| * (U + Real.log t₀) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hL0
    have a2 : C₀ * (U + Real.log t₀) ≤ |C₀| * (U + Real.log t₀) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₀) hL0
    nlinarith
  have hUL : (|C| + |C₀|) * (U + Real.log t₀) ≤ (|C| + |C₀|) * (9 * U) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hU0 : 0 < U := by linarith
  have k2 : δ / (2 * Real.pi) * Real.log t₀ ≤ 9 * (|C| + |C₀|) := by
    have := key.trans hUL
    have e : δ / (2 * Real.pi) * U * Real.log t₀ = (δ / (2 * Real.pi) * Real.log t₀) * U := by ring
    rw [e, show (|C| + |C₀|) * (9 * U) = (9 * (|C| + |C₀|)) * U by ring] at this
    exact le_of_mul_le_mul_right this hU0
  have k3 : δ / (2 * Real.pi) * (K + 1) ≤ δ / (2 * Real.pi) * Real.log t₀ :=
    mul_le_mul_of_nonneg_left hK' (by positivity)
  have k4 : δ / (2 * Real.pi) * (K + 1) = 18 * (|C| + |C₀|) + δ / (2 * Real.pi) := by
    rw [hK]
    field_simp
    ring
  have k5 : 0 < δ / (2 * Real.pi) := by positivity
  have k6 : 0 ≤ |C| + |C₀| := by positivity
  linarith

end Selberg.Explicit
