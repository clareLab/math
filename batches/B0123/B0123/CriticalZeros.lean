module

public import B0123.PhaseIdentity
public import SelbergOrthogonality.ZeroCount.RvM

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology Set B0072

theorem analyticOrderNatAt_mul_pow {g : ℂ → ℂ} (hg : Differentiable ℂ g) (k : ℕ) {ρ : ℂ}
    (hρ : ρ ≠ 1) : analyticOrderNatAt (fun s => g s * (s - 1) ^ k) ρ = analyticOrderNatAt g ρ := by
  have hq : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ k) ρ := by fun_prop
  have h0 : analyticOrderAt (fun s : ℂ => (s - 1) ^ k) ρ = 0 :=
    hq.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr hρ))
  have e : (fun s => g s * (s - 1) ^ k) = g * fun s : ℂ => (s - 1) ^ k := rfl
  rw [analyticOrderNatAt, analyticOrderNatAt, e, analyticOrderAt_mul (hg.analyticAt ρ) hq, h0,
    add_zero]

theorem criticalPoint_ne_one (t : ℝ) : criticalPoint t ≠ 1 := fun e =>
  criticalPoint_sub_one_ne_zero t (sub_eq_zero.mpr e)

variable {a : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ} {g : ℂ → ℂ}

theorem sum_le_zerosIn (hsa : SelbergClass a) (hfa : HasFunctionalEquation a G m g) {t₀ U : ℝ}
    (ht₀ : Selberg.ZeroCount.htop G.toArchimedean < t₀) (S : Finset ℝ)
    (hS : ∀ x ∈ S, t₀ ≤ x ∧ x ≤ t₀ + U ∧ g (criticalPoint x) = 0) :
    ∑ x ∈ S, (analyticOrderNatAt g (criticalPoint x) : ℝ) ≤ Selberg.zerosIn g t₀ U := by
  have hC := (hasFunctionalEquation_iff a G m g).mp hfa
  have hE := (hasEulerProduct_iff a).mp hsa.2.2.1
  have hg2 : g 2 ≠ 0 := left_ne_zero_of_mul (mul_pow_ne_zero_of_one_lt (m := 0) hsa hfa 2
    (by norm_num))
  set K : Set ℂ := Complex.re ⁻¹' Icc 0 1 ∩ Complex.im ⁻¹' Icc t₀ (t₀ + U) with hK
  have hKc : IsCompact K := by
    have : K = Icc 0 1 ×ℂ Icc t₀ (t₀ + U) := rfl
    rw [this]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hfin := Selberg.ZeroCount.finite_zeros_compact hfa.1 hg2 hKc
  set Z := hfin.toFinset with hZ
  have hmem : ∀ ρ : ℂ, g ρ = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U ↔ ρ ∈ Z := by
    intro ρ
    rw [hZ, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have hs := Selberg.ZeroCount.zero_strip hC hE (by linarith) h0
      exact ⟨⟨⟨hs.1, hs.2⟩, ⟨h1, h2⟩⟩, h0⟩
    · rintro ⟨⟨-, h1, h2⟩, h0⟩
      exact ⟨h0, h1, h2⟩
  have hz : Selberg.zerosIn g t₀ U = ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) := by
    unfold Selberg.zerosIn
    exact finsum_cond_eq_sum_of_cond_iff _ fun {ρ} _ => hmem ρ
  rw [hz, ← Finset.sum_image (f := fun ρ => (analyticOrderNatAt g ρ : ℝ))
    (fun x _ y _ e => criticalPoint_injective e)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) fun _ _ _ => Nat.cast_nonneg _
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hρ
  obtain ⟨h1, h2, h3⟩ := hS x hx
  exact (hmem _).mp ⟨h3, by simpa [criticalPoint] using h1, by simpa [criticalPoint] using h2⟩

theorem exists_sum_orders_le (hsa : SelbergClass a) (hfa : HasFunctionalEquation a G m g) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ S : Finset ℝ,
      (∀ x ∈ S, T / 2 ≤ x ∧ x ≤ 5 * T / 2 ∧ g (criticalPoint x) = 0) →
      ∑ x ∈ S, (analyticOrderNatAt g (criticalPoint x) : ℝ) ≤
        G.degree / Real.pi * T * Real.log T + C * T := by
  have hC := (hasFunctionalEquation_iff a G m g).mp hfa
  have hE := (hasEulerProduct_iff a).mp hsa.2.2.1
  obtain ⟨C, T₀, hrvm⟩ := hC.rvm hsa.1 hE
  set h₀ := Selberg.ZeroCount.htop G.toArchimedean
  refine ⟨5 * |C|, max (max (2 * T₀) (2 * h₀ + 2)) 4, fun T hT S hS => ?_⟩
  have hT4 : 4 ≤ T := le_trans (le_max_right _ _) hT
  have hT₀ : T₀ ≤ T / 2 := by
    have := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT); linarith
  have hTh : h₀ < T / 2 := by
    have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT); linarith
  have hdeg : G.toArchimedean.degree = G.degree := G.degree_toArchimedean
  set f : ℝ → ℝ := fun x => (analyticOrderNatAt g (criticalPoint x) : ℝ)
  have hsplit : ∑ x ∈ S, f x = ∑ x ∈ S.filter (fun x => x ≤ T), f x +
      ∑ x ∈ (S.filter fun x => ¬x ≤ T).filter (fun x => x ≤ 2 * T), f x +
      ∑ x ∈ (S.filter fun x => ¬x ≤ T).filter (fun x => ¬x ≤ 2 * T), f x := by
    rw [add_assoc, Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not]
  have h1 := sum_le_zerosIn hsa hfa (t₀ := T / 2) (U := T / 2) hTh (S.filter fun x => x ≤ T)
    fun x hx => by
      rw [Finset.mem_filter] at hx
      obtain ⟨h1, -, h3⟩ := hS x hx.1
      exact ⟨h1, by linarith [hx.2], h3⟩
  have h2 := sum_le_zerosIn hsa hfa (t₀ := T) (U := T) (by linarith)
    ((S.filter fun x => ¬x ≤ T).filter fun x => x ≤ 2 * T) fun x hx => by
      simp only [Finset.mem_filter] at hx
      obtain ⟨-, -, h3⟩ := hS x hx.1.1
      exact ⟨by linarith [hx.1.2], by linarith [hx.2], h3⟩
  have h3 := sum_le_zerosIn hsa hfa (t₀ := 2 * T) (U := T / 2) (by linarith)
    ((S.filter fun x => ¬x ≤ T).filter fun x => ¬x ≤ 2 * T) fun x hx => by
      simp only [Finset.mem_filter] at hx
      obtain ⟨-, h2, h3⟩ := hS x hx.1.1
      exact ⟨by linarith [hx.2], by linarith, h3⟩
  have hT0 : 0 < T := by linarith
  have hl1 : Real.log (T / 2) = Real.log T - Real.log 2 := Real.log_div hT0.ne' two_ne_zero
  have hl3 : Real.log (2 * T) = Real.log 2 + Real.log T := Real.log_mul two_ne_zero hT0.ne'
  have r1 := (abs_le.mp (hrvm (T / 2) (T / 2) hT₀ (by linarith) le_rfl)).2
  have r2 := (abs_le.mp (hrvm T T (by linarith) (by linarith) le_rfl)).2
  have r3 := (abs_le.mp (hrvm (2 * T) (T / 2) (by linarith) (by linarith) (by linarith))).2
  rw [hdeg, hl1] at r1
  rw [hdeg] at r2
  rw [hdeg, hl3] at r3
  have hlog : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hl2T : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have hC1 : C * (T / 2 + (Real.log T - Real.log 2)) ≤
      |C| * (T / 2 + (Real.log T - Real.log 2)) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have hC2 : C * (T + Real.log T) ≤ |C| * (T + Real.log T) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have hC3 : C * (T / 2 + (Real.log 2 + Real.log T)) ≤
      |C| * (T / 2 + (Real.log 2 + Real.log T)) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have hmain : G.degree / (2 * Real.pi) * (T / 2) * (Real.log T - Real.log 2) +
      G.degree / (2 * Real.pi) * T * Real.log T +
      G.degree / (2 * Real.pi) * (T / 2) * (Real.log 2 + Real.log T) =
      G.degree / Real.pi * T * Real.log T := by
    field_simp
    ring
  have hCa : 0 ≤ |C| := abs_nonneg C
  have hCl : |C| * Real.log T ≤ |C| * T := mul_le_mul_of_nonneg_left hlog hCa
  rw [hsplit]
  linarith

end B0123
