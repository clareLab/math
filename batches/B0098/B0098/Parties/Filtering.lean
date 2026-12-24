module

public import B0098.Parties.Ampliation
public import B0098.Matrix.Clipping

@[expose] public section

namespace B0098

open Matrix Statements Filter Topology
open scoped ComplexOrder MatrixOrder

section Distance

variable {m n : Type} [Fintype m] [Fintype n]

noncomputable def pairDistance (Y Y' : Matrix m n ℂ) (s s' : ℝ) : ℝ :=
  Real.sqrt (frobeniusNorm (Y - Y') ^ 2 + (s - s') ^ 2)

theorem pairDistance_triangle (Y Y' Y'' : Matrix m n ℂ) (s s' s'' : ℝ) :
    pairDistance Y Y'' s s'' ≤ pairDistance Y Y' s s' + pairDistance Y' Y'' s' s'' := by
  unfold pairDistance
  obtain ⟨p, hp⟩ : ∃ p, p = frobeniusNorm (Y - Y') := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = frobeniusNorm (Y' - Y'') := ⟨_, rfl⟩
  have h1 : frobeniusNorm (Y - Y'') ≤ p + q := by
    have h := frobeniusNorm_add_le (Y - Y') (Y' - Y'')
    rwa [sub_add_sub_cancel, ← hp, ← hq] at h
  have hp0 : 0 ≤ p := hp ▸ frobeniusNorm_nonneg _
  have hq0 : 0 ≤ q := hq ▸ frobeniusNorm_nonneg _
  rw [← hp, ← hq]
  have ha : 0 ≤ p ^ 2 + (s - s') ^ 2 := by positivity
  have hb : 0 ≤ q ^ 2 + (s' - s'') ^ 2 := by positivity
  have hc : p * q + (s - s') * (s' - s'') ≤
      Real.sqrt (p ^ 2 + (s - s') ^ 2) * Real.sqrt (q ^ 2 + (s' - s'') ^ 2) := by
    rw [← Real.sqrt_mul ha]
    exact (le_abs_self _).trans
      (Real.abs_le_sqrt (by nlinarith [sq_nonneg (p * (s' - s'') - (s - s') * q)]))
  have h3 : (Real.sqrt (p ^ 2 + (s - s') ^ 2) + Real.sqrt (q ^ 2 + (s' - s'') ^ 2)) ^ 2 =
      (p ^ 2 + (s - s') ^ 2) + (q ^ 2 + (s' - s'') ^ 2) +
        2 * (Real.sqrt (p ^ 2 + (s - s') ^ 2) * Real.sqrt (q ^ 2 + (s' - s'') ^ 2)) := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    ring
  have h4 : frobeniusNorm (Y - Y'') ^ 2 ≤ (p + q) ^ 2 :=
    pow_le_pow_left₀ (frobeniusNorm_nonneg _) h1 2
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  nlinarith [h3, h4, hc]

theorem frobeniusNorm_sub_sq (Y Y' : Matrix m n ℂ) :
    frobeniusNorm (Y - Y') ^ 2 =
      (Y * Yᴴ).trace.re + (Y' * Y'ᴴ).trace.re - 2 * (Yᴴ * Y').trace.re := by
  have e : (Y'ᴴ * Y).trace.re = (Yᴴ * Y').trace.re := by
    rw [show Y'ᴴ * Y = (Yᴴ * Y')ᴴ by rw [conjTranspose_mul, conjTranspose_conjTranspose],
      trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [frobeniusNorm_sq_eq_re_trace, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, trace_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re,
    Complex.sub_re, trace_mul_comm Yᴴ Y, trace_mul_comm Y'ᴴ Y']
  linarith

end Distance

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (X : Λ → Type) [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

theorem filtering (ρ₀ : Matrix (Cfg X) (Cfg X) ℂ) (hρ₀ : ρ₀.PosSemidef) (a : Finset Λ → ℝ)
    (ha : ∀ S, 0 ≤ a S) :
    ∀ F : Finset (Finset Λ), Laminar F → ∀ Y : Matrix (Cfg X) (Cfg X) ℂ,
      (Y * Yᴴ).trace.re ≤ 1 →
      (∀ S ∈ F, (marginal X S ρ₀ - marginal X S (Y * Yᴴ)).PosSemidef) →
      ∃ N : Matrix (Cfg X) (Cfg X) ℂ, (1 - Nᴴ * N).PosSemidef ∧
        (∀ S ∈ F, (a S • (1 : Matrix (CfgIn X S) (CfgIn X S) ℂ) -
          marginal X S (N * Y * (N * Y)ᴴ)).PosSemidef) ∧
        (∀ T : Finset Λ, ∀ c : ℝ, 0 ≤ c → (∀ S ∈ F, S ⊆ T ∨ Disjoint S T) →
          (c • (1 : Matrix (CfgIn X T) (CfgIn X T) ℂ) - marginal X T (Y * Yᴴ)).PosSemidef →
          (c • (1 : Matrix (CfgIn X T) (CfgIn X T) ℂ) -
            marginal X T (N * Y * (N * Y)ᴴ)).PosSemidef) ∧
        pairDistance Y (N * Y) (Real.sqrt (1 - (Y * Yᴴ).trace.re))
            (Real.sqrt (1 - (N * Y * (N * Y)ᴴ).trace.re)) ≤
          ∑ S ∈ F, Real.sqrt (2 *
            ∑ k, max ((posSemidef_marginal X S hρ₀).1.eigenvalues k - a S) 0) := by
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
  intro hF Y hY hYF
  rcases F.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, ?_, fun S hS => absurd hS (Finset.notMem_empty S), fun T c _ _ h => ?_, ?_⟩
    · rw [conjTranspose_one, Matrix.one_mul, sub_self]
      exact PosSemidef.zero
    · rwa [Matrix.one_mul]
    · rw [Matrix.one_mul, Finset.sum_empty]
      simp [pairDistance, frobeniusNorm]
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
  have htr : (N₁ * Y * (N₁ * Y)ᴴ).trace.re ≤ (Y * Yᴴ).trace.re := by
    rw [hρ₁, trace_mul_cycle]
    exact re_trace_mul_le hN₁c hYY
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
    ih (F.erase S) (Finset.erase_ssubset hS) hlam (N₁ * Y) (htr.trans hY) hY₁F
  have hstep : pairDistance Y (N₁ * Y) (Real.sqrt (1 - (Y * Yᴴ).trace.re))
      (Real.sqrt (1 - (N₁ * Y * (N₁ * Y)ᴴ).trace.re)) ≤
      Real.sqrt (2 * ∑ k, max (hω.1.eigenvalues k - a S) 0) := by
    unfold pairDistance
    apply Real.sqrt_le_sqrt
    have hfro := frobeniusNorm_sub_sq Y (N₁ * Y)
    have hR : (Yᴴ * (N₁ * Y)).trace.re = (C * marginal X S (Y * Yᴴ)).trace.re := by
      rw [trace_mul_comm, Matrix.mul_assoc, hN₁, trace_ampliation_mul]
    have h1 := re_trace_mul_nonneg hC1 hYS
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at h1
    have h2 := re_trace_one_sub_mul C (marginal X S (Y * Yᴴ))
    rw [trace_marginal] at h2
    have ht0 : 0 ≤ 1 - (Y * Yᴴ).trace.re := by linarith
    have ht1 : 0 ≤ 1 - (N₁ * Y * (N₁ * Y)ᴴ).trace.re := by linarith
    have hs0 := Real.sq_sqrt ht0
    have hs1 := Real.sq_sqrt ht1
    have hmono : Real.sqrt (1 - (Y * Yᴴ).trace.re) ≤
        Real.sqrt (1 - (N₁ * Y * (N₁ * Y)ᴴ).trace.re) :=
      Real.sqrt_le_sqrt (by linarith)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - (Y * Yᴴ).trace.re)) (sub_nonneg.mpr hmono)]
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
  · rw [Matrix.mul_assoc N' N₁ Y, ← Finset.add_sum_erase F _ hS]
    exact (pairDistance_triangle _ _ _ _ _ _).trans (add_le_add hstep hN'd)

theorem purifiedDistance_le_of_fidelity_ge {ρ σ : Matrix (Cfg X) (Cfg X) ℂ} {s : ℝ}
    (hs : 0 ≤ s) (hF : 1 - s ^ 2 / 2 ≤ fidelity ρ σ) : purifiedDistance ρ σ ≤ s := by
  have hF0 := fidelity_nonneg ρ σ
  unfold purifiedDistance
  rw [Real.sqrt_le_left hs]
  by_cases h1 : 1 ≤ s
  · nlinarith [sq_nonneg (fidelity ρ σ)]
  · have hu : 0 ≤ 1 - s ^ 2 / 2 := by nlinarith
    nlinarith [mul_le_mul hF hF hu hF0, sq_nonneg (s ^ 2)]

theorem laminar_smoothing_bound : LaminarSmoothingBound := by
  intro Λ _ _ F hF X _ _ ρ hρ ε hε
  have hY : hρ.1.1.cfc Real.sqrt * (hρ.1.1.cfc Real.sqrt)ᴴ = ρ := cfc_sqrt_mul_conjTranspose hρ.1
  obtain ⟨N, hN, hNa, -, hNd⟩ := filtering X ρ hρ.1 (fun S => infLamMaxTraceBall ε (marginal X S ρ))
    (fun S => infLamMaxTraceBall_nonneg _ _) F hF (hρ.1.1.cfc Real.sqrt) (by rw [hY]; exact hρ.2)
    (fun S _ => by rw [hY, sub_self]; exact PosSemidef.zero)
  generalize hρ.1.1.cfc Real.sqrt = Y at hY hNa hNd
  have hσ : N * Y * (N * Y)ᴴ = N * ρ * Nᴴ := by
    rw [conjTranspose_mul, show N * Y * (Yᴴ * Nᴴ) = N * (Y * Yᴴ) * Nᴴ by
      simp only [Matrix.mul_assoc], hY]
  have hσP : (N * ρ * Nᴴ).PosSemidef := hρ.1.mul_mul_conjTranspose_same N
  refine ⟨N, hN, ?_, fun S hS => ?_⟩
  · have hloss : ∑ S ∈ F, Real.sqrt (2 * ∑ k, max ((posSemidef_marginal X S hρ.1).1.eigenvalues k -
        infLamMaxTraceBall ε (marginal X S ρ)) 0) ≤ F.card * Real.sqrt (2 * ε) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun S _ => Real.sqrt_le_sqrt ?_
      have hsub : Subnormalised (marginal X S ρ) :=
        ⟨posSemidef_marginal X S hρ.1, by rw [trace_marginal]; exact hρ.2⟩
      have := sum_max_sub_infLamMaxTraceBall_le hsub hε.le
      linarith
    have hd := hNd.trans hloss
    rw [← hσ]
    have hσY := posSemidef_self_mul_conjTranspose (N * Y)
    refine purifiedDistance_le_of_fidelity_ge X (by positivity) ?_
    have hfid : (Yᴴ * (N * Y)).trace.re +
        Real.sqrt (1 - (Y * Yᴴ).trace.re) * Real.sqrt (1 - (N * Y * (N * Y)ᴴ).trace.re) ≤
        fidelity ρ (N * Y * (N * Y)ᴴ) := by
      have h := norm_trace_le_traceNorm_sqrt hρ.1 hσY hY (B := N * Y) rfl
      rw [fidelity_eq hρ.1 hσY, hY,
        ← Real.sqrt_mul (x := 1 - ρ.trace.re) (by linarith [hρ.2])]
      linarith [Complex.re_le_norm (Yᴴ * (N * Y)).trace]
    have hd0 : 0 ≤ pairDistance Y (N * Y) (Real.sqrt (1 - (Y * Yᴴ).trace.re))
        (Real.sqrt (1 - (N * Y * (N * Y)ᴴ).trace.re)) := Real.sqrt_nonneg _
    have hsq : pairDistance Y (N * Y) (Real.sqrt (1 - (Y * Yᴴ).trace.re))
        (Real.sqrt (1 - (N * Y * (N * Y)ᴴ).trace.re)) ^ 2 =
        2 - 2 * ((Yᴴ * (N * Y)).trace.re +
          Real.sqrt (1 - (Y * Yᴴ).trace.re) * Real.sqrt (1 - (N * Y * (N * Y)ᴴ).trace.re)) := by
      have htr : (N * Y * (N * Y)ᴴ).trace.re ≤ (Y * Yᴴ).trace.re := by
        rw [hσ, hY, trace_mul_cycle]
        exact re_trace_mul_le hN hρ.1
      have ht0 : 0 ≤ 1 - (Y * Yᴴ).trace.re := by rw [hY]; linarith [hρ.2]
      unfold pairDistance
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), frobeniusNorm_sub_sq, sub_sq,
        Real.sq_sqrt ht0,
        Real.sq_sqrt (show 0 ≤ 1 - (N * Y * (N * Y)ᴴ).trace.re by linarith)]
      ring
    nlinarith [hsq, hd, hd0, hfid]
  · rw [← hσ]
    apply smoothMinEntropyTrace_le_of_lamMax_le
    rcases isEmpty_or_nonempty (CfgIn X S) with hι | hι
    · rw [lamMax_of_isEmpty]
      exact infLamMaxTraceBall_nonneg _ _
    · exact (lamMax_le_iff (posSemidef_marginal X S
        (posSemidef_self_mul_conjTranspose (N * Y))).1 _).mpr (hNa S hS)

theorem simultaneousSmoothing_of_laminar {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {F : Finset (Finset Λ)} (hF : Laminar F) : SimultaneousSmoothing Λ F := by
  refine ⟨fun ε => (F.card : ℝ) * Real.sqrt (2 * ε), tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
  · have hc : Continuous fun ε : ℝ => (F.card : ℝ) * Real.sqrt (2 * ε) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
    have h := hc.tendsto 0
    simp only [mul_zero, Real.sqrt_zero] at h
    exact h
  · intro X _ _ ρ hρ ε hε
    obtain ⟨N, hN, hP, hS⟩ := laminar_smoothing_bound Λ F hF X ρ hρ ε hε
    have htr : (N * ρ * Nᴴ).trace.re ≤ 1 := by
      rw [trace_mul_cycle]
      exact (re_trace_mul_le hN hρ.1).trans hρ.2
    refine ⟨N * ρ * Nᴴ, ⟨hρ.1.mul_mul_conjTranspose_same N, htr⟩, hP, fun S hS' => ?_⟩
    have hsub : Subnormalised (marginal X S ρ) :=
      ⟨posSemidef_marginal X S hρ.1, by rw [trace_marginal]; exact hρ.2⟩
    exact (smoothing_ball_inclusion _ ε _ hsub).trans (hS S hS')

end B0098
