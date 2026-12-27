module

public import B0148.Overlap
public import B0148.Statements.Main
public import B0098.Classification.PureStates

@[expose] public section

namespace B0148

open Matrix B0098 B0098.Statements B0148.Statements
open scoped ComplexOrder MatrixOrder

theorem laminar_smoothing_sum_bound : LaminarSmoothingSumBound := by
  intro Λ _ _ F hF X _ _ ρ hρ ε hε
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ S ∈ F, ε S := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := by rw [hs]; exact Finset.sum_nonneg hε
  have hY : hρ.1.1.cfc Real.sqrt * (hρ.1.1.cfc Real.sqrt)ᴴ = ρ := cfc_sqrt_mul_conjTranspose hρ.1
  obtain ⟨N, hN, hNa, -, hNd⟩ := filtering_overlap X ρ hρ.1 (hρ.1.1.cfc Real.sqrt) hY
    (fun S => infLamMaxTraceBall (ε S) (marginal X S ρ))
    (fun S => infLamMaxTraceBall_nonneg _ _) F hF (hρ.1.1.cfc Real.sqrt)
    (fun S _ => by rw [hY, sub_self]; exact PosSemidef.zero)
  generalize hρ.1.1.cfc Real.sqrt = Y at hY hNa hNd
  have hloss : ∑ S ∈ F, ∑ k, max ((posSemidef_marginal X S hρ.1).1.eigenvalues k -
      infLamMaxTraceBall (ε S) (marginal X S ρ)) 0 ≤ s := by
    rw [hs]
    refine Finset.sum_le_sum fun S hS => ?_
    have hsub : Subnormalised (marginal X S ρ) :=
      ⟨posSemidef_marginal X S hρ.1, by rw [trace_marginal]; exact hρ.2⟩
    exact sum_max_sub_infLamMaxTraceBall_le hsub (hε S hS)
  have hσ : N * Y * (N * Y)ᴴ = N * ρ * Nᴴ := by
    rw [conjTranspose_mul, show N * Y * (Yᴴ * Nᴴ) = N * (Y * Yᴴ) * Nᴴ by
      simp only [Matrix.mul_assoc], hY]
  have hσY := posSemidef_self_mul_conjTranspose (N * Y)
  have htr : (N * Y * (N * Y)ᴴ).trace.re ≤ (Y * Yᴴ).trace.re := by
    rw [hσ, hY, trace_mul_cycle]
    exact re_trace_mul_le hN hρ.1
  have hfid : (Yᴴ * (N * Y)).trace.re +
      Real.sqrt (1 - (Y * Yᴴ).trace.re) * Real.sqrt (1 - (N * Y * (N * Y)ᴴ).trace.re) ≤
      fidelity ρ (N * Y * (N * Y)ᴴ) := by
    have h := norm_trace_le_traceNorm_sqrt hρ.1 hσY hY (B := N * Y) rfl
    rw [fidelity_eq hρ.1 hσY, hY,
      ← Real.sqrt_mul (x := 1 - ρ.trace.re) (by linarith [hρ.2])]
    linarith [Complex.re_le_norm (Yᴴ * (N * Y)).trace]
  have hre : (Yᴴ * (N * Y)).trace.re = (Y * Yᴴ).trace.re - (Yᴴ * (Y - N * Y)).trace.re := by
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, trace_mul_comm Yᴴ Y]
    ring
  have ht0 : 0 ≤ 1 - (Y * Yᴴ).trace.re := by rw [hY]; linarith [hρ.2]
  have hsq : 1 - (Y * Yᴴ).trace.re ≤
      Real.sqrt (1 - (Y * Yᴴ).trace.re) * Real.sqrt (1 - (N * Y * (N * Y)ᴴ).trace.re) := by
    calc 1 - (Y * Yᴴ).trace.re =
        Real.sqrt (1 - (Y * Yᴴ).trace.re) * Real.sqrt (1 - (Y * Yᴴ).trace.re) :=
          (Real.mul_self_sqrt ht0).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
  have hF : 1 - s ≤ fidelity ρ (N * ρ * Nᴴ) := by
    rw [← hσ]
    linarith
  have hP : purifiedDistance ρ (N * ρ * Nᴴ) ≤ Real.sqrt (2 * s) := by
    refine purifiedDistance_le_of_fidelity_ge X (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by linarith)]
    linarith
  have hP2 : s ≤ 1 → purifiedDistance ρ (N * ρ * Nᴴ) ^ 2 ≤ s * (2 - s) := by
    intro hs1
    have hf0 : 0 ≤ 1 - s := by linarith
    have hff : (1 - s) ^ 2 ≤ fidelity ρ (N * ρ * Nᴴ) ^ 2 := pow_le_pow_left₀ hf0 hF 2
    unfold purifiedDistance
    rcases le_total 0 (1 - fidelity ρ (N * ρ * Nᴴ) ^ 2) with h | h
    · rw [Real.sq_sqrt h]
      nlinarith
    · rw [Real.sqrt_eq_zero'.mpr h]
      nlinarith
  refine ⟨N, hN, hF, hP, hP2, fun S hS => ?_⟩
  rw [← hσ]
  apply smoothMinEntropyTrace_le_of_lamMax_le
  rcases isEmpty_or_nonempty (CfgIn X S) with hι | hι
  · rw [lamMax_of_isEmpty]
    exact infLamMaxTraceBall_nonneg _ _
  · exact (lamMax_le_iff (posSemidef_marginal X S
      (posSemidef_self_mul_conjTranspose (N * Y))).1 _).mpr (hNa S hS)

theorem smoothMinEntropyTrace_mono {ι : Type} [Fintype ι] [DecidableEq ι] {ε ε' : ℝ}
    (h : ε ≤ ε') (ω : Matrix ι ι ℂ) :
    smoothMinEntropyTrace ε ω ≤ smoothMinEntropyTrace ε' ω := by
  unfold smoothMinEntropyTrace
  exact iSup₂_mono' fun τ hτ => ⟨τ, ⟨hτ.1, hτ.2.trans h⟩, le_rfl⟩

theorem pure_smoothing_sum_bound : PureSmoothingSumBound := by
  intro Λ _ _ F hF X _ _ ψ hψ ε hε
  obtain ⟨R, hRlam, hRmem⟩ : ∃ R : Finset Λ → Finset Λ, Laminar (F.image R) ∧
      ∀ S ∈ F, R S = S ∨ R S = Finset.univ \ S := by
    rcases isEmpty_or_nonempty Λ with hΛ | ⟨⟨r⟩⟩
    · refine ⟨id, fun S _ T _ => Or.inl ?_, fun S _ => Or.inl rfl⟩
      intro x
      exact isEmptyElim x
    · refine ⟨reroot r, ((reroot_laminar Λ r F).1 hF).1, fun S _ => ?_⟩
      unfold reroot
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
  obtain ⟨ε', hε'⟩ : ∃ ε' : Finset Λ → ℝ, ε' = fun T => ∑ S ∈ F with R S = T, ε S := ⟨_, rfl⟩
  have hε'0 : ∀ T ∈ F.image R, 0 ≤ ε' T := fun T _ => by
    rw [hε']
    exact Finset.sum_nonneg fun S hS => hε S (Finset.mem_filter.mp hS).1
  have hsum : ∑ T ∈ F.image R, ε' T = ∑ S ∈ F, ε S := by
    rw [hε']
    exact Finset.sum_fiberwise_of_maps_to (fun S hS => Finset.mem_image_of_mem R hS) ε
  have hle : ∀ S ∈ F, ε S ≤ ε' (R S) := fun S hS => by
    rw [hε']
    exact Finset.single_le_sum (f := ε) (fun S' hS' => hε S' (Finset.mem_filter.mp hS').1)
      (Finset.mem_filter.mpr ⟨hS, rfl⟩)
  have hρ := subnormalised_vecMulVec hψ
  obtain ⟨N, hN, hF', hP, hP2, hS⟩ :=
    laminar_smoothing_sum_bound Λ (F.image R) hRlam X _ hρ ε' hε'0
  rw [hsum] at hF' hP hP2
  have hσ := mul_vecMulVec_mul N ψ
  have hnorm : (star (N *ᵥ ψ) ⬝ᵥ (N *ᵥ ψ)).re ≤ (star ψ ⬝ᵥ ψ).re := by
    rw [← trace_vecMulVec_star (N *ᵥ ψ), ← trace_vecMulVec_star ψ, ← hσ, trace_mul_cycle]
    exact re_trace_mul_le hN hρ.1
  rw [hσ] at hF' hP hP2
  refine ⟨N *ᵥ ψ, hnorm, hF', hP, hP2, fun S hSF => ?_⟩
  have hT := (smoothMinEntropyTrace_mono (hle S hSF) _).trans
    (hS (R S) (Finset.mem_image_of_mem R hSF))
  rw [hσ] at hT
  rcases hRmem S hSF with h | h
  · rwa [h] at hT
  · have hc := complement_smoothing Λ X ψ S (ε S) hψ
    have hc' := complement_smoothing Λ X (N *ᵥ ψ) S (ε S) (hnorm.trans hψ)
    have hm : minEntropy (marginal X S (vecMulVec (N *ᵥ ψ) (star (N *ᵥ ψ)))) =
        minEntropy (marginal X Sᶜ (vecMulVec (N *ᵥ ψ) (star (N *ᵥ ψ)))) := by
      unfold minEntropy
      rw [hc'.1]
    rw [hc.2.2, hm]
    rw [h, ← Finset.compl_eq_univ_sdiff] at hT
    exact hT

theorem smoothing_laminar_families_sharp :
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)),
      (Laminar F ↔ SimultaneousSmoothing Λ F) ∧
      (Laminar F →
        ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
          (ρ : Matrix (Cfg X) (Cfg X) ℂ), Subnormalised ρ → ∀ ε : ℝ, 0 < ε →
          ∃ N : Matrix (Cfg X) (Cfg X) ℂ, (1 - Nᴴ * N).PosSemidef ∧
            purifiedDistance ρ (N * ρ * Nᴴ) ≤ Real.sqrt (2 * F.card * ε) ∧
            ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S ρ) ≤
              minEntropy (marginal X S (N * ρ * Nᴴ))) := by
  intro Λ _ _ F
  refine ⟨(laminar_iff_smoothing Λ F).symm, fun hF X _ _ ρ hρ ε hε => ?_⟩
  obtain ⟨N, hN, -, hP, -, hS⟩ :=
    laminar_smoothing_sum_bound Λ F hF X ρ hρ (fun _ => ε) (fun _ _ => hε.le)
  rw [Finset.sum_const, nsmul_eq_mul] at hP
  refine ⟨N, hN, ?_, hS⟩
  rw [mul_assoc (2 : ℝ)]
  exact hP

theorem smoothing_pure_states_sharp :
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] (F : Finset (Finset Λ)),
      ((∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) ↔ SimultaneousSmoothingPure Λ F) ∧
      ((∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) →
        ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
          (ψ : Cfg X → ℂ), (star ψ ⬝ᵥ ψ).re ≤ 1 → ∀ ε : ℝ, 0 < ε →
          ∃ φ : Cfg X → ℂ, (star φ ⬝ᵥ φ).re ≤ (star ψ ⬝ᵥ ψ).re ∧
            purifiedDistance (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) ≤
              Real.sqrt (2 * F.card * ε) ∧
            ∀ S ∈ F, smoothMinEntropyTrace ε (marginal X S (vecMulVec ψ (star ψ))) ≤
              minEntropy (marginal X S (vecMulVec φ (star φ)))) := by
  intro Λ _ _ F
  refine ⟨(crossFree_iff_pure_smoothing Λ F).symm, fun hF X _ _ ψ hψ ε hε => ?_⟩
  obtain ⟨φ, hφ, -, hP, -, hS⟩ :=
    pure_smoothing_sum_bound Λ F hF X ψ hψ (fun _ => ε) (fun _ _ => hε.le)
  rw [Finset.sum_const, nsmul_eq_mul] at hP
  refine ⟨φ, hφ, ?_, hS⟩
  rw [mul_assoc (2 : ℝ)]
  exact hP

end B0148
