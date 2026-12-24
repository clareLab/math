module

public import B0098.Classification.Consequences

@[expose] public section

namespace B0098

open Matrix Statements Filter Topology B0031 B0031.Statements B0036.Statements
open scoped ComplexOrder MatrixOrder

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n : ℕ}

theorem half_le_purifiedDistance {S T : Finset Λ} {a b c : Λ} (haS : a ∈ S) (haT : a ∈ T)
    (hbS : b ∈ S) (hbT : b ∉ T) (hcT : c ∈ T) (hcS : c ∉ S)
    (hexp : Real.exp (-(n : ℝ) / 2000000) ≤ 3 / 4)
    (htr : (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ).trace.re = 1)
    {σ : Matrix (Cfg (copyLabels Λ n)) (Cfg (copyLabels Λ n)) ℂ} (hσ : Subnormalised σ)
    (hσS : (Real.exp (-(n * rate)) •
      (1 : Matrix (CfgIn (copyLabels Λ n) S) (CfgIn (copyLabels Λ n) S) ℂ) -
        marginal (copyLabels Λ n) S σ).PosSemidef)
    (hσT : (Real.exp (-(n * rate)) •
      (1 : Matrix (CfgIn (copyLabels Λ n) T) (CfgIn (copyLabels Λ n) T) ℂ) -
        marginal (copyLabels Λ n) T σ).PosSemidef) :
    1 / 2 ≤ purifiedDistance (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ) σ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Cfg (copyLabels Λ n) × (Fin n → Fin 2) → ℂ,
      ψ = fun p => Matrix.of (embeddedState n a b c cutAB) p.1 p.2 := ⟨_, rfl⟩
  have hτ := posSemidef_self_mul_conjTranspose (Matrix.of (embeddedState n a b c cutAB))
  obtain ⟨σ', hσ'1, hσ'2, hσ'3⟩ := exists_lift (Matrix.of (embeddedState n a b c cutAB)) hσ.1
    (0 : Fin n → Fin 2)
  rw [← hψ] at hσ'3
  have hPSD := hσ'1.submatrix (copiesEquiv Λ n)
  have htr' : ((σ'.submatrix (copiesEquiv Λ n) (copiesEquiv Λ n)).trace).re ≤ 1 := by
    rw [trace_submatrix_equiv]
    have h : σ'.trace = σ.trace := by
      rw [Matrix.trace, Fintype.sum_prod_type, Matrix.trace]
      exact Finset.sum_congr rfl fun x _ => congrFun (congrFun hσ'2 x) x
    rw [h]
    exact hσ.2
  have hmarg : ∀ R : Finset Λ, (Real.exp (-(n * rate)) •
      (1 : Matrix (CfgIn (copyLabels Λ n) R) (CfgIn (copyLabels Λ n) R) ℂ) -
        marginal (copyLabels Λ n) R σ).PosSemidef →
      (Real.exp (-(n * rate)) •
        (1 : Matrix (Fin n → {o // o ∈ liftSet R} → Fin 2)
          (Fin n → {o // o ∈ liftSet R} → Fin 2) ℂ) -
          marginalOn (liftSet R)
            (σ'.submatrix (copiesEquiv Λ n) (copiesEquiv Λ n))).PosSemidef := by
    intro R hR
    rw [marginalOn_submatrix_copiesEquiv, hσ'2]
    have h := hR.submatrix (insideCopies (n := n) R)
    rw [smul_one_sub_submatrix_of_injective (insideCopies_injective R)] at h
    exact h
  obtain ⟨-, -, hle⟩ := B0036.crossing_marginals (Option Λ) (some a) (some b) (some c) none
    (liftSet S) (liftSet T) (some_mem_liftSet.mpr haS) (some_mem_liftSet.mpr haT)
    (some_mem_liftSet.mpr hbS) (fun h => hbT (some_mem_liftSet.mp h)) (some_mem_liftSet.mpr hcT)
    (fun h => hcS (some_mem_liftSet.mp h)) (none_notMem_liftSet S) (none_notMem_liftSet T) n _
    hPSD htr' (Or.inr ⟨hmarg S hσS, hmarg T hσT⟩)
  have hΦ : embeddedPow (some a) (some b) (some c) none n = fun z => ψ (copiesEquiv Λ n z) := by
    rw [hψ]
    funext z
    exact embeddedPow_eq a b c z
  rw [hΦ, star_comp_dotProduct_submatrix_mulVec (copiesEquiv Λ n) ψ σ'] at hle
  have hF2 := hσ'3.trans hle
  have hfid : fidelity (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ) σ =
      traceNorm (hτ.1.cfc Real.sqrt * hσ.1.1.cfc Real.sqrt) := by
    rw [fidelity_eq hτ hσ.1, htr, sub_self, zero_mul, Real.sqrt_zero, add_zero]
  unfold purifiedDistance
  rw [hfid]
  have hsq : 1 / 4 ≤ 1 - traceNorm (hτ.1.cfc Real.sqrt * hσ.1.1.cfc Real.sqrt) ^ 2 := by
    linarith
  calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ _ := Real.sqrt_le_sqrt hsq

theorem posSemidef_smul_one_sub_marginal_normalised {R : Finset Λ} {r₁ r₂ s : Λ}
    (e : Pair → Pair → Word) (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R) (hne : r₁ ≠ r₂) (hs : s ∉ R)
    (he : pairMarginal e (rhoPow n) = ∑ J : Fin n → Fin 4,
      ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ) • vecMulVec (uJ J) (star (uJ J)))
    {ε : ℝ} (hε : 0 < ε)
    (hη1 : Real.exp (-(2 * n * (1 / 2000) ^ 2 / Real.log 3 ^ 2)) ≤ ε ^ 2)
    (hη2 : Real.exp (-(2 * n * (1 / 2000) ^ 2 / Real.log 3 ^ 2)) ≤ 1 / 2)
    (hn2 : 2 * Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) ≤
      Real.exp (-(n * rate)))
    {σ : Matrix (Cfg (copyLabels Λ n)) (Cfg (copyLabels Λ n)) ℂ} (hσ : σ.PosSemidef)
    (h : smoothMinEntropyNormalised ε (marginal (copyLabels Λ n) R
      (Matrix.of (embeddedState n r₁ r₂ s e) * (Matrix.of (embeddedState n r₁ r₂ s e))ᴴ)) ≤
        minEntropy (marginal (copyLabels Λ n) R σ)) :
    (Real.exp (-(n * rate)) •
      (1 : Matrix (CfgIn (copyLabels Λ n) R) (CfgIn (copyLabels Λ n) R) ℂ) -
        marginal (copyLabels Λ n) R σ).PosSemidef := by
  rw [marginal_embeddedState_eq_mul e h₁ h₂ hne hs he] at h
  have hμ : ∀ J : Fin n → Fin 4, 0 ≤ ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) :=
    fun J => Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
  have hw := typical_weight n (1 / 2000) (by norm_num)
  generalize hηdef : ∑ J : Fin n → Fin 4,
      (if Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) <
          ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6)
        then ∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) else 0) = η at hw
  obtain ⟨Γ, hΓ, htrΓ, hlam, hP⟩ := exists_normalised_truncation _
    (isometry_extension_mul h₁ h₂ hne) _ hμ (sum_prod_weight n) (Real.exp_pos _).le hηdef
    (by linarith)
  have hPε : purifiedDistance ((extensionMatrix (pairEmbedding n R r₁ r₂) * witnessBasis n) *
      diagonal (fun J : Fin n → Fin 4 =>
        ((∏ i, (if J i = 0 then (1 / 2 : ℝ) else 1 / 6) : ℝ) : ℂ)) *
      (extensionMatrix (pairEmbedding n R r₁ r₂) * witnessBasis n)ᴴ) Γ ≤ ε :=
    hP.trans ((Real.sqrt_le_sqrt (hw.trans hη1)).trans_eq (Real.sqrt_sq hε.le))
  have hre : Γ.trace.re = 1 := by rw [htrΓ, Complex.one_re]
  have h1 := (minEntropy_le_iff hΓ _).mp ((le_iSup₂_of_le Γ ⟨hΓ, hre, hPε⟩ le_rfl).trans h)
  have hσR := posSemidef_marginal (copyLabels Λ n) R hσ
  refine (lamMax_le_iff hσR.1 _).mp (h1.trans (hlam.trans ?_))
  have hc := Real.exp_pos (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000)))
  have hηh : η ≤ 1 / 2 := hw.trans hη2
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hηh (Real.exp_pos (-(n * rate))).le]

theorem not_exists_normalised_smoothing (F : Finset (Finset Λ)) :
    ¬ ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ρ : Matrix (Cfg X) (Cfg X) ℂ), Subnormalised ρ → ∀ ε : ℝ, 0 < ε →
        ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
          purifiedDistance ρ σ ≤ g ε ∧
          ∀ S ∈ F, smoothMinEntropy ε (marginal X S ρ) ≤ minEntropy (marginal X S σ) := by
  rintro ⟨g, hg, h⟩
  obtain ⟨ε, hgε, hε⟩ : ∃ ε, g ε < 1 ∧ ε ∈ Set.Ioi (0 : ℝ) :=
    ((hg.eventually (gt_mem_nhds one_pos)).and self_mem_nhdsWithin).exists
  obtain ⟨σ, -, htr, hP, -⟩ := h (fun _ => Unit) 0 ⟨PosSemidef.zero, by simp⟩ ε hε
  have hF : fidelity 0 σ = 0 := by
    simp [fidelity, traceNorm, htr]
  have hP1 : purifiedDistance 0 σ = 1 := by
    simp [purifiedDistance, hF]
  linarith

theorem laminar_of_normalised_smoothing {F : Finset (Finset Λ)}
    (hsm : ∃ g : ℝ → ℝ, Tendsto g (𝓝[>] 0) (𝓝 0) ∧
      ∀ (X : Λ → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
        (ρ : Matrix (Cfg X) (Cfg X) ℂ), ρ.PosSemidef → ρ.trace = 1 → ∀ ε : ℝ, 0 < ε →
        ∃ σ : Matrix (Cfg X) (Cfg X) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
          purifiedDistance ρ σ ≤ g ε ∧
          ∀ S ∈ F, smoothMinEntropyNormalised ε (marginal X S ρ) ≤
            minEntropy (marginal X S σ)) : Laminar F := by
  by_contra hF
  simp only [Laminar, not_forall] at hF
  obtain ⟨S, hS, T, hT, hST⟩ := hF
  obtain ⟨a, haS, haT⟩ := Finset.not_disjoint_iff.mp fun h => hST (Or.inr (Or.inr h))
  obtain ⟨b, hbS, hbT⟩ := Finset.not_subset.mp fun h => hST (Or.inl h)
  obtain ⟨c, hcT, hcS⟩ := Finset.not_subset.mp fun h => hST (Or.inr (Or.inl h))
  have hab : a ≠ b := fun h => hbT (h ▸ haT)
  have hac : a ≠ c := fun h => hcS (h ▸ haS)
  obtain ⟨g, hg, hsm⟩ := hsm
  obtain ⟨ε, hgε, hε⟩ : ∃ ε, g ε < 1 / 2 ∧ ε ∈ Set.Ioi (0 : ℝ) :=
    ((hg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα : 0 < 2 * (1 / 2000 : ℝ) ^ 2 / Real.log 3 ^ 2 := div_pos (by norm_num) (pow_pos hL 2)
  obtain ⟨N₁, hN₁⟩ := exists_nat_exp_le hα (half_pos (pow_pos hε0 2))
  obtain ⟨N₂, hN₂⟩ := exists_nat_exp_le hα (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₃, hN₃⟩ := exists_nat_exp_le (α := 1 / 2000000) (δ := 3 / 4) (by norm_num)
    (by norm_num)
  obtain ⟨N₄, hN₄⟩ := exists_nat_gt (2000 * Real.log 2)
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ : ∃ n, N₁ ≤ n ∧ N₂ ≤ n ∧ N₃ ≤ n ∧ N₄ ≤ n :=
    ⟨max (max N₁ N₂) (max N₃ N₄), le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hrw : ∀ m : ℕ, -(2 * (m : ℝ) * (1 / 2000) ^ 2 / Real.log 3 ^ 2) =
      -(2 * (1 / 2000) ^ 2 / Real.log 3 ^ 2 * m) := fun m => by ring
  have hη1 : Real.exp (-(2 * n * (1 / 2000) ^ 2 / Real.log 3 ^ 2)) ≤ ε ^ 2 := by
    rw [hrw]
    linarith [hN₁ n hn1, pow_pos hε0 2]
  have hη2 : Real.exp (-(2 * n * (1 / 2000) ^ 2 / Real.log 3 ^ 2)) ≤ 1 / 2 := by
    rw [hrw]
    exact hN₂ n hn2
  have hexp : Real.exp (-(n : ℝ) / 2000000) ≤ 3 / 4 := by
    rw [show -(n : ℝ) / 2000000 = -(1 / 2000000 * n) by ring]
    exact hN₃ n hn3
  have hn2c : 2 * Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) ≤
      Real.exp (-(n * rate)) := by
    have e2 : 2 * Real.exp (-(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) =
        Real.exp (Real.log 2 + -(n * (Real.log 2 + Real.log 3 / 2 - 1 / 2000))) := by
      rw [Real.exp_add, Real.exp_log (by norm_num)]
    have hn4' : 2000 * Real.log 2 ≤ n := by
      have : (N₄ : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    rw [e2, rate]
    exact Real.exp_le_exp.mpr (by linarith)
  have hτ := posSemidef_self_mul_conjTranspose (Matrix.of (embeddedState n a b c cutAB))
  have hmS := marginal_embeddedState_eq_mul (n := n) cutAB haS hbS hab hcS
    (pairMarginal_cutAB_rhoPow n)
  have htr : (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ).trace.re = 1 := by
    rw [← trace_marginal (copyLabels Λ n) S, hmS,
      trace_mul_diagonal_mul_conjTranspose (isometry_extension_mul haS hbS hab), sum_prod_weight]
  have htrC : (Matrix.of (embeddedState n a b c cutAB) *
      (Matrix.of (embeddedState n a b c cutAB))ᴴ).trace = 1 := by
    rw [trace_eq_ofReal hτ, htr, Complex.ofReal_one]
  obtain ⟨σ, hσ, hσtr, hP, hS'⟩ := hsm (copyLabels Λ n) _ hτ htrC ε hε0
  have hσsub : Subnormalised σ := ⟨hσ, by rw [hσtr, Complex.one_re]⟩
  have hσS := posSemidef_smul_one_sub_marginal_normalised (n := n) cutAB haS hbS hab hcS
    (pairMarginal_cutAB_rhoPow n) hε0 hη1 hη2 hn2c hσ (hS' S hS)
  have hσT : (Real.exp (-(n * rate)) •
      (1 : Matrix (CfgIn (copyLabels Λ n) T) (CfgIn (copyLabels Λ n) T) ℂ) -
        marginal (copyLabels Λ n) T σ).PosSemidef := by
    have h := hS' T hT
    rw [← embeddedState_cutAC a b c] at h
    exact posSemidef_smul_one_sub_marginal_normalised (n := n) cutAC haT hcT hac hbT
      (pairMarginal_cutAC_rhoPow n) hε0 hη1 hη2 hn2c hσ h
  have hge := half_le_purifiedDistance haS haT hbS hbT hcT hcS hexp htr hσsub hσS hσT
  linarith

theorem normalisation_variants : NormalisationVariants := fun _ _ _ F =>
  ⟨laminar_of_normalised_smoothing, not_exists_normalised_smoothing F⟩

end B0098
