module

public import B0098.Matrix.RankOne
public import B0098.Parties.Filtering

@[expose] public section

namespace B0098

open Matrix Statements Filter Topology
open scoped ComplexOrder MatrixOrder

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (X : Λ → Type) [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

def complInEquiv (S : Finset Λ) : CfgIn X Sᶜ ≃ CfgOut X S where
  toFun w i := w ⟨i.1, Finset.mem_compl.mpr i.2⟩
  invFun v i := v ⟨i.1, Finset.mem_compl.mp i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def complOutEquiv (S : Finset Λ) : CfgOut X Sᶜ ≃ CfgIn X S where
  toFun z i := z ⟨i.1, fun h => Finset.mem_compl.mp h i.2⟩
  invFun u i := u ⟨i.1, Classical.byContradiction fun h => i.2 (Finset.mem_compl.mpr h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem join_compl (S : Finset Λ) (w : CfgIn X Sᶜ) (z : CfgOut X Sᶜ) :
    join X Sᶜ w z = join X S (complOutEquiv X S z) (complInEquiv X S w) := by
  funext i
  by_cases h : i ∈ S
  · have h' : i ∉ Sᶜ := fun h'' => Finset.mem_compl.mp h'' h
    simp only [B0098.Statements.join, dite_eq_left h, dite_eq_right h']
    rfl
  · have h' : i ∈ Sᶜ := Finset.mem_compl.mpr h
    simp only [B0098.Statements.join, dite_eq_left h', dite_eq_right h]
    rfl

def pureFactor (S : Finset Λ) (ψ : Cfg X → ℂ) : Matrix (CfgIn X S) (CfgIn X Sᶜ) ℂ :=
  Matrix.of fun u w => ψ (join X S u (complInEquiv X S w))

omit [∀ i, DecidableEq (X i)] in
theorem marginal_vecMulVec_eq (S : Finset Λ) (ψ : Cfg X → ℂ) :
    marginal X S (vecMulVec ψ (star ψ)) = pureFactor X S ψ * (pureFactor X S ψ)ᴴ := by
  ext u u'
  simp only [marginal, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply, pureFactor, of_apply,
    Pi.star_apply]
  exact (Fintype.sum_equiv (complInEquiv X S) _ _ fun _ => rfl).symm

omit [∀ i, DecidableEq (X i)] in
theorem marginal_compl_vecMulVec_eq (S : Finset Λ) (ψ : Cfg X → ℂ) :
    marginal X Sᶜ (vecMulVec ψ (star ψ)) =
      ((pureFactor X S ψ)ᴴ * pureFactor X S ψ).map (starRingEnd ℂ) := by
  ext w w'
  simp only [marginal, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply, pureFactor, of_apply,
    Pi.star_apply, Matrix.map_apply, map_sum, map_mul, starRingEnd_apply, star_star]
  refine Fintype.sum_equiv (complOutEquiv X S) _ _ fun z => ?_
  rw [join_compl X S w z, join_compl X S w' z]

theorem complement_smoothing : ComplementSmoothing := by
  intro Λ _ _ X _ _ ψ S ε hψ
  have h1 := marginal_vecMulVec_eq X S ψ
  have h2 := marginal_compl_vecMulVec_eq X S ψ
  have hsub : Subnormalised (pureFactor X S ψ * (pureFactor X S ψ)ᴴ) := by
    rw [← h1]
    exact ⟨posSemidef_marginal X S (posSemidef_vecMulVec_self_star ψ), by
      rw [trace_marginal, trace_vecMulVec_star]; exact hψ⟩
  have hP := posSemidef_conjTranspose_mul_self (pureFactor X S ψ)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2, lamMax_map_conj hP.1, lamMax_mul_conjTranspose_comm]
  · rw [h1, h2, smoothMinEntropy_map_conj hP, smoothMinEntropy_mul_conjTranspose_comm hsub]
  · rw [h1, h2, smoothMinEntropyTrace_map_conj, smoothMinEntropyTrace_mul_conjTranspose_comm hsub]

section Reroot

theorem crossing_comm (S T : Finset Λ) : Crossing S T ↔ Crossing T S := by
  unfold Crossing
  rw [Finset.inter_comm, Finset.union_comm]
  tauto

theorem crossing_compl_left (S T : Finset Λ) :
    Crossing (Finset.univ \ S) T ↔ Crossing S T := by
  have e1 : (Finset.univ \ S) ∩ T = T \ S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have e2 : (Finset.univ \ S) \ T = Finset.univ \ (S ∪ T) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  have e3 : T \ (Finset.univ \ S) = S ∩ T := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have e4 : Finset.univ \ ((Finset.univ \ S) ∪ T) = S \ T := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  unfold Crossing
  rw [e1, e2, e3, e4]
  tauto

theorem crossing_compl_right (S T : Finset Λ) :
    Crossing S (Finset.univ \ T) ↔ Crossing S T := by
  rw [crossing_comm, crossing_compl_left, crossing_comm]

theorem crossing_reroot (r : Λ) (S T : Finset Λ) :
    Crossing (reroot r S) (reroot r T) ↔ Crossing S T := by
  unfold reroot
  split_ifs
  · rw [crossing_compl_left, crossing_compl_right]
  · rw [crossing_compl_left]
  · rw [crossing_compl_right]
  · exact Iff.rfl

theorem reroot_eq_univ_or_notMem (r : Λ) (S : Finset Λ) :
    reroot r S = Finset.univ ∨ r ∉ reroot r S := by
  unfold reroot
  by_cases h : r ∈ S ∧ S ≠ Finset.univ
  · rw [ite_eq_left h]
    right
    simp [h.1]
  · rw [ite_eq_right h]
    by_cases hr : r ∈ S
    · left
      by_contra hS
      exact h ⟨hr, hS⟩
    · right
      exact hr

theorem not_nested_of_crossing {S T : Finset Λ} (h : Crossing S T) :
    ¬ (S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) := by
  obtain ⟨h1, h2, h3, -⟩ := h
  rintro (h | h | h)
  · exact Finset.sdiff_nonempty.mp h2 h
  · exact Finset.sdiff_nonempty.mp h3 h
  · exact Finset.not_disjoint_iff_nonempty_inter.mpr h1 h

theorem crossing_of_not_nested {S T : Finset Λ} {r : Λ} (hS : r ∉ S) (hT : r ∉ T)
    (h : ¬ (S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)) : Crossing S T := by
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨Finset.not_disjoint_iff_nonempty_inter.mp h3, Finset.sdiff_nonempty.mpr h1,
    Finset.sdiff_nonempty.mpr h2, ⟨r, by simp [hS, hT]⟩⟩

theorem reroot_laminar : RerootLaminar := by
  intro Λ _ _ r F
  refine ⟨fun hF => ⟨?_, Finset.card_image_le⟩, fun c hc S hS T hT hST => ?_⟩
  · intro S' hS' T' hT'
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hS'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
    rcases reroot_eq_univ_or_notMem r S with h1 | h1
    · exact Or.inr (Or.inl (by rw [h1]; exact Finset.subset_univ _))
    rcases reroot_eq_univ_or_notMem r T with h2 | h2
    · exact Or.inl (by rw [h2]; exact Finset.subset_univ _)
    by_contra h
    exact hF S hS T hT ((crossing_reroot r S T).mp (crossing_of_not_nested h1 h2 h))
  · have hc'' : ∀ A B : Finset Λ, Crossing (if c A = true then Finset.univ \ A else A)
        (if c B = true then Finset.univ \ B else B) ↔ Crossing A B := fun A B => by
      split_ifs
      · rw [crossing_compl_left, crossing_compl_right]
      · rw [crossing_compl_left]
      · rw [crossing_compl_right]
      · exact Iff.rfl
    exact not_nested_of_crossing ((hc'' S T).mpr hST)
      (hc _ (Finset.mem_image_of_mem _ hS) _ (Finset.mem_image_of_mem _ hT))

end Reroot

theorem tendsto_card_mul_sqrt (k : ℕ) :
    Tendsto (fun ε : ℝ => (k : ℝ) * Real.sqrt (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have hc : Continuous fun ε : ℝ => (k : ℝ) * Real.sqrt (2 * ε) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
  have h := hc.tendsto 0
  simp only [mul_zero, Real.sqrt_zero] at h
  exact h

theorem pure_smoothing_bound : PureSmoothingBound := by
  intro Λ _ _ F hF X _ _ ψ hψ ε hε
  obtain ⟨F', hF'lam, hF'card, hF'mem⟩ : ∃ F' : Finset (Finset Λ), Laminar F' ∧
      F'.card ≤ F.card ∧ ∀ S ∈ F, S ∈ F' ∨ Finset.univ \ S ∈ F' := by
    rcases isEmpty_or_nonempty Λ with hΛ | ⟨⟨r⟩⟩
    · refine ⟨F, fun S _ T _ => Or.inl ?_, le_rfl, fun S hS => Or.inl hS⟩
      intro x
      exact isEmptyElim x
    · obtain ⟨h1, h2⟩ := (reroot_laminar Λ r F).1 hF
      refine ⟨F.image (reroot r), h1, h2, fun S hS => ?_⟩
      have hm := Finset.mem_image_of_mem (reroot r) hS
      unfold reroot at hm
      split_ifs at hm
      · exact Or.inr hm
      · exact Or.inl hm
  have hρ := subnormalised_vecMulVec hψ
  obtain ⟨N, hN, hP, hS⟩ := laminar_smoothing_bound Λ F' hF'lam X _ hρ ε hε
  have hσ := mul_vecMulVec_mul N ψ
  have hnorm : (star (N *ᵥ ψ) ⬝ᵥ (N *ᵥ ψ)).re ≤ (star ψ ⬝ᵥ ψ).re := by
    rw [← trace_vecMulVec_star (N *ᵥ ψ), ← trace_vecMulVec_star ψ, ← hσ, trace_mul_cycle]
    exact re_trace_mul_le hN hρ.1
  refine ⟨N *ᵥ ψ, hnorm, ?_, fun S hSF => ?_⟩
  · rw [← hσ]
    exact hP.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hF'card) (Real.sqrt_nonneg _))
  · rcases hF'mem S hSF with h | h
    · rw [← hσ]
      exact hS S h
    · have hc := complement_smoothing Λ X ψ S ε hψ
      have hc' := complement_smoothing Λ X (N *ᵥ ψ) S ε (hnorm.trans hψ)
      have hm : minEntropy (marginal X S (vecMulVec (N *ᵥ ψ) (star (N *ᵥ ψ)))) =
          minEntropy (marginal X Sᶜ (vecMulVec (N *ᵥ ψ) (star (N *ᵥ ψ)))) := by
        unfold minEntropy
        rw [hc'.1]
      rw [hc.2.2, hm, ← hσ]
      rw [← Finset.compl_eq_univ_sdiff] at h
      exact hS _ h

theorem simultaneousSmoothingPure_of_noCrossing {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {F : Finset (Finset Λ)} (hF : ∀ S ∈ F, ∀ T ∈ F, ¬ Crossing S T) :
    SimultaneousSmoothingPure Λ F := by
  refine ⟨fun ε => (F.card : ℝ) * Real.sqrt (2 * ε), tendsto_card_mul_sqrt F.card, ?_⟩
  intro X _ _ ψ hψ ε hε
  obtain ⟨φ, hφ, hP, hS⟩ := pure_smoothing_bound Λ F hF X ψ hψ ε hε
  refine ⟨vecMulVec φ (star φ), subnormalised_vecMulVec (hφ.trans hψ), hP, fun S hS' => ?_⟩
  have hsub : Subnormalised (marginal X S (vecMulVec ψ (star ψ))) :=
    ⟨posSemidef_marginal X S (posSemidef_vecMulVec_self_star ψ), by
      rw [trace_marginal, trace_vecMulVec_star]; exact hψ⟩
  exact (smoothing_ball_inclusion _ ε _ hsub).trans (hS S hS')

end B0098
