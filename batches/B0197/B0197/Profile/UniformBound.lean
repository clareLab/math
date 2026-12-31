module

public import B0197.Profile.Compactness

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem exists_eventually_abs_apply_le (hk : 0 < k) [Fact (0 < k)]
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {M α A K : ℝ} (hM : ∀ n, ‖Λ n‖ ≤ M)
    (hα : ProfileBound Λ α) (hA : 0 ≤ A) (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (x : Heis k) (m : ℤ) (G : HorizontalFields k), (∀ y, ‖G y‖ ≤ A) →
      (∀ y y', ‖G y - G y'‖ ≤ K * (2 : ℝ) ^ (-m) * heisDist y y') →
      (∀ y, 4 * (2 : ℝ) ^ m < heisDist x y → G y = 0) → |Λ n G| ≤ A * α + δ := by
  by_contra hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  simp only [not_forall, not_le, exists_prop] at hbad
  choose x m G hGA hGK hGs hGbad using hbad
  set τ : ℕ → Heis k ≃ₜ Heis k := fun n => coordinateMap (x n) (m n) with hτ
  set H : ℕ → HorizontalFields k := fun n => pullback (τ n).symm (G n) with hHdef
  have hHG : ∀ n, pushforward (τ n) (Λ (φ n)) (H n) = Λ (φ n) (G n) := fun n => by
    rw [pushforward_apply]
    congr 1
    ext y
    simp only [hHdef, pullback_apply, Homeomorph.symm_apply_apply]
  have hHy : ∀ n y, H n y = G n (x n * dilation ((2 : ℝ) ^ m n) y) := fun n y => by
    simp only [hHdef, pullback_apply, hτ, coordinateMap_symm_apply]
  have hpos : ∀ n, (0 : ℝ) < (2 : ℝ) ^ m n := fun n => zpow_pos two_pos _
  have hHA : ∀ n y, ‖H n y‖ ≤ A := fun n y => by
    rw [hHy]
    exact hGA n _
  have hHs : ∀ n y, 4 < heisDist 1 y → H n y = 0 := fun n y hy => by
    rw [hHy]
    refine hGs n _ ?_
    rw [heisDist_eq_one_left, inv_mul_cancel_left, ← dilation_one ((2 : ℝ) ^ m n),
      heisDist_dilation hk (hpos n)]
    linarith [mul_lt_mul_of_pos_left hy (hpos n)]
  have hHK : ∀ n y y', ‖H n y - H n y'‖ ≤ K * heisDist y y' := fun n y y' => by
    rw [hHy, hHy]
    refine (hGK n _ _).trans (le_of_eq ?_)
    rw [heisDist_mul_left, heisDist_dilation hk (hpos n), zpow_neg]
    field_simp
  obtain ⟨ψ₁, hψ₁, H₀, hH₀⟩ := exists_tendsto_subseq_of_lipschitz H hK hHA hHs hHK
  have : SecondCountableTopology (HorizontalFields k) := secondCountableTopology_zeroAtInfty
  obtain ⟨ψ₂, L, hψ₂, -, hL⟩ := exists_weakStar_subseq (Λ := fun n =>
    pushforward (τ (ψ₁ n)) (Λ (φ (ψ₁ n)))) (M := M) fun n =>
      (norm_pushforward_le _ _).trans (hM _)
  have hprof : IsProfile (Λ ∘ (φ ∘ ψ₁ ∘ ψ₂)) (fun n => (x (ψ₁ (ψ₂ n)), m (ψ₁ (ψ₂ n)))) L :=
    fun G => hL G
  have hLα := hα _ (hφ.comp (hψ₁.comp hψ₂)) _ _ hprof
  have hH₀A : ‖H₀‖ ≤ A := by
    have h1 : Tendsto (fun n => ‖H (ψ₁ n)‖) atTop (𝓝 ‖H₀‖) := (continuous_norm.tendsto _).comp hH₀
    exact le_of_tendsto' h1 fun n => norm_zeroAtInfty_le hA fun y => hHA _ y
  have hlim : Tendsto (fun n => pushforward (τ (ψ₁ (ψ₂ n))) (Λ (φ (ψ₁ (ψ₂ n))))
      (H (ψ₁ (ψ₂ n)))) atTop (𝓝 (L H₀)) := by
    have h1 : Tendsto (fun n => pushforward (τ (ψ₁ (ψ₂ n))) (Λ (φ (ψ₁ (ψ₂ n))))
        (H (ψ₁ (ψ₂ n)) - H₀)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n => M * ‖H (ψ₁ (ψ₂ n)) - H₀‖) atTop (𝓝 0) := by
        have h3 := ((hH₀.comp hψ₂.tendsto_atTop).sub_const H₀).norm.const_mul M
        simpa only [sub_self, norm_zero, mul_zero, Function.comp_apply] using h3
      refine squeeze_zero_norm (fun n => ?_) h2
      refine ((ContinuousLinearMap.le_opNorm _ _)).trans ?_
      exact mul_le_mul_of_nonneg_right ((norm_pushforward_le _ _).trans (hM _)) (norm_nonneg _)
    have h4 := h1.add (hL H₀)
    rw [zero_add] at h4
    refine h4.congr fun n => ?_
    rw [map_sub, sub_add_cancel]
  have hlim' : Tendsto (fun n => Λ (φ (ψ₁ (ψ₂ n))) (G (ψ₁ (ψ₂ n)))) atTop (𝓝 (L H₀)) :=
    hlim.congr fun n => hHG _
  have hLH : |L H₀| ≤ A * α := by
    rw [← Real.norm_eq_abs]
    refine (L.le_opNorm H₀).trans ?_
    rw [mul_comm A]
    exact mul_le_mul hLα hH₀A (norm_nonneg _) ((norm_nonneg L).trans hLα)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim' δ hδ
  have h5 := hN N le_rfl
  have h6 := hGbad (ψ₁ (ψ₂ N))
  rw [Real.dist_eq] at h5
  have h7 := abs_sub_abs_le_abs_sub (Λ (φ (ψ₁ (ψ₂ N))) (G (ψ₁ (ψ₂ N)))) (L H₀)
  linarith

end

end B0197
