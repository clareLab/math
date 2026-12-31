module

public import B0197.Profile.MollifierLocal

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem gradientField_eq_sum (hk : 0 < k) (a : Test k) :
    gradientField hk a = ∑ j ∈ a.support, layerField hk j (a j) := by
  ext1 x
  refine ext_inner_right ℝ fun v => ?_
  obtain ⟨p, rfl⟩ := (horizontalEquiv k).surjective v
  rw [inner_gradientField_eq_sum, finset_sum_apply_fields, sum_inner]
  exact Finset.sum_congr rfl fun j _ => (inner_layerField_eq_layerComponent hk j (a j) x p).symm

theorem apply_gradientField (hk : 0 < k) (L : StrongDual ℝ (HorizontalFields k)) (a : Test k) :
    L (gradientField hk a) = ∑ j ∈ a.support, inner ℝ (layerTransform hk j L) (a j) := by
  rw [gradientField_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => (inner_layerTransform hk j L (a j)).symm

theorem apply_gradientField_eq_zero (hk : 0 < k) {L : StrongDual ℝ (HorizontalFields k)}
    (hV : ∀ j, layerTransform hk j L = 0) (a : Test k) : L (gradientField hk a) = 0 := by
  rw [apply_gradientField]
  exact Finset.sum_eq_zero fun j _ => by rw [hV j, inner_zero_left]

variable [Fact (0 < k)]

def LocallyFlat (hk : 0 < k) (H : ℕ → HorizontalFields k) (φ : ℕ → ℕ) (c : ℕ → Heis k × ℤ) :
    Prop :=
  ∃ (κ C B : ℝ) (Y : ℕ → HorizontalFields k) (a : ℕ → Test k), 0 ≤ C ∧
    (∀ n, H (φ n) = pullback (coordinateMap (c n).1 (c n).2) (Y n) + κ • gradientField hk (a n)) ∧
    (∀ n y, ‖Y n y‖ ≤ B) ∧
    (∀ R, Tendsto (fun n => ∫ y in closedBall (1 : Heis k) R, ‖Y n y‖) atTop (𝓝 0)) ∧
    ∀ n (L : StrongDual ℝ (HorizontalFields k)) (E : ℝ),
      (∀ J, auxiliaryEnergy hk J L ≤ E) → |L (Y n)| ≤ C * √E

theorem LocallyFlat.comp {hk : 0 < k} {H : ℕ → HorizontalFields k} {φ : ℕ → ℕ}
    {c : ℕ → Heis k × ℤ} (h : LocallyFlat hk H φ c) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    LocallyFlat hk H (φ ∘ ψ) (c ∘ ψ) := by
  obtain ⟨κ, C, B, Y, a, hC, h1, h2, h3, h4⟩ := h
  exact ⟨κ, C, B, Y ∘ ψ, a ∘ ψ, hC, fun n => h1 (ψ n), fun n => h2 (ψ n),
    fun R => (h3 R).comp hψ.tendsto_atTop, fun n => h4 (ψ n)⟩


theorem tendsto_profile_apply_of_locallyFlat (hk : 0 < k)
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} (hE : EnergyVanishes hk Λ)
    {c : ℕ → Heis k × ℤ} {L : StrongDual ℝ (HorizontalFields k)} (hL : IsProfile Λ c L)
    {H : ℕ → HorizontalFields k} (hflat : LocallyFlat hk H id c) :
    Tendsto (fun n => L (pullback (coordinateMap (c n).1 (c n).2).symm (H n))) atTop (𝓝 0) := by
  obtain ⟨κ, C', B, Y, a, hC', hdec, hYB, hYloc, hYA⟩ := hflat
  have hV : ∀ j, layerTransform hk j L = 0 := layerTransform_eq_zero_of_isProfile hk hE hL
  have e : ∀ n, L (pullback (coordinateMap (c n).1 (c n).2).symm (H n)) = L (Y n) := fun n => by
    have h : H n = pullback (coordinateMap (c n).1 (c n).2) (Y n) + κ • gradientField hk (a n) :=
      hdec n
    have hY : pullback (coordinateMap (c n).1 (c n).2).symm
        (pullback (coordinateMap (c n).1 (c n).2) (Y n)) = Y n := by
      ext1 y
      simp only [pullback_apply, Homeomorph.apply_symm_apply]
    have hF : L (pullback (coordinateMap (c n).1 (c n).2).symm (gradientField hk (a n))) = 0 :=
      apply_gradientField_eq_zero hk (layerTransform_recenter hk _ _ hV) (a n)
    rw [h, map_add, map_smul, map_add, map_smul, hY, hF, smul_zero, add_zero]
  simp_rw [e]
  obtain ⟨C₀, -, hC₀⟩ := exists_auxiliaryEnergy_profile_le hk
  have hLE : ∀ J, auxiliaryEnergy hk J L ≤ C₀ * ‖L‖ ^ 2 := hC₀ Λ c L hE hL
  rw [Metric.tendsto_atTop]
  intro θ hθ
  obtain ⟨ε', hε', hmol⟩ := exists_mollify_auxiliaryEnergy_le hk L hLE
    (η := (θ / (2 * (C' + 1))) ^ 2) (by positivity)
  have hm := tendsto_mollify_apply hk L ε' hYB hYloc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hm (θ / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1
  have h2 := hYA n (L - mollify L ε') _ hmol
  rw [Real.sqrt_sq (by positivity), sub_apply] at h2
  have h3 : C' * (θ / (2 * (C' + 1))) < θ / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h4 := abs_sub_abs_le_abs_sub (L (Y n)) (mollify L ε' (Y n))
  linarith

theorem exists_eventually_abs_apply_le_of_insertion (hk : 0 < k) {C₁ C₂ : ℝ}
    (hsh : ∀ (Λ : ℕ → StrongDual ℝ (HorizontalFields k)) (M α : ℝ), (∀ n, ‖Λ n‖ ≤ M) →
      0 ≤ α → ProfileBound Λ α → ∀ ε > 0, ∀ δ > 0, ∀ᶠ n in atTop, ∀ J : Finset ℤ,
        |auxiliaryEnergy hk J (Λ n) - layerEnergy hk J (Λ n)| ≤
          C₁ * M ^ 2 * α / ε + C₂ * M * ε + δ)
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {M : ℝ} (hM : ∀ n, ‖Λ n‖ ≤ M)
    (hE : EnergyVanishes hk Λ) {H : ℕ → HorizontalFields k} {C : ℝ}
    (hH : ∀ n (L : StrongDual ℝ (HorizontalFields k)) (E : ℝ),
      (∀ J, auxiliaryEnergy hk J L ≤ E) → |L (H n)| ≤ C * √E)
    (hloc : ∀ (φ : ℕ → ℕ) (c : ℕ → Heis k × ℤ) (L : StrongDual ℝ (HorizontalFields k)),
      StrictMono φ → IsProfile (Λ ∘ φ) c L → L ≠ 0 →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ LocallyFlat hk H (φ ∘ ψ) (c ∘ ψ))
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ n in atTop,
      |Λ (φ n) (H (φ n))| ≤ C * √(4 * C₁ * M ^ 2 * ε + 2 * C₂ * M * ε + 2 * δ) + δ := by
  have hM0 : 0 ≤ M := (norm_nonneg (Λ 0)).trans (hM 0)
  obtain ⟨P, φ, c, L, hD, hB⟩ := exists_extraction hk hM hE (η := ε ^ 2) (by positivity)
    (LocallyFlat hk H) (fun φ c ψ hψ h => h.comp hψ) hloc
  obtain ⟨hφ, hL, -, horth, hflat, -⟩ := hD
  have hV : ∀ p j, layerTransform hk j (L p) = 0 := fun p j =>
    layerTransform_eq_zero_of_isProfile hk (hE.comp hφ) (hL p) j
  have hsumL : ∑ p, ‖L p‖ ≤ M := sum_norm_le_of_orthogonal hk (Λ := Λ ∘ φ)
    (fun n => hM (φ n)) c L hL (fun p y => measure_singleton_eq_zero_of_layerTransform hk (hV p) y)
    horth
  have hρM : ∀ n, ‖remainder (Λ ∘ φ) c L n‖ ≤ 2 * M := fun n =>
    (norm_remainder_le _ c L n).trans (by simp only [Function.comp_apply]; linarith [hM (φ n)])
  have hρE : EnergyVanishes hk (remainder (Λ ∘ φ) c L) :=
    energyVanishes_remainder (hE.comp hφ) c L hV
  have hshρ := hsh (remainder (Λ ∘ φ) c L) (2 * M) (ε ^ 2) hρM (sq_nonneg ε) hB ε hε δ hδ
  have hrem : ∀ᶠ n in atTop, |remainder (Λ ∘ φ) c L n (H (φ n))| ≤
      C * √(4 * C₁ * M ^ 2 * ε + 2 * C₂ * M * ε + 2 * δ) := by
    filter_upwards [hshρ, hρE δ hδ] with n h1 h2
    refine hH (φ n) _ _ fun J => ?_
    have h3 := (abs_le.1 (h1 J)).2
    have h4 := h2 J
    have e : C₁ * (2 * M) ^ 2 * ε ^ 2 / ε = 4 * C₁ * M ^ 2 * ε := by
      field_simp
      ring
    linarith
  have hprof : ∀ p, Tendsto (fun n => L p (pullback (coordinateMap (c p n).1 (c p n).2).symm
      (H (φ n)))) atTop (𝓝 0) := fun p =>
    tendsto_profile_apply_of_locallyFlat hk (hE.comp hφ) (hL p) (H := H ∘ φ) (hflat p)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin P)) fun p _ => hprof p
  rw [Finset.sum_const_zero] at hsum
  refine ⟨φ, hφ, ?_⟩
  have hsumev : ∀ᶠ n in atTop, |∑ p, L p (pullback (coordinateMap (c p n).1 (c p n).2).symm
      (H (φ n)))| < δ := by
    filter_upwards [hsum.eventually (Metric.ball_mem_nhds 0 hδ)] with n hn
    rwa [Real.dist_eq, sub_zero] at hn
  filter_upwards [hrem, hsumev] with n h1 h2
  have e : Λ (φ n) (H (φ n)) = remainder (Λ ∘ φ) c L n (H (φ n)) +
      ∑ p, L p (pullback (coordinateMap (c p n).1 (c p n).2).symm (H (φ n))) := by
    simp only [remainder, sub_apply, sum_apply, pushforward_apply, Function.comp_apply]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2.le)

theorem tendsto_apply_of_insertion (hk : 0 < k)
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {M : ℝ} (hM : ∀ n, ‖Λ n‖ ≤ M)
    (hE : EnergyVanishes hk Λ) {H : ℕ → HorizontalFields k} {C : ℝ} (hC0 : 0 ≤ C)
    (hH : ∀ n (L : StrongDual ℝ (HorizontalFields k)) (E : ℝ),
      (∀ J, auxiliaryEnergy hk J L ≤ E) → |L (H n)| ≤ C * √E)
    (hloc : ∀ (φ : ℕ → ℕ) (c : ℕ → Heis k × ℤ) (L : StrongDual ℝ (HorizontalFields k)),
      StrictMono φ → IsProfile (Λ ∘ φ) c L → L ≠ 0 →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ LocallyFlat hk H (φ ∘ ψ) (c ∘ ψ)) :
    Tendsto (fun n => Λ n (H n)) atTop (𝓝 0) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hsh⟩ := exists_shell_estimate hk
  have hM0 : 0 ≤ M := (norm_nonneg (Λ 0)).trans (hM 0)
  set K := 4 * C₁ * M ^ 2 + 2 * C₂ * M with hKdef
  have hK : 0 ≤ K := by positivity
  rw [Metric.tendsto_atTop]
  intro θ hθ
  by_contra hcon
  have hfreq : ∃ᶠ n in atTop, θ ≤ |Λ n (H n)| := by
    rw [frequently_atTop]
    intro N
    by_contra h2
    refine hcon ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_contra h3
    exact h2 ⟨n, hn, not_lt.1 h3⟩
  obtain ⟨φ₀, hφ₀, hbad⟩ := extraction_of_frequently_atTop hfreq
  set t := min (θ / 4) ((θ / (2 * C + 2)) ^ 2) with htdef
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  set ε := min 1 (t / (2 * (K + 1))) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨φ, hφ, hev⟩ := exists_eventually_abs_apply_le_of_insertion hk hsh
    (Λ := Λ ∘ φ₀) (fun n => hM (φ₀ n)) (hE.comp hφ₀) (H := H ∘ φ₀) (fun n => hH (φ₀ n))
    (fun φ c L hφ hL hL0 => hloc (φ₀ ∘ φ) c L (hφ₀.comp hφ) hL hL0) hε (δ := t / 4)
    (by positivity)
  obtain ⟨n, hn⟩ := hev.exists
  have h1 := hbad (φ n)
  simp only [Function.comp_apply] at hn
  have h2 : 4 * C₁ * M ^ 2 * ε + 2 * C₂ * M * ε + 2 * (t / 4) ≤ t := by
    have h3 : ε ≤ t / (2 * (K + 1)) := min_le_right _ _
    have h4 : K * ε ≤ t / 2 := by
      calc K * ε ≤ K * (t / (2 * (K + 1))) := mul_le_mul_of_nonneg_left h3 hK
        _ ≤ t / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
    have e : 4 * C₁ * M ^ 2 * ε + 2 * C₂ * M * ε = K * ε := by
      rw [hKdef]
      ring
    linarith
  have h5 : √(4 * C₁ * M ^ 2 * ε + 2 * C₂ * M * ε + 2 * (t / 4)) ≤ θ / (2 * C + 2) := by
    refine (Real.sqrt_le_sqrt h2).trans ?_
    refine (Real.sqrt_le_sqrt (min_le_right _ _)).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have h6 : C * (θ / (2 * C + 2)) < θ / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h7 : t ≤ θ / 4 := min_le_left _ _
  have h8 := mul_le_mul_of_nonneg_left h5 hC0
  linarith

end

end B0197
