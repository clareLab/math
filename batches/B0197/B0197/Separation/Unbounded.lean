module

public import B0197.Separation.Estimates
public import B0197.Classes.Reduction

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Set Metric
open scoped ZeroAtInfty

noncomputable section

variable {k l : ℕ}

theorem false_of_ballDistortion (hk : 0 < k) (hkl : k < l) {C : ℝ}
    (hC : ∀ R : ℕ, BallDistortionLE l (evaluationSpan k hk) R C) : False := by
  have hl : 0 < l := hk.trans hkl
  have : Fact (0 < l) := ⟨hl⟩
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨L, A, hL, hA, happ⟩ := exists_smooth_approximant hl hC
  choose S ψ v hdiff hder hdist using fun n : ℕ => happ 4 ((n : ℝ) + 1) (by positivity)
  set V : ℕ → Heis l → lp (fun _ : testBall k => ℝ) ⊤ :=
    fun n γ => (v n γ : lp (fun _ : testBall k => ℝ) ⊤) with hV
  set f : ℕ → Heis l → lp (fun _ : testBall k => ℝ) ⊤ :=
    fun n => approxSum (S n) (ψ n) (V n) with hf
  have hfcoe : ∀ n g, f n g =
      ((∑ γ ∈ S n, ψ n γ g • v n γ : evaluationSpan k hk) :
        lp (fun _ : testBall k => ℝ) ⊤) := by
    intro n g
    simp [hf, approxSum, hV]
  have hdcoe : ∀ n g p, approxDeriv (S n) (ψ n) (V n) g p =
      ((∑ γ ∈ S n, horizontalDeriv (ψ n γ) g p • v n γ : evaluationSpan k hk) :
        lp (fun _ : testBall k => ℝ) ⊤) := by
    intro n g p
    simp [approxDeriv, hV]
  have hdiff' : ∀ n, ∀ g ∈ closedBall (1 : Heis l) 4, ∀ γ ∈ S n,
      DifferentiableAt ℝ (coordRep (ψ n γ)) (coordEquiv l g) := fun n g hg γ _ =>
    hdiff n g (mem_closedBall_iff_heisDist.1 hg) γ
  have hder' : ∀ n, ∀ g ∈ closedBall (1 : Heis l) 4, ∀ p,
      ‖approxDeriv (S n) (ψ n) (V n) g p‖ ≤ L * horizNorm p := fun n g hg p => by
    rw [hdcoe]
    exact hder n g (mem_closedBall_iff_heisDist.1 hg) p
  have hup : ∀ n : ℕ, ∀ g ∈ closedBall (1 : Heis l) 4, ∀ h ∈ closedBall (1 : Heis l) 4,
      ‖f n g - f n h‖ ≤ L * heisDist g h + A / ((n : ℝ) + 1) := fun n g hg h hh => by
    rw [hfcoe, hfcoe, ← Submodule.coe_sub]
    exact (hdist n g h (mem_closedBall_iff_heisDist.1 hg) (mem_closedBall_iff_heisDist.1 hh)).2
  have hlow : ∀ n : ℕ, ∀ g ∈ closedBall (1 : Heis l) 4, ∀ h ∈ closedBall (1 : Heis l) 4,
      heisDist g h - A / ((n : ℝ) + 1) ≤ ‖f n g - f n h‖ := fun n g hg h hh => by
    rw [hfcoe, hfcoe, ← Submodule.coe_sub]
    exact (hdist n g h (mem_closedBall_iff_heisDist.1 hg) (mem_closedBall_iff_heisDist.1 hh)).1
  have hcontf : ∀ n, ∀ g ∈ closedBall (1 : Heis l) 4, ContinuousAt (f n) g := by
    intro n g hg
    have hψ : ∀ γ, ContinuousAt (ψ n γ) g := fun γ =>
      ((hdiff n g (mem_closedBall_iff_heisDist.1 hg) γ).continuousAt.comp
        continuous_coord.continuousAt : ContinuousAt (coordRep (ψ n γ) ∘ coordEquiv l) g)
    show Tendsto (fun g => ∑ γ ∈ S n, ψ n γ g • V n γ) (𝓝 g)
      (𝓝 (∑ γ ∈ S n, ψ n γ g • V n γ))
    exact tendsto_finsetSum _ fun γ _ => (hψ γ).smul continuousAt_const
  choose y hy hyM hyB using fun n => exists_derivative_lifts hk (S n) (ψ n) (V n)
    (fun γ => (v n γ).2) measurableSet_closedBall (hder' n)
  have hMy0 : 0 ≤ 3 * max L 0 := by positivity
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Heis l, DenseRange u :=
    ⟨_, TopologicalSpace.denseRange_denseSeq (Heis l)⟩
  obtain ⟨tj, htj⟩ : ∃ tj : ℕ → ℝ, tj = fun j : ℕ => 1 / ((j : ℝ) + 1) := ⟨_, rfl⟩
  have htj0 : ∀ j, 0 < tj j := fun j => by rw [htj]; positivity
  obtain ⟨cz, hcz_def⟩ : ∃ cz : ℝ, cz = heisDist (1 : Heis l) ⟨0, 0, 1⟩ := ⟨_, rfl⟩
  have hcz : 2 ≤ cz := by
    have h := two_sqrt_le_heisDist hl (⟨0, 0, 1⟩ : Heis l)
    have e : (⟨0, 0, 1⟩ : Heis l).t = 1 := rfl
    rw [e, abs_one, Real.sqrt_one, mul_one] at h
    rw [hcz_def]
    exact h
  have hcz0 : 0 < cz := by linarith only [hcz]
  choose a ha using fun n q => exists_norming_test
    ((tj (Nat.unpair q).2)⁻¹ • (f n (u (Nat.unpair q).1 * dilation (tj (Nat.unpair q).2)
      ⟨0, 0, 1⟩) - f n (u (Nat.unpair q).1)))
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  obtain ⟨tst, htst_eq⟩ : ∃ tst : ℕ → ℕ → Test k, ∀ n q, tst n q = (a n q : Test k) :=
    ⟨fun n q => (a n q : Test k), fun _ _ => rfl⟩
  have htst : ∀ n q, tst n q ∈ testBall k := fun n q => by rw [htst_eq]; exact (a n q).2
  have : TopologicalSpace.SeparableSpace (HorizontalFields k) := by
    have := secondCountableTopology_zeroAtInfty (X := Heis k) (E := HorizontalSpace k)
    infer_instance
  obtain ⟨ϑ0, hϑ0⟩ : ∃ ϑ0 : ℕ → HorizontalFields k, DenseRange ϑ0 :=
    ⟨_, TopologicalSpace.denseRange_denseSeq _⟩
  obtain ⟨ϑn, hϑn_eq⟩ : ∃ ϑn : ℕ → HorizontalFields k,
      ∀ θ, ϑn θ = (1 + ‖ϑ0 θ‖)⁻¹ • ϑ0 θ := ⟨_, fun _ => rfl⟩
  have hϑn : ∀ θ, ‖ϑn θ‖ ≤ 1 := fun θ => by
    have hp : (0 : ℝ) < 1 + ‖ϑ0 θ‖ := by positivity
    rw [hϑn_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp]
    linarith only [norm_nonneg (ϑ0 θ)]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → Heis k ≃ₜ Heis k, ∀ π n, T π n =
      coordinateMap (listedSystem (fun n => tst n (Nat.unpair π).1)
        (Nat.unpair (Nat.unpair π).2).1 (Nat.unpair (Nat.unpair (Nat.unpair π).2).2).1 n).1
      (listedSystem (fun n => tst n (Nat.unpair π).1)
        (Nat.unpair (Nat.unpair π).2).1 (Nat.unpair (Nat.unpair (Nat.unpair π).2).2).1 n).2 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨ϑ', hϑ'_eq⟩ : ∃ ϑ' : ℕ → HorizontalFields k,
      ∀ π, ϑ' π = ϑn (Nat.unpair (Nat.unpair (Nat.unpair π).2).2).2 := ⟨_, fun _ => rfl⟩
  have hϑ' : ∀ π, ‖ϑ' π‖ ≤ 1 := fun π => by rw [hϑ'_eq]; exact hϑn _
  obtain ⟨D, hD_eq⟩ : ∃ D : Set (Fin l ⊕ Fin l → ℝ),
      D = range (Pi.map fun _ : Fin l ⊕ Fin l => ((↑) : ℚ → ℝ)) := ⟨_, rfl⟩
  have hD : Dense D := by
    rw [hD_eq]
    exact DenseRange.piMap fun _ => Rat.denseRange_cast
  have hDc : D.Countable := by
    rw [hD_eq]
    exact countable_range _
  have hQ : (D ∪ (fun ξ => horizCoord (symplecticPartner (horizVector ξ))) '' D).Countable :=
    hDc.union (hDc.image _)
  obtain ⟨ν, Ξ, g₀, hν, hg₀, HL, Hlim, hac, HN⟩ :=
    exists_good_point hk (y := y) hy hMy0 hyM tst htst T hϑ' hQ
  have hg₀1 : heisDist 1 g₀ ≤ 1 := by
    have h := mem_ball.1 hg₀
    rw [dist_eq_heisDist, heisDist_comm] at h
    exact h.le
  obtain ⟨mass, hmass⟩ : ∃ mass : ℝ, mass = (pointMeasure Ξ g₀).real univ := ⟨_, rfl⟩
  have hmass0 : 0 ≤ mass := by rw [hmass]; exact measureReal_nonneg
  obtain ⟨dK, hdK_def⟩ : ∃ dK : ℝ, dK = (Module.finrank ℝ (HorizontalSpace k) : ℝ) + 1 :=
    ⟨_, rfl⟩
  have hdK : 1 ≤ dK := by rw [hdK_def]; simp
  have hdK' : (Module.finrank ℝ (HorizontalSpace k) : ℝ) ≤ dK := by rw [hdK_def]; simp
  obtain ⟨cardI, hcardI⟩ : ∃ cardI : ℝ, cardI = (Fintype.card (Fin l ⊕ Fin l) : ℝ) := ⟨_, rfl⟩
  have hcardI0 : 0 ≤ cardI := by rw [hcardI]; positivity
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = 32 * dK * cardI * (mass + 1) / cz + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    have : 0 ≤ 32 * dK * cardI * (mass + 1) / cz := by positivity
    rw [hR_def]
    linarith only [this]
  have hR0 : 0 < R := by linarith only [hR1]
  have hRbound : 4 * dK * cardI * (mass + 1) / R ≤ cz / 8 := by
    have e : cz * (32 * dK * cardI * (mass + 1) / cz + 1) = 32 * dK * cardI * (mass + 1) + cz := by
      field_simp
    rw [div_le_div_iff₀ hR0 (by norm_num), hR_def, e]
    linarith only [hcz0]
  obtain ⟨εsel, hεsel⟩ : ∃ εsel : ℝ, εsel = cz / (16 * dK * R) := ⟨_, rfl⟩
  have hεsel0 : 0 < εsel := by rw [hεsel]; positivity
  have hdim : Module.finrank ℝ (HorizontalSpace k) < Fintype.card (Fin l ⊕ Fin l) := by
    simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
    omega
  have hWm : ∀ i, Measurable fun y => tableMatrix Ξ g₀ y i := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin l ⊕ Fin l => HorizontalSpace k) i).continuous.measurable.comp
      ((stronglyMeasurable_tableDirection Ξ).measurable.comp measurable_prodMk_left)
  have : Nonempty (Fin l ⊕ Fin l) := ⟨Sum.inl ⟨0, hl⟩⟩
  obtain ⟨P, vs, χs, hvs, hχA, hχ1, hsel, hmassχ⟩ := exists_kernel_selection (pointMeasure Ξ g₀)
    hdim hWm (norm_tableMatrix_le Ξ g₀) hD (polynomialSubgroup k) one_mem_polynomialSubgroup
    dense_polynomialSubgroup hεsel0
  have hP0 : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h, Finset.range_zero, Finset.sum_empty] at hχ1
      have h2 := congrArg (fun F : C(TableSpace k, ℝ) => F (tableZero k)) hχ1
      simp at h2
    · exact h
  choose Pp hPp using hχA
  obtain ⟨ρζ, hρζ_def⟩ : ∃ ρζ : ℝ, ρζ = cz / (16 * (L + 1)) := ⟨_, rfl⟩
  have hρζ : 0 < ρζ := by rw [hρζ_def]; positivity
  have hLρ : 4 * L * ρζ ≤ heisDist (1 : Heis l) ⟨0, 0, 1⟩ / 4 := by
    rw [← hcz_def, hρζ_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hcz0]
  have hζc := continuous_averagingKernel (l := l) ρζ
  have hζs := hasCompactSupport_averagingKernel (l := l) ρζ
  have hζ0 : ∀ u : Heis l, 0 ≤ averagingKernel ρζ u := averagingKernel_nonneg hρζ
  have hζ1 : ∫ u, averagingKernel (l := l) ρζ u = 1 := integral_averagingKernel hρζ
  have hζne : ∀ u : Heis l, averagingKernel ρζ u ≠ 0 → heisDist 1 u ≤ ρζ :=
    fun u hu => averagingKernel_ne_zero hu
  have hζt : ∀ u ∈ tsupport (averagingKernel (l := l) ρζ), heisDist 1 u ≤ ρζ :=
    fun u hu => mem_tsupport_averagingKernel hu
  have hζB := abs_averagingKernel_le (l := l) hρζ
  obtain ⟨sp, hsp⟩ : ∃ sp : ℕ → ℕ → (Fin l → ℝ) × (Fin l → ℝ), ∀ p,
      sp p = rectangleSteps (horizVector (vs p)) (symplecticPartner (horizVector (vs p))) R :=
    ⟨_, fun _ => rfl⟩
  have hhv : ∀ p < P, horizNorm (horizVector (vs p)) ≠ 0 := fun p hp h => by
    have h1 := (hvs p hp).2.1.trans (norm_le_horizNorm_horizVector (vs p))
    rw [h] at h1
    norm_num at h1
  have hstep : ∀ p < P, stepPoint (sp p) 4 = ⟨0, 0, 1⟩ := fun p hp => by
    rw [hsp]
    exact stepPoint_rectangleSteps _ _ hR0.ne' (symp_symplecticPartner (hhv p hp))
  have hspsum : ∀ p, ∑ j ∈ Finset.range 4, sp p j = 0 := fun p => by
    rw [hsp]
    exact sum_rectangleSteps _ _ _
  obtain ⟨Smax, hSmax_def⟩ : ∃ Smax : ℝ, Smax = ∑ p ∈ Finset.range P, stepLength (sp p) 4 :=
    ⟨_, rfl⟩
  have hSp : ∀ p < P, stepLength (sp p) 4 ≤ Smax := fun p hp => by
    rw [hSmax_def]
    exact Finset.single_le_sum (f := fun p => stepLength (sp p) 4)
      (fun p _ => stepLength_nonneg _ _) (Finset.mem_range.2 hp)
  have hSmax0 : 0 ≤ Smax := by
    rw [hSmax_def]
    exact Finset.sum_nonneg fun p _ => stepLength_nonneg _ _
  obtain ⟨t₀, ht₀_def⟩ : ∃ t₀ : ℝ, t₀ = 3 / (ρζ + 2 * Smax + cz + 1) := ⟨_, rfl⟩
  have ht₀ : 0 < t₀ := by rw [ht₀_def]; positivity
  have hgood : ∀ j, tj j ≤ t₀ → tj j * (ρζ + 2 * Smax) ≤ 3 ∧ tj j * (ρζ + cz) ≤ 3 := by
    intro j hj
    rw [ht₀_def, le_div_iff₀ (by positivity)] at hj
    have h0 := htj0 j
    have h1 : tj j * (ρζ + 2 * Smax) ≤ tj j * (ρζ + 2 * Smax + cz + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hcz0]) h0.le
    have h2 : tj j * (ρζ + cz) ≤ tj j * (ρζ + 2 * Smax + cz + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hSmax0]) h0.le
    exact ⟨h1.trans hj, h2.trans hj⟩
  have htj_lim : Tendsto tj atTop (𝓝 0) := by
    rw [htj]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hgood_ev : ∀ᶠ j in atTop, tj j ≤ t₀ := htj_lim.eventually (ge_mem_nhds ht₀)
  obtain ⟨z, hz⟩ := exists_rectangle_family hk (fun n => S (ν n)) (fun n => ψ (ν n))
    (fun n => V (ν n)) (fun n => hdiff' (ν n)) (fun n => hder' (ν n)) (y := fun n => y (ν n))
    (fun n => hy (ν n)) (fun n => hyM (ν n)) (fun n => hyB (ν n)) hζc hζs hζt hζne hg₀1 sp hstep
    hSp tj htj0 (fun j => tj j ≤ t₀) fun j hj => (hgood j hj).1
  choose ij hij using fun j => hu.exists_dist_lt g₀ (show 0 < tj j * ρζ by
    have := htj0 j
    positivity)
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = cz / (4 * (2 + 4 * P * (dK + 1) + P)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_def]; positivity
  have hρS : ∀ p, 0 < ρζ + 2 * stepLength (sp p) 4 := fun p => by
    have := stepLength_nonneg (sp p) 4
    positivity
  have hφsupp : ∀ j, tj j ≤ t₀ → ∀ p < P, ∀ i, ∀ g ∉ closedBall (1 : Heis l) 4,
      rectangleField hζc hζne g₀ (htj0 j) (sp p) 4 i g = 0 := fun j hj p hp i g hg =>
    rectangleWeight_mem_closedBall hg₀1 (htj0 j) (sp p) 4
      ((mul_le_mul_of_nonneg_left (by linarith only [hSp p hp]) (htj0 j).le).trans
        (hgood j hj).1) hζne i hg
  have Flow : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      3 / 4 * cz - ε ≤ |pairing hk (z n j 0) (a (ν n) (Nat.pair (ij j) j))| := by
    filter_upwards [hgood_ev] with j hj
    have hg' : heisDist g₀ (u (ij j)) ≤ tj j * ρζ := (hij j).le
    have hlim1 : Tendsto (fun n => 1 / ((ν n : ℝ) + 1) * (1 + 3 * A / tj j)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => 1 / ((ν n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hν.tendsto_atTop
      simpa using h1.mul_const (1 + 3 * A / tj j)
    filter_upwards [hlim1.eventually (gt_mem_nhds hε)] with n hn
    have ha' := ha (ν n) (Nat.pair (ij j) j)
    rw [Nat.unpair_pair] at ha'
    have hb := lower_bound_of_norming hL (hup (ν n)) (hlow (ν n)) (hcontf (ν n)) hζc hζs hζ0 hζ1
      hζt hLρ hg₀1 (htj0 j) (by rw [← hcz_def]; exact (hgood j hj).2) hg'
      (a (ν n) (Nat.pair (ij j) j)) ha'
    rw [← hcz_def] at hb
    rw [((hz n j 0).1 hj hP0).2.2]
    have e1 : 1 / ((ν n : ℝ) + 1) + 3 * (A / ((ν n : ℝ) + 1)) / tj j =
        1 / ((ν n : ℝ) + 1) * (1 + 3 * A / tj j) := by
      have := htj0 j
      field_simp
    linarith only [hb, hn, e1]
  have hHlay : ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ φ : C₀(Heis l, ℝ),
      ∫ g, φ g = 0 → (∀ g, |φ g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
        ∀ᶠ n in atTop,
          ‖weightedIntegral (closedBall 1 4) (liftLayerVector (y (ν n))) φ‖ < ε := by
    intro K ε' hε'
    obtain ⟨δ, hδ, h⟩ := HL K ε' hε'
    exact ⟨δ, hδ, fun r hr hrδ φ h0 hb => (h r hr hrδ φ h0 hb).mono fun n hn => hn.1⟩
  have hHsys : ∀ K ε : ℝ, 0 < ε → ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ φ : C₀(Heis l, ℝ),
      ∫ g, φ g = 0 → (∀ g, |φ g| ≤ K / r ^ (2 * l + 2) * (closedBall g₀ r).indicator 1 g) →
        ∀ᶠ n in atTop, ‖weightedIntegral (closedBall 1 4)
          (systemVector (y (ν n)) (fun π => T π (ν n)) hϑ' (hyM (ν n))) φ‖ < ε := by
    intro K ε' hε'
    obtain ⟨δ, hδ, h⟩ := HL K ε' hε'
    exact ⟨δ, hδ, fun r hr hrδ φ h0 hb => (h r hr hrδ φ h0 hb).mono fun n hn => hn.2⟩
  have Flay : ∀ ε' > 0, ∀ p < P, ∀ᶠ j in atTop, ∀ᶠ n in atTop, ‖(z n j p).layer‖ ≤ ε' := by
    intro ε' hε' p hp
    have hc1 : (0 : ℝ) < cardI + 1 := by linarith only [hcardI0]
    filter_upwards [hgood_ev, eventually_weightedIntegral_rectangle_small hHlay hζc hζs hζne hζB
      (sp p) (hspsum p) (hρS p) tj htj0 htj_lim (ε' / (cardI + 1)) (div_pos hε' hc1)]
      with j hj hjn
    filter_upwards [hjn] with n hn
    rw [((hz n j p).1 hj hp).1]
    refine (norm_sum_integral_layer_le (hy (ν n)) hMy0 (hyM (ν n))
      (fun i => rectangleField hζc hζne g₀ (htj0 j) (sp p) 4 i) (hφsupp j hj p hp)).trans ?_
    calc ∑ i, ‖weightedIntegral (closedBall 1 4) (liftLayerVector (y (ν n)))
          (rectangleField hζc hζne g₀ (htj0 j) (sp p) 4 i)‖
        ≤ ∑ _i : Fin l ⊕ Fin l, ε' / (cardI + 1) := Finset.sum_le_sum fun i _ => (hn i).le
      _ = cardI * (ε' / (cardI + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardI]
      _ ≤ ε' := by
          rw [mul_div_assoc', div_le_iff₀ hc1]
          linarith only [hε']
  have Fsys : ∀ π, ∀ ε' > 0, ∀ p < P, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      |pushforward (T π (ν n)) (z n j p).functional (ϑ' π)| ≤ ε' := by
    intro π ε' hε' p hp
    have hc1 : (0 : ℝ) < (cardI + 1) * 2 ^ π := by
      have : (0 : ℝ) < cardI + 1 := by linarith only [hcardI0]
      positivity
    filter_upwards [hgood_ev, eventually_weightedIntegral_rectangle_small hHsys hζc hζs hζne hζB
      (sp p) (hspsum p) (hρS p) tj htj0 htj_lim (ε' / ((cardI + 1) * 2 ^ π)) (div_pos hε' hc1)]
      with j hj hjn
    filter_upwards [hjn] with n hn
    rw [pushforward_apply, ((hz n j p).1 hj hp).2.1]
    refine (abs_integral_systemValue_le (hy (ν n)) (fun π => T π (ν n)) hϑ' hMy0 (hyM (ν n))
      (fun i => rectangleField hζc hζne g₀ (htj0 j) (sp p) 4 i) (hφsupp j hj p hp) π).trans ?_
    calc ∑ i, 2 ^ π * ‖weightedIntegral (closedBall 1 4)
          (systemVector (y (ν n)) (fun π => T π (ν n)) hϑ' (hyM (ν n)))
          (rectangleField hζc hζne g₀ (htj0 j) (sp p) 4 i)‖
        ≤ ∑ _i : Fin l ⊕ Fin l, 2 ^ π * (ε' / ((cardI + 1) * 2 ^ π)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn i).le (by positivity)
      _ = cardI * (2 ^ π * (ε' / ((cardI + 1) * 2 ^ π))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardI]
      _ ≤ ε' := by
          have h2 : (2 : ℝ) ^ π * (ε' / ((cardI + 1) * 2 ^ π)) = ε' / (cardI + 1) := by
            field_simp
          rw [h2, mul_div_assoc', div_le_iff₀ (by linarith only [hcardI0])]
          linarith only [hε']
  obtain ⟨Gf, hGf⟩ : ∃ Gf : ℕ → ℕ → ℕ → HorizontalFields k, ∀ p j n, Gf p j n =
      transferField (continuous_tableMap hk (tst (ν n)) (htst (ν n)))
        (tendsto_tableMap hk (tst (ν n)) (htst (ν n)))
        (scaledTableVector (χs p) (Nat.pair (ij j) j)).continuous := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Ξn, hΞn⟩ : ∃ Ξn : ℕ → C₀(Heis l × TableSpace k, JointValues k l) → ℝ, ∀ n G,
      Ξn n G = ∫ g in closedBall 1 4, jointIntegrand (continuous_tableMap hk (tst (ν n))
        (htst (ν n))) (tendsto_tableMap hk (tst (ν n)) (htst (ν n))) (y (ν n)) G g :=
    ⟨_, fun _ _ => rfl⟩
  have Hlim' : ∀ G, Tendsto (fun n => Ξn n G) atTop (𝓝 (Ξ G)) := fun G =>
    (Hlim G).congr fun n => (hΞn n G).symm
  obtain ⟨Gt, hGt⟩ : ∃ Gt : ℕ → ℕ → ℕ → C₀(Heis l × TableSpace k, JointValues k l),
      ∀ p j' j, Gt p j' j = tensorField (sideField hζc hζne g₀ (htj0 j) (stepPoint (sp p) j')
        (sp p j')) (jointValue (horizCoord (sp p j'))
          (scaledTableVector (χs p) (Nat.pair (ij j) j))) := ⟨_, fun _ _ _ => rfl⟩
  have Fdec : ∀ j n, |pairing hk (z n j 0) (a (ν n) (Nat.pair (ij j) j))| ≤
      ‖(z n j 0).layer‖ + ∑ p ∈ Finset.range P, |(z n j p).functional (Gf p j n)| +
        ∑ p ∈ Finset.range P, |(z n j 0 - z n j p).functional (Gf p j n)| := by
    intro j n
    have hsub : (⟨tst (ν n) (Nat.pair (ij j) j), htst _ _⟩ : testBall k) =
        a (ν n) (Nat.pair (ij j) j) := Subtype.ext (htst_eq _ _)
    rw [← hsub]
    simp only [hGf]
    exact abs_pairing_le_decomposition hk (z n j 0) (fun p => z n j p) (tst (ν n)) (htst (ν n))
      hχ1 (Nat.pair (ij j) j)
  have Fside : ∀ᶠ j in atTop, ∀ n, ∀ p < P,
      |(z n j p).functional (Gf p j n)| ≤ ∑ j' ∈ Finset.range 4, |Ξn n (Gt p j' j)| := by
    filter_upwards [hgood_ev] with j hj n p hp
    rw [functional_eq_sum_side (hy (ν n)) (hyM (ν n)) hζc hζne g₀ (htj0 j) (sp p) 4
      ((hz n j p).1 hj hp).2.1 (Gf p j n)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j' hj' => ?_))
    have hs : ∀ g ∉ closedBall (1 : Heis l) 4,
        sideField hζc hζne g₀ (htj0 j) (stepPoint (sp p) j') (sp p j') g = 0 := by
      intro g hg
      by_contra h
      exact hg (sideWeight_mem_closedBall hg₀1 (htj0 j) (hgood j hj).1 (sp p) (hSp p hp) hζne
        (Finset.mem_range.1 hj') h)
    rw [hΞn, hGt, setIntegral_jointIntegrand_tensorField _ _ (y (ν n)) _ _ _ hs, hGf]
    rfl
  have FX : ∀ pj ∈ Finset.range P ×ˢ Finset.range 4, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      |Ξn n (Gt pj.1 pj.2 j)| ≤
        dK * (tableDensity Ξ (horizCoord (sp pj.1 pj.2)) (χs pj.1) g₀ + ε) + ε := by
    intro pj hpj
    obtain ⟨hp, hj'⟩ := Finset.mem_product.1 hpj
    have hp' := Finset.mem_range.1 hp
    have hj'' := Finset.mem_range.1 hj'
    have hmem : χs pj.1 ∈ polynomialSubgroup k := ⟨Pp pj.1, hPp pj.1⟩
    have hv := HN (vs pj.1) (Or.inl (hvs pj.1 hp').1) (χs pj.1) hmem
    rw [← show horizCoord (horizVector (vs pj.1)) = vs pj.1 from
      funext (horizCoord_horizVector _)] at hv
    have hw := HN _ (Or.inr ⟨vs pj.1, (hvs pj.1 hp').1, rfl⟩) (χs pj.1) hmem
    have hleb := lebesgue_rectangleSteps Ξ (χs pj.1) _ _ R hv hw hj''
    rw [← hsp pj.1] at hleb
    have h := eventually_abs_side_le Ξ hac Ξn Hlim' hζc hζs hζ0 hζ1 hζne hζB
      (stepPoint (sp pj.1) pj.2) (sp pj.1 pj.2) (stepPoint_le_stepLength (sp pj.1) hj'').1
      (stepPoint_le_stepLength (sp pj.1) hj'').2 (hρS pj.1) tj htj0 htj_lim _ (χs pj.1) hleb
      (fun j => scaledTableVector (χs pj.1) (Nat.pair (ij j) j)) (by linarith only [hdK])
      (fun j y => (norm_scaledTableVector_le _ _ y).trans
        (mul_le_mul_of_nonneg_right hdK' (abs_nonneg _))) ε hε
    simpa only [hGt] using h
  have hzM : ∀ n j p, p < P → ‖(z n j p).functional‖ ≤ cardI * (Smax * (3 * max L 0)) := by
    intro n j p hp
    by_cases hj : tj j ≤ t₀
    · refine (norm_functional_le_of_rectangle hMy0 (hyM (ν n)) hζc hζs hζne hζ0 hζ1 g₀ (htj0 j)
        (sp p) 4 ((hz n j p).1 hj hp).2.1).trans ?_
      rw [hcardI]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hSp p hp) hMy0)
        (by positivity)
    · rw [(hz n j p).2 (fun h => hj h.1), show (0 : LiftSpace k).functional = 0 from rfl,
        ContinuousLinearMap.opNorm_zero]
      exact mul_nonneg hcardI0 (mul_nonneg hSmax0 hMy0)
  have hpair0 : ∀ n j p, p < P → pairing hk (z n j 0 - z n j p) = 0 := by
    intro n j p hp
    by_cases hj : tj j ≤ t₀
    · rw [map_sub, ((hz n j 0).1 hj hP0).2.2, ((hz n j p).1 hj hp).2.2, sub_self]
    · rw [(hz n j 0).2 (fun h => hj h.1), (hz n j p).2 (fun h => hj h.1), sub_self, map_zero]
  have FY : ∀ p ∈ Finset.range P, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      |(z n j 0 - z n j p).functional (Gf p j n)| ≤ ε := by
    intro p hp
    have hp' := Finset.mem_range.1 hp
    obtain ⟨Nq, bq, P', hP'⟩ := exists_field_polynomial (Pp p)
    refine eventually_abs_apply_le_of_diagonal hk (μ := fun j n => (z n j 0 - z n j p).functional)
      (M := 2 * (cardI * (Smax * (3 * max L 0)))) (fun j n => ?_)
      (lay := fun j n => ‖(z n j 0 - z n j p).layer‖ ^ 2)
      (fun j n J => layerEnergy_le_of_pairing_eq_zero hk (hpair0 n j p hp') J) ?_
      (fun n q => tst (ν n) q) (fun n q => htst _ _) bq P' (fun j => Nat.pair (ij j) j)
      (fun j n => Gf p j n) (fun j n x => ?_) (fun π n => T π (ν n)) ϑ' (fun π ε' hε' => ?_)
      ϑ0 hϑ0 (fun q s r θ => ?_) ε hε
    · change ‖(z n j 0).functional - (z n j p).functional‖ ≤ _
      refine (norm_sub_le (z n j 0).functional (z n j p).functional).trans ?_
      have h0 := hzM n j 0 hP0
      have h1 := hzM n j p hp'
      linarith only [h0, h1]
    · intro ε' hε'
      have he : 0 < min (1 / 2) (ε' / 4) := lt_min (by norm_num) (by positivity)
      filter_upwards [Flay _ he 0 hP0, Flay _ he p hp'] with j h0 hp2
      filter_upwards [h0, hp2] with n hn0 hnp
      have hn : ‖(z n j 0 - z n j p).layer‖ ≤ 2 * min (1 / 2) (ε' / 4) := by
        change ‖(z n j 0).layer - (z n j p).layer‖ ≤ _
        exact (norm_sub_le _ _).trans (by linarith only [hn0, hnp])
      have hm1 : min (1 / 2) (ε' / 4) ≤ 1 / 2 := min_le_left _ _
      have hm2 : min (1 / 2) (ε' / 4) ≤ ε' / 4 := min_le_right _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      change ‖(z n j 0 - z n j p).layer‖ ^ 2 ≤ ε'
      nlinarith only [hsq, hm1, hm2, he, hε']
    · rw [hGf, transferField_scaledTableVector, ← hPp p, hP']
    · have he : 0 < ε' / 2 := half_pos hε'
      filter_upwards [Fsys π _ he 0 hP0, Fsys π _ he p hp'] with j h0 hp2
      filter_upwards [h0, hp2] with n hn0 hnp
      change |pushforward (T π (ν n)) (z n j 0).functional (ϑ' π) -
        pushforward (T π (ν n)) (z n j p).functional (ϑ' π)| ≤ ε'
      exact (abs_sub _ _).trans (by linarith only [hn0, hnp])
    · refine ⟨Nat.pair q (Nat.pair s (Nat.pair r θ)), (1 + ‖ϑ0 θ‖)⁻¹, by positivity,
        fun n => ?_, ?_⟩
      · rw [hT]
        simp only [Nat.unpair_pair]
        rfl
      · rw [hϑ'_eq]
        simp only [Nat.unpair_pair]
        exact hϑn_eq θ
  have hNbound : dK * ∑ p ∈ Finset.range P, ∑ j' ∈ Finset.range 4,
      tableDensity Ξ (horizCoord (sp p j')) (χs p) g₀ ≤ cz / 4 := by
    have hfour : ∀ p, ∑ j' ∈ Finset.range 4, tableDensity Ξ (horizCoord (sp p j')) (χs p) g₀ =
        2 * R * tableDensity Ξ (vs p) (χs p) g₀ + 2 * R⁻¹ *
          tableDensity Ξ (horizCoord (symplecticPartner (horizVector (vs p)))) (χs p) g₀ := by
      intro p
      rw [hsp, sum_range_four_tableDensity Ξ _ _ hR0,
        show horizCoord (horizVector (vs p)) = vs p from funext (horizCoord_horizVector _)]
    have hNv := sum_tableDensity_le Ξ g₀ hsel
    have hNw := sum_tableDensity_partner_le Ξ g₀ (fun p hp => (hvs p hp).2.1) hmassχ
    rw [← hmass, ← hcardI] at hNw
    simp only [hfour, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have h1 : dK * (2 * R * εsel) = cz / 8 := by
      rw [hεsel]
      field_simp
      ring
    have h2 : dK * (2 * R⁻¹ * (cardI * 2 * (mass + 1))) = 4 * dK * cardI * (mass + 1) / R := by
      field_simp
      ring
    have h3 : dK * (2 * R * ∑ p ∈ Finset.range P, tableDensity Ξ (vs p) (χs p) g₀) ≤
        dK * (2 * R * εsel) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNv (by positivity)) (by positivity)
    have h4 : dK * (2 * R⁻¹ * ∑ p ∈ Finset.range P,
        tableDensity Ξ (horizCoord (symplecticPartner (horizVector (vs p)))) (χs p) g₀) ≤
        dK * (2 * R⁻¹ * (cardI * 2 * (mass + 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNw (by positivity)) (by positivity)
    linarith only [h1, h2, h3, h4, hRbound]
  obtain ⟨j, h1, h2, h3, h4, h5⟩ := (Flow.and ((Flay ε hε 0 hP0).and
    ((eventually_eventually_forall_finset _ FX).and
      ((eventually_eventually_forall_finset _ FY).and Fside)))).exists
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (h1.and (h2.and (h3.and h4))).exists
  exact false_of_estimates (N := fun p j' => tableDensity Ξ (horizCoord (sp p j')) (χs p) g₀)
    hcz0 hdK hε_def hn1 (Fdec j n) hn2
    (fun p hp => (h5 n p (Finset.mem_range.1 hp)).trans (Finset.sum_le_sum fun j' hj' =>
      hn3 (p, j') (Finset.mem_product.2 ⟨hp, hj'⟩))) hn4 hNbound

theorem latticeBallsUnbounded : LatticeBallsUnbounded := by
  intro k hk l hkl C
  by_contra h
  push Not at h
  exact false_of_ballDistortion hk hkl h

end

end B0197
