module

public import B0049.Cone.NormalCones

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem false_of_minimizer {N : ℕ} [NeZero N] (u : Fin N → E) (hu : ∀ j, ‖u j‖ = 1)
    (hdist : ∀ i j, i ≠ j → u i ≠ u j) (hneg : arcsinDeficit (polyCone u) < 0)
    (hmin : ∀ v : Fin N → E, (∀ j, ‖v j‖ = 1) →
      arcsinDeficit (polyCone u) ≤ arcsinDeficit (polyCone v)) :
    False := by
  classical
  have hN : 0 < N := Nat.pos_of_neZero N
  set K := polyCone u with hKdef
  have hKc : IsClosed K := isClosed_polyCone u
  have hKm : MeasurableSet K := hKc.measurableSet
  have hu0 : ∀ j, u j ≠ 0 := fun j h ↦ by
    have := hu j
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have j0 : Fin N := ⟨0, hN⟩
  have hp1 : gaussianMass K ≤ 1 / 2 := gaussianMass_le_half (hu0 j0) (fun x hx ↦ hx j0)
  have hp0 : 0 ≤ gaussianMass K := ENNReal.toReal_nonneg
  have hm1 : ‖scaledFirstMoment K‖ ≤ 1 := norm_scaledFirstMoment_le_one hKm
  have hsep : arcsin ‖scaledFirstMoment K‖ - π * gaussianMass K < 0 := hneg
  set m := ‖scaledFirstMoment K‖ with hmdef
  have hpos : 0 < gaussianMass K := by
    rcases hp0.eq_or_lt with h | h
    · rw [← h, mul_zero, sub_zero] at hsep
      linarith [arcsin_nonneg.2 (norm_nonneg (scaledFirstMoment K))]
    · exact h
  have hKpos : 0 < stdGaussian E K := (ENNReal.toReal_pos_iff.1 hpos).1
  have hm1' : m < 1 := by
    rcases hm1.eq_or_lt with h | h
    · rw [h, arcsin_one] at hsep
      nlinarith [pi_pos]
    · exact h
  have hS : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hI := inner_setIntegral_polyCone_pos hu0 hKpos
  have hb : scaledFirstMoment K = √(2 * π) • ∫ y in K, y ∂stdGaussian E := rfl
  have hint_b : ∀ y : E, ⟪y, scaledFirstMoment K⟫ = √(2 * π) * ⟪y, ∫ y in K, y ∂stdGaussian E⟫ :=
    fun y ↦ by rw [hb, real_inner_smul_right]
  have hIb : ∀ j, 0 < ⟪u j, scaledFirstMoment K⟫ := fun j ↦ by
    rw [hint_b]
    exact mul_pos hS (hI j)
  have hm0 : 0 < m := by
    have : scaledFirstMoment K ≠ 0 := fun h ↦ by
      have := hIb j0
      rw [h, inner_zero_right] at this
      exact lt_irrefl _ this
    exact norm_pos_iff.2 this
  obtain ⟨n, hndef⟩ : ∃ n : E, n = m⁻¹ • scaledFirstMoment K := ⟨_, rfl⟩
  have hn : ‖n‖ = 1 := by
    rw [hndef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hm0.ne']
  have hbn : scaledFirstMoment K = m • n := by
    rw [hndef, smul_smul, mul_inv_cancel₀ hm0.ne', one_smul]
  have hc : ∀ j, 0 < ⟪u j, n⟫ := fun j ↦ by
    rw [hndef, real_inner_smul_right]
    exact mul_pos (inv_pos.2 hm0) (hIb j)
  have hmemW : ∀ j, n - (⟪u j, n⟫)⁻¹ • u j ∈ (ℝ ∙ n)ᗮ := by
    intro j
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn, ← real_inner_comm n (u j),
      inv_mul_cancel₀ (hc j).ne']
    norm_num
  let a : Fin N → (ℝ ∙ n)ᗮ := fun j ↦ ⟨n - (⟪u j, n⟫)⁻¹ • u j, hmemW j⟩
  have ha : ∀ j, (a j : E) = n - (⟪u j, n⟫)⁻¹ • u j := fun j ↦ rfl
  have hepi : ∀ a' : Fin N → (ℝ ∙ n)ᗮ, arcsinDeficit K ≤ arcsinDeficit (epigraphCone n a') := by
    intro a'
    have hne : ∀ j, n - (a' j : E) ≠ 0 := by
      intro j h0
      have h1 : ⟪n, n - (a' j : E)⟫ = 1 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hn, inner_orthogonal (a' j)]
        norm_num
      rw [h0, inner_zero_right] at h1
      exact zero_ne_one h1
    have hv : ∀ j, ‖‖n - (a' j : E)‖⁻¹ • (n - (a' j : E))‖ = 1 := fun j ↦ by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne j))]
    have hpoly : polyCone (fun j ↦ ‖n - (a' j : E)‖⁻¹ • (n - (a' j : E))) =
        epigraphCone n a' := by
      ext y
      simp only [polyCone, epigraphCone, mem_ofPred_eq, real_inner_smul_left]
      exact forall_congr' fun j ↦
        mul_nonneg_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 (hne j)))
    rw [← hpoly]
    exact hmin _ hv
  have hKa : epigraphCone n a = K := by
    ext y
    simp only [epigraphCone, polyCone, hKdef, mem_ofPred_eq, ha, sub_sub_cancel,
      real_inner_smul_left]
    exact forall_congr' fun j ↦ mul_nonneg_iff_of_pos_left (inv_pos.2 (hc j))
  have hadist : ∀ i j, i ≠ j → a i ≠ a j := by
    intro i j hij heq
    have h1 : (a i : E) = a j := congrArg Subtype.val heq
    rw [ha, ha] at h1
    have h2 : (⟪u i, n⟫)⁻¹ • u i = (⟪u j, n⟫)⁻¹ • u j := sub_right_injective h1
    have h3 := congrArg norm h2
    rw [norm_smul, norm_smul, hu, hu, mul_one, mul_one,
      Real.norm_of_nonneg (inv_nonneg.2 (hc i).le),
      Real.norm_of_nonneg (inv_nonneg.2 (hc j).le)] at h3
    rw [h3] at h2
    exact hdist i j hij (smul_right_injective E (inv_ne_zero (hc j).ne') h2)
  have hFOC : ∀ j (w : (ℝ ∙ n)ᗮ), ∫ x in normalCone a (a j), phi (supportFun a x) *
      (supportFun a x - √(π / 2) * √(1 - m ^ 2)) * ⟪w, x⟫ ∂stdGaussian (ℝ ∙ n)ᗮ = 0 := by
    intro j w
    refine integral_normalCone_first_order hn a j hm0 hm1'
      (by rw [hKa]; exact hbn)
      (fun w s ↦ ?_) w
    rw [hKa]
    exact hepi _
  have hh : ∀ x, 0 ≤ supportFun a x := by
    intro x
    have hmem : supportFun a x • n + (x : E) ∈ K := by
      rw [← hKa]
      exact (mem_epigraphCone hn a _ x).2 le_rfl
    have h1 := inner_moment_nonneg hKc (convex_polyCone u)
      (fun y hy t ht ↦ smul_mem_polyCone hy ht) hmem
    have h2 : ⟪supportFun a x • n + (x : E), scaledFirstMoment K⟫ = supportFun a x * m := by
      rw [hbn, real_inner_smul_right, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn, real_inner_comm, inner_orthogonal x]
      ring
    rw [hint_b] at h2
    have h3 := mul_nonneg hS.le h1
    nlinarith
  have hnull : stdGaussian (ℝ ∙ n)ᗮ {x | supportFun a x = 0} = 0 := by
    have hzero : ∀ x, supportFun a x = 0 → ∀ l, ⟪a l, x⟫ = 0 := by
      intro x hx l
      have hmem : (x : E) ∈ K := by
        rw [← hKa]
        have := (mem_epigraphCone hn a 0 x).2 hx.le
        simpa using this
      have hperp : ⟪(x : E), ∫ y in K, y ∂stdGaussian E⟫ = 0 := by
        have h1 : ⟪(x : E), scaledFirstMoment K⟫ = 0 := by
          rw [hbn, real_inner_smul_right, real_inner_comm, inner_orthogonal x, mul_zero]
        rw [hint_b] at h1
        exact (mul_eq_zero.1 h1).resolve_left hS.ne'
      have hneg' := neg_mem_of_inner_eq_zero hKc (convex_polyCone u)
        (fun y hy t ht ↦ smul_mem_polyCone hy ht) hKpos hmem hperp
      have h2 : (0 : ℝ) • n + ((-x : (ℝ ∙ n)ᗮ) : E) ∈ epigraphCone n a := by
        rw [hKa]
        simpa using hneg'
      have h3 := (mem_epigraphCone hn a 0 (-x)).1 h2
      have h4 := (supportFun_le_iff a (-x) 0).1 h3 l
      have h5 := (supportFun_le_iff a x 0).1 hx.le l
      rw [inner_neg_right] at h4
      linarith
    by_cases hall : ∃ l, a l ≠ 0
    · obtain ⟨l, hl⟩ := hall
      exact measure_mono_null (fun x hx ↦ hzero x hx l) (stdGaussian_inner_eq_zero hl)
    · push Not at hall
      exfalso
      have hh0 : ∀ x, supportFun a x = 0 := fun x ↦ le_antisymm
        ((supportFun_le_iff a x 0).2 fun l ↦ by rw [hall l, inner_zero_left]) (hh x)
      have h1 := inner_scaledFirstMoment_epigraphCone hn a
      have e1 : ∫ x, phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ = phi 0 := by
        simp only [hh0]
        rw [integral_const]
        simp
      rw [hKa, hbn, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, e1,
        sqrt_two_pi_mul_phi_zero, one_pow, mul_one] at h1
      linarith
  have hφint : Integrable (fun x ↦ phi (supportFun a x)) (stdGaussian (ℝ ∙ n)ᗮ) :=
    Integrable.of_bound (continuous_phi.comp (continuous_supportFun a)).aestronglyMeasurable
      (phi 0) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (phi_nonneg _)]
        exact phi_le _)
  have hmint : Integrable (fun x ↦ phi (supportFun a x) * mills (supportFun a x))
      (stdGaussian (ℝ ∙ n)ᗮ) := by
    have hhc := continuous_supportFun a
    refine Integrable.of_bound ((continuous_phi.comp hhc).measurable.mul
      (antitone_mills.measurable.comp hhc.measurable)).aestronglyMeasurable
      (phi 0 * √(π / 2)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (phi_nonneg _) (mills_pos _).le)]
    exact mul_le_mul (phi_le _) (mills_le (hh x)) (mills_pos _).le (phi_nonneg 0)
  have hmass : gaussianMass K =
      ∫ x, phi (supportFun a x) * mills (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ := by
    rw [← hKa, gaussianMass_epigraphCone hn a]
    congr 1
    ext x
    exact (phi_mul_mills _).symm
  have hφm : ∫ x, phi (supportFun a x) ∂stdGaussian (ℝ ∙ n)ᗮ = m / √(2 * π) := by
    have h1 := inner_scaledFirstMoment_epigraphCone hn a
    rw [hKa, hbn, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one] at h1
    rw [eq_div_iff hS.ne', h1]
    ring
  have hbound : gaussianMass K ≤
      m / √(2 * π) * ∫ z, mills (√(1 - m ^ 2) * |z|) ∂gaussianReal 0 1 := by
    have hinj : Set.InjOn a (Finset.univ : Finset (Fin N)) :=
      fun i _ j _ h ↦ by_contra fun hij ↦ hadist i j hij h
    rw [hmass, integral_eq_sum_normalCone a hmint, Finset.sum_image hinj, ← hφm,
      integral_eq_sum_normalCone a hφint, Finset.sum_image hinj, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ normalCone_bound a j hm0 hm1' hh hnull (hFOC j)
  have hθ0 : 0 < arcsin m := arcsin_pos.2 hm0
  have hθ1 : arcsin m < π / 2 := arcsin_lt_pi_div_two.2 hm1'
  have hG := sector_moment hθ0 hθ1
  rw [cos_arcsin, sin_arcsin (by linarith) hm1'.le] at hG
  rw [hG] at hbound
  have hπ := pi_pos
  have e2 : m / √(2 * π) * (√(2 * π) * arcsin m / (π * m)) = arcsin m / π := by
    field_simp
  rw [e2] at hbound
  have h4 : π * gaussianMass K ≤ arcsin m := by
    calc π * gaussianMass K ≤ π * (arcsin m / π) := mul_le_mul_of_nonneg_left hbound hπ.le
      _ = arcsin m := by field_simp
  linarith

theorem arcsinDeficit_polyCone_nonneg (N : ℕ) (hN : 1 ≤ N) (u : Fin N → E) (hu : ∀ j, ‖u j‖ = 1) :
    0 ≤ arcsinDeficit (polyCone u) := by
  classical
  by_contra hcon
  push Not at hcon
  have hex : ∃ N, 1 ≤ N ∧ ∃ u : Fin N → E, (∀ j, ‖u j‖ = 1) ∧ arcsinDeficit (polyCone u) < 0 :=
    ⟨N, hN, u, hu, hcon⟩
  obtain ⟨hN₀, u₁, hu₁, hneg₁⟩ := Nat.find_spec hex
  have : NeZero (Nat.find hex) := ⟨by omega⟩
  have hSc : IsCompact (Set.pi univ fun _ : Fin (Nat.find hex) ↦ Metric.sphere (0 : E) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1
  have hmemS : ∀ v : Fin (Nat.find hex) → E,
      v ∈ Set.pi univ (fun _ ↦ Metric.sphere (0 : E) 1) ↔ ∀ j, ‖v j‖ = 1 := by
    intro v
    simp
  have hcont : ContinuousOn (fun v : Fin (Nat.find hex) → E ↦ arcsinDeficit (polyCone v))
      (Set.pi univ fun _ ↦ Metric.sphere (0 : E) 1) := by
    intro v hv
    have hv0 : ∀ j, v j ≠ 0 := fun j h ↦ by
      have := (hmemS v).1 hv j
      rw [h, norm_zero] at this
      exact zero_ne_one this
    exact ((continuous_arcsin.continuousAt.comp
      (continuousAt_scaledFirstMoment_polyCone hv0).norm).sub
        (continuousAt_const.mul (continuousAt_gaussianMass_polyCone hv0))).continuousWithinAt
  obtain ⟨v, hvS, hvmin⟩ := hSc.exists_isMinOn ⟨u₁, (hmemS u₁).2 hu₁⟩ hcont
  have hv : ∀ j, ‖v j‖ = 1 := (hmemS v).1 hvS
  have hmin : ∀ w : Fin (Nat.find hex) → E, (∀ j, ‖w j‖ = 1) →
      arcsinDeficit (polyCone v) ≤ arcsinDeficit (polyCone w) :=
    fun w hw ↦ isMinOn_iff.1 hvmin w ((hmemS w).2 hw)
  have hneg : arcsinDeficit (polyCone v) < 0 := lt_of_le_of_lt (hmin u₁ hu₁) hneg₁
  have hdist : ∀ i j, i ≠ j → v i ≠ v j := by
    intro i j hij heq
    obtain ⟨v', hv'1, hv'2⟩ := exists_polyCone_eq_of_eq v hij heq
    have hij' : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    have hlt : Nat.find hex - 1 < Nat.find hex := by omega
    refine Nat.find_min hex hlt ⟨by omega, v', fun k ↦ ?_, by rw [hv'2]; exact hneg⟩
    obtain ⟨l, hl⟩ := hv'1 k
    rw [hl]
    exact hv l
  exact false_of_minimizer v hv hdist hneg hmin

theorem polyhedralBound : PolyhedralBound E := by
  intro N u hu
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : polyCone u = univ := by
      ext x
      simp [polyCone]
    rw [this]
    simp [gaussianMass]
  have hK := arcsinDeficit_polyCone_nonneg N hN u hu
  have hmeas := (isClosed_polyCone u).measurableSet
  have hu0 : u ⟨0, hN⟩ ≠ 0 := by
    rw [← norm_ne_zero_iff, hu]
    norm_num
  have hp1 : gaussianMass (polyCone u) ≤ 1 / 2 := gaussianMass_le_half hu0 fun x hx ↦ hx ⟨0, hN⟩
  have hp0 : 0 ≤ gaussianMass (polyCone u) := ENNReal.toReal_nonneg
  have hm1 := norm_scaledFirstMoment_le_one hmeas
  rw [sin_le_iff_arcsin hp0 hp1 (norm_nonneg _) hm1]
  unfold arcsinDeficit at hK
  linarith

theorem gaussianFirstMoment_bound (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : IsClosedConvexCone K) :
    sin (π * gaussianMass K) / √(2 * π) ≤ ‖gaussianFirstMoment K‖ := by
  have h := scaledFirstMoment_bound_of_poly polyhedralBound hK.1 hK.2.1 hK.2.2
  rw [scaledFirstMoment, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
  exact h.trans_eq (mul_comm _ _)

end B0049
