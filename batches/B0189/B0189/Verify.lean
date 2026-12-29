module

public import B0189.Matching.Ranks
public import B0189.Matching.SignGraph
public import B0189.ProjectiveRank.Spectrum
public import B0189.TracialRank.Monotone
public import B0189.TracialRank.Spectrum
public import B0189.ApproximateRank.Ultraproduct
public import B0189.Petz.LimitRadius
public import B0189.Petz.RadiusSpectrum
public import B0189.Petz.ApproximationLimit
public import B0189.Matching.ApproximateRank
public import B0189.Haemers.Capacity
public import B0189.Haemers.SingleMeasurement
public import B0189.Haemers.Monotone
public import B0189.Haemers.Codes
public import B0189.Spectrum.Compactness
public import B0189.Haemers.RelativeEquality
public import B0189.Haemers.Separation
public import B0189.Spectrum.CapacityMinimum
public import B0189.Haemers.RegularMinimum
public import B0189.Haemers.FittingRateLimit
public import B0189.Haemers.RateProduct
public import B0189.Incidence.FiniteConfiguration
public import B0189.MagicSquare.Separation

public section

namespace B0189

open Statements Filter Topology
open Incidence.MeasurementRow.ProjectionFamily

theorem R0500 : Statements.CapacityGap :=
  ⟨fun G => ⟨quantumCapacity_le_commutingQuantumCapacity G, commutingQuantumCapacity_le G,
    fun _ _ _ τ _ h => le_fractionalHaemersBound_of_resolution τ h⟩, separation.2.2.2,
    fun _ _ _ _ τ P x => fractionalHaemersBound_of_exceptional_row τ P x,
    fun _ _ _ hg hc => power_ratios_of_code hg hc,
    fun _ _ _ _ _ hn hm hd hh ht hc =>
      (capacitySeparation_of_degeneration hn hm hd hh ht hc).2⟩

theorem R0501 : Statements.StrictSpectrumInclusion := by
  refine ⟨⟨fractionalHaemersBound_eq_of_finite_extension, fractionalHaemersBound_mem_spectrum,
    fractionalHaemersBound_mem_quantumSpectrum⟩, separation.2.1, fractionalHaemersBounds,
    fun _ _ _ _ _ hd => fractionalHaemersBound_le_of_representation hd, ?_⟩
  obtain ⟨G, H, hg, hh, hp, hr, he, hq, hb, hu, hf, ht, ha, hc⟩ := separation.1
  refine ⟨G, H, hg, hh, hp, ⟨?_, ?_⟩, he, hq, hb, hu, hf, ht, ha, hc⟩
  · rintro ⟨A, _, τ, P, ⟨hs, hi, ho⟩, hsa⟩
    have h : HasPartialResolution G H 1 := by
      refine ⟨A, inferInstance, τ, P, ⟨fun i y => ⟨?_, hsa i y⟩, ?_, ho⟩, fun i => ?_⟩
      · change P i y * P i y = P i y
        simpa using hi i y y
      · intro i y z hyz
        simpa [hyz] using hi i y z
      · rw [← Complex.re_sum, ← map_sum, hs, τ.map_one, Complex.one_re]
    have hle := h.bound one_pos
    rw [one_mul, ht] at hle
    exact hr.not_ge hle
  · have hl := independenceNumber_le_of_bounds
      (classical_le_quantum.trans quantum_le_idempotent) le_rfl H
    rw [ha] at hl
    have hle := idempotent_le_fittingRate Set.univ_nonempty H
    have htop := (fittingRate_le_fractional Set.univ H).trans hf.le
    have heq : independenceNumber IdempotentCohomomorphism H = 5 :=
      Nat.le_antisymm (by exact_mod_cast hle.trans htop) hl
    rw [heq, Nat.cast_ofNat] at hle
    exact ⟨heq, htop.antisymm hle⟩

theorem R0502 : Statements.OneShotSeparation :=
  ⟨singleMeasurementBound, separation.2.2.1⟩

theorem triangleFreeBounds : TriangleFreeBounds := by
  intro G ht l
  have h : (G.n : ℝ) / 2 ≤ complementTracialRank G :=
    le_csInf (tracialValues_nonempty G) fun _ hc => half_card_le_of_mem_tracialValues ht hc
  have hl := pow_le_pow_left₀ (by positivity) h l
  rw [← spectralPoint_strongPower complementTracialRankSpectrum] at hl
  have ha := hl.trans (approximateProjectiveRankBounds.2.1 _)
  exact ⟨hl, ha, ha.trans (approximateProjectiveRankBounds.2.2 _)⟩

theorem R0503 : Statements.ComplementRanks := by
  refine ⟨complementProjectiveRankSpectrum, complementTracialRankSpectrum,
    complementTracialRankMonotone, triangleFreeMatchingRanks, matchingApproximateRank, ?_,
    signConflictGraphMatching, triangleFreeBounds,
    fun _ _ h => ⟨projectiveValues_subset h, tracialValues_subset h⟩⟩
  intro G ht hm l
  obtain ⟨hp, htr, _⟩ := triangleFreeMatchingRanks G ht hm
  rw [spectralPoint_strongPower complementProjectiveRankSpectrum.1,
    spectralPoint_strongPower complementTracialRankSpectrum, hp, htr]
  exact ⟨rfl, rfl⟩

theorem R0504 : Statements.RadiusLimits :=
  ⟨petzRenyiRadiusSpectrum, approximateProjectiveRankLimit, approximateProjectiveRankBounds,
    petzRenyiLimitRadiusEq, fun _ _ _ => tendsto_expPetzRenyiDivergence,
    fun G => ⟨Set.Subset.antisymm
      (approximateValues_subset_traceApproximateValues G)
      (traceApproximateValues_subset_approximateValues G),
      Set.Subset.antisymm (fun _ hx => csInf_le (approximateValues_bddBelow G) hx)
        (fun _ hx => mem_approximateValues_of_radius_le fun _ ha =>
          (petzRenyiRadius_le_complementApproximateProjectiveRank ha G).trans hx)⟩⟩

theorem R0505 : Statements.PetzSeparation := MagicSquare.petzSeparation

theorem relativeCapacityBounds : Statements.RelativeCapacityBounds := by
  intro R hR g hg G
  have hs : Statements.asymptoticSpectrum R ⊆
      Statements.asymptoticSpectrum Statements.ClassicalCohomomorphism := by
    rcases hR with rfl | rfl
    · exact Set.Subset.rfl
    · exact quantumSpectrum_subset_classicalSpectrum
  exact ⟨isCompact_dominatedValues hs g G, exists_least_dominatedValue hs hg G⟩

theorem zeroExponentRate : ZeroExponentRate := by
  intro G
  let S := auxiliaryValues ClassicalCohomomorphism haemersBound G
  have hu : fittingRate G {0} ∈ upperBounds S :=
    auxiliaryValues_bound le_rfl (classical_le_quantum.trans quantum_le_idempotent)
      fractionalHaemersBound_le_haemersBound G
  have hb : BddAbove S := ⟨_, hu⟩
  refine le_antisymm ?_ (csSup_le (show S.Nonempty from ⟨_, edgeless 1, one_pos, rfl⟩)
    (fun _ hx => hu hx))
  refine csSup_le (show (conversionValues G {0}).Nonempty from ⟨0, Or.inl rfl⟩) ?_
  rintro _ (rfl | ⟨n, m, t, hn, hm, ht, hd, rfl⟩)
  · exact le_trans (div_nonneg (Nat.cast_nonneg _) (haemersBound_nonneg _))
      (le_csSup hb ⟨edgeless 1, one_pos, rfl⟩)
  change t = 0 at ht
  subst t
  obtain ⟨C, hc, hh, hf, _⟩ := auxiliaryGraph_of_degeneration hd 1
  simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, pow_one] at hc hh hf
  have hp : 0 < C.n := by rwa [hc]
  have hl := classicalCode_le_independenceNumber (classicalCode_of_power_one hf)
  refine le_trans ?_ (le_csSup hb ⟨C, hp, rfl⟩)
  exact div_le_div₀ (by positivity) (by exact_mod_cast hl)
    (one_pos.trans_le (one_le_haemersBound hp)) hh

theorem R0506 : Statements.RelativeCapacityFormula := by
  refine ⟨relativeSpectrum, relativeCapacityBounds,
    fun G _ _ hl hu hg hh => relativeCapacity_eq_of_bounds hl hu hg hh G,
    fun G H => ?_, idempotent_le_fittingRate Set.univ_nonempty,
    fittingRate_le_fractional Set.univ, idempotent_product_le Set.univ_nonempty,
    ⟨fittingRate_mul_le, fun E hE => ⟨idempotent_le_fittingRate hE, fittingRate_le_fractional E,
      idempotent_product_le hE⟩⟩, zeroExponentRate, auxiliaryGraphs,
    FittingPencil.minimum, FittingPencil.regularMinimum,
    fittingRateLimit, ?_⟩
  · have he : Set.image2 (· + ·) (Set.univ : Set ℕ) Set.univ = Set.univ := by
      exact Set.eq_univ_of_forall fun x => ⟨x, trivial, 0, trivial, Nat.add_zero x⟩
    simpa only [he] using fittingRate_mul_le G H Set.univ Set.univ
  intro G hG E hE
  constructor
  · rintro _ ⟨k, hk, rfl⟩
    have hu := conversionRate_le E (strongPower G k)
    rw [relativeCapacity_power] at hu
    have hn : 0 ≤ conversionRate E (strongPower G k) :=
      le_csSup (show BddAbove (conversionValues (strongPower G k) E) from
        ⟨_, conversionValues_bdd _ _⟩) (Or.inl rfl)
    exact (Real.rpow_le_rpow hn hu (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans_eq
      (Real.pow_rpow_inv_natCast (zero_le_one.trans (one_le_relativeCapacity hG)) hk.ne')
  · intro b hb
    refine le_of_tendsto ((fittingRateLimit G hG).1 E hE) ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact hb ⟨k, hk, rfl⟩

#print axioms R0500
#print axioms R0501
#print axioms R0502
#print axioms R0503
#print axioms R0504
#print axioms R0505
#print axioms R0506

end B0189
