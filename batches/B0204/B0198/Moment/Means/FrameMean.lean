module

public import B0198.Moment.Means.DerivativeMajorant
public import B0198.Moment.Means.RestrictedMean

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums NumberField
open B0198.RamifiedCharacters (Extension)
open scoped BigOperators

variable {D : Datum}

theorem frame_mean_decay (hrect : Arith.GaloisRectangleDyadic) (hsec : Local.SectionFamilies)
    (hbig : Arith.IsEnlargedAll) (htame : Local.TameGeneratorVanishing)
    (hpre : PrefixCocycleOfLiftsFixed) (hpf : Arith.PrefixFieldBounds) (hcube : CubePhase)
    (hcorner : MissingCornerClosure) (n : ℕ) (c : ℝ) (hc : 0 < c) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (fr : CubeFrame D) (spec : Specification fr)
      (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
      (J : ℕ), 0 < J →
      (∀ (E : Set Gal(D.L/D.F)) (P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
        (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k),
        (∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).2 ∉ enlargedSet D) →
        PrefixProblem fr.d E P (fun i => twistDifference fr.d (P i).1 (P i).2) f →
        ∀ [NumberField (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f)],
        Nat.card (ClassGroup (𝓞 (prefixField fr.d (fun i => twistDifference fr.d (P i).1 (P i).2)
          f)) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 (prefixField fr.d
            (fun i => twistDifference fr.d (P i).1 (P i).2) f)) →* _).range) ≤ J) →
      7 ≤ fr.k → fr.IsFirstEligible spec.column → spec.lifts ≠ [] →
      IsHalfCountCharacter D.F D.L F₀ → B0198.Cohomology.Statements.RelativePhase →
      ∀ (A B Δ A' Eₓ B' : ℝ), 2 ≤ A → 2 ≤ B → 0 ≤ Δ → 1 ≤ A' → 0 ≤ Eₓ → 0 ≤ B' →
      Function.Injective (fun i => (fr.prefixRecords i).1) →
      (∀ i, (fr.prefixRecords i).1 ≠ fr.recordA.1 ∧ (fr.prefixRecords i).1 ≠ fr.recordB.1) →
      fr.recordA.1 ≠ fr.recordB.1 →
      (∀ i, ∀ p ∈ candidates D fr.k fr.X (fr.prefixRecords i), primeNorm p ≤ A) →
      (∀ p ∈ candidates D fr.k fr.X fr.recordA, primeNorm p ≤ A) →
      (∀ p ∈ candidates D fr.k fr.X fr.recordB, primeNorm p ∈ Set.Icc B (2 * B)) →
      (Ideal.absNorm (Ideal.span {(2 : 𝓞 D.F)}) : ℝ) ^ 2 * ∏ p ∈ enlargedSet D, primeNorm p ≤ A →
      (Fintype.card fr.axisA.carrier : ℝ) ≤ c * A →
      (Fintype.card fr.axisB.carrier : ℝ) ≤ c * B →
      (∀ (P : (Fin fr.k → Bool) → Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
        (f : (Fin fr.k → Bool) → Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
        (Rp : Finset (PrimeIdeal D.F)),
        (∀ ν, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) (P ν)
          (fun i => twistDifference fr.d (P ν i).1 (P ν i).2) (f ν)) →
        (∀ ν i, (P ν i).1 ∈ candidates D fr.k fr.X (fr.prefixRecords i) ∧
          (P ν i).2 ∈ candidates D fr.k fr.X (fr.prefixRecords i)) →
        (∀ ν i, (P ν i).1 ∈ Rp ∧ (P ν i).2 ∈ Rp) → Rp.card ≤ 3 * fr.k →
        ∀ [NumberField (prefixCompositum fr P f)],
          Module.finrank ℚ (prefixCompositum fr P f) ≤ n ∧
          Module.finrank D.F (prefixCompositum fr P f) ≤ n ∧
          |(absoluteDiscriminant (prefixCompositum fr P f) : ℝ)| ≤ Δ) →
      (Nat.card (EndpointColour fr J (oldColourBound (Extension (PrefixRing D fr.d.lattice fr.k))
        (2 ^ (fr.k + 2 ^ fr.k * D.n) * Module.finrank D.F (residualField D fr.d.lattice))
        (Module.finrank ℚ D.F))) : ℝ) ^ 2 ≤ Real.exp B' →
      rectangleBound K₀ A B Δ n (((3 * fr.k + 2 ^ fr.k + 1 + 1) * (n + 1) : ℕ) : ℝ) /
          ((Fintype.card fr.axisA.carrier : ℝ) * Fintype.card fr.axisB.carrier) +
        (2 ^ fr.k * J : ℝ) / Fintype.card fr.axisA.carrier + 3 * inverseSizeSum fr.prefixAxes ≤
        A' * Real.exp (-Eₓ) →
      inverseSizeSum fr.prefixAxes + inverseSize fr.axisA.carrier + inverseSize fr.axisB.carrier ≤
        A' * Real.exp (-Eₓ) →
      ‖mean fr.prefixAxes (specifiedPhase fr spec F₀)‖ ≤
        2 * A' * Real.exp (3 * B') * Real.exp (-Eₓ / 2 ^ (2 * fr.k + 2)) := by
  obtain ⟨K₀, hK₀, hD⟩ := derivative_majorant hrect hsec hbig n c hc
  refine ⟨K₀, hK₀, ?_⟩
  intro fr spec F₀ J hJ0 hJ hk hfirst hlifts hF₀ hrel A B Δ A' Eₓ B' hA hB hΔ hA' hE hB' hcell
    hcAB hAB hnP hnA hnB hS hα hβc hT hcard hKmean hweight
  obtain ⟨Zf, cc, dd, hZ, hanc⟩ := exists_controlFamily_bounded hsec hbig htame hpre hpf fr spec
    hk hfirst hlifts hJ0 hJ
  have hfin := (card_endpointColour_le fr J (oldColourBound
    (Extension (PrefixRing D fr.d.lattice fr.k))
    (2 ^ (fr.k + 2 ^ fr.k * D.n) * Module.finrank D.F (residualField D fr.d.lattice))
    (Module.finrank ℚ D.F))).1
  have : Fintype (EndpointColour fr J (oldColourBound (Extension (PrefixRing D fr.d.lattice fr.k))
      (2 ^ (fr.k + 2 ^ fr.k * D.n) * Module.finrank D.F (residualField D fr.d.lattice))
      (Module.finrank ℚ D.F))) := Fintype.ofFinite _
  have : Nonempty (EndpointColour fr J (oldColourBound (Extension (PrefixRing D fr.d.lattice fr.k))
      (2 ^ (fr.k + 2 ^ fr.k * D.n) * Module.finrank D.F (residualField D fr.d.lattice))
      (Module.finrank ℚ D.F))) := ⟨cc (Classical.arbitrary _) (Classical.arbitrary _)
        (Classical.arbitrary _)⟩
  have hβ : betaResidue D fr.d.lattice (fr.halfResidue spec.column.2.2.2.1)
      (fr.halfResidue spec.column.2.2.2.2) = 1 := hfirst.2.1.2.2.2.2.2.2
  refine specified_mean_decay_restricted hcube hcorner fr spec F₀ cc dd Zf hZ hk hfirst hlifts hF₀
    hrel
    (prefixCondition fr) (isCubeRestriction_prefixCondition hpre fr spec hk hfirst hlifts)
    (fun _ _ _ => rectangleBound K₀ A B Δ n (((3 * fr.k + 2 ^ fr.k + 1 + 1) * (n + 1) : ℕ) : ℝ) /
      ((Fintype.card fr.axisA.carrier : ℝ) * Fintype.card fr.axisB.carrier) +
        (2 ^ fr.k * J : ℝ) / Fintype.card fr.axisA.carrier) (fun _ _ _ => ?_)
    (fun y x z hxy _ hxz => hD fr spec J Zf A B Δ hA hB hΔ (by omega) hanc hβ hcell hcAB hAB hnP
      hnA hnB hS hα hβc hT x z y hxy hxz) hA' hE hB' ?_ ?_ hweight
  · have hcα : (0 : ℝ) < Fintype.card fr.axisA.carrier := by exact_mod_cast Fintype.card_pos
    have hcβ : (0 : ℝ) < Fintype.card fr.axisB.carrier := by exact_mod_cast Fintype.card_pos
    exact add_nonneg (div_nonneg (rectangleBound_nonneg n hK₀.le (by linarith) (by linarith) hΔ)
      (mul_pos hcα hcβ).le) (div_nonneg (by positivity) hcα.le)
  · rw [Fintype.card_prod, Nat.cast_mul, ← Nat.card_eq_fintype_card, ← sq]
    exact hcard
  · simpa only [Fintype.expect_const] using hKmean

end B0198.Moment.Means
