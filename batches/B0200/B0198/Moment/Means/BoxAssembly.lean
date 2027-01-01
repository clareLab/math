module

public import B0198.Moment.Means.TwistFibres
public import B0198.Moment.Means.BoxDecomposition

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube Finset
open Filter Topology

variable {D : Datum}

def boxCount (fr : CubeFrame D) : ℕ :=
  Fintype.card (B0198.Sums.Points fr.prefixAxes) * Fintype.card fr.axisA.carrier *
    Fintype.card fr.axisB.carrier

theorem indicator_nonneg_of (P : Prop) : 0 ≤ B0198.Sums.indicator P := by
  unfold B0198.Sums.indicator
  split_ifs <;> norm_num

theorem indicator_eq_one {P : Prop} (h : P) : B0198.Sums.indicator P = 1 := by
  unfold B0198.Sums.indicator
  simp [h]

theorem mass_nonneg_of {F : Type} [Field F] [NumberField F] (P : SquareClass F → Prop) (X : ℕ) :
    0 ≤ mass Set.univ P X := by
  unfold mass average
  exact div_nonneg (finsum_nonneg fun a => finsum_nonneg fun _ => indicator_nonneg_of _)
    (Nat.cast_nonneg _)

theorem card_filter_le_mass {F : Type} [Field F] [NumberField F]
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (P Q₁ Q₂ : SquareClass F → Prop) [DecidablePred P] (X : ℕ)
    (h : ∀ a ∈ sample (Set.univ : Set (SquareClass F)) X, P a → Q₁ a ∨ Q₂ a) :
    (((sample_finite (F := F) hfin X).toFinset.filter P).card : ℝ) ≤
      (mass Set.univ Q₁ X + mass Set.univ Q₂ X) *
        Nat.card (sample (Set.univ : Set (SquareClass F)) X) := by
  classical
  set s := (sample_finite (F := F) hfin X).toFinset with hs
  have hN : (Nat.card (sample (Set.univ : Set (SquareClass F)) X) : ℝ) = s.card := by
    rw [Nat.card_eq_card_finite_toFinset (sample_finite (F := F) hfin X)]
  have hsum : ∀ Q : SquareClass F → Prop,
      mass Set.univ Q X * s.card = ∑ a ∈ s, B0198.Sums.indicator (Q a) := by
    intro Q
    unfold mass average
    rw [finsum_mem_eq_finite_toFinset_sum _ (sample_finite (F := F) hfin X), hN]
    by_cases h0 : (s.card : ℝ) = 0
    · have e : s = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast h0)
      rw [← hs, e]
      simp
    · rw [← hs]
      exact div_mul_cancel₀ _ h0
  rw [add_mul, hN, hsum, hsum, ← Finset.sum_add_distrib, Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun a ha => ?_
  have h1 := indicator_nonneg_of (Q₁ a)
  have h2 := indicator_nonneg_of (Q₂ a)
  by_cases hP : P a
  · rw [ite_eq_left hP]
    rcases h a ((Set.Finite.mem_toFinset _).mp ha) hP with hq | hq
    · rw [indicator_eq_one hq]
      linarith
    · rw [indicator_eq_one hq]
      linarith
  · rw [ite_eq_right hP]
    linarith

theorem mass_not_good_tendsto (hfm : B0198.Moment.Main.FirstMomentBoundsPaired) {k : ℕ}
    (hk : 7 ≤ k) :
    Tendsto (fun X : ℕ => mass Set.univ (fun a : SquareClass D.F => a ∉ Good' D k X) X) atTop
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := (hfm.2 D).1 k hk 1
  have hup : Tendsto (fun X : ℕ => C / Real.log (Real.log X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_loglog_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun X => mass_nonneg_of _ X) ?_
  filter_upwards [hC, eventually_ge_atTop 16] with X hX h16
  have hb : 0 < Real.log (Real.log (X : ℝ)) := lt_trans one_pos (B0198.Moment.Cube.one_lt_bOf h16)
  rw [pow_one] at hX
  rw [le_div_iff₀ hb]
  exact hX

def interiorEndEvent (k X : ℕ) (a : SquareClass D.F) : Prop :=
  ∃ p ∈ B0198.Moment.largePrimes D X a, ∃ i : ℕ, 0 < i ∧ i < k ∧
    Real.log (Real.log (Real.exp (B0198.Moment.bOf X ^ 8) *
      (1 + Real.exp (-B0198.Moment.bOf X)) ^
        ⌊Real.log (primeNorm p / Real.exp (B0198.Moment.bOf X ^ 8)) /
          Real.log (1 + Real.exp (-B0198.Moment.bOf X))⌋)) =
    B0198.Moment.bOf X ^ (0.35 : ℝ) +
      i * (B0198.Moment.bOf X ^ (0.45 : ℝ) - B0198.Moment.bOf X ^ (0.35 : ℝ)) / k

theorem boxDecomposition_of_weightBound
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hgrid : Arith.GridDecompositionAll) (hsup : Arith.SupportMoments)
    (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (hfacts : B0198.Moment.Cube.StrictLabelFactsSplit)
    (hfm : B0198.Moment.Main.FirstMomentBoundsPaired) (hend : Arith.InteriorEndpointMass)
    (hloc : Arith.LocalClassFromCharacters)
    (hweight : ∀ (D : Datum) (d : LowDatum D) (R k : ℕ), 1 ≤ R → 7 ≤ k → ∃ Cc : ℝ,
      ∀ᶠ X : ℕ in atTop, ∑ x ∈ (frameSet_finite d k X hfin).toFinset,
        ((specSet d k X R hfin x).card : ℝ) * (boxCount (mkFrame d k X x) : ℝ) ≤
          X * Real.exp (Cc * (1 + bOf X) ^ 3)) :
    ∀ (D : Datum) (d : LowDatum D) (R j : ℕ), 1 ≤ R → 8 ≤ j →
      ∀ F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle,
        Local.HalfCountCharacter D.F D.L F₀ → ∃ C₀ Cc : ℝ, ∃ ε : ℕ → ℝ,
          Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ X in atTop, BoxDecomposition d R j F₀ C₀ Cc (ε X) X := by
  classical
  intro D d R j hR hj F₀ _
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hk : 7 ≤ k := by omega
  obtain ⟨hinj, htab, hlift, -⟩ := hfacts
  obtain ⟨Cc, hCc⟩ := hweight D d R k hR hk
  obtain ⟨hC₀, -⟩ := regConstK'_pos (D := D) hsup hbig (k := k) (by omega)
  obtain ⟨X₁, hX₁⟩ := phaseSum_sub_boxTotal_le hgrid hsup hbig hsec htab hloc hfin d hk
  have ht₂ : Tendsto (fun X : ℕ => mass Set.univ (interiorEndEvent (D := D) k X) X) atTop
      (𝓝 0) := hend D k hk
  refine ⟨(regConstK' D k).1, Cc, fun X => 2 * (R : ℝ) ^ 2 *
    (mass Set.univ (fun a : SquareClass D.F => a ∉ Good' D k X) X +
      mass Set.univ (interiorEndEvent (D := D) k X) X), ?_, ?_⟩
  · have h := ((mass_not_good_tendsto (D := D) hfm hk).add ht₂).const_mul (2 * (R : ℝ) ^ 2)
    simpa using h
  filter_upwards [hCc, eventually_ge_atTop X₁] with X hc hX1
  refine ⟨specIndex d k X R hfin, inferInstance, fun i => mkFrame d k X i.1.1,
    fun i => ⟨i.1.2.1, i.1.2.2.1, i.1.2.2.2.1, List.ofFn i.1.2.2.2.2.2⟩,
    fun i => expansionCoefficient i.1.2.2.2.2.1, ?_, ?_, ?_⟩
  · rintro ⟨⟨x, τ, ℓ₂, ℓ₃, s, ℓ⟩, hi⟩
    have hi' := hi
    simp only [specIndex, specSet, Finset.mem_sigma, Finset.mem_product, Set.Finite.mem_toFinset,
      Finset.mem_erase] at hi'
    obtain ⟨hx, -, hcol, -, ⟨hs, -⟩, -⟩ := hi'
    refine ⟨rfl, by show k = k + 1 - 1; omega, rfl, ?_, prefixCells_injective hbig hsec hx,
      (recordCells_nonneg hx).1, (recordCells_nonneg hx).2.1, (recordCells_nonneg hx).2.2, ?_, ?_⟩
    · obtain ⟨a, ha, hsub⟩ := inactive_card_le hbig hsec hx
      have h1 : ((oddSupport (enlargedSet D) a).ncard : ℝ) ≤ (regConstK' D k).1 * bOf X :=
        ha.2.1.1
      have h2 : ((mkFrame d k X x).inactive.card : ℝ) ≤ (oddSupport (enlargedSet D) a).ncard := by
        rw [← Set.ncard_coe_finset]
        exact_mod_cast Set.ncard_le_ncard hsub (B0198.Moment.Cube.oddSupport_finite _ a)
      show ((mkFrame d k X x).inactive.card : ℝ) ≤ (regConstK' D k).1 * (1 + bOf X)
      nlinarith
    · obtain ⟨p, -, t, hch, rfl⟩ := hcol
      exact (chosenData_isChosen hch).2.2
    · intro hnil
      have hnil' : List.ofFn ℓ = [] := hnil
      have e := congrArg List.length hnil'
      rw [List.length_ofFn, List.length_nil] at e
      exact hs (Finset.card_eq_zero.mp e)
  · have hκ : ∀ i : specIndex d k X R hfin, ‖expansionCoefficient i.1.2.2.2.2.1‖ *
        (boxCount (mkFrame d k X i.1.1) : ℝ) ≤ (boxCount (mkFrame d k X i.1.1) : ℝ) := fun i =>
      mul_le_of_le_one_left (Nat.cast_nonneg _) (norm_expansionCoefficient_le _)
    refine (Finset.sum_le_sum fun i _ => hκ i).trans ?_
    refine le_trans (le_of_eq ?_) hc
    rw [Finset.sum_coe_sort (specIndex d k X R hfin)
      (fun q => (boxCount (mkFrame d k X q.1) : ℝ))]
    unfold specIndex
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
  · have he := sum_expansion_eq (d := d) (k := k) (X := X) (R := R) (hfin := hfin) hinj hlift F₀
    have hpay := hX₁ X hX1 R F₀
    have hbad := card_filter_le_mass hfin (fun a => ¬ IsGoodTwist k X a)
      (fun a => a ∉ Good' D k X) (interiorEndEvent (D := D) k X) X (by
        intro a ha hn
        by_cases hg : a ∈ Good' D k X
        · right
          have hni : ¬ noInteriorEnd k X a := fun h => hn ⟨ha, hg, h⟩
          unfold noInteriorEnd at hni
          push Not at hni
          obtain ⟨p, hp, i, h1, h2, h3⟩ := hni
          exact ⟨p, hp, i, h1, h2, h3⟩
        · exact Or.inl hg)
    show ‖(∑ᶠ i ∈ liftSet' d R (k + 1) X, toComplex (phaseValue d i.1.1 (k + 1) F₀ i.2.1)) -
        ∑ i : specIndex d k X R hfin, expansionCoefficient i.1.2.2.2.2.1 *
          ∑ p, ∑ a, ∑ b, specifiedPhase (mkFrame d k X i.1.1)
            ⟨i.1.2.1, i.1.2.2.1, i.1.2.2.2.1, List.ofFn i.1.2.2.2.2.2⟩ F₀ p a b‖ ≤ _
    rw [he]
    refine hpay.trans ?_
    have hR2 : (0 : ℝ) ≤ 2 * (R : ℝ) ^ 2 := by positivity
    calc 2 * (R : ℝ) ^ 2 * (((sample_finite (F := D.F) hfin X).toFinset.filter
          fun a => ¬ IsGoodTwist k X a).card : ℝ)
        ≤ 2 * (R : ℝ) ^ 2 * ((mass Set.univ (fun a : SquareClass D.F => a ∉ Good' D k X) X +
            mass Set.univ (interiorEndEvent (D := D) k X) X) *
              Nat.card (sample (Set.univ : Set (SquareClass D.F)) X)) :=
          mul_le_mul_of_nonneg_left hbad hR2
      _ = 2 * (R : ℝ) ^ 2 * (mass Set.univ (fun a : SquareClass D.F => a ∉ Good' D k X) X +
            mass Set.univ (interiorEndEvent (D := D) k X) X) *
              Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) := by ring

theorem phaseSumsPaired_of_weightBound
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hgrid : Arith.GridDecompositionAll) (hsup : Arith.SupportMoments)
    (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (hfacts : B0198.Moment.Cube.StrictLabelFactsSplit)
    (hfm : B0198.Moment.Main.FirstMomentBoundsPaired) (hend : Arith.InteriorEndpointMass)
    (hloc : Arith.LocalClassFromCharacters) (hden : Arith.SampleDensity)
    (hrect : Arith.GaloisRectangleDyadic) (htame : Local.TameGeneratorVanishing)
    (hpre : PrefixCocycleOfLiftsFixed) (hpf : Arith.PrefixFieldBounds)
    (hcube : CubePhase) (hcorner : MissingCornerClosure)
    (hweight : ∀ (D : Datum) (d : LowDatum D) (R k : ℕ), 1 ≤ R → 7 ≤ k → ∃ Cc : ℝ,
      ∀ᶠ X : ℕ in atTop, ∑ x ∈ (frameSet_finite d k X hfin).toFinset,
        ((specSet d k X R hfin x).card : ℝ) * (boxCount (mkFrame d k X x) : ℝ) ≤
          X * Real.exp (Cc * (1 + bOf X) ^ 3)) :
    PhaseSumsPaired :=
  phaseSums_of_boxDecomposition hden hrect hsec hbig htame hpre hpf hcube hcorner
    (boxDecomposition_of_weightBound hfin hgrid hsup hbig hsec hfacts hfm hend hloc hweight)

end B0198.Moment.Means
