module

public import B0198.Moment.Assembly
public import B0198.RamifiedCharacters.Descent.ThreeLevels
public import B0198.RamifiedCharacters.Sums.AverageExpectation
public import B0198.RamifiedCharacters.Arithmetic.SelmerRankBound
public import B0198.RamifiedCharacters.Arithmetic.SelmerFiniteDimensional
public import B0198.Densities.Averages
public import B0198.Sums.Moments
public import B0198.Moment.Means.CirclePhase
public import B0198.Cohomology.RelativePhase

public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists Filter Topology
open scoped BigOperators

theorem indicator_eq_one {P : Prop} (h : P) : B0198.Sums.indicator P = 1 := by
  unfold B0198.Sums.indicator
  rw [ite_eq_left h]

theorem indicator_eq_zero {P : Prop} (h : ¬ P) : B0198.Sums.indicator P = 0 := by
  unfold B0198.Sums.indicator
  rw [ite_eq_right h]

theorem indicator_le_indicator {P Q : Prop} (h : P → Q) :
    B0198.Sums.indicator P ≤ B0198.Sums.indicator Q := by
  by_cases hP : P
  · rw [indicator_eq_one hP, indicator_eq_one (h hP)]
  · rw [indicator_eq_zero hP]
    exact indicator_nonneg _

theorem mass_sample_eq {F : Type} [Field F] [NumberField F] (Q : ℕ → SquareClass F → Prop)
    [∀ X, Fintype (sample (Set.univ : Set (SquareClass F)) X)] (X : ℕ) :
    B0198.Sums.mass (fun X (x : sample (Set.univ : Set (SquareClass F)) X) => Q X x.1) X =
      B0198.Twists.mass Set.univ (Q X) X := by
  unfold B0198.Sums.mass B0198.Twists.mass
  rw [B0198.RamifiedCharacters.average_expectation F Set.univ _ X]

theorem toComplex_phaseValue_eq_one {D : Datum} (d : LowDatum D) (a : SquareClass D.F) (j : ℕ)
    (hj : 8 ≤ j)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (c : Gal(D.L/D.F) → Residue D d.lattice 3) (hc : c ∈ representatives d 3 a)
    (hl : HasLift d 3 (j + 3) a c) : toComplex (phaseValue d a j F₀ c) = 1 := by
  obtain ⟨h, h', hexact, hfull⟩ := Local.admissiblePhase D d a j hj
  obtain ⟨lift, -⟩ := hfull c hc hl
  obtain ⟨-, -, -, -, -, hz⟩ :=
    B0198.Cohomology.relativePhase _ _ _ _ _ _ F₀ j hj hexact _ lift
  rw [phaseValue, dite_eq_left h, dite_eq_left h', hz (hfull c hc hl), Means.toComplex_zero]

theorem tendsto_mass_liftableGenerating {D : Datum} (d : LowDatum D) :
    Tendsto (fun X => B0198.Twists.mass Set.univ (liftableGenerating' d X) X) atTop (𝓝 0) := by
  obtain ⟨hfin, h8, ⟨C, hC⟩, hnest, -⟩ := firstMomentBoundsPaired.1 D d
  obtain ⟨F₀, hF₀⟩ := Local.phaseOnL D.F D.L
  let _ : ∀ X, Fintype (sample (Set.univ : Set (SquareClass D.F)) X) :=
    fun X => (B0198.Twists.sample_finite _ X).fintype
  have hN : ∀ X, (Fintype.card (sample (Set.univ : Set (SquareClass D.F)) X) : ℝ) =
      Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) := fun X => by
    rw [Nat.card_eq_fintype_card]
  have hcard : ∀ R j X, ((hfin R j X).toFinset.card : ℝ) = (liftSet' d R j X).ncard :=
    fun R j X => by rw [Set.ncard_eq_toFinset_card _ (hfin R j X)]
  refine Tendsto.congr (fun X => mass_sample_eq (fun X a => liftableGenerating' d X a) X)
    (B0198.RamifiedCharacters.three_level_descent
      (fun X => sample (Set.univ : Set (SquareClass D.F)) X) (fun X => liftCarrier d X)
      (fun X x => liftableGenerating' d X x.1) (fun _ _ => True)
      (fun R j X => (hfin R j X).toFinset)
      (fun R j X i => toComplex (phaseValue d i.1.1 j F₀ i.2.1)) C (fun _ _ => 0) (fun _ => 0) 0
      ?_ ?_ ?_ ?_ ?_ ?_).1
  · intro R hR X
    dsimp only
    rw [hcard, hN]
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) (h8 R hR X)
  · intro R hR j hj
    convert hC R hR j hj using 1
    funext X
    dsimp only
    rw [hcard, hN]
    congr 1
    exact mass_sample_eq (fun X a => liftableGenerating' d X a) X
  · intro R _ j hj X i hi
    rw [Set.Finite.mem_toFinset] at hi ⊢
    exact hnest R j X (by omega) hi
  · intro R _ j _ X i _
    exact (norm_toComplex _).le
  · intro R _ j hj X i hi
    rw [Set.Finite.mem_toFinset] at hi
    exact toComplex_phaseValue_eq_one d i.1.1 j hj F₀ i.2.1 i.2.2 hi.2.2.2.2.2.2
  · intro R hR j hj
    refine (phaseSumsPaired D d R j hR hj F₀ hF₀ B0198.Cohomology.relativePhase).congr
      fun X => ?_
    dsimp only
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin R j X), hN]

theorem tendsto_mass_not_lowGood (D : Datum) :
    Tendsto (fun X => B0198.Twists.mass Set.univ (fun a => a ∉ LowGood' D X) X) atTop
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := (firstMomentBoundsPaired.2 D).1 7 le_rfl 1
  have hb := tendsto_bOf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).div_atTop hb)
    (Eventually.of_forall fun X => average_nonneg (fun _ => indicator_nonneg _) X) ?_
  filter_upwards [hC, hb.eventually_gt_atTop 0] with X hX hpos
  rw [le_div_iff₀ hpos]
  calc B0198.Twists.mass Set.univ (fun a => a ∉ LowGood' D X) X * bOf X
      ≤ B0198.Twists.mass Set.univ (fun a => a ∉ Good' D 7 X) X * bOf X :=
        mul_le_mul_of_nonneg_right
          (average_mono (fun _ => indicator_le_indicator fun h h' => h h'.1) X) hpos.le
    _ = B0198.Twists.mass Set.univ (fun a => a ∉ Good' D 7 X) X * bOf X ^ 1 := by
        rw [pow_one]
    _ ≤ C := hX

theorem tendsto_mass_generating (D : Datum) :
    Tendsto (fun X => B0198.Twists.mass Set.univ (IsGenerating D.L D.ρ D.S D.C) X) atTop
      (𝓝 0) := by
  have hlim : Tendsto (fun X => B0198.Twists.mass Set.univ (fun a => a ∉ LowGood' D X) X +
      ∑ d : LowDatum D, B0198.Twists.mass Set.univ (liftableGenerating' d X) X) atTop
      (𝓝 0) := by
    have h := (tendsto_mass_not_lowGood D).add
      (tendsto_finsetSum (Finset.univ : Finset (LowDatum D)) fun d _ =>
        tendsto_mass_liftableGenerating d)
    rwa [Finset.sum_const_zero, zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun X => average_nonneg (fun _ => indicator_nonneg _) X) ?_
  filter_upwards [eventually_ge_atTop 3] with X hX
  have hpt : ∀ a, B0198.Sums.indicator (IsGenerating D.L D.ρ D.S D.C a) ≤
      B0198.Sums.indicator (a ∉ LowGood' D X) +
        ∑ d : LowDatum D, B0198.Sums.indicator (liftableGenerating' d X a) := by
    intro a
    have hs : 0 ≤ ∑ d : LowDatum D, B0198.Sums.indicator (liftableGenerating' d X a) :=
      Finset.sum_nonneg fun _ _ => indicator_nonneg _
    by_cases hg : IsGenerating D.L D.ρ D.S D.C a
    · rw [indicator_eq_one hg]
      by_cases hl : a ∈ LowGood' D X
      · obtain ⟨d, hd⟩ := (firstMomentBoundsPaired.2 D).2.2 X a hX hl hg
        calc (1 : ℝ) = B0198.Sums.indicator (liftableGenerating' d X a) :=
              (indicator_eq_one hd).symm
          _ ≤ ∑ d' : LowDatum D, B0198.Sums.indicator (liftableGenerating' d' X a) :=
              Finset.single_le_sum
                (f := fun d' => B0198.Sums.indicator (liftableGenerating' d' X a))
                (fun _ _ => indicator_nonneg _) (Finset.mem_univ d)
          _ ≤ _ := le_add_of_nonneg_left (indicator_nonneg _)
      · rw [indicator_eq_one hl]
        exact le_add_of_nonneg_right hs
    · rw [indicator_eq_zero hg]
      exact add_nonneg (indicator_nonneg _) hs
  calc B0198.Twists.mass Set.univ (IsGenerating D.L D.ρ D.S D.C) X
      ≤ B0198.Twists.average Set.univ (fun a => B0198.Sums.indicator (a ∉ LowGood' D X) +
          ∑ d : LowDatum D, B0198.Sums.indicator (liftableGenerating' d X a)) X :=
        average_mono hpt X
    _ = _ := by
      rw [average_add, average_sum]
      rfl

open scoped Classical in
theorem tendsto_generating_moment (D : Datum) (h : ℕ) :
    Tendsto (B0198.Twists.average Set.univ fun a =>
      if IsGenerating D.L D.ρ D.S D.C a then (1 + (selmerRank D.L D.ρ D.S D.C a : ℝ)) ^ h
        else 0) atTop (𝓝 0) := by
  let _ : ∀ X, Fintype (sample (Set.univ : Set (SquareClass D.F)) X) :=
    fun X => (B0198.Twists.sample_finite _ X).fintype
  have hb := tendsto_bOf
  have havg : ∀ (f : SquareClass D.F → ℝ) X, B0198.Twists.average Set.univ f X =
      𝔼 a : sample (Set.univ : Set (SquareClass D.F)) X, f a :=
    fun f X => B0198.RamifiedCharacters.average_expectation D.F Set.univ f X
  obtain ⟨c, hc⟩ :=
    B0198.RamifiedCharacters.rank_bound D.F D.L D.n D.ρ D.S D.C D.cont D.dyadic D.unram
  obtain ⟨C₀, w, -, -, -, hmom⟩ :=
    Arith.supportMoments D.F D.L D.S D.dyadic [] (by simp) [] 1 one_pos (by simp)
  obtain ⟨Dm, hDm⟩ := hmom h
  obtain ⟨Ce, hCe⟩ := (firstMomentBoundsPaired.2 D).1 7 le_rfl (2 * h + 1)
  obtain ⟨Cf, hCf⟩ := (firstMomentBoundsPaired.2 D).2.1
  refine Tendsto.congr (fun X => ?_) (B0198.Sums.restricted_moments
    (fun X => sample (Set.univ : Set (SquareClass D.F)) X)
    (fun X x => IsGenerating D.L D.ρ D.S D.C x.1) (fun X x => x.1 ∈ LowGood' D X)
    (fun X x => selmerRank D.L D.ρ D.S D.C x.1) bOf h ?_ hb ?_ ?_ ?_)
  · rw [havg]
    congr 1
    funext x
    by_cases hg : IsGenerating D.L D.ρ D.S D.C x.1
    · rw [indicator_eq_one hg, ite_eq_left hg, mul_one]
    · rw [indicator_eq_zero hg, ite_eq_right hg, mul_zero]
  · exact (tendsto_mass_generating D).congr fun X =>
      (mass_sample_eq (fun _ a => IsGenerating D.L D.ρ D.S D.C a) X).symm
  · refine ⟨Ce, ?_⟩
    filter_upwards [hCe, hb.eventually_ge_atTop 0] with X hX hpos
    calc B0198.Sums.mass (fun X (x : sample (Set.univ : Set (SquareClass D.F)) X) =>
          ¬ x.1 ∈ LowGood' D X) X * bOf X ^ (2 * h + 1)
        = B0198.Twists.mass Set.univ (fun a => a ∉ LowGood' D X) X *
            bOf X ^ (2 * h + 1) := by
          congr 1
          exact mass_sample_eq (fun X a => a ∉ LowGood' D X) X
      _ ≤ B0198.Twists.mass Set.univ (fun a => a ∉ Good' D 7 X) X * bOf X ^ (2 * h + 1) :=
          mul_le_mul_of_nonneg_right
            (average_mono (fun _ => indicator_le_indicator fun h h' => h h'.1) X)
            (pow_nonneg hpos _)
      _ ≤ Ce := hX
  · refine ⟨(1 + |c|) ^ (2 * h) * Dm, ?_⟩
    filter_upwards [hDm] with X hX
    have hpt : ∀ a : SquareClass D.F, (1 + (selmerRank D.L D.ρ D.S D.C a : ℝ)) ^ (2 * h) ≤
        (1 + |c|) ^ (2 * h) * (1 + (({p | p ∉ D.S ∧ ¬ Even (ord p (Quotient.out a))} :
          Set (PrimeIdeal D.F)).ncard : ℝ)) ^ (2 * h) := by
      intro a
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have h1 := hc a
      have hω : (0 : ℝ) ≤ (({p | p ∉ D.S ∧ ¬ Even (ord p (Quotient.out a))} :
          Set (PrimeIdeal D.F)).ncard : ℝ) := Nat.cast_nonneg _
      have h2 : c * (1 + (({p | p ∉ D.S ∧ ¬ Even (ord p (Quotient.out a))} :
          Set (PrimeIdeal D.F)).ncard : ℝ)) ≤ |c| * (1 + (({p | p ∉ D.S ∧
            ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal D.F)).ncard : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
      nlinarith [abs_nonneg c]
    have hK : (0 : ℝ) ≤ (1 + |c|) ^ (2 * h) := by positivity
    calc 𝔼 x : sample (Set.univ : Set (SquareClass D.F)) X,
          (1 + (selmerRank D.L D.ρ D.S D.C x.1 : ℝ)) ^ (2 * h)
        = B0198.Twists.average Set.univ
            (fun a => (1 + (selmerRank D.L D.ρ D.S D.C a : ℝ)) ^ (2 * h)) X :=
          (havg (fun a => (1 + (selmerRank D.L D.ρ D.S D.C a : ℝ)) ^ (2 * h)) X).symm
      _ ≤ B0198.Twists.average Set.univ (fun a => (1 + |c|) ^ (2 * h) *
            (1 + (({p | p ∉ D.S ∧ ¬ Even (ord p (Quotient.out a))} :
              Set (PrimeIdeal D.F)).ncard : ℝ)) ^ (2 * h)) X := average_mono hpt X
      _ = (1 + |c|) ^ (2 * h) * B0198.Twists.average Set.univ (fun a =>
            (1 + (({p | p ∉ D.S ∧ ¬ Even (ord p (Quotient.out a))} :
              Set (PrimeIdeal D.F)).ncard : ℝ)) ^ (2 * h)) X := average_const_mul _ _ _ X
      _ ≤ (1 + |c|) ^ (2 * h) * (Dm * (1 + Real.log (Real.log X)) ^ (2 * h)) :=
          mul_le_mul_of_nonneg_left hX hK
      _ = (1 + |c|) ^ (2 * h) * Dm * (1 + bOf X) ^ (2 * h) := by
          rw [mul_assoc]
          rfl
  · refine ⟨Cf, hCf.mono fun X hX => le_trans (le_of_eq (havg (fun a =>
      (2 : ℝ) ^ selmerRank D.L D.ρ D.S D.C a * B0198.Sums.indicator
        (a ∈ LowGood' D X ∧ IsGenerating D.L D.ρ D.S D.C a)) X).symm) hX⟩

theorem generatingClasses : B0198.Statements.GeneratingClasses := by
  intro F L _ _ _ _ _ n ρ S C β hcont hdy hss hun hnf hst hne hsym hcyc hiso
  refine ⟨B0198.RamifiedCharacters.selmer_finite_dimensional F L n ρ S C hcont hdy hun,
    fun h => ?_⟩
  exact tendsto_generating_moment
    { F := F, L := L, n := n, ρ := ρ, S := S, C := C, β := β, cont := hcont, dyadic := hdy,
      semisimple := hss, unram := hun, noFrob := hnf, stable := hst, ne := hne, symm := hsym,
      cyc := hcyc, iso := hiso } h

end B0198.Moment
