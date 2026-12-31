module

public import B0198.Moment.Means.TwistIdentity

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment Finset

variable {D : Datum}

section Totals

variable {d : LowDatum D} {k X : ℕ}

open scoped Classical in
theorem qualifyingCount_eq_card (R : ℕ) (Φ : Finset (FrameData D k)) (a : SquareClass D.F)
    (c : Gal(D.L/D.F) → Residue D d.lattice 3) :
    qualifyingCount d k X R Φ a c =
      (((Φ.sigma fun x => tuplesOfTwist d k X x a).filter
        fun p => Qualifies d k X R a c p.1 p.2).card : ℂ) := by
  unfold qualifyingCount
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_sigma]
  push_cast
  rfl

open scoped Classical in
theorem qualifyingCount_le_one (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (R : ℕ) (Φ : Finset (FrameData D k)) (a : SquareClass D.F)
    (hcell : ∀ p ∈ largePrimes D X a, ∀ q ∈ largePrimes D X a,
      B0198.Moment.Cube.cellOf X p = B0198.Moment.Cube.cellOf X q → p = q)
    (c : Gal(D.L/D.F) → Residue D d.lattice 3) :
    ((Φ.sigma fun x => tuplesOfTwist d k X x a).filter
        fun p => Qualifies d k X R a c p.1 p.2).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp p' hp' => ?_
  have h := qualifies_unique hbig hsec hcell (Finset.mem_filter.mp hp).2
    (Finset.mem_filter.mp hp').2
  obtain ⟨x, t⟩ := p
  obtain ⟨x', t'⟩ := p'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

open scoped Classical in
theorem qualifyingCount_good (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (htab : B0198.Moment.Cube.TableDecidesCountsSplit)
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) (R : ℕ)
    (hex : ∀ a : SquareClass D.F, Req D k X a → ∀ θ ∈ representatives d 2 a,
      (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) → IsFull d 2 X a θ →
      noInteriorEnd k X a → ∃ q, IsChosenData d k X a θ q)
    {a : SquareClass D.F} (ha : IsGoodTwist k X a)
    {c : Gal(D.L/D.F) → Residue D d.lattice 3} (hc : c ∈ fullThreeOf d X a) :
    qualifyingCount d k X R (frameSet_finite d k X hfin).toFinset a c =
      if CountsBounded d X R a then 1 else 0 := by
  rw [qualifyingCount_eq_card]
  have hcell := cell_injective_of_good ha.2.1
  by_cases hcb : CountsBounded d X R a
  · rw [ite_eq_left hcb]
    obtain ⟨hc3, hθ⟩ := mem_fullThreeOf.mp hc
    have hp : (a, fun g => residueMap D d.lattice 3 2 (c g)) ∈ goodPairs d k X := ⟨ha, hθ⟩
    obtain ⟨⟨x₀, t₀⟩, hch, hq⟩ := chosenData_spec (hex a ha.2.1.2.2 _ hθ.1 hθ.2.1 hθ.2.2 ha.2.2)
    have hx₀ : x₀ ∈ frameSet d k X := ⟨_, hp, t₀, hch⟩
    have hgood : t₀ ∈ goodTuples d k X x₀ := ⟨_, hp, hch⟩
    have hQ : Qualifies d k X R a c x₀ t₀ := by
      refine ⟨hq.1, hq.2.1, ⟨t₀, ⟨hgood, ?_⟩, rfl⟩, ⟨_, hp, t₀, hch, rfl⟩,
        ⟨t₀, hgood, c, ?_, rfl⟩⟩
      · rw [hq.2.1]
        exact hcb
      · rw [fullThree_eq hq.2.1]
        exact hc
    have hmem : (⟨x₀, t₀⟩ : Σ _ : FrameData D k, B0198.Moment.Cube.ActiveTuple k D.F) ∈
        (((frameSet_finite d k X hfin).toFinset.sigma fun x => tuplesOfTwist d k X x a).filter
          fun p => Qualifies d k X R a c p.1 p.2) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, hQ⟩
      · exact (Set.Finite.mem_toFinset _).mpr hx₀
      · exact Finset.mem_filter.mpr
          ⟨(mem_candTuples _ _).mpr ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1⟩, hq.2.1⟩
    have hle := qualifyingCount_le_one hbig hsec R (frameSet_finite d k X hfin).toFinset a hcell c
    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
    have : (((frameSet_finite d k X hfin).toFinset.sigma fun x => tuplesOfTwist d k X x a).filter
        fun p => Qualifies d k X R a c p.1 p.2).card = 1 := by omega
    rw [this, Nat.cast_one]
  · rw [ite_eq_right hcb]
    have : (((frameSet_finite d k X hfin).toFinset.sigma fun x => tuplesOfTwist d k X x a).filter
        fun p => Qualifies d k X R a c p.1 p.2) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun p _ hQ => hcb ?_
      have := countsBounded_of_table htab hQ.1 hQ.2.2.1
      rw [hQ.2.1] at this
      exact this
    rw [this, Finset.card_empty, Nat.cast_zero]

open scoped Classical in
theorem twistTotal_good (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (htab : B0198.Moment.Cube.TableDecidesCountsSplit)
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) (R : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (hex : ∀ a : SquareClass D.F, Req D k X a → ∀ θ ∈ representatives d 2 a,
      (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) → IsFull d 2 X a θ →
      noInteriorEnd k X a → ∃ q, IsChosenData d k X a θ q)
    {a : SquareClass D.F} (ha : IsGoodTwist k X a) :
    ∑ x ∈ (frameSet_finite d k X hfin).toFinset, ∑ t ∈ tuplesOfTwist d k X x a,
        tupleBox d k X R F₀ x t =
      ∑ c ∈ fullThreeOf d X a, if CountsBounded d X R a ∧ HasLift d 3 (k + 1) a c then
        toComplex (phaseValue d a (k + 1) F₀ c) else 0 := by
  rw [sum_tupleBox]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [qualifyingCount_good hbig hsec htab hfin R hex ha hc]
  by_cases hcb : CountsBounded d X R a <;> by_cases hl : HasLift d 3 (k + 1) a c <;>
    simp [hcb, hl]

theorem card_fullThreeOf_le (hS : D.S ⊆ enlargedSet D) (a : SquareClass D.F) :
    (fullThreeOf d X a).card ≤ fullCount d X a * allowedCount d a := by
  classical
  have hsub : (↑(fullThreeOf d X a) : Set (Gal(D.L/D.F) → Residue D d.lattice 3)) ⊆
      {c | c ∈ representatives d 3 a ∧ IsFull d 3 X a c ∧
        ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g} := by
    intro c hc
    obtain ⟨hc3, hθ, hcol, hfull⟩ := mem_fullThreeOf.mp (Finset.mem_coe.mp hc)
    have hcol' : ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g := fun g => by
      rw [← residueMap_residueMap d.lattice (show 2 ≤ 3 by norm_num) (show 1 ≤ 2 by norm_num)]
      exact hcol g
    exact ⟨hc3, (isFull_reduce_iff hS hcol').mpr hfull, hcol'⟩
  have hfin : {c | c ∈ representatives d 3 a ∧ IsFull d 3 X a c ∧
      ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g}.Finite :=
    (representatives_finite d 3 a).subset fun c h => h.1
  calc (fullThreeOf d X a).card
      = (↑(fullThreeOf d X a) : Set (Gal(D.L/D.F) → Residue D d.lattice 3)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin
    _ ≤ _ := full_lift_count hS d X a

open scoped Classical in
theorem twistTotal_bound (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (htab : B0198.Moment.Cube.TableDecidesCountsSplit) (R : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (Φ : Finset (FrameData D k)) (hΦ : ∀ x ∈ Φ, x ∈ frameSet d k X) (a : SquareClass D.F) :
    ‖∑ x ∈ Φ, ∑ t ∈ tuplesOfTwist d k X x a, tupleBox d k X R F₀ x t‖ ≤ (R : ℝ) ^ 2 := by
  rw [sum_tupleBox]
  by_cases hex : ∃ c ∈ fullThreeOf d X a, ∃ p ∈ (Φ.sigma fun x => tuplesOfTwist d k X x a),
      Qualifies d k X R a c p.1 p.2
  · obtain ⟨c₀, -, ⟨x₀, t₀⟩, hp₀, hQ₀⟩ := hex
    have hx₀ := hΦ x₀ (Finset.mem_sigma.mp hp₀).1
    have hcell := cell_injective_of_qualifies hbig hsec hx₀ hQ₀
    have hcb : CountsBounded d X R a := by
      have := countsBounded_of_table htab hQ₀.1 hQ₀.2.2.1
      rw [hQ₀.2.1] at this
      exact this
    have hS : D.S ⊆ enlargedSet D := (hbig D).1
    have hterm : ∀ c ∈ fullThreeOf d X a,
        ‖(if HasLift d 3 (k + 1) a c then toComplex (phaseValue d a (k + 1) F₀ c) else 0) *
          qualifyingCount d k X R Φ a c‖ ≤ 1 := by
      intro c _
      rw [norm_mul, qualifyingCount_eq_card, Complex.norm_natCast]
      have h1 : ‖(if HasLift d 3 (k + 1) a c then toComplex (phaseValue d a (k + 1) F₀ c)
          else 0)‖ ≤ 1 := by
        split_ifs
        · rw [norm_toComplex]
        · simp
      have h2 : ((((Φ.sigma fun x => tuplesOfTwist d k X x a).filter
          fun p => Qualifies d k X R a c p.1 p.2).card : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast qualifyingCount_le_one hbig hsec R Φ a hcell c
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Nat.cast_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖∑ c ∈ fullThreeOf d X a,
          (if HasLift d 3 (k + 1) a c then toComplex (phaseValue d a (k + 1) F₀ c) else 0) *
            qualifyingCount d k X R Φ a c‖
        ≤ ∑ c ∈ fullThreeOf d X a, ‖(if HasLift d 3 (k + 1) a c then
            toComplex (phaseValue d a (k + 1) F₀ c) else 0) *
              qualifyingCount d k X R Φ a c‖ := norm_sum_le _ _
      _ ≤ ∑ _c ∈ fullThreeOf d X a, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (fullThreeOf d X a).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (fullCount d X a * allowedCount d a : ℕ) := by
          exact_mod_cast card_fullThreeOf_le hS a
      _ ≤ (R : ℝ) ^ 2 := by
          rw [sq]
          push_cast
          exact mul_le_mul (by exact_mod_cast hcb.2.1) (by exact_mod_cast hcb.2.2)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · push Not at hex
    have hzero : ∀ c ∈ fullThreeOf d X a, qualifyingCount d k X R Φ a c = 0 := by
      intro c hc
      rw [qualifyingCount_eq_card]
      have : ((Φ.sigma fun x => tuplesOfTwist d k X x a).filter
          fun p => Qualifies d k X R a c p.1 p.2) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p hp => hex c hc p hp
      rw [this, Finset.card_empty, Nat.cast_zero]
    rw [Finset.sum_eq_zero fun c hc => by rw [hzero c hc, mul_zero], norm_zero]
    positivity

end Totals

end B0198.Moment.Means
