module

public import B0198.Moment.Means.ExpansionIndex
public import B0198.Moment.Means.SampleMembership
public import B0198.Moment.Means.FibreSums

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube Finset

variable {D : Datum}

theorem sum_eq_sum_fibres {α β : Type*} [DecidableEq β] (T : Finset α) (A : Finset β)
    (τ : α → β) (G : α → ℂ) (h : ∀ t ∈ T, G t ≠ 0 → τ t ∈ A) :
    ∑ t ∈ T, G t = ∑ a ∈ A, ∑ t ∈ T.filter (fun t => τ t = a), G t := by
  rw [← Finset.sum_filter_of_ne (p := fun t => τ t ∈ A) fun t ht hG => h t ht hG,
    ← Finset.sum_fiberwise_of_maps_to (s := T.filter fun t => τ t ∈ A) (t := A) (g := τ)
      fun t ht => (Finset.mem_filter.mp ht).2]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun t _ => ?_) fun _ _ => rfl
  exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ ha, h'⟩⟩

section Fibres

variable {d : LowDatum D} {k X : ℕ}

theorem table_mem_tableSet {R : ℕ} {x : FrameData D k} {t : ActiveTuple k D.F}
    (h : tableOf (mkFrame d k X x) t ∈ tableSet d k X R x) :
    ∃ t₁, (mkFrame d k X x).IsAdmissible t₁ ∧ (mkFrame d k X x).twistAt t₁ ∈ Good' D k X ∧
      tableOf (mkFrame d k X x) t = tableOf (mkFrame d k X x) t₁ := by
  obtain ⟨t₁, ⟨⟨p, hp, hch⟩, -⟩, he⟩ := h
  have hc := chosenData_isChosen hch
  refine ⟨t₁, hc.1, ?_, he.symm⟩
  have h2 : (mkFrame d k X x).twistAt t₁ = p.1 := hc.2.1
  rw [h2]
  exact hp.1.2.1

theorem twistAt_mem_sample_of_tupleBox (hgrid : Arith.GridDecompositionAll)
    (hsup : Arith.SupportMoments) (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (hloc : Arith.LocalClassFromCharacters) (d : LowDatum D) (hk : 1 ≤ k) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ (R : ℕ)
      (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
      (x : FrameData D k), x ∈ frameSet d k X → ∀ t : ActiveTuple k D.F,
        tupleBox d k X R F₀ x t ≠ 0 →
          (mkFrame d k X x).twistAt t ∈ sample (Set.univ : Set (SquareClass D.F)) X := by
  obtain ⟨X₀, hX₀⟩ := twistAt_mem_sample hgrid hsup hbig hsec hloc d hk
  refine ⟨X₀, fun X hX R F₀ x hx t ht => ?_⟩
  have hc : (mkFrame d k X x).IsAdmissible t ∧
      tableOf (mkFrame d k X x) t ∈ tableSet d k X R x := by
    by_contra hn
    apply ht
    unfold tupleBox
    rw [ite_eq_right hn]
  obtain ⟨t₁, ht₁, hg, he⟩ := table_mem_tableSet hc.2
  exact hX₀ X hX x t t₁ (frameSet_distinctCells hbig hsec hx) hc.1 ht₁ he hg

theorem boxTotal_eq_sum_twists (hgrid : Arith.GridDecompositionAll)
    (hsup : Arith.SupportMoments) (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (hloc : Arith.LocalClassFromCharacters)
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) (d : LowDatum D)
    (hk : 1 ≤ k) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ (R : ℕ)
      (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle),
      ∑ x ∈ (frameSet_finite d k X hfin).toFinset, ∑ t ∈ candTuples (mkFrame d k X x),
          tupleBox d k X R F₀ x t =
        ∑ a ∈ (sample_finite (F := D.F) hfin X).toFinset,
          ∑ x ∈ (frameSet_finite d k X hfin).toFinset, ∑ t ∈ tuplesOfTwist d k X x a,
            tupleBox d k X R F₀ x t := by
  classical
  obtain ⟨X₀, hX₀⟩ := twistAt_mem_sample_of_tupleBox hgrid hsup hbig hsec hloc d hk
  refine ⟨X₀, fun X hX R F₀ => ?_⟩
  rw [Finset.sum_comm (s := (sample_finite (F := D.F) hfin X).toFinset)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x ∈ frameSet d k X := (Set.Finite.mem_toFinset _).mp hx
  rw [sum_eq_sum_fibres (candTuples (mkFrame d k X x)) (sample_finite (F := D.F) hfin X).toFinset
    (fun t => (mkFrame d k X x).twistAt t) (tupleBox d k X R F₀ x)
    fun t _ ht => (Set.Finite.mem_toFinset _).mpr (hX₀ X hX R F₀ x hx' t ht)]
  rfl

open scoped Classical in
def liftFibreSum (R : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (a : SquareClass D.F) : ℂ :=
  if a ∈ LowGood' D X then
    ∑ c ∈ fullThreeOf d X a, if CountsBounded d X R a ∧ HasLift d 3 (k + 1) a c then
      toComplex (phaseValue d a (k + 1) F₀ c) else 0
  else 0

open scoped Classical in
theorem representative_sum_eq (hbig : Arith.IsEnlargedAll) (R : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    {a : SquareClass D.F} (ha : a ∈ sample (Set.univ : Set (SquareClass D.F)) X) :
    (∑ c ∈ (representatives_finite d 3 a).toFinset,
      if h : a ∈ sample (Set.univ : Set (SquareClass D.F)) X ∧ c ∈ representatives d 3 a then
        (if (⟨⟨a, h.1⟩, ⟨c, h.2⟩⟩ : liftCarrier d X) ∈ liftSet' d R (k + 1) X then
          toComplex (phaseValue d a (k + 1) F₀ c) else 0) else 0) =
      liftFibreSum (d := d) (k := k) (X := X) R F₀ a := by
  classical
  have hS : D.S ⊆ enlargedSet D := (hbig D).1
  unfold liftFibreSum
  by_cases hlow : a ∈ LowGood' D X
  · rw [ite_eq_left hlow]
    unfold fullThreeOf
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc' : c ∈ representatives d 3 a := (Set.Finite.mem_toFinset _).mp hc
    rw [dite_eq_left ⟨ha, hc'⟩]
    have hmem := liftSet'_mem_iff (R := R) (k := k) hS
      (⟨⟨a, ha⟩, ⟨c, hc'⟩⟩ : liftCarrier d X) hlow
    by_cases h1 : (fun g => residueMap D d.lattice 3 2 (c g)) ∈ fullTwo d X a
    · have hf : c ∈ fullThreeOf d X a := mem_fullThreeOf.mpr ⟨hc', h1⟩
      rw [ite_eq_left h1]
      by_cases h2 : CountsBounded d X R a ∧ HasLift d 3 (k + 1) a c
      · rw [ite_eq_left (hmem.mpr ⟨hf, h2⟩), ite_eq_left h2]
      · rw [ite_eq_right fun h => h2 (hmem.mp h).2, ite_eq_right h2]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (mem_fullThreeOf.mp (hmem.mp h).1).2]
  · rw [ite_eq_right hlow]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hc' : c ∈ representatives d 3 a := (Set.Finite.mem_toFinset _).mp hc
    rw [dite_eq_left ⟨ha, hc'⟩]
    exact ite_eq_right fun h => hlow h.1

theorem phaseSum_eq_sum_fibres (hbig : Arith.IsEnlargedAll)
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) (R : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle) :
    (∑ᶠ i ∈ liftSet' d R (k + 1) X, toComplex (phaseValue d i.1.1 (k + 1) F₀ i.2.1)) =
      ∑ a ∈ (sample_finite (F := D.F) hfin X).toFinset,
        liftFibreSum (d := d) (k := k) (X := X) R F₀ a :=
  (finsum_liftSet' hfin R (k + 1) X _).trans (Finset.sum_congr rfl fun _ ha =>
    representative_sum_eq hbig R F₀ ((Set.Finite.mem_toFinset _).mp ha))

theorem norm_liftFibreSum_le (hbig : Arith.IsEnlargedAll) (R : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (a : SquareClass D.F) : ‖liftFibreSum (d := d) (k := k) (X := X) R F₀ a‖ ≤ (R : ℝ) ^ 2 := by
  classical
  unfold liftFibreSum
  by_cases hlow : a ∈ LowGood' D X
  · rw [ite_eq_left hlow]
    by_cases hcb : CountsBounded d X R a
    · refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ c ∈ fullThreeOf d X a, ‖(if CountsBounded d X R a ∧ HasLift d 3 (k + 1) a c
          then toComplex (phaseValue d a (k + 1) F₀ c) else 0)‖ ≤ 1 := by
        intro c _
        split_ifs
        · rw [norm_toComplex]
        · simp
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 := card_fullThreeOf_le (d := d) (X := X) (hbig D).1 a
      have h3 : fullCount d X a * allowedCount d a ≤ R * R :=
        Nat.mul_le_mul hcb.2.1 hcb.2.2
      have h4 : ((fullThreeOf d X a).card : ℝ) ≤ (R : ℝ) * R := by exact_mod_cast h2.trans h3
      nlinarith
    · rw [Finset.sum_eq_zero fun c _ => ite_eq_right fun h => hcb h.1, norm_zero]
      positivity
  · rw [ite_eq_right hlow, norm_zero]
    positivity

theorem liftFibreSum_good (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (htab : B0198.Moment.Cube.TableDecidesCountsSplit)
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) (R : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (hex : ∀ a : SquareClass D.F, Req D k X a → ∀ θ ∈ representatives d 2 a,
      (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) → IsFull d 2 X a θ →
      noInteriorEnd k X a → ∃ q, IsChosenData d k X a θ q)
    {a : SquareClass D.F} (ha : IsGoodTwist k X a) :
    liftFibreSum (d := d) (k := k) (X := X) R F₀ a =
      ∑ x ∈ (frameSet_finite d k X hfin).toFinset, ∑ t ∈ tuplesOfTwist d k X x a,
        tupleBox d k X R F₀ x t := by
  classical
  unfold liftFibreSum
  rw [ite_eq_left ha.2.1.1, twistTotal_good hbig hsec htab hfin R F₀ hex ha]

open scoped Classical in
theorem phaseSum_sub_boxTotal_le (hgrid : Arith.GridDecompositionAll)
    (hsup : Arith.SupportMoments) (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    (htab : B0198.Moment.Cube.TableDecidesCountsSplit)
    (hloc : Arith.LocalClassFromCharacters)
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0}) (d : LowDatum D)
    (hk : 7 ≤ k) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ (R : ℕ)
      (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle),
      ‖(∑ᶠ i ∈ liftSet' d R (k + 1) X, toComplex (phaseValue d i.1.1 (k + 1) F₀ i.2.1)) -
          ∑ x ∈ (frameSet_finite d k X hfin).toFinset, ∑ t ∈ candTuples (mkFrame d k X x),
            tupleBox d k X R F₀ x t‖ ≤
        2 * (R : ℝ) ^ 2 * (((sample_finite (F := D.F) hfin X).toFinset.filter
          fun a => ¬ IsGoodTwist k X a).card : ℝ) := by
  classical
  obtain ⟨X₁, hX₁⟩ := boxTotal_eq_sum_twists (k := k) hgrid hsup hbig hsec hloc hfin d (by omega)
  obtain ⟨X₂, hX₂⟩ := exists_chosenData hbig hsec d hk
  refine ⟨max X₁ X₂, fun X hX R F₀ => ?_⟩
  rw [phaseSum_eq_sum_fibres hbig hfin R F₀, hX₁ X (le_of_max_le_left hX) R F₀,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hbound : ∀ a ∈ (sample_finite (F := D.F) hfin X).toFinset,
      ‖liftFibreSum (d := d) (k := k) (X := X) R F₀ a -
        ∑ x ∈ (frameSet_finite d k X hfin).toFinset, ∑ t ∈ tuplesOfTwist d k X x a,
          tupleBox d k X R F₀ x t‖ ≤
        2 * (R : ℝ) ^ 2 * (if ¬ IsGoodTwist k X a then 1 else 0) := by
    intro a _
    by_cases hg : IsGoodTwist k X a
    · rw [liftFibreSum_good hbig hsec htab hfin R F₀ (hX₂ X (le_of_max_le_right hX)) hg,
        sub_self, norm_zero, ite_eq_right (not_not.mpr hg), mul_zero]
    · rw [ite_eq_left hg, mul_one]
      refine (norm_sub_le _ _).trans ?_
      have e1 := norm_liftFibreSum_le (d := d) (k := k) (X := X) hbig R F₀ a
      have e2 := twistTotal_bound (d := d) (k := k) (X := X) hbig hsec htab R F₀
        (frameSet_finite d k X hfin).toFinset (fun x hx => (Set.Finite.mem_toFinset _).mp hx) a
      linarith
  refine (Finset.sum_le_sum hbound).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_boole]

end Fibres

end B0198.Moment.Means
