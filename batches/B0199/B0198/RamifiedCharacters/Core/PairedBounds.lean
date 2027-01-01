module

public import B0198.RamifiedCharacters.Core.LevelFields
public import B0198.Moment.ReferencePairs

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

variable {D : Datum}

theorem liftSet'_fibre_ncard (hS : D.S ⊆ enlargedSet D) (d : LowDatum D) (R j X : ℕ)
    (a : sample (Set.univ : Set (SquareClass D.F)) X) :
    {c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet' d R j X}.ncard ≤ R ^ 2 := by
  rcases Set.eq_empty_or_nonempty {c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet' d R j X} with
    he | ⟨c₀, hc₀⟩
  · rw [he, Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨-, -, hfR, haR, -, -, -⟩ := hc₀
  have hfin3 : {c | c ∈ representatives d 3 a.1 ∧ IsFull d 3 X a.1 c ∧
      ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g}.Finite :=
    (representatives_finite d 3 a.1).subset fun c hc => hc.1
  have hsub : Subtype.val '' {c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet' d R j X} ⊆
      {c | c ∈ representatives d 3 a.1 ∧ IsFull d 3 X a.1 c ∧
        ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g} := by
    rintro _ ⟨c, ⟨-, -, -, -, hfull, hcol, -⟩, rfl⟩
    exact ⟨c.2, hfull, hcol⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ((Set.ncard_le_ncard hsub hfin3).trans (full_lift_count hS d X a.1)).trans ?_
  rw [sq]
  exact Nat.mul_le_mul hfR haR

theorem liftSet'_finite (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (d : LowDatum D) (R j X : ℕ) : (liftSet' d R j X).Finite := by
  have := liftCarrier_finite hfin d X
  exact Set.toFinite _

theorem liftSet'_ncard (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hS : D.S ⊆ enlargedSet D) (d : LowDatum D) (R j X : ℕ) :
    (liftSet' d R j X).ncard ≤
      R ^ 2 * Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) := by
  classical
  have := liftCarrier_finite hfin d X
  have : Finite (sample (Set.univ : Set (SquareClass D.F)) X) :=
    (sample_finite hfin X).to_subtype
  have := Fintype.ofFinite (sample (Set.univ : Set (SquareClass D.F)) X)
  set s := (liftSet'_finite hfin d R j X).toFinset
  have key : ∀ a ∈ s.image Sigma.fst, (s.filter fun x => x.1 = a).card ≤ R ^ 2 := by
    intro a _
    have : Finite (representatives d 3 a.1) := (representatives_finite d 3 a.1).to_subtype
    have hsub : ((s.filter fun x => x.1 = a : Finset (liftCarrier d X)) :
        Set (liftCarrier d X)) ⊆
        Sigma.mk a '' {c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet' d R j X} := by
      intro x hx
      rw [Finset.coe_filter] at hx
      obtain ⟨hxs, rfl⟩ := hx
      exact ⟨x.2, show (⟨x.1, x.2⟩ : liftCarrier d X) ∈ liftSet' d R j X from
        (Set.Finite.mem_toFinset (liftSet'_finite hfin d R j X)).1 hxs, rfl⟩
    rw [← Set.ncard_coe_finset]
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))).trans (liftSet'_fibre_ncard hS d R j X a)
  rw [Set.ncard_eq_toFinset_card _ (liftSet'_finite hfin d R j X)]
  refine (Finset.card_le_mul_card_image s (R ^ 2) key).trans ?_
  rw [Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_left _ (Finset.card_le_univ _)

theorem liftSet'_subset (d : LowDatum D) (R : ℕ) {j : ℕ} (hj : 3 ≤ j) (X : ℕ) :
    liftSet' d R (j + 3) X ⊆ liftSet' d R j X := by
  rintro i ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, hasLift_of_le hj (Nat.le_add_right j 3) h7⟩

theorem liftSet'_bounds (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (D : Datum) (hS : D.S ⊆ enlargedSet D) (d : LowDatum D) :
    (∀ R j X, (liftSet' d R j X).Finite) ∧
    (∀ R : ℕ, 1 ≤ R → ∀ X, ((liftSet' d R 8 X).ncard : ℝ) ≤
      R ^ 2 * Nat.card (sample (Set.univ : Set (SquareClass D.F)) X)) ∧
    (∀ R j X, 3 ≤ j → liftSet' d R (j + 3) X ⊆ liftSet' d R j X) ∧
    ∀ R j X (a : sample (Set.univ : Set (SquareClass D.F)) X),
      ({c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet' d R j X}.ncard : ℝ) ≤ R ^ 2 :=
  ⟨liftSet'_finite hfin d, fun R _ X => by exact_mod_cast liftSet'_ncard hfin hS d R 8 X,
    fun R _ X hj => liftSet'_subset d R hj X,
    fun R j X a => by exact_mod_cast liftSet'_fibre_ncard hS d R j X a⟩

theorem largePrimes_nonempty_of_regular {X : ℕ} (hX : 3 ≤ X) {a : SquareClass D.F}
    {Ks : List (IntermediateField D.F D.L)} {c₁ c₂ : ℝ}
    (ha : Arith.Regular (enlargedSet D) Ks lowIntervals c₁ c₂ X a)
    {K : IntermediateField D.F D.L} (hK : K ∈ Ks) [FiniteDimensional D.F K] :
    (largePrimes D X a).Nonempty := by
  have hI : (fun b : ℝ => (0.15 * b, 0.25 * b)) ∈ lowIntervals := List.mem_cons_self
  have hc : (0 : ℝ) < (0.25 * bOf X - 0.15 * bOf X) /
      (8 * (Module.finrank D.F K : ℝ)) := by
    have hb := bOf_pos hX
    have hf : 0 < Module.finrank D.F K := Module.finrank_pos
    apply div_pos
    · linarith
    · positivity
  obtain ⟨p, hp⟩ := nonempty_of_ncard_ge hc (ha.2.2.2.2.2 _ hK _ hI)
  exact ⟨p, hp.1⟩

theorem referenceField_mem_referenceFields' {d : LowDatum D} (hd : HasReferencePair d) :
    referenceField d ∈ referenceFields' D := by
  classical
  unfold referenceFields'
  refine List.mem_map.2 ⟨d, Finset.mem_toList.2 ?_, rfl⟩
  convert Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩

theorem levelField_mem_levelFields' {d : LowDatum D} (hd : HasReferencePair d) (j : ℕ) :
    levelField d j ∈ levelFields' D j := by
  classical
  unfold levelFields'
  refine List.mem_map.2 ⟨d, Finset.mem_toList.2 ?_, rfl⟩
  convert Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩

theorem liftableGenerating'_of_lowGood' (hS : D.S ⊆ enlargedSet D) {X : ℕ} (hX : 3 ≤ X)
    {a : SquareClass D.F} (ha : a ∈ LowGood' D X) (hgen : IsGenerating D.L D.ρ D.S D.C a) :
    ∃ d : LowDatum D, liftableGenerating' d X a := by
  obtain ⟨T₀, h₀⟩ := lowLattices_nonempty D
  have hd : HasReferencePair (zeroDatum ⟨T₀, h₀⟩) := zeroDatum_reference ⟨T₀, h₀⟩
  have : FiniteDimensional D.F (referenceField (zeroDatum ⟨T₀, h₀⟩)) :=
    finiteDimensional_referenceField _ hd
  have hP := largePrimes_nonempty_of_regular hX ha.1 (referenceField_mem_referenceFields' hd)
  obtain ⟨d, h⟩ := exists_liftableColumn hS ha.2.1.1 hgen hP
  exact ⟨d, ha, hgen, h⟩

end B0198.Moment
