module

public import B0198.Moment.Means.FrameIndex

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment

variable {D : Datum}

section Specifications

variable (d : LowDatum D) (k X : ℕ)

def frameSet : Set (FrameData D k) :=
  {x | ∃ p ∈ goodPairs d k X, ∃ t, chosenData d k X p.1 p.2 = some (x, t)}

def goodTuples (x : FrameData D k) : Set (B0198.Moment.Cube.ActiveTuple k D.F) :=
  {t | ∃ p ∈ goodPairs d k X, chosenData d k X p.1 p.2 = some (x, t)}

def CountsBounded (R : ℕ) (a : SquareClass D.F) : Prop :=
  0 < fullCount d X a ∧ fullCount d X a ≤ R ∧ allowedCount d a ≤ R

def tableSet (R : ℕ) (x : FrameData D k) :
    Set (B0198.Moment.Cube.Position (mkFrame d k X x) →
      B0198.Moment.Cube.Position (mkFrame d k X x) →
        B0198.Moment.Cube.TableEntry (mkFrame d k X x)) :=
  tableOf (mkFrame d k X x) '' {t | t ∈ goodTuples d k X x ∧
    CountsBounded d X R ((mkFrame d k X x).twistAt t)}

def columnSet (x : FrameData D k) : Set ((mkFrame d k X x).StrictLabel 2) :=
  {ℓ | ∃ p ∈ goodPairs d k X, ∃ t, chosenData d k X p.1 p.2 = some (x, t) ∧
    ℓ = (mkFrame d k X x).strictLabel 2 t p.2}

def labelSet (x : FrameData D k) : Set ((mkFrame d k X x).StrictLabel 3) :=
  {ℓ | ∃ t ∈ goodTuples d k X x, ∃ c ∈ fullThree (mkFrame d k X x) t,
    ℓ = (mkFrame d k X x).strictLabel 3 t c}

def liftLabelSet (x : FrameData D k) : Set ((mkFrame d k X x).StrictLabel (k + 1)) :=
  {ℓ | ∃ t ∈ goodTuples d k X x, ∃ c ∈ fullThree (mkFrame d k X x) t,
    ℓ ∈ liftLabels (mkFrame d k X x) t c}

variable (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
include hfin

theorem frameSet_finite : (frameSet d k X).Finite := by
  have hS := (goodPairs_finite hfin d k X).image fun p => (chosenData d k X p.1 p.2).map Prod.fst
  refine (Set.Finite.preimage (Option.some_injective _).injOn hS).subset ?_
  rintro x ⟨p, hp, t, ht⟩
  exact ⟨p, hp, by simp [ht]⟩

theorem goodTuples_finite (x : FrameData D k) : (goodTuples d k X x).Finite := by
  have hS := (goodPairs_finite hfin d k X).image fun p => chosenData d k X p.1 p.2
  refine (Set.Finite.preimage (f := fun t => some (x, t))
    (fun t _ t' _ e => (Prod.ext_iff.mp (Option.some_injective _ e)).2) hS).subset ?_
  rintro t ⟨p, hp, ht⟩
  exact ⟨p, hp, ht⟩

theorem tableSet_finite (R : ℕ) (x : FrameData D k) : (tableSet d k X R x).Finite := by
  have h : {t | t ∈ goodTuples d k X x ∧ CountsBounded d X R ((mkFrame d k X x).twistAt t)} ⊆
      goodTuples d k X x := fun _ h => h.1
  exact ((goodTuples_finite d k X hfin x).subset h).image _

theorem columnSet_finite (x : FrameData D k) : (columnSet d k X x).Finite := by
  have hΘ := (goodPairs_finite hfin d k X).image Prod.snd
  refine (((goodTuples_finite d k X hfin x).prod hΘ).image
    fun q => (mkFrame d k X x).strictLabel 2 q.1 q.2).subset ?_
  rintro ℓ ⟨p, hp, t, ht, rfl⟩
  exact ⟨(t, p.2), ⟨⟨p, hp, ht⟩, p, hp, rfl⟩, rfl⟩

theorem labelSet_finite (x : FrameData D k) : (labelSet d k X x).Finite := by
  refine ((goodTuples_finite d k X hfin x).biUnion fun t _ =>
    ((fullThree (mkFrame d k X x) t).finite_toSet.image
      ((mkFrame d k X x).strictLabel 3 t))).subset ?_
  rintro ℓ ⟨t, ht, c, hc, rfl⟩
  exact Set.mem_biUnion ht ⟨c, hc, rfl⟩

theorem liftLabelSet_finite (x : FrameData D k) : (liftLabelSet d k X x).Finite := by
  refine ((goodTuples_finite d k X hfin x).biUnion fun t _ =>
    (fullThree (mkFrame d k X x) t).finite_toSet.biUnion fun c _ =>
      (liftLabels (mkFrame d k X x) t c).finite_toSet).subset ?_
  rintro ℓ ⟨t, ht, c, hc, hℓ⟩
  exact Set.mem_biUnion ht (Set.mem_biUnion hc hℓ)

end Specifications

end B0198.Moment.Means
