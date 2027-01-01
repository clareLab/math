module

public import B0198.Moment.Means.FrameSpecs
public import B0198.Moment.Means.BoxValue
public import B0198.Moment.Means.TupleSums

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment Finset

variable {D : Datum}

section Twists

variable {d : LowDatum D} {k X : ℕ}

theorem chosen_of_column {x : FrameData D k} {t : B0198.Moment.Cube.ActiveTuple k D.F}
    {a : SquareClass D.F} {θ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (ht : (mkFrame d k X x).IsAdmissible t) (hta : (mkFrame d k X x).twistAt t = a)
    (hcol : (mkFrame d k X x).strictLabel 2 t θ ∈ columnSet d k X x) :
    IsChosenData d k X a θ (x, t) := by
  obtain ⟨p, -, t₀, h₀, he⟩ := hcol
  have hc := chosenData_isChosen h₀
  refine ⟨ht, hta, ?_⟩
  change (mkFrame d k X x).IsFirstEligible ((mkFrame d k X x).strictLabel 2 t θ)
  rw [he]
  exact hc.2.2

theorem frameSet_distinctCells (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    {x : FrameData D k} (hx : x ∈ frameSet d k X) : HasDistinctCells (mkFrame d k X x) := by
  obtain ⟨p, hp, t, h⟩ := hx
  have hc := chosenData_isChosen h
  refine distinctCells_of_cell_injective (hbig D) (Classical.epsilon_spec (hsec D d)) hc.1 ?_
  rw [hc.2.1]
  exact cell_injective_of_good hp.1.2.1

theorem records_split {x : FrameData D k} {t : B0198.Moment.Cube.ActiveTuple k D.F}
    {θ : Gal(D.L/D.F) → Residue D d.lattice 2} {a : SquareClass D.F}
    (h : IsChosenData d k X a θ (x, t)) :
    (∀ i, (mkFrame d k X x).RecordSplits ((mkFrame d k X x).prefixRecords i)) ∧
      (mkFrame d k X x).RecordSplits (mkFrame d k X x).recordA ∧
      (mkFrame d k X x).RecordSplits (mkFrame d k X x).recordB :=
  ⟨fun i => (h.2.2.1 i).1.1, h.2.2.2.1.1, h.2.2.2.1.2.1⟩

theorem countsBounded_of_table (htab : B0198.Moment.Cube.TableDecidesCountsSplit) {R : ℕ}
    {x : FrameData D k} {t : B0198.Moment.Cube.ActiveTuple k D.F}
    (ht : (mkFrame d k X x).IsAdmissible t)
    (htab' : tableOf (mkFrame d k X x) t ∈ tableSet d k X R x) :
    CountsBounded d X R ((mkFrame d k X x).twistAt t) := by
  obtain ⟨t₀, ⟨⟨p, -, h₀⟩, hb⟩, he⟩ := htab'
  have hc := chosenData_isChosen h₀
  obtain ⟨hpre, hA, hB⟩ := records_split hc
  have hcounts := htab D (mkFrame d k X x) hpre hA hB t₀ t hc.1 ht
    (fun P Q => congrFun (congrFun he P) Q)
  obtain ⟨h1, h2, -, -⟩ := hcounts
  refine ⟨?_, ?_, ?_⟩
  · have := hb.1
    change 0 < fullCount d X ((mkFrame d k X x).twistAt t₀) at this
    change 0 < fullCount d X ((mkFrame d k X x).twistAt t)
    rw [← show fullCount d X ((mkFrame d k X x).twistAt t₀) =
      fullCount d X ((mkFrame d k X x).twistAt t) from h1]
    exact this
  · have := hb.2.1
    change fullCount d X ((mkFrame d k X x).twistAt t) ≤ R
    rw [← show fullCount d X ((mkFrame d k X x).twistAt t₀) =
      fullCount d X ((mkFrame d k X x).twistAt t) from h1]
    exact this
  · have := hb.2.2
    change allowedCount d ((mkFrame d k X x).twistAt t) ≤ R
    rw [← show allowedCount d ((mkFrame d k X x).twistAt t₀) =
      allowedCount d ((mkFrame d k X x).twistAt t) from h2]
    exact this

variable (d k X) in
def Qualifies (R : ℕ) (a : SquareClass D.F) (c : Gal(D.L/D.F) → Residue D d.lattice 3)
    (x : FrameData D k) (t : B0198.Moment.Cube.ActiveTuple k D.F) : Prop :=
  (mkFrame d k X x).IsAdmissible t ∧ (mkFrame d k X x).twistAt t = a ∧
    tableOf (mkFrame d k X x) t ∈ tableSet d k X R x ∧
    (mkFrame d k X x).strictLabel 2 t (reduceThree (mkFrame d k X x) c) ∈ columnSet d k X x ∧
    (mkFrame d k X x).strictLabel 3 t c ∈ labelSet d k X x

theorem qualifies_unique (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies) {R : ℕ}
    {a : SquareClass D.F} {c : Gal(D.L/D.F) → Residue D d.lattice 3}
    (hcell : ∀ p ∈ largePrimes D X a, ∀ q ∈ largePrimes D X a,
      B0198.Moment.Cube.cellOf X p = B0198.Moment.Cube.cellOf X q → p = q)
    {x x' : FrameData D k} {t t' : B0198.Moment.Cube.ActiveTuple k D.F}
    (h : Qualifies d k X R a c x t) (h' : Qualifies d k X R a c x' t') : (x, t) = (x', t') :=
  chosenData_unique hbig hsec hcell (chosen_of_column h.1 h.2.1 h.2.2.2.1)
    (chosen_of_column h'.1 h'.2.1 h'.2.2.2.1)

theorem cell_injective_of_qualifies (hbig : Arith.IsEnlargedAll) (hsec : Local.SectionFamilies)
    {R : ℕ} {a : SquareClass D.F} {c : Gal(D.L/D.F) → Residue D d.lattice 3}
    {x : FrameData D k} {t : B0198.Moment.Cube.ActiveTuple k D.F} (hx : x ∈ frameSet d k X)
    (h : Qualifies d k X R a c x t) :
    ∀ p ∈ largePrimes D X a, ∀ q ∈ largePrimes D X a,
      B0198.Moment.Cube.cellOf X p = B0198.Moment.Cube.cellOf X q → p = q := by
  have key := cell_injective_of_distinctCells (fr := mkFrame d k X x) (hbig D)
    (Classical.epsilon_spec (hsec D d)) (frameSet_distinctCells hbig hsec hx) h.1
  intro p hp q hq e
  have ha : (mkFrame d k X x).twistAt t = a := h.2.1
  have hp' : p ∈ largePrimes D X ((mkFrame d k X x).twistAt t) := by rw [ha]; exact hp
  have hq' : q ∈ largePrimes D X ((mkFrame d k X x).twistAt t) := by rw [ha]; exact hq
  exact key p hp' q hq' e

variable (d k X) in
open scoped Classical in
def fullThreeOf (a : SquareClass D.F) : Finset (Gal(D.L/D.F) → Residue D d.lattice 3) :=
  (representatives_finite d 3 a).toFinset.filter fun c =>
    (fun g => residueMap D d.lattice 3 2 (c g)) ∈ fullTwo d X a

theorem mem_fullThreeOf {a : SquareClass D.F} {c : Gal(D.L/D.F) → Residue D d.lattice 3} :
    c ∈ fullThreeOf d X a ↔ c ∈ representatives d 3 a ∧
      (fun g => residueMap D d.lattice 3 2 (c g)) ∈ fullTwo d X a := by
  classical
  unfold fullThreeOf
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]

theorem fullThree_eq {x : FrameData D k} {t : B0198.Moment.Cube.ActiveTuple k D.F}
    {a : SquareClass D.F} (hta : (mkFrame d k X x).twistAt t = a) :
    fullThree (mkFrame d k X x) t = fullThreeOf d X a := by
  ext c
  rw [mem_fullThreeOf]
  unfold fullThree
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  rw [hta]
  rfl

variable (d k X) in
open scoped Classical in
def tupleBox (R : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (x : FrameData D k) (t : B0198.Moment.Cube.ActiveTuple k D.F) : ℂ :=
  if (mkFrame d k X x).IsAdmissible t ∧ tableOf (mkFrame d k X x) t ∈ tableSet d k X R x then
    ∑ c ∈ (fullThree (mkFrame d k X x) t).filter (fun c =>
        (mkFrame d k X x).strictLabel 2 t (reduceThree (mkFrame d k X x) c) ∈ columnSet d k X x ∧
          (mkFrame d k X x).strictLabel 3 t c ∈ labelSet d k X x),
      (if HasLift d 3 (k + 1) ((mkFrame d k X x).twistAt t) c then
        toComplex (phaseValue d ((mkFrame d k X x).twistAt t) (k + 1) F₀ c) else 0)
  else 0

open scoped Classical in
theorem tupleBox_eq (R : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    {a : SquareClass D.F} (x : FrameData D k) (t : B0198.Moment.Cube.ActiveTuple k D.F)
    (hta : (mkFrame d k X x).twistAt t = a) :
    tupleBox d k X R F₀ x t = ∑ c ∈ fullThreeOf d X a,
      if Qualifies d k X R a c x t then
        (if HasLift d 3 (k + 1) a c then toComplex (phaseValue d a (k + 1) F₀ c) else 0)
      else 0 := by
  unfold tupleBox
  by_cases hc : (mkFrame d k X x).IsAdmissible t ∧ tableOf (mkFrame d k X x) t ∈ tableSet d k X R x
  · rw [ite_eq_left hc, fullThree_eq hta, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hiff : Qualifies d k X R a c x t ↔
        ((mkFrame d k X x).strictLabel 2 t (reduceThree (mkFrame d k X x) c) ∈ columnSet d k X x ∧
          (mkFrame d k X x).strictLabel 3 t c ∈ labelSet d k X x) :=
      ⟨fun h => ⟨h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨hc.1, hta, hc.2, h.1, h.2⟩⟩
    rw [hta]
    by_cases hq : Qualifies d k X R a c x t
    · rw [ite_eq_left hq, ite_eq_left (hiff.mp hq)]
    · rw [ite_eq_right hq, ite_eq_right (fun h => hq (hiff.mpr h))]
  · rw [ite_eq_right hc]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    exact ite_eq_right fun h => hc ⟨h.1, h.2.2.1⟩

variable (d k X) in
open scoped Classical in
def tuplesOfTwist (x : FrameData D k) (a : SquareClass D.F) :
    Finset (B0198.Moment.Cube.ActiveTuple k D.F) :=
  (candTuples (mkFrame d k X x)).filter fun t => (mkFrame d k X x).twistAt t = a

variable (d k X) in
open scoped Classical in
def qualifyingCount (R : ℕ) (Φ : Finset (FrameData D k)) (a : SquareClass D.F)
    (c : Gal(D.L/D.F) → Residue D d.lattice 3) : ℂ :=
  ∑ x ∈ Φ, ∑ t ∈ tuplesOfTwist d k X x a, if Qualifies d k X R a c x t then 1 else 0

open scoped Classical in
theorem sum_tupleBox (R : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (Φ : Finset (FrameData D k)) (a : SquareClass D.F) :
    ∑ x ∈ Φ, ∑ t ∈ tuplesOfTwist d k X x a, tupleBox d k X R F₀ x t =
      ∑ c ∈ fullThreeOf d X a,
        (if HasLift d 3 (k + 1) a c then toComplex (phaseValue d a (k + 1) F₀ c) else 0) *
          qualifyingCount d k X R Φ a c := by
  have h1 : ∀ x ∈ Φ, ∑ t ∈ tuplesOfTwist d k X x a, tupleBox d k X R F₀ x t =
      ∑ t ∈ tuplesOfTwist d k X x a, ∑ c ∈ fullThreeOf d X a,
        if Qualifies d k X R a c x t then
          (if HasLift d 3 (k + 1) a c then toComplex (phaseValue d a (k + 1) F₀ c) else 0)
        else 0 := by
    intro x _
    refine Finset.sum_congr rfl fun t ht => ?_
    have hta : (mkFrame d k X x).twistAt t = a := (Finset.mem_filter.mp ht).2
    exact tupleBox_eq R F₀ x t hta
  rw [Finset.sum_congr rfl h1]
  unfold qualifyingCount
  calc ∑ x ∈ Φ, ∑ t ∈ tuplesOfTwist d k X x a, ∑ c ∈ fullThreeOf d X a,
        (if Qualifies d k X R a c x t then
          (if HasLift d 3 (k + 1) a c then toComplex (phaseValue d a (k + 1) F₀ c) else 0)
        else 0)
      = ∑ x ∈ Φ, ∑ c ∈ fullThreeOf d X a, ∑ t ∈ tuplesOfTwist d k X x a,
        (if Qualifies d k X R a c x t then
          (if HasLift d 3 (k + 1) a c then toComplex (phaseValue d a (k + 1) F₀ c) else 0)
        else 0) := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ c ∈ fullThreeOf d X a, ∑ x ∈ Φ, ∑ t ∈ tuplesOfTwist d k X x a,
        (if Qualifies d k X R a c x t then
          (if HasLift d 3 (k + 1) a c then toComplex (phaseValue d a (k + 1) F₀ c) else 0)
        else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hq : Qualifies d k X R a c x t
        · rw [ite_eq_left hq, ite_eq_left hq, mul_one]
        · rw [ite_eq_right hq, ite_eq_right hq, mul_zero]

end Twists

end B0198.Moment.Means
