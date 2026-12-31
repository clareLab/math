module

public import B0198.Moment.Cube.Defs

@[expose] public section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

def PrefixCocycleUniqueness : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (Z : Set (PrimeIdeal D.F)) (E : Set Gal(D.L/D.F)),
    IsSeparating d Z E → ∀ {k : ℕ} (P : Fin k → PrimeIdeal D.F × PrimeIdeal D.F)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (f f' : Gal(D.L/D.F) → PrefixRing D d.lattice k),
    PrefixProblem d E P η f → PrefixProblem d E P η f' → f = f'

def StrictLabelInjective : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (t : ActiveTuple fr.k D.F) (m : ℕ), 1 ≤ m →
    fr.IsAdmissible t → ∀ θ ∈ representatives fr.d m (fr.twistAt t),
    ∀ θ' ∈ representatives fr.d m (fr.twistAt t), fr.strictLabel m t θ = fr.strictLabel m t θ' →
    θ = θ'

def TableDecidesCounts : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (t t' : ActiveTuple fr.k D.F),
    fr.IsAdmissible t → fr.IsAdmissible t' →
    (∀ P Q, fr.lowTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.lowTable (fr.primeAt t' P) (fr.primeAt t' Q)) →
    fullCount fr.d fr.X (fr.twistAt t) = fullCount fr.d fr.X (fr.twistAt t') ∧
    allowedCount fr.d (fr.twistAt t) = allowedCount fr.d (fr.twistAt t') ∧
    (∀ (m : ℕ) (v : Place D.F), (IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) →
      localAllowed fr.d m (fr.twistAt t) v = localAllowed fr.d m (fr.twistAt t') v) ∧
    ∀ θ ∈ representatives fr.d 2 (fr.twistAt t), ∀ θ' ∈ representatives fr.d 2 (fr.twistAt t'),
      fr.strictLabel 2 t θ = fr.strictLabel 2 t' θ' →
      (IsFull fr.d 2 fr.X (fr.twistAt t) θ ↔ IsFull fr.d 2 fr.X (fr.twistAt t') θ')

def LiftLabelCount : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (t : ActiveTuple fr.k D.F), fr.IsAdmissible t →
    ∀ c ∈ representatives fr.d 3 (fr.twistAt t),
    let n := {ℓ | ∃ θ ∈ representatives fr.d (fr.k + 1) (fr.twistAt t),
      (∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (θ g) = c g) ∧
        fr.strictLabel (fr.k + 1) t θ = ℓ}
    n.Finite ∧ (n.ncard = 0 ∨ ∃ e : ℕ, n.ncard = 2 ^ e)

def StrictLabelCount : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (m k : ℕ) (C₀ : ℝ), 0 < C₀ → ∃ C : ℝ,
    ∀ (fr : CubeFrame D) (t : ActiveTuple fr.k D.F), fr.d = d → fr.k = k →
      (fr.inactive.card : ℝ) ≤ C₀ * (1 + bOf fr.X) → fr.IsAdmissible t →
      let n := {ℓ | ∃ θ ∈ representatives fr.d m (fr.twistAt t), fr.strictLabel m t θ = ℓ}
      n.Finite ∧ (n.ncard : ℝ) ≤ 2 ^ (C * (1 + bOf fr.X))

def ActivePositionChoice : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (k : ℕ), 7 ≤ k → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ a ∈ Good D k X, ∀ θ ∈ representatives d 2 a,
    (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) → IsFull d 2 X a θ →
    let Chosen := fun q : Σ fr : CubeFrame D, ActiveTuple fr.k D.F =>
      ∃ h : q.1.d = d, q.1.k = k ∧ q.1.X = X ∧ q.1.IsAdmissible q.2 ∧ q.1.twistAt q.2 = a ∧
        q.1.IsFirstEligible (q.1.strictLabel 2 q.2 (h ▸ θ))
    (∀ q q', Chosen q → Chosen q' → q = q') ∧
    ((∀ p ∈ largePrimes D X a, ∀ i : ℕ, 0 < i → i < k →
      cellLevel X (cellOf X p) ≠ bOf X ^ (0.35 : ℝ) +
        i * (bOf X ^ (0.45 : ℝ) - bOf X ^ (0.35 : ℝ)) / k) → ∃ q, Chosen q)

def SpecifiedChoice : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (spec : Specification fr) (t : ActiveTuple fr.k D.F),
    fr.Satisfies spec t → ∃! θ, θ ∈ representatives fr.d 2 (fr.twistAt t) ∧
      fr.strictLabel 2 t θ = spec.column ∧
        ∀ g, residueMap D fr.d.lattice 2 1 (θ g) = fr.d.column g

def SeparatingSetSeparates : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (Z : Finset (PrimeIdeal D.F)),
    IsSeparating d (Z : Set (PrimeIdeal D.F)) ↑(separatingSet d (Z : Set (PrimeIdeal D.F)))

def RepresentativesDetermined : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (t : ActiveTuple fr.k D.F) (m : ℕ), 1 ≤ m →
    fr.IsAdmissible t → ∀ θ ∈ representatives fr.d m (fr.twistAt t),
    ∀ θ' ∈ representatives fr.d m (fr.twistAt t),
    (∀ g ∈ separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)), θ g = θ' g) →
    (∀ i, θ (selTau D.L (t.1 i)) = θ' (selTau D.L (t.1 i))) →
    θ (selTau D.L t.2.1) = θ' (selTau D.L t.2.1) → θ (selTau D.L t.2.2) = θ' (selTau D.L t.2.2) →
    θ = θ'

def ActivePositionUniqueness : Prop :=
  ∀ (D : Datum) (d : LowDatum D) (k X : ℕ) (a : SquareClass D.F),
    (∀ p ∈ largePrimes D X a, ∀ q ∈ largePrimes D X a, cellOf X p = cellOf X q → p = q) →
    ∀ (θ : Gal(D.L/D.F) → Residue D d.lattice 2)
      (q q' : Σ fr : CubeFrame D, ActiveTuple fr.k D.F),
    (∃ h : q.1.d = d, q.1.k = k ∧ q.1.X = X ∧ q.1.IsAdmissible q.2 ∧ q.1.twistAt q.2 = a ∧
      q.1.IsFirstEligible (q.1.strictLabel 2 q.2 (h ▸ θ))) →
    (∃ h : q'.1.d = d, q'.1.k = k ∧ q'.1.X = X ∧ q'.1.IsAdmissible q'.2 ∧
      q'.1.twistAt q'.2 = a ∧ q'.1.IsFirstEligible (q'.1.strictLabel 2 q'.2 (h ▸ θ))) → q = q'

def TableDecidesLocalData : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (t t' : ActiveTuple fr.k D.F),
    fr.IsAdmissible t → fr.IsAdmissible t' →
    (∀ P Q, fr.lowTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.lowTable (fr.primeAt t' P) (fr.primeAt t' Q)) →
    (∀ (m : ℕ) (v : Place D.F), (IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) →
      localAllowed fr.d m (fr.twistAt t) v = localAllowed fr.d m (fr.twistAt t') v) ∧
    ∀ θ ∈ representatives fr.d 2 (fr.twistAt t), ∀ θ' ∈ representatives fr.d 2 (fr.twistAt t'),
      fr.strictLabel 2 t θ = fr.strictLabel 2 t' θ' →
      (IsFull fr.d 2 fr.X (fr.twistAt t) θ ↔ IsFull fr.d 2 fr.X (fr.twistAt t') θ')

def PrefixCocycleOfLifts : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (spec : Specification fr) (t₀ t₁ : Fin fr.k → PrimeIdeal D.F)
    (A B : PrimeIdeal D.F), 7 ≤ fr.k → fr.IsFirstEligible spec.column → spec.lifts ≠ [] →
    (∀ i, t₀ i ≠ t₁ i) →
    (∀ ε : Fin fr.k → Bool, fr.Satisfies spec (fun i => if ε i then t₁ i else t₀ i, A, B)) →
    (∃! f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀ i, t₁ i)) (fun i => twistDifference fr.d (t₀ i) (t₁ i)) f) ∧
    ∀ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀ i, t₁ i)) (fun i => twistDifference fr.d (t₀ i) (t₁ i)) f →
      IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (t₀ i) (t₁ i)) f) A ∧
      IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (t₀ i) (t₁ i)) f) B

def TableDecidesLocalDataFixed : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (t t' : ActiveTuple fr.k D.F),
    fr.IsAdmissible t → fr.IsAdmissible t' →
    (∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q)) →
    (∀ (m : ℕ) (v : Place D.F), (IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) →
      localAllowed fr.d m (fr.twistAt t) v = localAllowed fr.d m (fr.twistAt t') v) ∧
    ∀ θ ∈ representatives fr.d 2 (fr.twistAt t), ∀ θ' ∈ representatives fr.d 2 (fr.twistAt t'),
      fr.strictLabel 2 t θ = fr.strictLabel 2 t' θ' →
      (IsFull fr.d 2 fr.X (fr.twistAt t) θ ↔ IsFull fr.d 2 fr.X (fr.twistAt t') θ')

def SpecifiedChoiceFixed : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (spec : Specification fr) (t : ActiveTuple fr.k D.F),
    fr.SatisfiesFixed spec t → ∃! θ, θ ∈ representatives fr.d 2 (fr.twistAt t) ∧
      fr.strictLabel 2 t θ = spec.column ∧
        ∀ g, residueMap D fr.d.lattice 2 1 (θ g) = fr.d.column g

def MissingCornerClosure : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (spec : Specification fr), 7 ≤ fr.k →
    ∀ (x y : B0198.Sums.Points fr.prefixAxes) (a r : fr.axisA.carrier) (b s : fr.axisB.carrier),
    B0198.Sums.apart fr.prefixAxes x y → a ≠ r → b ≠ s →
    B0198.Sums.boundary fr.prefixAxes (fr.specifiedFixed spec) x y a r b s →
      fr.specifiedFixed spec x a b

def PrefixCocycleOfLiftsFixed : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (spec : Specification fr) (t₀ t₁ : Fin fr.k → PrimeIdeal D.F)
    (A B : PrimeIdeal D.F), 7 ≤ fr.k → fr.IsFirstEligible spec.column → spec.lifts ≠ [] →
    (∀ i, t₀ i ≠ t₁ i) →
    (∀ ε : Fin fr.k → Bool, fr.SatisfiesFixed spec (fun i => if ε i then t₁ i else t₀ i, A, B)) →
    (∃! f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀ i, t₁ i)) (fun i => twistDifference fr.d (t₀ i) (t₁ i)) f) ∧
    ∀ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀ i, t₁ i)) (fun i => twistDifference fr.d (t₀ i) (t₁ i)) f →
      IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (t₀ i) (t₁ i)) f) A ∧
      IsSplitIn (prefixField fr.d (fun i => twistDifference fr.d (t₀ i) (t₁ i)) f) B

def CubePhase : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D) (spec : Specification fr) (t₀ t₁ : ActiveTuple fr.k D.F)
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
    (Z₁ Z₂ : Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle),
    7 ≤ fr.k → fr.IsFirstEligible spec.column → spec.lifts ≠ [] →
    (∀ i, t₀.1 i ≠ t₁.1 i) → t₀.2.1 ≠ t₁.2.1 → t₀.2.2 ≠ t₁.2.2 →
    (∀ ε, fr.SatisfiesFixed spec (cubeCorner t₀ t₁ ε)) →
    PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀.1 i, t₁.1 i)) (fun i => twistDifference fr.d (t₀.1 i) (t₁.1 i)) f →
    fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.1 t₁.2.1
      (fr.halfResidue spec.column.2.2.2.1) Z₁ →
    fr.IsControl (fun i => (t₀.1 i, t₁.1 i)) f t₀.2.2 t₁.2.2
      (fr.halfResidue spec.column.2.2.2.2) Z₂ →
    IsHalfCountCharacter D.F D.L F₀ → B0198.Cohomology.Statements.RelativePhase →
    ∑ ε, cornerSign ε • phaseValue fr.d (fr.twistAt (cubeCorner t₀ t₁ ε)) (fr.k + 1) F₀
        (fr.labelledRepresentative (cubeCorner t₀ t₁ ε) 3 spec.label) =
      ∑ l : Bool, ((((fr.endpointPairing (Z₁ (selPhi D.L (if l then t₁.2.2 else t₀.2.2)))
        (fr.halfResidue spec.column.2.2.2.2)).val : ℚ) / 2 : ℚ) : B0198.Cohomology.Circle)

def TableDecidesCountsSplit : Prop :=
  ∀ (D : Datum) (fr : CubeFrame D), (∀ i, fr.RecordSplits (fr.prefixRecords i)) →
    fr.RecordSplits fr.recordA → fr.RecordSplits fr.recordB →
    ∀ (t t' : ActiveTuple fr.k D.F), fr.IsAdmissible t → fr.IsAdmissible t' →
    (∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) =
      fr.fixedPlaceTable (fr.primeAt t' P) (fr.primeAt t' Q)) →
    fullCount fr.d fr.X (fr.twistAt t) = fullCount fr.d fr.X (fr.twistAt t') ∧
    allowedCount fr.d (fr.twistAt t) = allowedCount fr.d (fr.twistAt t') ∧
    (∀ (m : ℕ) (v : Place D.F), (IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p) →
      localAllowed fr.d m (fr.twistAt t) v = localAllowed fr.d m (fr.twistAt t') v) ∧
    ∀ θ ∈ representatives fr.d 2 (fr.twistAt t), ∀ θ' ∈ representatives fr.d 2 (fr.twistAt t'),
      fr.strictLabel 2 t θ = fr.strictLabel 2 t' θ' →
      (IsFull fr.d 2 fr.X (fr.twistAt t) θ ↔ IsFull fr.d 2 fr.X (fr.twistAt t') θ')

def StrictLabelFactsSplit : Prop :=
  StrictLabelInjective ∧ TableDecidesCountsSplit ∧ LiftLabelCount ∧ StrictLabelCount ∧
    ActivePositionChoice ∧ SpecifiedChoiceFixed

end B0198.Moment.Cube
