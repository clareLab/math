module

public import B0198.Moment.Supports

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

def tameGenerators (D : Datum) (Z : Set (PrimeIdeal D.F)) : Set Gal(D.L/D.F) :=
  {g | ∃ q : PrimeIdeal D.F, q ∉ enlargedSet D ∧ q ∉ Z ∧ (2 : 𝓞 D.F) ∉ q.asIdeal ∧
    g = selTau D.L q}

def IsSeparating (d : LowDatum D) (Z : Set (PrimeIdeal D.F)) (E : Set Gal(D.L/D.F)) : Prop :=
  (∀ z : Gal(D.L/D.F) → Residue D d.lattice 1, IsLocallyConstant z →
    (∀ g h, z (g * h) = z g + residueAction D d.lattice 1 g (z h)) →
    (∀ g ∈ tameGenerators D Z, z g = 0) → (∀ g ∈ E, z g = 0) → z = 0) ∧
  ∀ z : Gal(D.L/D.F) → ZMod 2, IsLocallyConstant z → (∀ g h, z (g * h) = z g + z h) →
    (∀ g ∈ tameGenerators D Z, z g = 0) → (∀ g ∈ E, z g = 0) → z = 0

def separatingSet (d : LowDatum D) (Z : Set (PrimeIdeal D.F)) : Finset Gal(D.L/D.F) :=
  Classical.epsilon fun E : Finset Gal(D.L/D.F) => IsSeparating d Z ↑E ∧
    ∀ E' : Finset Gal(D.L/D.F), IsSeparating d Z ↑E' → E.card ≤ E'.card

def quadraticBit (L : Type) {F : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (a : SquareClass F) (g : Gal(L/F)) : ZMod 2 :=
  if quadraticCharacter L a g = 1 then 0 else 1

def twistDifference (d : LowDatum D) (p q : PrimeIdeal D.F) (g : Gal(D.L/D.F)) : ZMod 2 :=
  sectionScalar d q 1 g - sectionScalar d p 1 g

abbrev GridRecord (D : Datum) (k : ℕ) := ℤ × (Fin (levelFields D (k + 1)).length → Bool)

structure CubeFrame (D : Datum) where
  d : LowDatum D
  k : ℕ
  X : ℕ
  prefixRecords : Fin k → GridRecord D k
  recordA : GridRecord D k
  recordB : GridRecord D k
  inactive : Finset (PrimeIdeal D.F)
  base : SquareClass D.F

def candidates (D : Datum) (k X : ℕ) (e : GridRecord D k) : Set (PrimeIdeal D.F) :=
  let b := Real.log (Real.log X)
  let Z := Real.exp (b ^ 8)
  let ρ := 1 + Real.exp (-b)
  let cell : PrimeIdeal D.F → ℤ := fun p => ⌊Real.log (primeNorm p / Z) / Real.log ρ⌋
  let split : IntermediateField D.F D.L → PrimeIdeal D.F → Prop := fun K p =>
    ∀ g ∈ decomposition D.L (.inl p), g ∈ K.fixingSubgroup
  {p | p ∉ enlargedSet D ∧ Z < primeNorm p ∧ cell p = e.1 ∧
    ∀ m, (split ((levelFields D (k + 1)).get m) p ↔ e.2 m = true)}

def cellOf (X : ℕ) (p : PrimeIdeal D.F) : ℤ :=
  let b := Real.log (Real.log X)
  let Z := Real.exp (b ^ 8)
  let ρ := 1 + Real.exp (-b)
  ⌊Real.log (primeNorm p / Z) / Real.log ρ⌋

def cellLevel (X : ℕ) (c : ℤ) : ℝ :=
  let b := Real.log (Real.log X)
  let Z := Real.exp (b ^ 8)
  let ρ := 1 + Real.exp (-b)
  Real.log (Real.log (Z * ρ ^ c))

def paddedLength (D : Datum) (X : ℕ) (c : ℤ) : ℕ :=
  let b := Real.log (Real.log X)
  let Z := Real.exp (b ^ 8)
  let ρ := 1 + Real.exp (-b)
  max 1 (⌈2 * (Module.finrank ℚ D.F : ℝ) * Z * ρ ^ (c + 1)⌉).toNat

def padding (D : Datum) (k X : ℕ) (e : GridRecord D k) :
    Fin (paddedLength D X e.1) → Option (PrimeIdeal D.F) :=
  Classical.epsilon fun π : Fin (paddedLength D X e.1) → Option (PrimeIdeal D.F) =>
    (∀ n p, π n = some p → p ∈ candidates D k X e) ∧
      ∀ p ∈ candidates D k X e, ∃! n, π n = some p

def paddedAxis (D : Datum) (X : ℕ) (c : ℤ) : B0198.Sums.Axis where
  carrier := Fin (paddedLength D X c)
  inhabited := ⟨⟨0, lt_max_of_lt_left Nat.one_pos⟩⟩

def axisList : (n : ℕ) → (Fin n → B0198.Sums.Axis) → List B0198.Sums.Axis
  | 0, _ => []
  | n + 1, ax => ax 0 :: axisList n fun i => ax i.succ

def pointValue : (n : ℕ) → (ax : Fin n → B0198.Sums.Axis) →
    B0198.Sums.Points (axisList n ax) → (i : Fin n) → (ax i).carrier
  | 0, _, _, i => i.elim0
  | n + 1, ax, x, i => Fin.cases (motive := fun i => (ax i).carrier) x.1
      (fun i => pointValue n (fun i => ax i.succ) x.2 i) i

abbrev ActiveTuple (k : ℕ) (F : Type) [Field F] [NumberField F] :=
  (Fin k → PrimeIdeal F) × PrimeIdeal F × PrimeIdeal F

abbrev Position (fr : CubeFrame D) := ↥fr.inactive ⊕ (Fin fr.k ⊕ Bool)

namespace CubeFrame

variable (fr : CubeFrame D)

def prefixAxes : List B0198.Sums.Axis :=
  axisList fr.k fun i => paddedAxis D fr.X (fr.prefixRecords i).1

def axisA : B0198.Sums.Axis := paddedAxis D fr.X fr.recordA.1

def axisB : B0198.Sums.Axis := paddedAxis D fr.X fr.recordB.1

def prefixEntry (x : B0198.Sums.Points fr.prefixAxes) (i : Fin fr.k) :
    Option (PrimeIdeal D.F) :=
  padding D fr.k fr.X (fr.prefixRecords i) (pointValue fr.k _ x i)

open scoped Classical in
def tupleAt (x : B0198.Sums.Points fr.prefixAxes) (a : fr.axisA.carrier)
    (b : fr.axisB.carrier) : Option (ActiveTuple fr.k D.F) :=
  if h : (∀ i, (fr.prefixEntry x i).isSome) ∧ (padding D fr.k fr.X fr.recordA a).isSome ∧
      (padding D fr.k fr.X fr.recordB b).isSome then
    some (fun i => (fr.prefixEntry x i).get (h.1 i), (padding D fr.k fr.X fr.recordA a).get h.2.1,
      (padding D fr.k fr.X fr.recordB b).get h.2.2)
  else none

def primeAt (t : ActiveTuple fr.k D.F) : Position fr → PrimeIdeal D.F
  | .inl p => p.1
  | .inr (.inl i) => t.1 i
  | .inr (.inr false) => t.2.1
  | .inr (.inr true) => t.2.2

def IsAdmissible (t : ActiveTuple fr.k D.F) : Prop :=
  (∀ i, t.1 i ∈ candidates D fr.k fr.X (fr.prefixRecords i)) ∧
  t.2.1 ∈ candidates D fr.k fr.X fr.recordA ∧ t.2.2 ∈ candidates D fr.k fr.X fr.recordB ∧
  Function.Injective (fr.primeAt t) ∧ oddSupport (enlargedSet D) fr.base = ↑fr.inactive

def twistAt (t : ActiveTuple fr.k D.F) : SquareClass D.F :=
  Classical.epsilon fun a : SquareClass D.F => ∀ g, quadraticBit D.L a g =
    quadraticBit D.L fr.base g + ∑ i, sectionScalar fr.d (t.1 i) 1 g +
      sectionScalar fr.d t.2.1 1 g + sectionScalar fr.d t.2.2 1 g

abbrev StrictLabel (m : ℕ) :=
  (↥(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) → Residue D fr.d.lattice m) ×
  ((v : Place D.F) → decomposition D.L v → Residue D fr.d.lattice m) ×
  (Fin fr.k → Residue D fr.d.lattice m) × Residue D fr.d.lattice m × Residue D fr.d.lattice m

open scoped Classical in
def strictLabel (m : ℕ) (t : ActiveTuple fr.k D.F)
    (θ : Gal(D.L/D.F) → Residue D fr.d.lattice m) : fr.StrictLabel m :=
  (fun g => θ g.1,
    fun v g => if IsOld (enlargedSet D) v ∨ ∃ p ∈ fr.inactive, v = .inl p then θ g.1 else 0,
    fun i => θ (selTau D.L (t.1 i)), θ (selTau D.L t.2.1), θ (selTau D.L t.2.2))

def labelledRepresentative (t : ActiveTuple fr.k D.F) (m : ℕ) (ℓ : fr.StrictLabel m) :
    Gal(D.L/D.F) → Residue D fr.d.lattice m :=
  Classical.epsilon fun θ => θ ∈ representatives fr.d m (fr.twistAt t) ∧ fr.strictLabel m t θ = ℓ

end CubeFrame

def IsOldCocycle (d : LowDatum D) (z : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) : Prop :=
  IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + extendedAction d g (z h)) ∧
    ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z g = 0

structure TableEntry (fr : CubeFrame D) where
  vector : Residue D fr.d.lattice 1 → Residue D fr.d.lattice 1 × Residue D fr.d.lattice 1
  dual : (Residue D fr.d.lattice 1 →+ ZMod 2) →
    (Residue D fr.d.lattice 1 →+ ZMod 2) × (Residue D fr.d.lattice 1 →+ ZMod 2)
  extended : Residue D fr.d.lattice 1 × ZMod 2 →
    (Residue D fr.d.lattice 1 × ZMod 2) × (Residue D fr.d.lattice 1 × ZMod 2)
  extendedDual : (Residue D fr.d.lattice 1 × ZMod 2 →+ ZMod 2) →
    (Residue D fr.d.lattice 1 × ZMod 2 →+ ZMod 2) × (Residue D fr.d.lattice 1 × ZMod 2 →+ ZMod 2)
  scalar : ZMod 2 × ZMod 2
  reference : Residue D fr.d.lattice 2 × Residue D fr.d.lattice 2
  base : ZMod 2 × ZMod 2
  old : (Gal(D.L/D.F) → Residue D fr.d.lattice 1 × ZMod 2) → Residue D fr.d.lattice 1 × ZMod 2
  localVector : (v : Place D.F) → Residue D fr.d.lattice 1 → decomposition D.L v →
    Residue D fr.d.lattice 1
  localDual : (v : Place D.F) → (Residue D fr.d.lattice 1 →+ ZMod 2) → decomposition D.L v →
    (Residue D fr.d.lattice 1 →+ ZMod 2)
  localExtended : (v : Place D.F) → Residue D fr.d.lattice 1 × ZMod 2 → decomposition D.L v →
    Residue D fr.d.lattice 1 × ZMod 2
  localExtendedDual : (v : Place D.F) → (Residue D fr.d.lattice 1 × ZMod 2 →+ ZMod 2) →
    decomposition D.L v → (Residue D fr.d.lattice 1 × ZMod 2 →+ ZMod 2)
  localScalar : (v : Place D.F) → decomposition D.L v → ZMod 2
  oldScalar : Residue D fr.d.lattice 1 × ZMod 2 → Gal(D.L/D.F) → ZMod 2
  separatingVector : Residue D fr.d.lattice 1 →
    ↥(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) → Residue D fr.d.lattice 1
  separatingScalar : ↥(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))) → ZMod 2

namespace CubeFrame

variable (fr : CubeFrame D)

open scoped Classical in
def lowTable (p q : PrimeIdeal D.F) : TableEntry fr where
  vector s := (sectionV fr.d p s (selPhi D.L q), sectionV fr.d p s (selTau D.L q))
  dual l := (sectionDual fr.d p l (selPhi D.L q), sectionDual fr.d p l (selTau D.L q))
  extended m := (sectionExtended fr.d p m (selPhi D.L q), sectionExtended fr.d p m (selTau D.L q))
  extendedDual l :=
    (sectionExtendedDual fr.d p l (selPhi D.L q), sectionExtendedDual fr.d p l (selTau D.L q))
  scalar := (sectionScalar fr.d p 1 (selPhi D.L q), sectionScalar fr.d p 1 (selTau D.L q))
  reference := (referenceCocycle fr.d (selPhi D.L q), referenceCocycle fr.d (selTau D.L q))
  base := (quadraticBit D.L fr.base (selPhi D.L q), quadraticBit D.L fr.base (selTau D.L q))
  old z := if IsOldCocycle fr.d z then z (selPhi D.L q) else 0
  localVector v s g := if IsOld (enlargedSet D) v ∨ v = .inl q then sectionV fr.d p s g.1 else 0
  localDual v l g := if IsOld (enlargedSet D) v ∨ v = .inl q then sectionDual fr.d p l g.1 else 0
  localExtended v m g :=
    if IsOld (enlargedSet D) v ∨ v = .inl q then sectionExtended fr.d p m g.1 else 0
  localExtendedDual v l g :=
    if IsOld (enlargedSet D) v ∨ v = .inl q then sectionExtendedDual fr.d p l g.1 else 0
  localScalar v g := if IsOld (enlargedSet D) v ∨ v = .inl q then sectionScalar fr.d p 1 g.1 else 0
  oldScalar m g := (sectionExtended fr.d p m g).2 - m.2 * sectionScalar fr.d p 1 g
  separatingVector s g := sectionV fr.d p s g.1
  separatingScalar g := sectionScalar fr.d p 1 g.1

end CubeFrame

structure Specification (fr : CubeFrame D) where
  table : Position fr → Position fr → TableEntry fr
  column : fr.StrictLabel 2
  label : fr.StrictLabel 3
  lifts : List (fr.StrictLabel (fr.k + 1))

namespace CubeFrame

variable (fr : CubeFrame D)

def Satisfies (spec : Specification fr) (t : ActiveTuple fr.k D.F) : Prop :=
  fr.IsAdmissible t ∧
  (∀ P Q, fr.lowTable (fr.primeAt t P) (fr.primeAt t Q) = spec.table P Q) ∧
  ∃ c₂ ∈ representatives fr.d 2 (fr.twistAt t), fr.strictLabel 2 t c₂ = spec.column ∧
    (∀ g, residueMap D fr.d.lattice 2 1 (c₂ g) = fr.d.column g) ∧
    IsFull fr.d 2 fr.X (fr.twistAt t) c₂ ∧
    ∃ c₃ ∈ representatives fr.d 3 (fr.twistAt t), fr.strictLabel 3 t c₃ = spec.label ∧
      (∀ g, residueMap D fr.d.lattice 3 2 (c₃ g) = c₂ g) ∧
      ∀ ℓ ∈ spec.lifts, ∃ c ∈ representatives fr.d (fr.k + 1) (fr.twistAt t),
        fr.strictLabel (fr.k + 1) t c = ℓ ∧
        ∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (c g) = c₃ g

def specified (spec : Specification fr) (x : B0198.Sums.Points fr.prefixAxes)
    (a : fr.axisA.carrier) (b : fr.axisB.carrier) : Prop :=
  ∃ t, fr.tupleAt x a b = some t ∧ fr.Satisfies spec t

def halfResidue (x : Residue D fr.d.lattice 2) : Residue D fr.d.lattice 1 :=
  Classical.epsilon fun s => ∃ y : Lat D fr.d.lattice,
    x = toResidue D fr.d.lattice 2 (2 • y) ∧ s = toResidue D fr.d.lattice 1 y

def RecordSplits (e : GridRecord D fr.k) : Prop :=
  ∃ m, (levelFields D (fr.k + 1)).get m = levelField fr.d (fr.k + 1) ∧ e.2 m = true

def positionCell : Position fr → ℤ
  | .inl p => cellOf fr.X p.1
  | .inr (.inl i) => (fr.prefixRecords i).1
  | .inr (.inr false) => fr.recordA.1
  | .inr (.inr true) => fr.recordB.1

def PositionLargeSplit : Position fr → Prop
  | .inl p => Real.exp (bOf fr.X ^ 8) < primeNorm p.1 ∧ IsSplitIn (levelField fr.d (fr.k + 1)) p.1
  | .inr (.inl i) => fr.RecordSplits (fr.prefixRecords i)
  | .inr (.inr false) => fr.RecordSplits fr.recordA
  | .inr (.inr true) => fr.RecordSplits fr.recordB

open scoped Classical in
def positionLabel (ℓ : fr.StrictLabel 2) : Position fr → Residue D fr.d.lattice 2
  | .inl p => if h : selTau D.L p.1 ∈ decomposition D.L (.inl p.1) then ℓ.2.1 (.inl p.1) ⟨_, h⟩
      else 0
  | .inr (.inl i) => ℓ.2.2.1 i
  | .inr (.inr false) => ℓ.2.2.2.1
  | .inr (.inr true) => ℓ.2.2.2.2

def prefixBounds (i : Fin fr.k) : ℝ × ℝ :=
  let b := bOf fr.X
  (b ^ (0.35 : ℝ) + i * (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / fr.k,
    b ^ (0.35 : ℝ) + (i + 1) * (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / fr.k)

def PrefixEligible (ℓ : fr.StrictLabel 2) (i : Fin fr.k) (P : Position fr) : Prop :=
  fr.PositionLargeSplit P ∧ fr.positionLabel ℓ P = 0 ∧
    (fr.prefixBounds i).1 ≤ cellLevel fr.X (fr.positionCell P) ∧
    cellLevel fr.X (fr.positionCell P) ≤ (fr.prefixBounds i).2

def EndpointEligible (ℓ : fr.StrictLabel 2) (P Q : Position fr) : Prop :=
  let b := bOf fr.X
  fr.PositionLargeSplit P ∧ fr.PositionLargeSplit Q ∧
    b ^ (0.72 : ℝ) ≤ cellLevel fr.X (fr.positionCell P) ∧
    cellLevel fr.X (fr.positionCell P) ≤ b ^ (0.76 : ℝ) ∧
    b ^ (0.84 : ℝ) ≤ cellLevel fr.X (fr.positionCell Q) ∧
    cellLevel fr.X (fr.positionCell Q) ≤ b ^ (0.9 : ℝ) ∧
    betaResidue D fr.d.lattice (fr.halfResidue (fr.positionLabel ℓ P))
      (fr.halfResidue (fr.positionLabel ℓ Q)) = 1

def IsFirstEligible (ℓ : fr.StrictLabel 2) : Prop :=
  (∀ i, fr.PrefixEligible ℓ i (.inr (.inl i)) ∧
    ∀ P, fr.PrefixEligible ℓ i P → (fr.prefixRecords i).1 ≤ fr.positionCell P) ∧
  fr.EndpointEligible ℓ (.inr (.inr false)) (.inr (.inr true)) ∧
  ∀ P Q, fr.EndpointEligible ℓ P Q → fr.recordA.1 < fr.positionCell P ∨
    (fr.recordA.1 = fr.positionCell P ∧ fr.recordB.1 ≤ fr.positionCell Q)

def IsControl (P : Fin fr.k → PrimeIdeal D.F × PrimeIdeal D.F)
    (f : Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k) (e₀ e₁ : PrimeIdeal D.F)
    (s : Residue D fr.d.lattice 1)
    (Z : Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k)) :
    Prop :=
  IsLocallyConstant Z ∧
  (∀ g h, Z (g * h) = Z g +
    extensionAction fr.d (fun i => twistDifference fr.d (P i).1 (P i).2) f g (Z h)) ∧
  (∀ g, (Z g).2.2 = twistDifference fr.d e₀ e₁ g) ∧
  (∀ g ∈ separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)), Z g = 0) ∧
  (∀ v : Place D.F, (IsOld (enlargedSet D) v ∨ (∃ p ∈ fr.inactive, v = .inl p) ∨
      ∃ i, v = .inl (P i).1 ∨ v = .inl (P i).2) → ∀ g ∈ decomposition D.L v, Z g = 0) ∧
  (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ∉ fr.inactive →
    (∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) → q ≠ e₀ → q ≠ e₁ →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), Z g = 0) ∧
  (Z (selTau D.L e₀)).2 = (Pi.single 0 s, 1) ∧ (Z (selTau D.L e₁)).2 = (Pi.single 0 s, 1)

def endpointPairing
    (z : B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (q : Residue D fr.d.lattice 1) : ZMod 2 :=
  z.1 + prefixPairing D fr.d.lattice z.2.1 (Pi.single 0 q)

end CubeFrame

def cubeCorner {k : ℕ} {F : Type} [Field F] [NumberField F] (t₀ t₁ : ActiveTuple k F)
    (ε : (Fin k → Bool) × Bool × Bool) : ActiveTuple k F :=
  (fun i => if ε.1 i then t₁.1 i else t₀.1 i, if ε.2.1 then t₁.2.1 else t₀.2.1,
    if ε.2.2 then t₁.2.2 else t₀.2.2)

def cornerSign {k : ℕ} (ε : (Fin k → Bool) × Bool × Bool) : ℤ :=
  (-1) ^ ((Finset.univ.filter fun i => ε.1 i = true).card + (if ε.2.1 then 1 else 0) +
    (if ε.2.2 then 1 else 0))

open B0198.Cohomology B0198.Cohomology.DiscreteModule in
def IsHalfCountCharacter (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (F₀ : RelativeGroup (B0198.Moment.localL F L) →+ Circle) : Prop :=
  ∀ z : relativeCycles (B0198.Moment.localL F L), Supported (oddPlaces F) z →
    F₀ (QuotientAddGroup.mk z) = halfCount z

namespace CubeFrame

variable (fr : CubeFrame D)

open scoped Classical in
def fixedPlaceTable (p q : PrimeIdeal D.F) : TableEntry fr where
  vector s := (sectionV fr.d p s (selPhi D.L q), sectionV fr.d p s (selTau D.L q))
  dual l := (sectionDual fr.d p l (selPhi D.L q), sectionDual fr.d p l (selTau D.L q))
  extended m := (sectionExtended fr.d p m (selPhi D.L q), sectionExtended fr.d p m (selTau D.L q))
  extendedDual l :=
    (sectionExtendedDual fr.d p l (selPhi D.L q), sectionExtendedDual fr.d p l (selTau D.L q))
  scalar := (sectionScalar fr.d p 1 (selPhi D.L q), sectionScalar fr.d p 1 (selTau D.L q))
  reference := (referenceCocycle fr.d (selPhi D.L q), referenceCocycle fr.d (selTau D.L q))
  base := (quadraticBit D.L fr.base (selPhi D.L q), quadraticBit D.L fr.base (selTau D.L q))
  old z := if IsOldCocycle fr.d z then z (selPhi D.L q) else 0
  localVector v s g := if IsOld (enlargedSet D) v ∨ (v = .inl q ∧ q ∈ fr.inactive) then
    sectionV fr.d p s g.1 else 0
  localDual v l g := if IsOld (enlargedSet D) v ∨ (v = .inl q ∧ q ∈ fr.inactive) then
    sectionDual fr.d p l g.1 else 0
  localExtended v m g := if IsOld (enlargedSet D) v ∨ (v = .inl q ∧ q ∈ fr.inactive) then
    sectionExtended fr.d p m g.1 else 0
  localExtendedDual v l g := if IsOld (enlargedSet D) v ∨ (v = .inl q ∧ q ∈ fr.inactive) then
    sectionExtendedDual fr.d p l g.1 else 0
  localScalar v g := if IsOld (enlargedSet D) v ∨ (v = .inl q ∧ q ∈ fr.inactive) then
    sectionScalar fr.d p 1 g.1 else 0
  oldScalar m g := (sectionExtended fr.d p m g).2 - m.2 * sectionScalar fr.d p 1 g
  separatingVector s g := sectionV fr.d p s g.1
  separatingScalar g := sectionScalar fr.d p 1 g.1

def SatisfiesFixed (spec : Specification fr) (t : ActiveTuple fr.k D.F) : Prop :=
  fr.IsAdmissible t ∧
  (∀ P Q, fr.fixedPlaceTable (fr.primeAt t P) (fr.primeAt t Q) = spec.table P Q) ∧
  ∃ c₂ ∈ representatives fr.d 2 (fr.twistAt t), fr.strictLabel 2 t c₂ = spec.column ∧
    (∀ g, residueMap D fr.d.lattice 2 1 (c₂ g) = fr.d.column g) ∧
    IsFull fr.d 2 fr.X (fr.twistAt t) c₂ ∧
    ∃ c₃ ∈ representatives fr.d 3 (fr.twistAt t), fr.strictLabel 3 t c₃ = spec.label ∧
      (∀ g, residueMap D fr.d.lattice 3 2 (c₃ g) = c₂ g) ∧
      ∀ ℓ ∈ spec.lifts, ∃ c ∈ representatives fr.d (fr.k + 1) (fr.twistAt t),
        fr.strictLabel (fr.k + 1) t c = ℓ ∧
        ∀ g, residueMap D fr.d.lattice (fr.k + 1) 3 (c g) = c₃ g

def specifiedFixed (spec : Specification fr) (x : B0198.Sums.Points fr.prefixAxes)
    (a : fr.axisA.carrier) (b : fr.axisB.carrier) : Prop :=
  ∃ t, fr.tupleAt x a b = some t ∧ fr.SatisfiesFixed spec t

end CubeFrame

end B0198.Moment.Cube
