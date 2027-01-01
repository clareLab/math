module

public import B0199.Moment.Cube.Defs
public import B0199.Moment.DetectionDefs
public import B0198.Sums.Defs

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet)

abbrev GridRecord (D : Datum) (m : ℕ) :=
  ℤ × (Fin (levelFields D m).length → Bool) × ZMod D.p

def candP (D : Datum) (m : ℕ) (H : ℝ) (e : GridRecord D m) : Set (PrimeIdeal D.F) :=
  let S := enlargedSet D
  let Ks := levelFields D m
  let b := Real.log (Real.log H)
  let Z := Real.exp (b ^ 8)
  let θ := 1 + Real.exp (-b ^ 2)
  let cell : PrimeIdeal D.F → ℤ := fun q => ⌊Real.log (primeNorm q / Z) / Real.log θ⌋
  let split : IntermediateField D.F D.L → PrimeIdeal D.F → Prop := fun K q =>
    ∀ g ∈ decomposition D.L (.inl q), g ∈ K.fixingSubgroup
  {q | q ∉ S ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] ∧ Z < primeNorm q ∧ cell q = e.1 ∧
    ∀ m, (split (Ks.get m) q ↔ e.2.1 m = true)}

def cellOf {F : Type} [Field F] [NumberField F] (H : ℝ) (q : PrimeIdeal F) : ℤ :=
  let b := Real.log (Real.log H)
  let Z := Real.exp (b ^ 8)
  let θ := 1 + Real.exp (-b ^ 2)
  ⌊Real.log (primeNorm q / Z) / Real.log θ⌋

def cellLevel (H : ℝ) (k : ℤ) : ℝ :=
  let b := Real.log (Real.log H)
  let Z := Real.exp (b ^ 8)
  let θ := 1 + Real.exp (-b ^ 2)
  Real.log (Real.log (Z * θ ^ k))

def paddedLength (D : Datum) (H : ℝ) (k : ℤ) : ℕ :=
  let b := Real.log (Real.log H)
  let Z := Real.exp (b ^ 8)
  let θ := 1 + Real.exp (-b ^ 2)
  max 1 (⌈2 * (Module.finrank ℚ D.F : ℝ) * Z * θ ^ (k + 1)⌉).toNat

def padding (D : Datum) (m : ℕ) (H : ℝ) (e : GridRecord D m) :
    Fin (paddedLength D H e.1) → Option (PrimeIdeal D.F) :=
  Classical.epsilon fun π : Fin (paddedLength D H e.1) → Option (PrimeIdeal D.F) =>
    (∀ n q, π n = some q → q ∈ candP D m H e) ∧ ∀ q ∈ candP D m H e, ∃! n, π n = some q

def paddedAxis (D : Datum) (H : ℝ) (k : ℤ) : B0198.Sums.Axis where
  carrier := Fin (paddedLength D H k)
  inhabited := ⟨⟨0, lt_max_of_lt_left Nat.one_pos⟩⟩

def axisList : (n : ℕ) → (Fin n → B0198.Sums.Axis) → List B0198.Sums.Axis
  | 0, _ => []
  | n + 1, ax => ax 0 :: axisList n fun i => ax i.succ

def pointValue : (n : ℕ) → (ax : Fin n → B0198.Sums.Axis) →
    B0198.Sums.Points (axisList n ax) → (i : Fin n) → (ax i).carrier
  | 0, _, _, i => i.elim0
  | n + 1, ax, x, i => Fin.cases (motive := fun i => (ax i).carrier) x.1
      (fun i => pointValue n (fun i => ax i.succ) x.2 i) i

abbrev ActiveTuple (m : ℕ) (F : Type) [Field F] [NumberField F] := Position m → PrimeIdeal F

def cubeCorner {m : ℕ} {F : Type} [Field F] [NumberField F] (t₀ t₁ : ActiveTuple m F)
    (ε : Cube (Position m)) : ActiveTuple m F :=
  fun s => if ε s then t₁ s else t₀ s

def prefixTuple {m : ℕ} {F : Type} [Field F] [NumberField F]
    (t₀ t₁ : Fin (m - 2) → PrimeIdeal F) (A B : PrimeIdeal F) (ε : Fin (m - 2) → Bool) :
    ActiveTuple m F
  | .inl i => if ε i then t₁ i else t₀ i
  | .inr j => if j = 0 then A else B

def cornerSign (m : ℕ) (ε : Cube (Position m)) : ℤ := (-1) ^ (m - (cornerSet ε).card)

def tameUnramified (D : Datum) (Z : Set (PrimeIdeal D.F)) {U : Type} [Zero U]
    (z : Gal(D.L/D.F) → U) : Prop :=
  ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ∉ Z → ∀ g ∈ inertiaAt D q, z g = 0

variable {D : Datum}

def IsSeparatingSet (d : LowDatum D) (Z : Set (PrimeIdeal D.F)) (E : Set Gal(D.L/D.F)) :
    Prop :=
  (∀ z : Gal(D.L/D.F) → Residue D d.lattice 1, IsLocallyConstant z →
    (∀ g h, z (g * h) = z g + residueAct D d.lattice 1 g (z h)) → tameUnramified D Z z →
    (∀ g ∈ E, z g = 0) → z = 0) ∧
  ∀ z : Gal(D.L/D.F) → ZMod D.p, IsLocallyConstant z → (∀ g h, z (g * h) = z g + z h) →
    tameUnramified D Z z → (∀ g ∈ E, z g = 0) → z = 0

def separatingSet (d : LowDatum D) (Z : Set (PrimeIdeal D.F)) : Finset Gal(D.L/D.F) :=
  Classical.epsilon fun E : Finset Gal(D.L/D.F) => IsSeparatingSet d Z ↑E ∧
    ∀ E' : Finset Gal(D.L/D.F), IsSeparatingSet d Z ↑E' → E.card ≤ E'.card

def levelOneLabel (d : LowDatum D) (γ : ZMod D.p) (x : Residue D d.lattice 2) :
    Residue D d.lattice 1 :=
  Classical.epsilon fun s : Residue D d.lattice 1 => ∃ y z : Lat D d.lattice,
    (z : SpaceP D.p D.n) = (D.Z ^ γ.val - 1) (y : SpaceP D.p D.n) ∧
      x = Submodule.Quotient.mk z ∧ s = Submodule.Quotient.mk y

structure Shape (D : Datum) (d : LowDatum D) (m : ℕ) where
  H : ℝ
  R : ℕ
  prefixRecords : Fin (m - 2) → GridRecord D m
  recordA : GridRecord D m
  recordB : GridRecord D m
  inactive : Finset (PrimeIdeal D.F)
  base : PChar D.p D.F D.L

structure SectionEntry (D : Datum) (U : Type) (E : Finset Gal(D.L/D.F)) where
  evaluation : U → U
  localValue : (v : Place D.F) → U → decomposition D.L v → U
  separating : U → E → U

open scoped Classical in
def sectionEntry {U : Type} [Zero U] (act : Gal(D.L/D.F) → U → U)
    (R : PrimeIdeal D.F → U → Gal(D.L/D.F) → U) (Z : Finset (PrimeIdeal D.F))
    (E : Finset Gal(D.L/D.F)) (q r : PrimeIdeal D.F) : SectionEntry D U E where
  evaluation u := if act (selPhi D q) u = u then R q u (selPhi D r) else 0
  localValue v u g :=
    if act (selPhi D q) u = u ∧ (IsOld (enlargedSet D) v ∨ ∃ w ∈ Z, v = .inl w) then
      R q u g.1 else 0
  separating u g := if act (selPhi D q) u = u then R q u g.1 else 0

def RecordSplits (d : LowDatum D) {m : ℕ} (e : GridRecord D m) : Prop :=
  ∃ i, (levelFields D m).get i = Kprime d m ∧ e.2.1 i = true

def window (m : ℕ) (s : Position m) : ℝ → ℝ × ℝ :=
  (windowList m).getD (match s with | .inl i => i.val | .inr j => m - 2 + j.val) fun _ => (0, 0)

variable {d : LowDatum D} {m : ℕ}

namespace Shape

variable (fr : Shape D d m)

def record : Position m → GridRecord D m
  | .inl i => fr.prefixRecords i
  | .inr j => if j = 0 then fr.recordA else fr.recordB

def γ (s : Position m) : ZMod D.p := (fr.record s).2.2

def separators : Finset Gal(D.L/D.F) := separatingSet d ↑fr.inactive

abbrev TablePosition := ↥fr.inactive ⊕ Position m

def primeAt (x : ActiveTuple m D.F) : fr.TablePosition → PrimeIdeal D.F
  | .inl q => q.1
  | .inr s => x s

def IsAdmissible (x : ActiveTuple m D.F) : Prop :=
  (∀ s, x s ∈ candP D m fr.H (fr.record s)) ∧ (∀ s, fr.γ s ≠ 0) ∧
    Function.Injective (fr.primeAt x) ∧
    supportSet D.p D.L (enlargedSet D) fr.base = ↑fr.inactive

def twistAt (x : ActiveTuple m D.F) : PChar D.p D.F D.L :=
  haveI : Nonempty (PChar D.p D.F D.L) := ⟨⟨1, by exact IsLocallyConstant.const 1⟩⟩
  Classical.epsilon fun χ : PChar D.p D.F D.L => ∀ g, Multiplicative.toAdd (χ.1 g) =
    Multiplicative.toAdd (fr.base.1 g) + ∑ s, fr.γ s * sectionScalar d (x s) 1 g

abbrev StrictLabel (k : ℕ) :=
  (↥fr.separators → Residue D d.lattice k) ×
  ((v : Place D.F) → decomposition D.L v → Residue D d.lattice k) ×
  (Position m → Residue D d.lattice k)

open scoped Classical in
def strictLabel (k : ℕ) (x : ActiveTuple m D.F) (θ : Gal(D.L/D.F) → Residue D d.lattice k) :
    fr.StrictLabel k :=
  (fun g => θ g.1,
    fun v g => if IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q then θ g.1 else 0,
    fun s => θ (selTau D (x s)))

def labelledRep (x : ActiveTuple m D.F) (k : ℕ) (ℓ : fr.StrictLabel k) :
    Gal(D.L/D.F) → Residue D d.lattice k :=
  Classical.epsilon fun θ => θ ∈ representatives D d.lattice k (fr.twistAt x) ∧
    fr.strictLabel k x θ = ℓ

structure TableEntry where
  vector : SectionEntry D (Residue D d.lattice 1) fr.separators
  dual : SectionEntry D (Residue D d.lattice 1 →+ ZMod D.p) fr.separators
  extended : SectionEntry D (Residue D d.lattice 1 × ZMod D.p) fr.separators
  extendedDual : SectionEntry D (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) fr.separators
  scalar : SectionEntry D (ZMod D.p) fr.separators
  base : ZMod D.p
  reference : ZMod D.p
  referenceCocycle : Residue D d.lattice 2
  action : Residue D d.lattice 2 → Residue D d.lattice 2

def fixedPlaceTable (q r : PrimeIdeal D.F) : fr.TableEntry where
  vector := sectionEntry (fun g x => residueAct D d.lattice 1 g x)
    (fun q u => sectionV d q u) fr.inactive fr.separators q r
  dual := sectionEntry (dualAction D d.lattice) (fun q u => sectionDual d q u) fr.inactive
    fr.separators q r
  extended := sectionEntry (extendedAction d) (fun q u => sectionExtended d q u) fr.inactive
    fr.separators q r
  extendedDual := sectionEntry (extendedDualAction d) (fun q u => sectionExtendedDual d q u)
    fr.inactive fr.separators q r
  scalar := sectionEntry (fun _ t => t) (fun q u => sectionScalar d q u) fr.inactive
    fr.separators q r
  base := Multiplicative.toAdd (fr.base.1 (selPhi D r))
  reference := Multiplicative.toAdd ((refChar d).1 (selPhi D r))
  referenceCocycle := refCocycle d (selPhi D r)
  action x := residueAct D d.lattice 2 (selPhi D r) x

def table (x : ActiveTuple m D.F) : fr.TablePosition → fr.TablePosition → fr.TableEntry :=
  fun P Q => fr.fixedPlaceTable (fr.primeAt x P) (fr.primeAt x Q)

structure Specification where
  table : fr.TablePosition → fr.TablePosition → fr.TableEntry
  column : fr.StrictLabel 2
  lifts : List (fr.StrictLabel (m - 1))

def coordinate : fr.TablePosition → ZMod D.p
  | .inl q => Multiplicative.toAdd (fr.base.1 (selTau D q.1))
  | .inr s => fr.γ s

def positionCell : fr.TablePosition → ℤ
  | .inl q => cellOf fr.H q.1
  | .inr s => (fr.record s).1

def PositionLargeSplit : fr.TablePosition → Prop
  | .inl q => Real.exp (Real.log (Real.log fr.H) ^ 8) < primeNorm q.1 ∧
      IsSplitIn (Kprime d m) q.1
  | .inr s => RecordSplits d (fr.record s)

open scoped Classical in
def positionValue (ℓ : fr.StrictLabel 2) : fr.TablePosition → Residue D d.lattice 2
  | .inl q => if h : selTau D q.1 ∈ decomposition D.L (.inl q.1) then
      ℓ.2.1 (.inl q.1) ⟨_, h⟩ else 0
  | .inr s => ℓ.2.2 s

def positionLabel (ℓ : fr.StrictLabel 2) (P : fr.TablePosition) : Residue D d.lattice 1 :=
  levelOneLabel d (fr.coordinate P) (fr.positionValue ℓ P)

def InWindow (s : Position m) (P : fr.TablePosition) : Prop :=
  let b := Real.log (Real.log fr.H)
  (window m s b).1 ≤ cellLevel fr.H (fr.positionCell P) ∧
    cellLevel fr.H (fr.positionCell P) < (window m s b).2

def PrefixEligible (ℓ : fr.StrictLabel 2) (i : Fin (m - 2)) (P : fr.TablePosition) : Prop :=
  fr.PositionLargeSplit P ∧ fr.positionLabel ℓ P = 0 ∧ fr.InWindow (.inl i) P

def EndpointEligible (ℓ : fr.StrictLabel 2) (P Q : fr.TablePosition) : Prop :=
  fr.PositionLargeSplit P ∧ fr.PositionLargeSplit Q ∧ fr.InWindow (posA m) P ∧
    fr.InWindow (posB m) Q ∧
    residueForm D d.lattice (fr.positionLabel ℓ P) (fr.positionLabel ℓ Q) ≠ 0

def IsFirstEligible (ℓ : fr.StrictLabel 2) : Prop :=
  (∀ i, fr.PrefixEligible ℓ i (.inr (.inl i)) ∧
    ∀ P, fr.PrefixEligible ℓ i P → fr.positionCell (.inr (.inl i)) ≤ fr.positionCell P) ∧
  fr.EndpointEligible ℓ (.inr (posA m)) (.inr (posB m)) ∧
  (∀ P Q, fr.EndpointEligible ℓ P Q → fr.positionCell (.inr (posA m)) ≤ fr.positionCell P) ∧
  ∀ Q, fr.EndpointEligible ℓ (.inr (posA m)) Q →
    fr.positionCell (.inr (posB m)) ≤ fr.positionCell Q

def SatisfiesFixed (spec : fr.Specification) (x : ActiveTuple m D.F) : Prop :=
  fr.IsAdmissible x ∧ (∀ s, RecordSplits d (fr.record s)) ∧ fr.table x = spec.table ∧
  fr.twistAt x ∈ charSample D.p D.L (enlargedSet D) fr.H ∧
  Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1 (regConst D).2
    fr.H (fr.twistAt x) ∧
  Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
    (regConstK D m).2 fr.H (fr.twistAt x) ∧
  fr.IsFirstEligible spec.column ∧
  0 < fullCount d fr.H (fr.twistAt x) ∧ fullCount d fr.H (fr.twistAt x) ≤ fr.R ∧
  allowedCount D d.lattice (fr.twistAt x) ≤ fr.R ∧ spec.lifts ≠ [] ∧
  ∃ τ ∈ representatives D d.lattice 2 (fr.twistAt x), fr.strictLabel 2 x τ = spec.column ∧
    (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g) ∧
    IsFull d 2 fr.H (fr.twistAt x) τ ∧
    ∀ ℓ ∈ spec.lifts, ∃ c ∈ representatives D d.lattice (m - 1) (fr.twistAt x),
      fr.strictLabel (m - 1) x c = ℓ ∧
      ∃ h : 2 ≤ m - 1, ∀ g, residueMap D d.lattice h (c g) = τ g

def prefixAxes : List B0198.Sums.Axis :=
  axisList (m - 2) fun i => paddedAxis D fr.H (fr.prefixRecords i).1

def axisA : B0198.Sums.Axis := paddedAxis D fr.H fr.recordA.1

def axisB : B0198.Sums.Axis := paddedAxis D fr.H fr.recordB.1

def prefixEntry (x : B0198.Sums.Points fr.prefixAxes) (i : Fin (m - 2)) :
    Option (PrimeIdeal D.F) :=
  padding D m fr.H (fr.prefixRecords i) (pointValue (m - 2) _ x i)

open scoped Classical in
def tupleAt (x : B0198.Sums.Points fr.prefixAxes) (a : fr.axisA.carrier)
    (b : fr.axisB.carrier) : Option (ActiveTuple m D.F) :=
  if h : (∀ i, (fr.prefixEntry x i).isSome) ∧ (padding D m fr.H fr.recordA a).isSome ∧
      (padding D m fr.H fr.recordB b).isSome then
    some fun s => match s with
      | .inl i => (fr.prefixEntry x i).get (h.1 i)
      | .inr j => if j = 0 then (padding D m fr.H fr.recordA a).get h.2.1
          else (padding D m fr.H fr.recordB b).get h.2.2
  else none

def specifiedFixed (spec : fr.Specification) (x : B0198.Sums.Points fr.prefixAxes)
    (a : fr.axisA.carrier) (b : fr.axisB.carrier) : Prop :=
  ∃ t, fr.tupleAt x a b = some t ∧ fr.SatisfiesFixed spec t

def difference (t₀ t₁ : ActiveTuple m D.F) (s : Position m) (g : Gal(D.L/D.F)) : ZMod D.p :=
  fr.γ s * (sectionScalar d (t₁ s) 1 g - sectionScalar d (t₀ s) 1 g)

def prefixDifference (t₀ t₁ : Fin (m - 2) → PrimeIdeal D.F) (i : Fin (m - 2))
    (g : Gal(D.L/D.F)) : ZMod D.p :=
  fr.γ (.inl i) * (sectionScalar d (t₁ i) 1 g - sectionScalar d (t₀ i) 1 g)

def cubeLabel (spec : fr.Specification) (s : Position m) : Residue D d.lattice 1 :=
  levelOneLabel d (fr.γ s) (spec.column.2.2 s)

def cubeZB (spec : fr.Specification) : Xi D d.lattice (m - 2) :=
  (0, Pi.single ∅ ((fr.γ (posB m)).val • fr.cubeLabel spec (posB m)), -fr.γ (posB m))

def IsCubeControl (spec : fr.Specification) (t₀ t₁ : ActiveTuple m D.F)
    (K : ControlData D d m) : Prop :=
  ∀ Q : CubeData D d m, Q.inactive = fr.inactive →
    (∀ s ν, Q.cand s ν = if ν then t₁ s else t₀ s) → Q.γ = fr.γ →
    Q.η = fr.difference t₀ t₁ → Q.label = fr.cubeLabel spec →
    IsControlP Q ↑fr.separators K

end Shape

end B0199.Moment.Cube
