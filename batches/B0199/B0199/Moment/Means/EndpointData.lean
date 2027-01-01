module

public import B0199.Moment.Means.EndpointLast
public import B0199.Moment.Means.PaddedTuples
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

open scoped Classical in
def prefixPrimes (fr : Shape D d m) (x : Points fr.prefixAxes) :
    Option (Fin (m - 2) → PrimeIdeal D.F) :=
  if h : ∀ i, (fr.prefixEntry x i).isSome then some fun i => (fr.prefixEntry x i).get (h i)
  else none

def prefixPairs (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F) :
    Fin (m - 2) → PrimeIdeal D.F × PrimeIdeal D.F :=
  fun i => (P₀ i, P₁ i)

def IsPrefixSolution (fr : Shape D d m) (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F)
    (f : Gal(D.L/D.F) → PrefixRingP D d.lattice (m - 2)) : Prop :=
  PrefixProblemP d ↑fr.separators (prefixPairs P₀ P₁) (fr.prefixDifference P₀ P₁) f

def prefixSolution (fr : Shape D d m) (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F) :
    Gal(D.L/D.F) → PrefixRingP D d.lattice (m - 2) :=
  Classical.epsilon (IsPrefixSolution fr P₀ P₁)

def controlField (fr : Shape D d m) (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F) :
    IntermediateField D.F D.L :=
  prefixFieldP d (fr.prefixDifference P₀ P₁) (prefixSolution fr P₀ P₁)

def IsEndpointPrime (fr : Shape D d m) (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F)
    (e : PrimeIdeal D.F) : Prop :=
  e ∉ enlargedSet D ∧ (∀ i, e ≠ P₀ i ∧ e ≠ P₁ i) ∧ IsSplitIn (controlField fr P₀ P₁) e

def primeOver (K : IntermediateField D.F D.L) [NumberField K] (e : PrimeIdeal D.F) :
    PrimeIdeal K :=
  primeBelow K (primeAbove D.L e) e

def endpointClass (K : IntermediateField D.F D.L) [NumberField K] (e : PrimeIdeal D.F) :
    ClassGroup (𝓞 K) ⧸ (powMonoidHom D.p : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range :=
  powerClass D.p (primeIntegral (primeOver K e))

def baseCandidates (fr : Shape D d m) (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F)
    [NumberField (controlField fr P₀ P₁)] (rec : GridRecord D m)
    (c : ClassGroup (𝓞 (controlField fr P₀ P₁)) ⧸
      (powMonoidHom D.p : ClassGroup (𝓞 (controlField fr P₀ P₁)) →* _).range) :
    Finset (Fin (paddedLength D fr.H rec.1)) := by
  classical
  exact univ.filter fun a => ∃ e', padding D m fr.H rec a = some e' ∧
    IsEndpointPrime fr P₀ P₁ e' ∧ endpointClass (controlField fr P₀ P₁) e' = c

open scoped Classical in
def baseIndex (fr : Shape D d m) (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F)
    [NumberField (controlField fr P₀ P₁)] (rec : GridRecord D m) (e : PrimeIdeal D.F) :
    Option (Fin (paddedLength D fr.H rec.1)) :=
  if h : (baseCandidates fr P₀ P₁ rec (endpointClass (controlField fr P₀ P₁) e)).Nonempty
  then some (Finset.min' _ h) else none

def basePrime (fr : Shape D d m) (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F)
    [NumberField (controlField fr P₀ P₁)] (rec : GridRecord D m) (e : PrimeIdeal D.F) :
    Option (PrimeIdeal D.F) :=
  (baseIndex fr P₀ P₁ rec e).bind (padding D m fr.H rec)

open scoped Classical in
def pairUnit (K : IntermediateField D.F D.L) [NumberField K] (A A₀ : PrimeIdeal K) : Kˣ :=
  if h : powerClass D.p (primeIntegral A) = powerClass D.p (primeIntegral A₀) ∧ A ≠ A₀ then
    Units.mk0 (algebraMap (𝓞 K) K
      (Classical.choose (exists_pair_generator D.p D.prime.out.pos A A₀ h.1)))
      (by simpa using (Classical.choose_spec (exists_pair_generator D.p D.prime.out.pos A A₀
        h.1)).1)
  else 1

def endpointUnit (fr : Shape D d m) (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F)
    [NumberField (controlField fr P₀ P₁)] (rec : GridRecord D m) (e : PrimeIdeal D.F) :
    (controlField fr P₀ P₁)ˣ :=
  match basePrime fr P₀ P₁ rec e with
  | some e₀ => pairUnit (controlField fr P₀ P₁) (primeOver (controlField fr P₀ P₁) e)
      (primeOver (controlField fr P₀ P₁) e₀)
  | none => 1

def prefixXiAct (fr : Shape D d m) (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F) :
    Gal(D.L/D.F) → Xi D d.lattice (m - 2) → Xi D d.lattice (m - 2) :=
  xiAct (fr.prefixDifference P₀ P₁) (prefixSolution fr P₀ P₁)

structure IsControlConfiguration (fr : Shape D d m) (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F) :
    Prop where
  solution : IsPrefixSolution fr P₀ P₁ (prefixSolution fr P₀ P₁)
  finiteDimensional : FiniteDimensional D.F (controlField fr P₀ P₁)
  isGalois : IsGalois D.F (controlField fr P₀ P₁)
  finite : Finite (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)
  isOpen : IsOpen ((controlField fr P₀ P₁).fixingSubgroup : Set Gal(D.L/D.F))
  roots : (zetaL D : D.L) ∈ controlField fr P₀ P₁
  trivial : ∀ h ∈ (controlField fr P₀ P₁).fixingSubgroup, ∀ X, prefixXiAct fr P₀ P₁ h X = X
  distrib : IsDistribAction (prefixXiAct fr P₀ P₁)
  additive : ∀ i g h, fr.prefixDifference P₀ P₁ i (g * h) =
    fr.prefixDifference P₀ P₁ i g + fr.prefixDifference P₀ P₁ i h
  locallyConstant : ∀ i, IsLocallyConstant (fr.prefixDifference P₀ P₁ i)
  unramified : ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → (∀ i, q ≠ P₀ i ∧ q ≠ P₁ i) →
    (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ (controlField fr P₀ P₁).fixingSubgroup
  outside : ∀ i, P₀ i ∉ enlargedSet D ∧ P₁ i ∉ enlargedSet D
  primitive : IsPrimitiveRoot (zetaL D : D.L) D.p
  etaUnramified : ∀ i (q : PrimeIdeal D.F), q ∉ enlargedSet D → (∀ j, q ≠ P₀ j ∧ q ≠ P₁ j) →
    ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), fr.prefixDifference P₀ P₁ i g = 0

open scoped Classical in
def controlAt (fr : Shape D d m) (z : Xi D d.lattice (m - 2)) (rec : GridRecord D m)
    (P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F) (e : PrimeIdeal D.F) :
    Gal(D.L/D.F) → Xi D d.lattice (m - 2) :=
  if h : IsControlConfiguration fr P₀ P₁ ∧ IsEndpointPrime fr P₀ P₁ e then
    haveI := h.1.finiteDimensional
    haveI : NumberField (controlField fr P₀ P₁) := NumberField.of_module_finite D.F _
    haveI := h.1.finite
    haveI := Fintype.ofFinite (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)
    kummerTransfer (controlField fr P₀ P₁) (fun c => Quotient.out c) (prefixXiAct fr P₀ P₁)
      (algebraMap (controlField fr P₀ P₁) D.L (endpointUnit fr P₀ P₁ rec e).val) z
  else 0

open scoped Classical in
def endpointControl (fr : Shape D d m) (z : Xi D d.lattice (m - 2)) (rec : GridRecord D m)
    (x y : Points fr.prefixAxes) (a : Fin (paddedLength D fr.H rec.1)) :
    Gal(D.L/D.F) → Xi D d.lattice (m - 2) :=
  if h : (prefixPrimes fr x).isSome ∧ (prefixPrimes fr y).isSome ∧
      (padding D m fr.H rec a).isSome then
    controlAt fr z rec ((prefixPrimes fr x).get h.1) ((prefixPrimes fr y).get h.2.1)
      ((padding D m fr.H rec a).get h.2.2)
  else 0

def endpointVector (fr : Shape D d m) (spec : fr.Specification) (s : Position m) :
    Xi D d.lattice (m - 2) :=
  (0, Pi.single ∅ ((fr.γ s).val • fr.cubeLabel spec s), -fr.γ s)

theorem endpointVector_posB (fr : Shape D d m) (spec : fr.Specification) :
    endpointVector fr spec (posB m) = fr.cubeZB spec := rfl

theorem prefixPrimes_eq_some {fr : Shape D d m} {x : Points fr.prefixAxes}
    {P : Fin (m - 2) → PrimeIdeal D.F} (h : ∀ i, fr.prefixEntry x i = some (P i)) :
    prefixPrimes fr x = some P := by
  have hs : ∀ i, (fr.prefixEntry x i).isSome := fun i => by rw [h i]; rfl
  unfold prefixPrimes
  rw [dite_eq_left hs]
  congr 1
  funext i
  exact Option.some_injective _ ((Option.some_get _).trans (h i))

theorem prefixEntry_of_prefixPrimes {fr : Shape D d m} {x : Points fr.prefixAxes}
    {P : Fin (m - 2) → PrimeIdeal D.F} (h : prefixPrimes fr x = some P) (i : Fin (m - 2)) :
    fr.prefixEntry x i = some (P i) := by
  unfold prefixPrimes at h
  split_ifs at h with hs
  rw [← Option.some_injective _ h]
  exact (Option.some_get _).symm

theorem endpointControl_eq {fr : Shape D d m} {z : Xi D d.lattice (m - 2)} {rec : GridRecord D m}
    {x y : Points fr.prefixAxes} {a : Fin (paddedLength D fr.H rec.1)}
    {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F} {e : PrimeIdeal D.F}
    (hx : prefixPrimes fr x = some P₀) (hy : prefixPrimes fr y = some P₁)
    (ha : padding D m fr.H rec a = some e) :
    endpointControl fr z rec x y a = controlAt fr z rec P₀ P₁ e := by
  have h : (prefixPrimes fr x).isSome ∧ (prefixPrimes fr y).isSome ∧
      (padding D m fr.H rec a).isSome := by
    rw [hx, hy, ha]
    exact ⟨rfl, rfl, rfl⟩
  unfold endpointControl
  rw [dite_eq_left h]
  congr 1
  · exact Option.some_injective _ ((Option.some_get _).trans hx)
  · exact Option.some_injective _ ((Option.some_get _).trans hy)
  · exact Option.some_injective _ ((Option.some_get _).trans ha)

end B0199.Moment.Means
