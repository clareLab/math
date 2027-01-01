module

public import B0198.Statements.Main
public import B0198.RamifiedCharacters.Defs
public import B0198.Arithmetic.Defs
public import B0198.Cohomology.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField

structure Datum where
  F : Type
  L : Type
  [field : Field F]
  [numberField : NumberField F]
  [fieldL : Field L]
  [algebra : Algebra F L]
  [closure : IsAlgClosure F L]
  n : ℕ
  ρ : Representation ℚ_[2] Gal(L/F) (Space n)
  S : Finset (PrimeIdeal F)
  C : B0198.Twists.LocalConditions L ρ
  β : LinearMap.BilinForm ℚ_[2] (Space n)
  cont : Continuous (fun p : Gal(L/F) × Space n => ρ p.1 p.2)
  dyadic : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S
  semisimple : B0198.Twists.Semisimple ρ
  unram : UnramifiedOutside L ρ S
  noFrob : NoFrobeniusSigns L ρ S
  stable : Stable L ρ C
  ne : β ≠ 0
  symm : ∀ x y, β x y = β y x
  cyc : IsCyclotomic L ρ β
  iso : Isotropic L ρ S C β

attribute [instance] Datum.field Datum.numberField Datum.fieldL Datum.algebra Datum.closure

def oddSupport {F : Type} [Field F] [NumberField F] (S : Finset (PrimeIdeal F))
    (a : SquareClass F) : Set (PrimeIdeal F) :=
  {p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))}

def bOf (X : ℕ) : ℝ := Real.log (Real.log X)

def oddPlace {F : Type} [Field F] [NumberField F] : Place F → Prop
  | .inl p => (2 : 𝓞 F) ∉ p.asIdeal
  | .inr _ => False

section Choices

variable {F : Type} [Field F] [NumberField F] (L : Type) [Field L] [Algebra F L]
  [IsAlgClosure F L]

def selTau (p : PrimeIdeal F) : Gal(L/F) :=
  Classical.epsilon fun τ : Gal(L/F) => τ ∈ (primeAbove L p).inertia Gal(L/F) ∧
    ∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ y ≠ y

def selPhi (p : PrimeIdeal F) : Gal(L/F) :=
  Classical.epsilon fun φ : Gal(L/F) => IsFrobenius L p (primeAbove L p) φ ∧
    φ ∈ decomposition L (.inl p)

def rootSystem : ℕ → Lˣ :=
  Classical.epsilon fun ζ : ℕ → Lˣ =>
    ∀ k, IsPrimitiveRoot (ζ k) (2 ^ k) ∧ ζ (k + 1) ^ 2 = ζ k

end Choices

def localL (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (v : Place F) :
    B0198.Cohomology.Localization (B0198.Cohomology.unitsModule F L)
      ((B0198.Cohomology.unitsModule F L).restrict (decomposition L v)) where
  res := (decomposition L v).subtype
  continuous := continuous_subtype_val
  incl := AddMonoidHom.id _
  equivariant := fun _ _ => rfl

def toComplex (t : B0198.Cohomology.Circle) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((Quotient.out t : ℚ) : ℂ))

def IsSIntegral {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    (S : Finset (PrimeIdeal F)) (x : L) : Prop :=
  ∃ s : 𝓞 F, s ≠ 0 ∧ (∀ p : PrimeIdeal F, s ∈ p.asIdeal → p ∈ S) ∧
    IsIntegral ℤ (algebraMap F L (algebraMap (𝓞 F) F s) * x)

def IsSUnitOver {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    (S : Finset (PrimeIdeal F)) (x : L) : Prop :=
  x ≠ 0 ∧ IsSIntegral S x ∧ IsSIntegral S x⁻¹

section Lattices

variable (D : Datum)

def Lat (T : Set (Space D.n)) : AddSubgroup (Space D.n) := AddSubgroup.closure T

def scaled (T : Set (Space D.n)) (k : ℕ) : AddSubgroup (Space D.n) :=
  (Lat D T).map (nsmulAddMonoidHom (2 ^ k))

abbrev Residue (T : Set (Space D.n)) (k : ℕ) :=
  ↥(Lat D T) ⧸ (scaled D T k).addSubgroupOf (Lat D T)

def toResidue (T : Set (Space D.n)) (k : ℕ) (y : Lat D T) : Residue D T k :=
  QuotientAddGroup.mk y

instance residueModule (T : Set (Space D.n)) (k : ℕ) : Module (ZMod (2 ^ k)) (Residue D T k) :=
  QuotientAddGroup.zmodModule fun y =>
    AddSubgroup.mem_addSubgroupOf.mpr (AddSubgroup.mem_map.mpr ⟨y, y.2, rfl⟩)

instance residueModuleTwo (T : Set (Space D.n)) : Module (ZMod 2) (Residue D T 1) :=
  QuotientAddGroup.zmodModule fun y =>
    AddSubgroup.mem_addSubgroupOf.mpr (AddSubgroup.mem_map.mpr ⟨y, y.2, by rw [pow_one]; rfl⟩)

def residueAction (T : Set (Space D.n)) (k : ℕ) (g : Gal(D.L/D.F)) (x : Residue D T k) :
    Residue D T k :=
  Classical.epsilon fun x' => ∃ y z : Lat D T, x = toResidue D T k y ∧
    x' = toResidue D T k z ∧ (z : Space D.n) = D.ρ g y

def twistedAction (T : Set (Space D.n)) (k : ℕ) (a : SquareClass D.F) (g : Gal(D.L/D.F))
    (x : Residue D T k) : Residue D T k :=
  ((quadraticCharacter D.L a g : ℤˣ) : ℤ) • residueAction D T k g x

def residueMap (T : Set (Space D.n)) (k l : ℕ) (x : Residue D T k) : Residue D T l :=
  Classical.epsilon fun x' => ∃ y : Lat D T, x = toResidue D T k y ∧ x' = toResidue D T l y

def scaleResidue (T : Set (Space D.n)) (k m : ℕ) (x : Residue D T k) : Residue D T (k + m) :=
  Classical.epsilon fun x' => ∃ y : Lat D T, x = toResidue D T k y ∧
    x' = toResidue D T (k + m) (2 ^ m • y)

def embed (T : Set (Space D.n)) (j : ℕ) (x : Residue D T 3) : Residue D T (j + 3) :=
  Classical.epsilon fun x' => ∃ y : Lat D T, x = toResidue D T 3 y ∧
    x' = toResidue D T (j + 3) (2 ^ j • y)

def lowLattices : Finset (Set (Space D.n)) :=
  Classical.epsilon fun s : Finset (Set (Space D.n)) => (∀ T ∈ s, IsStableLattice D.ρ T) ∧
    ∀ T, IsStableLattice D.ρ T → ∃ T₀ ∈ s, ∃ e : Space D.n ≃ₗ[ℚ_[2]] Space D.n,
      (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ T = e '' T₀

def normalScale (T : Set (Space D.n)) : ℚ_[2] :=
  Classical.epsilon fun c : ℚ_[2] => c ≠ 0 ∧ (∀ x ∈ T, ∀ y ∈ T, ‖c * D.β x y‖ ≤ 1) ∧
    (∃ x ∈ T, ∃ y ∈ T, c * D.β x y = 1) ∧
    ∀ v : Place D.F, IsOld D.S v → ∀ (ψ : decomposition D.L v →* ℤˣ)
      (u w : B0198.Twists.cocycles (localTwist D.L D.ρ v ψ)), (∀ d, u.1 d ∈ T) →
      (∀ d, w.1 d ∈ T) → Submodule.Quotient.mk u ∈ D.C v ψ →
      Submodule.Quotient.mk w ∈ D.C v ψ →
      ∀ k : ℕ, 0 < k → ∃ b : decomposition D.L v → ZMod (2 ^ k), IsLocallyConstant b ∧
        ∀ g h, B0198.Twists.reduction k (c * D.β (u.1 g) (localTwist D.L D.ρ v ψ g (w.1 h))) =
          b g + PadicInt.toZModPow k (B0198.Twists.cyclotomic D.L g.val) * b h - b (g * h)

def residualField (T : Set (Space D.n)) : IntermediateField D.F D.L :=
  IntermediateField.fixedField (Subgroup.closure
    {g : Gal(D.L/D.F) | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1})

def IsLowColumn (T : Set (Space D.n)) (v : Gal(D.L/D.F) → Residue D T 1) : Prop :=
  IsLocallyConstant v ∧ (∀ g h, v (g * h) = v g + residueAction D T 1 g (v h)) ∧
    ∀ g h, h ∈ (residualField D T).fixingSubgroup → v (g * h) = v g

def lowColumns (T : Set (Space D.n)) : Finset (Gal(D.L/D.F) → Residue D T 1) :=
  Classical.epsilon fun s : Finset (Gal(D.L/D.F) → Residue D T 1) =>
    ∀ v, v ∈ s ↔ IsLowColumn D T v

abbrev LowDatum := Σ T : lowLattices D, lowColumns D T.1

variable {D}

abbrev LowDatum.lattice (d : LowDatum D) : Set (Space D.n) := d.1.1

abbrev LowDatum.column (d : LowDatum D) : Gal(D.L/D.F) → Residue D d.lattice 1 := d.2.1

def localAllowed (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) (v : Place D.F) :
    Set (decomposition D.L v → Residue D d.lattice k) :=
  {x | ∃ u : B0198.Twists.cocycles (localTwist D.L D.ρ v
      ((quadraticCharacter D.L a).comp (decomposition D.L v).subtype)),
    (IsOld D.S v → Submodule.Quotient.mk u ∈
      D.C v ((quadraticCharacter D.L a).comp (decomposition D.L v).subtype)) ∧
    (¬ IsOld D.S v → (Submodule.Quotient.mk u : B0198.Twists.H1 _) = 0) ∧
    ∃ hu : ∀ g, u.1 g ∈ Lat D d.lattice, ∀ g, x g = toResidue D d.lattice k ⟨u.1 g, hu g⟩}

def representatives (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) :
    Set (Gal(D.L/D.F) → Residue D d.lattice k) :=
  {θ | IsLocallyConstant θ ∧
    (∀ g h, θ (g * h) = θ g + twistedAction D d.lattice k a g (θ h)) ∧
    ∀ v : Place D.F, (fun g : decomposition D.L v => θ g.1) ∈ localAllowed d k a v}

def inertiaLabel (d : LowDatum D) (k : ℕ) (θ : Gal(D.L/D.F) → Residue D d.lattice k)
    (p : PrimeIdeal D.F) : Residue D d.lattice 1 :=
  Classical.epsilon fun s => ∃ y : Lat D d.lattice,
    θ (selTau D.L p) = toResidue D d.lattice k (2 • y) ∧ s = toResidue D d.lattice 1 y

def HasLift (d : LowDatum D) (k j : ℕ) (a : SquareClass D.F)
    (c : Gal(D.L/D.F) → Residue D d.lattice k) : Prop :=
  ∃ c' ∈ representatives d j a, ∀ g, residueMap D d.lattice j k (c' g) = c g

def referencePair (d : LowDatum D) :
    SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2) :=
  Classical.epsilon fun q : SquareClass D.F × (Gal(D.L/D.F) → Residue D d.lattice 2) =>
    q.2 ∈ representatives d 2 q.1 ∧ ∀ g, residueMap D d.lattice 2 1 (q.2 g) = d.column g

def referenceClass (d : LowDatum D) : SquareClass D.F := (referencePair d).1

def referenceCocycle (d : LowDatum D) : Gal(D.L/D.F) → Residue D d.lattice 2 :=
  (referencePair d).2

def referenceSign (d : LowDatum D) (a : SquareClass D.F) (g : Gal(D.L/D.F)) : ZMod 2 :=
  if quadraticCharacter D.L a g = quadraticCharacter D.L (referenceClass d) g then 0 else 1

variable (D)

def classFields : Set (IntermediateField D.F D.L) :=
  {K | K = ⊥ ∨ ∃ d : LowDatum D, ∃ γ : Gal(D.L/D.F), K = IntermediateField.fixedField
    (Subgroup.closure (insert γ ((residualField D d.lattice).fixingSubgroup : Set Gal(D.L/D.F))))}

def IsEnlargedSet (S' : Finset (PrimeIdeal D.F)) : Prop :=
  D.S ⊆ S' ∧
  (∀ K ∈ classFields D, ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
    (∀ Q : Ideal (𝓞 K), Q.IsPrime → J ≤ Q → ∃ p ∈ S', ∀ x ∈ p.asIdeal,
      ∃ y ∈ Q, algebraMap (𝓞 K) K y = algebraMap D.F K (algebraMap (𝓞 D.F) D.F x)) ∧
    (I * J).IsPrincipal) ∧
  ∀ d : LowDatum D, oddSupport D.S (referenceClass d) ⊆ (S' : Set (PrimeIdeal D.F))

def enlargedSet : Finset (PrimeIdeal D.F) := Classical.epsilon (IsEnlargedSet D)

def largePrimes (X : ℕ) (a : SquareClass D.F) : Set (PrimeIdeal D.F) :=
  {p | p ∈ oddSupport (enlargedSet D) a ∧ Real.exp (bOf X ^ 8) < primeNorm p}

variable {D}

def IsFull (d : LowDatum D) (k X : ℕ) (a : SquareClass D.F)
    (θ : Gal(D.L/D.F) → Residue D d.lattice k) : Prop :=
  AddSubgroup.closure {m : Residue D d.lattice 1 × ZMod 2 | ∃ p ∈ largePrimes D X a,
    ∃ g : Gal(D.L/D.F),
      m = (residueAction D d.lattice 1 g (inertiaLabel d k θ p) + d.column g, 1)} = ⊤

def fullCount (d : LowDatum D) (X : ℕ) (a : SquareClass D.F) : ℕ :=
  {θ | θ ∈ representatives d 2 a ∧ (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) ∧
    IsFull d 2 X a θ}.ncard

def allowedCount (d : LowDatum D) (a : SquareClass D.F) : ℕ :=
  (representatives d 1 a).ncard

def referenceKernel (d : LowDatum D) : Set Gal(D.L/D.F) :=
  {g | (∀ y ∈ Lat D d.lattice, D.ρ g y - y ∈ scaled D d.lattice 2) ∧
    quadraticCharacter D.L (referenceClass d) g = 1 ∧ referenceCocycle d g = 0 ∧
    g ∈ (residualField D d.lattice).fixingSubgroup ∧
    ∀ y : D.L, y ^ 2 ∈ residualField D d.lattice → IsSUnitOver (enlargedSet D) (y ^ 2) →
      g y = y}

def referenceField (d : LowDatum D) : IntermediateField D.F D.L :=
  IntermediateField.fixedField (Subgroup.closure (referenceKernel d))

def levelField (d : LowDatum D) (j : ℕ) : IntermediateField D.F D.L :=
  IntermediateField.fixedField (Subgroup.closure {g | g ∈ referenceKernel d ∧
    (∀ y ∈ Lat D d.lattice, D.ρ g y - y ∈ scaled D d.lattice (j + 5)) ∧
    g (rootSystem D.L (j + 5) : D.L) = rootSystem D.L (j + 5)})

variable (D)

abbrev PrefixRing (T : Set (Space D.n)) (k : ℕ) := (Fin k → ZMod 2) → Residue D T 1

def prefixAction (T : Set (Space D.n)) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (g : Gal(D.L/D.F)) (t : PrefixRing D T k) : PrefixRing D T k :=
  fun e => residueAction D T 1 g (t (e + fun i => η i g))

def betaResidue (T : Set (Space D.n)) (x y : Residue D T 1) : ZMod 2 :=
  Classical.epsilon fun b : ZMod 2 => ∃ x₁ y₁ : Lat D T, x = toResidue D T 1 x₁ ∧
    y = toResidue D T 1 y₁ ∧
    ∃ t : ℤ_[2], (t : ℚ_[2]) = normalScale D T * D.β x₁ y₁ ∧ b = PadicInt.toZMod t

def prefixPairing (T : Set (Space D.n)) {k : ℕ} (s t : PrefixRing D T k) : ZMod 2 :=
  ∑ e, betaResidue D T (s e) (t (e + 1))

def prefixQuadratic (T : Set (Space D.n)) {k : ℕ} (s : PrefixRing D T k) : ZMod 2 :=
  if h : 0 < k then
    ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = 0),
      betaResidue D T (s e) (s (e + 1))
  else 0

variable {D}

def PrefixProblem (d : LowDatum D) {k : ℕ} (E : Set Gal(D.L/D.F))
    (P : Fin k → PrimeIdeal D.F × PrimeIdeal D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k) : Prop :=
  IsLocallyConstant f ∧
  (∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) ∧
  (∀ g, ∑ e, f g e = d.column g) ∧
  (∀ g ∈ E, ∀ e, e ≠ 0 → f g e = 0) ∧
  (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → (∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) →
    ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), f g = 0) ∧
  ∀ i, f (selTau D.L (P i).1) = 0 ∧ f (selTau D.L (P i).2) = 0

def extensionAction (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k) (g : Gal(D.L/D.F))
    (x : B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)) :
    B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k) :=
  (x.1 + prefixPairing D d.lattice (f g) (prefixAction D d.lattice η g x.2.1) +
      x.2.2 * prefixQuadratic D d.lattice (f g),
    prefixAction D d.lattice η g x.2.1 + x.2.2 • f g, x.2.2)

def prefixField (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k) : IntermediateField D.F D.L :=
  IntermediateField.fixedField (Subgroup.closure
    {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ i, η i g = 0) ∧ f g = 0})

end Lattices

end B0198.Moment
