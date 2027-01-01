module

public import B0198.Moment.Defs
public import B0198.Moment.Arith.Conditions
public import B0198.Sums.Defs

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

def intervalList (k : ℕ) : List (ℝ → ℝ × ℝ) :=
  (List.range k).map (fun i : ℕ => fun b : ℝ =>
    (b ^ (0.35 : ℝ) + i * (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k,
      b ^ (0.35 : ℝ) + (i + 1) * (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k)) ++
    [fun b => (b ^ (0.72 : ℝ), b ^ (0.76 : ℝ)), fun b => (b ^ (0.84 : ℝ), b ^ (0.9 : ℝ))]

def lowIntervals : List (ℝ → ℝ × ℝ) :=
  [fun b => (0.15 * b, 0.25 * b), fun b => (0.6 * b, 0.7 * b)]

def cellLogLog {F : Type} [Field F] [NumberField F] (X : ℕ) (p : PrimeIdeal F) : ℝ :=
  let b := Real.log (Real.log X)
  let Z := Real.exp (b ^ 8)
  let ρ := 1 + Real.exp (-b)
  if primeNorm p ≤ Z then Real.log (Real.log (primeNorm p))
  else Real.log (Real.log (Z * ρ ^ ⌊Real.log (primeNorm p / Z) / Real.log ρ⌋))

def IsSplitIn {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    (K : IntermediateField F L) (p : PrimeIdeal F) : Prop :=
  ∀ g ∈ decomposition L (.inl p), g ∈ K.fixingSubgroup

section Supports

variable (D : Datum)

def referenceFields : List (IntermediateField D.F D.L) :=
  (Finset.univ : Finset (LowDatum D)).toList.map fun d => referenceField d

def levelFields (j : ℕ) : List (IntermediateField D.F D.L) :=
  (Finset.univ : Finset (LowDatum D)).toList.map fun d => levelField d j

def IsRegularityConstant (Ks : List (IntermediateField D.F D.L)) (Is : List (ℝ → ℝ × ℝ))
    (c : ℝ × ℝ) : Prop :=
  0 < c.1 ∧ 0 < c.2 ∧ ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ X : ℕ in atTop,
    mass Set.univ (fun a => ¬ Arith.Regular (enlargedSet D) Ks Is c.1 c.2 X a) X *
      Real.log (Real.log X) ^ M ≤ C

def regConst : ℝ × ℝ :=
  Classical.epsilon (IsRegularityConstant D (referenceFields D) lowIntervals)

def regConstK (k : ℕ) : ℝ × ℝ :=
  Classical.epsilon (IsRegularityConstant D (levelFields D (k + 1)) (intervalList k))

def dualAction (T : Set (Space D.n)) (g : Gal(D.L/D.F)) (l : Residue D T 1 →+ ZMod 2) :
    Residue D T 1 →+ ZMod 2 :=
  Classical.epsilon fun l' : Residue D T 1 →+ ZMod 2 =>
    ∀ x, l' x = l (residueAction D T 1 g⁻¹ x)

variable {D}

def extendedAction (d : LowDatum D) (g : Gal(D.L/D.F))
    (m : Residue D d.lattice 1 × ZMod 2) : Residue D d.lattice 1 × ZMod 2 :=
  (residueAction D d.lattice 1 g m.1 + m.2 • d.column g, m.2)

def extendedDualAction (d : LowDatum D) (g : Gal(D.L/D.F))
    (l : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2 :=
  Classical.epsilon fun l' : Residue D d.lattice 1 × ZMod 2 →+ ZMod 2 =>
    ∀ m, l' m = l (extendedAction d g⁻¹ m)

variable (D)

def DetectionEvent (K : IntermediateField D.F D.L) {U : Type} [AddCommGroup U]
    (act : Gal(D.L/D.F) → U → U) (X : ℕ) (a : SquareClass D.F) : Prop :=
  ∃ z : Gal(D.L/D.F) → U, IsLocallyConstant z ∧ (∀ g h, z (g * h) = z g + act g (z h)) ∧
    (∃ g ∈ K.fixingSubgroup, z g ≠ 0) ∧
    (∀ p : PrimeIdeal D.F, p ∉ enlargedSet D →
      (Even (ord p (Quotient.out a)) ∨ Real.exp (bOf X ^ 8) < primeNorm p) →
      ∀ g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F), z g = 0) ∧
    ∀ p : PrimeIdeal D.F, p ∉ enlargedSet D → ¬ Even (ord p (Quotient.out a)) →
      Real.exp (bOf X ^ 8) < primeNorm p → IsSplitIn K p → z (selPhi D.L p) = 0

def DetGood (X : ℕ) (a : SquareClass D.F) : Prop :=
  (∀ T ∈ lowLattices D, ¬ DetectionEvent D (residualField D T) (residueAction D T 1) X a) ∧
  ∀ d : LowDatum D, ¬ DetectionEvent D (referenceField d) (dualAction D d.lattice) X a ∧
    ¬ DetectionEvent D (referenceField d) (extendedAction d) X a ∧
    ¬ DetectionEvent D (referenceField d) (extendedDualAction d) X a

def IsSectionFamily {U : Type} [AddCommGroup U] (act : Gal(D.L/D.F) → U → U)
    (R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U)) : Prop :=
  ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ enlargedSet D →
    ∀ t, act (selPhi D.L p) t = t →
      IsLocallyConstant (R p t) ∧ (∀ g h, R p t (g * h) = R p t g + act g (R p t h)) ∧
      R p t (selTau D.L p) = t ∧
      ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → q ≠ p →
        ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), R p t g = 0

variable {D}

abbrev SectionData (d : LowDatum D) :=
  (PrimeIdeal D.F → Residue D d.lattice 1 →+ (Gal(D.L/D.F) → Residue D d.lattice 1)) ×
  (PrimeIdeal D.F → (Residue D d.lattice 1 →+ ZMod 2) →+
    (Gal(D.L/D.F) → (Residue D d.lattice 1 →+ ZMod 2))) ×
  (PrimeIdeal D.F → Residue D d.lattice 1 × ZMod 2 →+
    (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)) ×
  (PrimeIdeal D.F → (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2) →+
    (Gal(D.L/D.F) → (Residue D d.lattice 1 × ZMod 2 →+ ZMod 2))) ×
  (PrimeIdeal D.F → ZMod 2 →+ (Gal(D.L/D.F) → ZMod 2))

def IsSectionData (d : LowDatum D) (R : SectionData d) : Prop :=
  IsSectionFamily D (residueAction D d.lattice 1) R.1 ∧
  IsSectionFamily D (dualAction D d.lattice) R.2.1 ∧
  IsSectionFamily D (extendedAction d) R.2.2.1 ∧
  IsSectionFamily D (extendedDualAction d) R.2.2.2.1 ∧
  IsSectionFamily D (fun _ t => t) R.2.2.2.2 ∧
  (∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ enlargedSet D →
    IsSplitIn (referenceField d) p → ∀ s (v : Place D.F), IsOld (enlargedSet D) v →
      ∃ x, ∀ g ∈ decomposition D.L v, R.1 p s g = residueAction D d.lattice 1 g x - x) ∧
  ∀ p s g, R.2.2.1 p (s, 0) g = (R.1 p s g, 0)

def sectionData (d : LowDatum D) : SectionData d := Classical.epsilon (IsSectionData d)

def sectionV (d : LowDatum D) := (sectionData d).1

def sectionDual (d : LowDatum D) := (sectionData d).2.1

def sectionExtended (d : LowDatum D) := (sectionData d).2.2.1

def sectionExtendedDual (d : LowDatum D) := (sectionData d).2.2.2.1

def sectionScalar (d : LowDatum D) := (sectionData d).2.2.2.2

variable (D)

def smallPrimes (X : ℕ) (a : SquareClass D.F) : Set (PrimeIdeal D.F) :=
  {p | p ∈ oddSupport (enlargedSet D) a ∧ primeNorm p ≤ Real.exp (bOf X ^ 8)}

def SmallRank (X : ℕ) (a : SquareClass D.F) : Prop :=
  ∀ (d : LowDatum D) (l : PrimeIdeal D.F → (Residue D d.lattice 1 →+ ZMod 2)),
    (∀ t ∈ smallPrimes D X a, ∀ x, l t (residueAction D d.lattice 1 (selPhi D.L t) x) = l t x) →
    (∀ i ∈ largePrimes D X a, IsSplitIn (referenceField d) i → ∀ s : Residue D d.lattice 1,
      ∑ᶠ t ∈ smallPrimes D X a, l t (sectionV d i s (selPhi D.L t)) = 0) →
    ∀ t ∈ smallPrimes D X a, l t = 0

def LowGood (X : ℕ) : Set (SquareClass D.F) :=
  {a | Arith.Regular (enlargedSet D) (referenceFields D) lowIntervals (regConst D).1
      (regConst D).2 X a ∧ DetGood D X a ∧ SmallRank D X a}

def Req (k X : ℕ) (a : SquareClass D.F) : Prop :=
  let b := bOf X
  ∀ (d : LowDatum D) (θ : Gal(D.L/D.F) → Residue D d.lattice 2), θ ∈ representatives d 2 a →
    (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) → IsFull d 2 X a θ →
    (∀ i : Fin k, ∃ p ∈ largePrimes D X a, IsSplitIn (levelField d (k + 1)) p ∧
      inertiaLabel d 2 θ p = 0 ∧
      b ^ (0.35 : ℝ) + i * (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k ≤ cellLogLog X p ∧
      cellLogLog X p ≤ b ^ (0.35 : ℝ) + (i + 1) * (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / k) ∧
    ∃ p ∈ largePrimes D X a, ∃ q ∈ largePrimes D X a,
      IsSplitIn (levelField d (k + 1)) p ∧ IsSplitIn (levelField d (k + 1)) q ∧
      b ^ (0.72 : ℝ) ≤ cellLogLog X p ∧ cellLogLog X p ≤ b ^ (0.76 : ℝ) ∧
      b ^ (0.84 : ℝ) ≤ cellLogLog X q ∧ cellLogLog X q ≤ b ^ (0.9 : ℝ) ∧
      betaResidue D d.lattice (inertiaLabel d 2 θ p) (inertiaLabel d 2 θ q) = 1

def Good (k X : ℕ) : Set (SquareClass D.F) :=
  {a | a ∈ LowGood D X ∧
    Arith.Regular (enlargedSet D) (levelFields D (k + 1)) (intervalList k) (regConstK D k).1
      (regConstK D k).2 X a ∧ Req D k X a}

variable {D}

def ActionLaws (T : Set (Space D.n)) (k : ℕ) (a : SquareClass D.F) : Prop :=
  (∀ x, twistedAction D T k a 1 x = x) ∧
  (∀ g h x, twistedAction D T k a (g * h) x = twistedAction D T k a g (twistedAction D T k a h x)) ∧
  (∀ g, twistedAction D T k a g 0 = 0) ∧
  ∀ g x y, twistedAction D T k a g (x + y) = twistedAction D T k a g x + twistedAction D T k a g y

abbrev residueDistribMulAction (T : Set (Space D.n)) (k : ℕ) (a : SquareClass D.F)
    (h : ActionLaws T k a) : DistribMulAction Gal(D.L/D.F) (Residue D T k) where
  smul g x := twistedAction D T k a g x
  one_smul := h.1
  mul_smul := h.2.1
  smul_zero := h.2.2.1
  smul_add := h.2.2.2

def levelBeta (T : Set (Space D.n)) (k : ℕ) (x y : Residue D T k) : ZMod (2 ^ k) :=
  Classical.epsilon fun c : ZMod (2 ^ k) => ∃ x₁ y₁ : Lat D T, x = toResidue D T k x₁ ∧
    y = toResidue D T k y₁ ∧ c = B0198.Twists.reduction k (normalScale D T * D.β x₁ y₁)

def levelForm (d : LowDatum D) (j : ℕ) (x y : Residue D d.lattice (j + 3)) : Additive D.Lˣ :=
  Additive.ofMul (rootSystem D.L (j + 3) ^ (levelBeta d.lattice (j + 3) x y).val)

def PairingLaws (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) : Prop :=
  ActionLaws d.lattice (j + 3) a ∧
  (∀ x, IsLocallyConstant fun g : Gal(D.L/D.F) => twistedAction D d.lattice (j + 3) a g x) ∧
  (∀ x y z, levelForm d j x (y + z) = levelForm d j x y + levelForm d j x z) ∧
  (∀ x y z, levelForm d j (x + y) z = levelForm d j x z + levelForm d j y z) ∧
  ∀ g x y, levelForm d j (twistedAction D d.lattice (j + 3) a g x)
    (twistedAction D d.lattice (j + 3) a g y) = Additive.ofMul (g • (levelForm d j x y).toMul)

def pairingL (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) (h : PairingLaws d a j) :
    B0198.Cohomology.Pairing (B0198.Cohomology.unitsModule D.F D.L) where
  D := Residue D d.lattice (j + 3)
  act := residueDistribMulAction d.lattice (j + 3) a h.1
  orbit := h.2.1
  form := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (levelForm d j x) (h.2.2.1 x))
    fun x y => AddMonoidHom.ext fun z => h.2.2.2.1 x y z
  equivariant := h.2.2.2.2

def allowedGroup (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) (v : Place D.F) :
    AddSubgroup (decomposition D.L v → Residue D d.lattice k) :=
  AddSubgroup.closure (localAllowed d k a v)

def ConditionLaws (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) (h : PairingLaws d a j) :
    Prop :=
  (∀ v u, u ∈ allowedGroup d (j + 3) a v → (pairingL d a j h).localCocycle (localL D.F D.L v) u) ∧
  ∀ v u w, u ∈ allowedGroup d (j + 3) a v → w ∈ allowedGroup d (j + 3) a v →
    B0198.Cohomology.IsBoundary ((pairingL d a j h).localCup (localL D.F D.L v) u w)

def conditionsL (d : LowDatum D) (a : SquareClass D.F) (j : ℕ) (h : PairingLaws d a j)
    (h' : ConditionLaws d a j h) :
    B0198.Cohomology.LocalConditions (localL D.F D.L) (pairingL d a j h) where
  allowed v := allowedGroup d (j + 3) a v
  cocycle := h'.1
  isotropic := h'.2

open scoped Classical in
def phaseValue (d : LowDatum D) (a : SquareClass D.F) (j : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (c : Gal(D.L/D.F) → Residue D d.lattice 3) : B0198.Cohomology.Circle :=
  if h : PairingLaws d a j then
    if h' : ConditionLaws d a j h then
      B0198.Cohomology.phase F₀ (conditionsL d a j h h') j fun g => embed D d.lattice j (c g)
    else 0
  else 0

theorem norm_toComplex (t : B0198.Cohomology.Circle) : ‖toComplex t‖ = 1 := by
  simp [toComplex, Complex.norm_exp]

abbrev liftCarrier (d : LowDatum D) (X : ℕ) :=
  Σ a : sample (Set.univ : Set (SquareClass D.F)) X, representatives d 3 a.1

def liftSet (d : LowDatum D) (R j X : ℕ) : Set (liftCarrier d X) :=
  {i | i.1.1 ∈ LowGood D X ∧ 0 < fullCount d X i.1.1 ∧ fullCount d X i.1.1 ≤ R ∧
    allowedCount d i.1.1 ≤ R ∧ IsFull d 3 X i.1.1 i.2.1 ∧
    (∀ g, residueMap D d.lattice 3 1 (i.2.1 g) = d.column g) ∧ HasLift d 3 j i.1.1 i.2.1}

end Supports

end B0198.Moment
