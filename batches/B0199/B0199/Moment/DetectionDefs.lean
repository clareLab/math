module

public import B0199.Moment.Defs
public import B0199.Moment.Arith.Conditions
public import B0199.Moment.Algebra.Defs

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter Topology

def windowList (m : ℕ) : List (ℝ → ℝ × ℝ) :=
  (List.range (m - 2)).map (fun i : ℕ => fun b : ℝ =>
    (b ^ (0.35 : ℝ) + i * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / (m - 2 : ℕ)),
      b ^ (0.35 : ℝ) + (i + 1) * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / (m - 2 : ℕ)))) ++
    [fun b => (b ^ (0.72 : ℝ), b ^ (0.76 : ℝ)), fun b => (b ^ (0.84 : ℝ), b ^ (0.9 : ℝ))]

def lowIntervals : List (ℝ → ℝ × ℝ) :=
  [fun b => (0.15 * b, 0.25 * b), fun b => (0.6 * b, 0.7 * b)]

def logLevel {F : Type} [Field F] [NumberField F] (H : ℝ) (q : PrimeIdeal F) : ℝ :=
  let b := Real.log (Real.log H)
  let Z := Real.exp (b ^ 8)
  let θ := 1 + Real.exp (-b ^ 2)
  if primeNorm q ≤ Z then Real.log (Real.log (primeNorm q))
  else Real.log (Real.log (Z * θ ^ ⌊Real.log (primeNorm q / Z) / Real.log θ⌋))

def IsSplitIn {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    (K : IntermediateField F L) (q : PrimeIdeal F) : Prop :=
  ∀ g ∈ decomposition L (.inl q), g ∈ K.fixingSubgroup

section Supports

variable (D : Datum)

open scoped Classical in
def lowFields : List (IntermediateField D.F D.L) :=
  (Finset.univ : Finset (LowDatum D)).toList.map fun d => K1 d

open scoped Classical in
def levelFields (m : ℕ) : List (IntermediateField D.F D.L) :=
  (Finset.univ : Finset (LowDatum D)).toList.map fun d => Kprime d m

def IsRegularityConstant (Ks : List (IntermediateField D.F D.L)) (Is : List (ℝ → ℝ × ℝ))
    (c : ℝ × ℝ) : Prop :=
  0 < c.1 ∧ 0 < c.2 ∧ ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ H : ℝ in atTop,
    ({χ | χ ∈ charSample D.p D.L (enlargedSet D) H ∧
      ¬ Arith.RegularP D.p (enlargedSet D) Ks Is c.1 c.2 H χ}.ncard : ℝ) *
        Real.log (Real.log H) ^ M ≤ C * scale D.p D.F D.L H

def regConst : ℝ × ℝ :=
  Classical.epsilon (IsRegularityConstant D (lowFields D) lowIntervals)

def regConstK (m : ℕ) : ℝ × ℝ :=
  Classical.epsilon (IsRegularityConstant D (levelFields D m) (windowList m))

def DetectionEvent (K : IntermediateField D.F D.L) {U : Type} [AddCommGroup U]
    (act : Gal(D.L/D.F) → U → U) (H : ℝ) (h : Set (PrimeIdeal D.F)) : Prop :=
  ∃ z : Gal(D.L/D.F) → U, IsLocallyConstant z ∧ (∀ g g', z (g * g') = z g + act g (z g')) ∧
    (∃ g ∈ K.fixingSubgroup, z g ≠ 0) ∧
    (∀ q : PrimeIdeal D.F, q ∉ enlargedSet D →
      (q ∉ h ∨ Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q) →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), z g = 0) ∧
    ∀ q ∈ h, Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q → IsSplitIn K q →
      z (selPhi D q) = 0

def DetGood (H : ℝ) (h : Set (PrimeIdeal D.F)) : Prop :=
  (∀ T ∈ lowLattices D, ¬ DetectionEvent D (residualField D T)
    (fun g x => residueAct D T 1 g x) H h) ∧
  ∀ d : LowDatum D, ¬ DetectionEvent D (K1 d) (dualAction D d.lattice) H h

variable {D}

def IsSectionFamilyP (d : LowDatum D) {U : Type} [AddCommGroup U]
    (act : Gal(D.L/D.F) → U → U) (R : PrimeIdeal D.F → U →+ (Gal(D.L/D.F) → U)) : Prop :=
  ∀ q : PrimeIdeal D.F, q ∉ enlargedSet D → Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] →
    ∀ t, act (selPhi D q) t = t →
      IsLocallyConstant (R q t) ∧ (∀ g h, R q t (g * h) = R q t g + act g (R q t h)) ∧
      R q t (selTau D q) = t ∧
      (∀ r : PrimeIdeal D.F, r ∉ enlargedSet D → r ≠ q →
        ∀ g ∈ (primeAbove D.L r).inertia Gal(D.L/D.F), R q t g = 0) ∧
      (IsSplitIn (K1 d) q → ∀ v : Place D.F, IsOld (enlargedSet D) v →
        ∃ x, ∀ g ∈ decomposition D.L v, R q t g = act g x - x)

abbrev SectionData (d : LowDatum D) :=
  (PrimeIdeal D.F → Residue D d.lattice 1 →+ (Gal(D.L/D.F) → Residue D d.lattice 1)) ×
  (PrimeIdeal D.F → (Residue D d.lattice 1 →+ ZMod D.p) →+
    (Gal(D.L/D.F) → (Residue D d.lattice 1 →+ ZMod D.p))) ×
  (PrimeIdeal D.F → Residue D d.lattice 1 × ZMod D.p →+
    (Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p)) ×
  (PrimeIdeal D.F → (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p) →+
    (Gal(D.L/D.F) → (Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p))) ×
  (PrimeIdeal D.F → ZMod D.p →+ (Gal(D.L/D.F) → ZMod D.p))

def IsSectionData (d : LowDatum D) (R : SectionData d) : Prop :=
  IsSectionFamilyP d (fun g x => residueAct D d.lattice 1 g x) R.1 ∧
  IsSectionFamilyP d (dualAction D d.lattice) R.2.1 ∧
  IsSectionFamilyP d (extendedAction d) R.2.2.1 ∧
  IsSectionFamilyP d (extendedDualAction d) R.2.2.2.1 ∧
  IsSectionFamilyP d (fun _ t => t) R.2.2.2.2 ∧
  (∀ q s g, R.2.2.1 q (s, 0) g = (R.1 q s g, 0)) ∧
  (∀ q m g, (R.2.2.1 q m g).2 = R.2.2.2.2 q m.2 g) ∧
  ∀ q l g s, R.2.2.2.1 q l g (s, 0) =
    R.2.1 q (l.comp (AddMonoidHom.inl (Residue D d.lattice 1) (ZMod D.p))) g s

def sectionData (d : LowDatum D) : SectionData d := Classical.epsilon (IsSectionData d)

def sectionV (d : LowDatum D) := (sectionData d).1

def sectionDual (d : LowDatum D) := (sectionData d).2.1

def sectionExtended (d : LowDatum D) := (sectionData d).2.2.1

def sectionExtendedDual (d : LowDatum D) := (sectionData d).2.2.2.1

def sectionScalar (d : LowDatum D) := (sectionData d).2.2.2.2

variable (D)

def smallPrimes (H : ℝ) (h : Set (PrimeIdeal D.F)) : Set (PrimeIdeal D.F) :=
  {q | q ∈ h ∧ primeNorm q ≤ Real.exp (Real.log (Real.log H) ^ 8)}

def largePrimesOf (H : ℝ) (h : Set (PrimeIdeal D.F)) : Set (PrimeIdeal D.F) :=
  {q | q ∈ h ∧ Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q}

def SmallRank (H : ℝ) (h : Set (PrimeIdeal D.F)) : Prop :=
  ∀ (d : LowDatum D) (l : PrimeIdeal D.F → (Residue D d.lattice 1 →+ ZMod D.p)),
    (∀ t ∈ smallPrimes D H h, ∀ x, l t (residueAct D d.lattice 1 (selPhi D t) x) = l t x) →
    (∀ i ∈ largePrimesOf D H h, IsSplitIn (K1 d) i → ∀ s : Residue D d.lattice 1,
      ∑ᶠ t ∈ smallPrimes D H h, l t (sectionV d i s (selPhi D t)) = 0) →
    ∀ t ∈ smallPrimes D H h, l t = 0

def lowSupports (H : ℝ) : Set (Set (PrimeIdeal D.F)) :=
  {h | (∃ χ : PChar D.p D.F D.L, supportSet D.p D.L (enlargedSet D) χ = h ∧
      Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1
        (regConst D).2 H χ) ∧ DetGood D H h ∧ SmallRank D H h}

def LowGood (H : ℝ) : Set (PChar D.p D.F D.L) :=
  {χ | supportSet D.p D.L (enlargedSet D) χ ∈ lowSupports D H}

def Req (m : ℕ) (H : ℝ) (χ : PChar D.p D.F D.L) : Prop :=
  ∀ (d : LowDatum D) (τ : Gal(D.L/D.F) → Residue D d.lattice 2),
    τ ∈ representatives D d.lattice 2 χ →
    (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g) →
    IsFull d 2 H χ τ → ∀ I ∈ windowList m, ∀ w : Residue D d.lattice 1,
      ∃ q ∈ largePrimes D H χ, IsSplitIn (Kprime d m) q ∧
        (I (Real.log (Real.log H))).1 ≤ logLevel H q ∧
        logLevel H q < (I (Real.log (Real.log H))).2 ∧
        inertiaLabel D d.lattice 2 τ χ q = w

def Good (m : ℕ) (H : ℝ) : Set (PChar D.p D.F D.L) :=
  {χ | χ ∈ LowGood D H ∧
    Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
      (regConstK D m).2 H χ ∧ Req D m H χ}

def rootOfUnityValue (a : Algebra.QpModZp D.p) : Additive D.Lˣ :=
  Classical.epsilon fun r : Additive D.Lˣ => ∃ (N : ℕ) (z : ℤ_[D.p]),
    (D.p : ℚ_[D.p]) ^ N * Quotient.out a = z ∧
      r = Additive.ofMul (rootSystemP D N ^ (PadicInt.toZModPow N z).val)

def scaledForm (T : Set (SpaceP D.p D.n)) : LinearMap.BilinForm ℚ_[D.p] (SpaceP D.p D.n) :=
  D.β.compl₁₂ (formScale D T) LinearMap.id

def residueLam (T : Set (SpaceP D.p D.n)) (k : ℕ) : Module.End ℤ_[D.p] (Residue D T k) :=
  residueEnd D T k (latLam D T) (Commute.refl _)

variable {D}

def levelFormP (d : LowDatum D) (m : ℕ) (x y : Residue D d.lattice (m + 1)) : Additive D.Lˣ :=
  Classical.epsilon fun r : Additive D.Lˣ => ∃ x₁ y₁ : Lat D d.lattice,
    x = Submodule.Quotient.mk x₁ ∧ y = Submodule.Quotient.mk y₁ ∧
      r = rootOfUnityValue D (Algebra.levelPairing (scaledForm D d.lattice) D.Z (m + 1)
        (x₁ : SpaceP D.p D.n) (y₁ : SpaceP D.p D.n))

def PairingLawsP (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ) : Prop :=
  (∀ x, twistedAct D d.lattice (m + 1) χ 1 x = x) ∧
  (∀ g h x, twistedAct D d.lattice (m + 1) χ (g * h) x =
    twistedAct D d.lattice (m + 1) χ g (twistedAct D d.lattice (m + 1) χ h x)) ∧
  (∀ x, IsLocallyConstant fun g : Gal(D.L/D.F) => twistedAct D d.lattice (m + 1) χ g x) ∧
  (∀ x y z, levelFormP d m x (y + z) = levelFormP d m x y + levelFormP d m x z) ∧
  (∀ x y z, levelFormP d m (x + y) z = levelFormP d m x z + levelFormP d m y z) ∧
  (∀ g x y, levelFormP d m (twistedAct D d.lattice (m + 1) χ g x)
    (twistedAct D d.lattice (m + 1) χ g y) = Additive.ofMul (g • (levelFormP d m x y).toMul)) ∧
  ∀ g x, residueLam D d.lattice (m + 1) (twistedAct D d.lattice (m + 1) χ g x) =
    twistedAct D d.lattice (m + 1) χ g (residueLam D d.lattice (m + 1) x)

abbrev residueDistribMulAction (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ)
    (h : PairingLawsP d χ m) : DistribMulAction Gal(D.L/D.F) (Residue D d.lattice (m + 1)) where
  smul g x := twistedAct D d.lattice (m + 1) χ g x
  one_smul := h.1
  mul_smul := h.2.1
  smul_zero g := map_zero (twistedAct D d.lattice (m + 1) χ g)
  smul_add g := map_add (twistedAct D d.lattice (m + 1) χ g)

def pairingLP (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ) (h : PairingLawsP d χ m) :
    LamPairing (B0198.Cohomology.unitsModule D.F D.L) where
  D := Residue D d.lattice (m + 1)
  act := residueDistribMulAction d χ m h
  orbit := h.2.2.1
  form := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (levelFormP d m x) (h.2.2.2.1 x))
    fun x y => AddMonoidHom.ext fun z => h.2.2.2.2.1 x y z
  equivariant := h.2.2.2.2.2.1
  lam := (residueLam D d.lattice (m + 1)).toAddMonoidHom
  lam_smul := h.2.2.2.2.2.2

def allowedGroup (d : LowDatum D) (k : ℕ) (χ : PChar D.p D.F D.L) (v : Place D.F) :
    AddSubgroup (decomposition D.L v → Residue D d.lattice k) :=
  AddSubgroup.closure (localAllowed D d.lattice k χ v)

def ConditionLawsP (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ) (h : PairingLawsP d χ m) :
    Prop :=
  (∀ v u, u ∈ allowedGroup d (m + 1) χ v →
    (pairingLP d χ m h).localCocycle (localL D.F D.L v) u) ∧
  ∀ v u w, u ∈ allowedGroup d (m + 1) χ v → w ∈ allowedGroup d (m + 1) χ v →
    B0198.Cohomology.IsBoundary ((pairingLP d χ m h).localCup (localL D.F D.L v) u w)

def conditionsLP (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ) (h : PairingLawsP d χ m)
    (h' : ConditionLawsP d χ m h) : LamLocalConditions (localL D.F D.L) (pairingLP d χ m h) where
  allowed v := allowedGroup d (m + 1) χ v
  cocycle := h'.1
  isotropic := h'.2

open scoped Classical in
def phaseValueP (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    (τ : Gal(D.L/D.F) → Residue D d.lattice 2) : B0198.Cohomology.Circle :=
  if h : PairingLawsP d χ m then
    if h' : ConditionLawsP d χ m h then
      lamPhase F₀ (conditionsLP d χ m h h') (m - 1) fun g => embedP D d.lattice m (τ g)
    else 0
  else 0

abbrev liftCarrier (d : LowDatum D) (H : ℝ) :=
  Σ χ : charSample D.p D.L (enlargedSet D) H, representatives D d.lattice 2 χ.1

def liftSet (d : LowDatum D) (R j : ℕ) (H : ℝ) : Set (liftCarrier d H) :=
  {i | i.1.1 ∈ LowGood D H ∧ 0 < fullCount d H i.1.1 ∧ fullCount d H i.1.1 ≤ R ∧
    allowedCount D d.lattice i.1.1 ≤ R ∧ IsFull d 2 H i.1.1 i.2.1 ∧
    (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (i.2.1 g) = d.column g) ∧
    HasLift D d.lattice 2 j i.1.1 i.2.1}

def liftableGenerating (d : LowDatum D) (H : ℝ) (χ : PChar D.p D.F D.L) : Prop :=
  χ ∈ LowGood D H ∧ IsGeneratingP D.p D.L D.ρ D.Z D.S D.C χ ∧
    ∃ c ∈ representatives D d.lattice 2 χ, IsFull d 2 H χ c ∧
      (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (c g) = d.column g) ∧
      ∀ j, 2 ≤ j → HasLift D d.lattice 2 j χ c

variable (D)

def sc (H : ℝ) : ℝ := scale D.p D.F D.L H

theorem norm_toComplex (t : B0198.Cohomology.Circle) : ‖toComplex t‖ = 1 := by
  simp [toComplex, Complex.norm_exp]

theorem toComplex_nsmul (n : ℕ) (t : B0198.Cohomology.Circle) :
    toComplex (n • t) = toComplex t ^ n := by
  have h : ((Quotient.out (n • t) : ℚ) - n * (Quotient.out t : ℚ)) ∈
      AddSubgroup.zmultiples (1 : ℚ) := by
    have e : (QuotientAddGroup.mk (Quotient.out (n • t)) : B0198.Cohomology.Circle) =
        QuotientAddGroup.mk (n * Quotient.out t) := by
      rw [QuotientAddGroup.out_eq', ← nsmul_eq_mul, QuotientAddGroup.mk_nsmul,
        QuotientAddGroup.out_eq']
    exact (QuotientAddGroup.eq_iff_sub_mem.mp e)
  obtain ⟨k, hk⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hk
  have e : (Quotient.out (n • t) : ℚ) = n * Quotient.out t + k := by linarith
  rw [toComplex, toComplex, e, ← Complex.exp_nat_mul]
  push_cast
  rw [show 2 * ↑Real.pi * Complex.I * (↑n * ↑(Quotient.out t : ℚ) + ↑k) =
    ↑n * (2 * ↑Real.pi * Complex.I * ↑(Quotient.out t : ℚ)) + ↑k * (2 * ↑Real.pi * Complex.I)
    by ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end Supports

end B0199.Moment
