module

public import B0198.Statements.Main
public import B0198.RamifiedCharacters.Defs
public import B0198.Arithmetic.Defs
public import B0198.Cohomology.Defs
public import B0198.Moment.Supports

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField

def TameGeneratorVanishing : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F), (2 : 𝓞 F) ∉ p.asIdeal →
  ∀ τ ∈ (primeAbove L p).inertia Gal(L/F),
    (∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ y ≠ y) →
  ∀ (M : Type) [AddCommGroup M] [Finite M] [DistribMulAction Gal(L/F) M], IsAddPGroup 2 M →
    (∀ x : M, IsOpen (MulAction.stabilizer Gal(L/F) x : Set Gal(L/F))) →
    (∀ g ∈ (primeAbove L p).inertia Gal(L/F), ∃ m : ℕ, ∀ x : M, g ^ (2 ^ m) • x = x) →
  ∀ z : Gal(L/F) → M, IsLocallyConstant z → (∀ g h, z (g * h) = z g + g • z h) → z τ = 0 →
    (∀ g ∈ (primeAbove L p).inertia Gal(L/F), z g = 0) ∧
    ((∀ g ∈ (primeAbove L p).inertia Gal(L/F), ∀ x : M, g • x = x) →
      ∀ k g, g ∈ (primeAbove L p).inertia Gal(L/F) → z (k * g * k⁻¹) = 0)

open scoped Classical in
def BinaryCupReciprocity : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (M : Type) [AddCommGroup M] [Module (ZMod 2) M] [Finite M] [DistribMulAction Gal(L/F) M],
    (∀ x : M, IsOpen (MulAction.stabilizer Gal(L/F) x : Set Gal(L/F))) →
  ∀ (u : Gal(L/F) → M) (w : Gal(L/F) → (M →+ ZMod 2)),
    IsLocallyConstant u → IsLocallyConstant w →
    (∀ g h, u (g * h) = u g + g • u h) →
    (∀ g h x, w (g * h) x = w g x + w h (g⁻¹ • x)) →
  ∀ Z : Finset (PrimeIdeal F), (∀ p ∈ Z, (2 : 𝓞 F) ∉ p.asIdeal) →
    let e : Gal(L/F) → Gal(L/F) → ZMod 2 := fun g h => w g (g • u h)
    let cob : Subgroup Gal(L/F) → Prop := fun H => ∃ b : H → ZMod 2, IsLocallyConstant b ∧
      ∀ g h : H, e g h = b g + b h - b (g * h)
    (∀ v : Place F, (∀ p ∈ Z, v ≠ .inl p) → cob (decomposition L v)) →
    Even (Z.filter fun p => ¬ cob (decomposition L (.inl p))).card

def TameCupError : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (M : Type) [AddCommGroup M] [Module (ZMod 2) M] [Finite M] [DistribMulAction Gal(L/F) M],
    (∀ x : M, IsOpen (MulAction.stabilizer Gal(L/F) x : Set Gal(L/F))) →
  ∀ (u : Gal(L/F) → M) (w : Gal(L/F) → (M →+ ZMod 2)),
    IsLocallyConstant u → IsLocallyConstant w →
    (∀ g h, u (g * h) = u g + g • u h) → (∀ g h x, w (g * h) x = w g x + w h (g⁻¹ • x)) →
  ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∉ p.asIdeal →
    (∀ g ∈ (primeAbove L p).inertia Gal(L/F), ∀ x : M, g • x = x) →
    (∀ g ∈ (primeAbove L p).inertia Gal(L/F), u g = 0) →
  ∀ τ ∈ (primeAbove L p).inertia Gal(L/F), (∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ y ≠ y) →
  ∀ φ : Gal(L/F), IsFrobenius L p (primeAbove L p) φ →
    ((¬ ∃ b : decomposition L (.inl p) → ZMod 2, IsLocallyConstant b ∧
        ∀ g h : decomposition L (.inl p), w g (g • u h) = b g + b h - b (g * h)) ↔
      w τ (u φ) = 1)

open B0198.RamifiedCharacters in
def ConstantLocalEntry : Prop :=
  ∀ {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] (q : Refinement V)
    (a : SignedTranslation G) (Λ : AddSubgroup V), Isotropic q Λ →
  ∀ (X c : G → Coefficients V) (α : G → R), IsLocallyConstant X → IsLocallyConstant c →
    (∀ g h, c (g * h) = c g + a.act g (c h)) → (∀ g, c g = ((c g).1, 0, 0, 0)) →
    (∀ g, a.i g = ⟨false, false⟩) → (∀ g, Defect Λ (X g - c g)) →
    (∀ g h, Defect Λ (a.diff X g h)) →
    ∃ b : G → R, IsLocallyConstant b ∧
      ∀ g h, localCochain q a X c α g h = b g + b h - b (g * h)

open B0198.RamifiedCharacters in
def UnramifiedLocalEntry : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] (n : ℕ), 0 < n →
  ∀ ψ : G →* Multiplicative (ZMod (4 * n)), IsLocallyConstant ψ → Function.Surjective ψ →
  ∀ (ω : ZMod n → ZMod n → R) (z : G → G → R),
    (∀ g h, z g h = ω (ZMod.castHom (dvd_mul_left n 4) (ZMod n) (ψ g).toAdd)
      (ZMod.castHom (dvd_mul_left n 4) (ZMod n) (ψ h).toAdd)) →
    (∀ g h k, z g h + z (g * h) k = z h k + z g (h * k)) →
    ∃ b : G → R, IsLocallyConstant b ∧ ∀ g h, z g h = b g + b h - b (g * h)

def HalfCountCharacter (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L]
    (F₀ : B0198.Cohomology.RelativeGroup (B0198.Moment.localL F L) →+ B0198.Cohomology.Circle) :
    Prop :=
  ∀ z : B0198.Cohomology.relativeCycles (B0198.Moment.localL F L),
    B0198.Cohomology.Supported (B0198.Cohomology.oddPlaces F) z →
      F₀ (QuotientAddGroup.mk z) = B0198.Cohomology.halfCount z

def PhaseOnL : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L],
    ∃ F₀ : B0198.Cohomology.RelativeGroup (B0198.Moment.localL F L) →+
      B0198.Cohomology.Circle, HalfCountCharacter F L F₀

def AdmissiblePhase : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (a : SquareClass D.F) (j : ℕ), 8 ≤ j →
    ∃ h : B0198.Moment.PairingLaws d a j, ∃ h' : B0198.Moment.ConditionLaws d a j h,
      (B0198.Moment.pairingL d a j h).IsExactLevel j ∧
      ∀ c ∈ B0198.Moment.representatives d 3 a, B0198.Moment.HasLift d 3 (j + 3) a c →
        B0198.Cohomology.FullLift (B0198.Moment.conditionsL d a j h h') j
          (fun g => B0198.Moment.embed D d.lattice j (c g))

def SectionFamilies : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D), ∃ R, B0198.Moment.IsSectionData d R

open B0198.RamifiedCharacters in
def TwistedLocalCocycle : Prop :=
  ∀ {G W : Type} [Group G] [AddCommGroup W] (q : Refinement W) (Λ : AddSubgroup W),
    Isotropic q Λ → ∀ (i : G → Bits) (T : G → W →+ W) (u : G → R),
    (∀ g h, i (g * h) = compose (i g) (i h)) → (∀ g h v, T (g * h) v = T g (T h v)) →
    (∀ g, 2 * u g = 2) → (∀ g v, q.Q (T g v) = u g * q.Q v) → (∀ g v, v ∈ Λ → T g v ∈ Λ) →
    ∀ (X c : G → Coefficients W) (α : G → R),
    (∀ g h, c (g * h) = c g + translate (i g) (diagonalAction (T g) (c h))) →
    (∀ g, coefficientsIn Λ (X g - c g)) →
    (∀ g h, Defect Λ (X g + translate (i g) (diagonalAction (T g) (X h)) - X (g * h))) →
    (∀ g h, 2 * α (g * h) =
      2 * centre q (i h) (X g) (diagonalAction (T g) (X h)) (α g) (α h)) →
    let J := transportedCochain q T i X c α
    ∀ g h k, u g * J h k - J (g * h) k + J g (h * k) - J g h = 0

open B0198.RamifiedCharacters in
def TwistedLocalReplacement : Prop :=
  ∀ {G W : Type} [Group G] [AddCommGroup W] (q : Refinement W) (Λ : AddSubgroup W),
    Isotropic q Λ → ∀ (i : G → Bits) (T : G → W →+ W) (u : G → R),
    (∀ g, 2 * u g = 2) → (∀ g v, q.Q (T g v) = u g * q.Q v) → (∀ g v, v ∈ Λ → T g v ∈ Λ) →
    ∀ (X c E : G → Coefficients W) (α : G → R),
    (∀ g, coefficientsIn Λ (X g - c g)) →
    (∀ g h, Defect Λ (X g + translate (i g) (diagonalAction (T g) (X h)) - X (g * h))) →
    (∀ g, Defect Λ (E g)) → ∀ g h,
    transportedCochain q T i X c α g h - transportedCochain q T i (X - E) c α g h =
      pair q (X (g * h)) (E (g * h)) - pair q (X g) (E g) - u g * pair q (X h) (E h)

open B0198.RamifiedCharacters in
def TwistedConstantLocalEntry : Prop :=
  ∀ {G W : Type} [Group G] [TopologicalSpace G] [AddCommGroup W] (q : Refinement W)
    (Λ : AddSubgroup W), Isotropic q Λ → ∀ (i : G → Bits) (T : G → W →+ W) (u : G → R),
    (∀ g, i g = ⟨false, false⟩) →
    (∀ g, 2 * u g = 2) → (∀ g v, q.Q (T g v) = u g * q.Q v) → (∀ g v, v ∈ Λ → T g v ∈ Λ) →
    ∀ (X c : G → Coefficients W) (α : G → R), IsLocallyConstant X → IsLocallyConstant c →
    (∀ g h, c (g * h) = c g + translate (i g) (diagonalAction (T g) (c h))) →
    (∀ g, c g = ((c g).1, 0, 0, 0)) → (∀ g, Defect Λ (X g - c g)) →
    (∀ g h, Defect Λ (X g + translate (i g) (diagonalAction (T g) (X h)) - X (g * h))) →
    ∃ b : G → R, IsLocallyConstant b ∧
      ∀ g h, transportedCochain q T i X c α g h = b g + u g * b h - b (g * h)

open B0198.RamifiedCharacters in
def TwistedUnramifiedLocalEntry : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] (n : ℕ), 0 < n →
  ∀ ψ : G →* Multiplicative (ZMod (4 * n)), IsLocallyConstant ψ → Function.Surjective ψ →
  ∀ (ν : ZMod n → R) (ω : ZMod n → ZMod n → R) (u : G → R) (z : G → G → R),
    (∀ g, u g = ν (ZMod.castHom (dvd_mul_left n 4) (ZMod n) (ψ g).toAdd)) →
    (∀ g h, u (g * h) = u g * u h) → (∀ g, 2 * u g = 2) →
    (∀ g h, z g h = ω (ZMod.castHom (dvd_mul_left n 4) (ZMod n) (ψ g).toAdd)
      (ZMod.castHom (dvd_mul_left n 4) (ZMod n) (ψ h).toAdd)) →
    (∀ g h k, u g * z h k - z (g * h) k + z g (h * k) - z g h = 0) →
    ∃ b : G → R, IsLocallyConstant b ∧ ∀ g h, z g h = b g + u g * b h - b (g * h)

open B0198.RamifiedCharacters in
open scoped Pointwise in
def EndpointLocalClass : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ d : ℕ,
    Nat.card (𝓞 F ⧸ p.asIdeal) = 8 * d + 1 →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ k : ℕ, 0 < k → ∀ π : D →* InertiaProduct k, IsLocallyConstant π →
    π x = inertiaBasis k → π y = frobeniusBasis k →
    ∀ {V : Type} [AddCommGroup V], (∀ w : V, w + w + (w + w) = 0) →
    ∀ (q : Refinement V) (v : LocalValues k V) (b lam t : Bool) (u m l : V),
    v.Prescribed b lam t u m l → q.Q (v.J (frobeniusBasis k)) = 0 →
    ∀ ζ : Lˣ, IsPrimitiveRoot ζ.val 4 →
      let z := v.value q b
      let trivial := fun r : ℕ => ∃ c : D → Lˣ, IsLocallyConstant c ∧
        ∀ g h : D, (ζ ^ (z (π g) (π h)).val) ^ r = c g * (g.val • c h) / c (g * h)
      trivial 2 ∧ (trivial 1 ↔ b = false ∨
        2 * (q.B u (v.J (frobeniusBasis k)) + v.α (frobeniusBasis k)) = 0)

open B0198.RamifiedCharacters in
def UnitClassOfCoboundary : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (H : Subgroup Gal(L/F)) (ζ : Lˣ), IsPrimitiveRoot ζ.val 4 → ∀ u : H → R,
    (∀ g : H, g.val • ζ = ζ ^ (u g).val) → ∀ (z : H → H → R) (b : H → R), IsLocallyConstant b →
    (∀ g h, z g h = b g + u g * b h - b (g * h)) →
    ∃ c : H → Lˣ, IsLocallyConstant c ∧
      ∀ g h, ζ ^ (z g h).val = c g * (g.val • c h) / c (g * h)

def LocalEntries : Prop :=
  TwistedLocalCocycle ∧ TwistedLocalReplacement ∧ TwistedConstantLocalEntry ∧
    TwistedUnramifiedLocalEntry ∧ EndpointLocalClass ∧ UnitClassOfCoboundary

def UnramifiedLocalInterpolant : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (j : ℕ), 1 ≤ j →
  ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ D.S →
  ∀ {N ι : Type} [AddCommGroup N] [Finite N]
    (A : decomposition D.L (.inl p) →* AddMonoid.End N), IsLocallyConstant A →
    (∀ g : decomposition D.L (.inl p), g.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) →
      A g = 1) →
  ∀ (a : ι → SquareClass D.F) (s : ι → N →+ B0198.Moment.Residue D d.lattice (j + 3)),
    (∀ ε, Even (ord p (Quotient.out (a ε)))) →
    (∀ ε g x, s ε (A g x) = B0198.Moment.twistedAction D d.lattice (j + 3) (a ε) g.1 (s ε x)) →
  ∀ c : ι → decomposition D.L (.inl p) → B0198.Moment.Residue D d.lattice j,
    (∀ ε, c ε ∈ B0198.Moment.localAllowed d j (a ε) (.inl p)) →
  ∀ φ : decomposition D.L (.inl p), φ.1 = B0198.Moment.selPhi D.L p →
  ∀ T : N, (∀ ε, B0198.Moment.residueMap D d.lattice (j + 3) j (s ε T) = c ε φ) →
  ∃ C : decomposition D.L (.inl p) → N, IsLocallyConstant C ∧
    (∀ g h, C (g * h) = C g + A g (C h)) ∧ C φ = T ∧
    (∀ g : decomposition D.L (.inl p), g.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) →
      C g = 0) ∧
    ∀ ε, (fun g => s ε (C g)) ∈ B0198.Moment.localAllowed d (j + 3) (a ε) (.inl p) ∧
      ∀ g, B0198.Moment.residueMap D d.lattice (j + 3) j (s ε (C g)) = c ε g

def ConstantLocalInterpolant : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (j : ℕ), 1 ≤ j →
  ∀ (v : Place D.F) (a₀ : SquareClass D.F) {N ι : Type} [AddCommGroup N]
    (A : decomposition D.L v →* AddMonoid.End N) (a : ι → SquareClass D.F)
    (s : ι → N →+ B0198.Moment.Residue D d.lattice (j + 3))
    (e : B0198.Moment.Residue D d.lattice (j + 3) →+ N),
    (∀ ε, ∀ g : decomposition D.L v,
      quadraticCharacter D.L (a ε) g.1 = quadraticCharacter D.L a₀ g.1) →
    (∀ ε x, s ε (e x) = x) →
    (∀ g x, A g (e x) = e (B0198.Moment.twistedAction D d.lattice (j + 3) a₀ g.1 x)) →
  ∀ c ∈ B0198.Moment.localAllowed d j a₀ v,
  ∃ y ∈ B0198.Moment.localAllowed d (j + 3) a₀ v,
    (∀ g, B0198.Moment.residueMap D d.lattice (j + 3) j (y g) = c g) ∧
    IsLocallyConstant (fun g => e (y g)) ∧
    (∀ g h, e (y (g * h)) = e (y g) + A g (e (y h))) ∧
    ∀ ε, (fun g => s ε (e (y g))) ∈ B0198.Moment.localAllowed d (j + 3) (a ε) v ∧
      ∀ g, B0198.Moment.residueMap D d.lattice (j + 3) j (s ε (e (y g))) = c g

open B0198.RamifiedCharacters in
def EndpointLocalInterpolant : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (j : ℕ), 1 ≤ j →
  ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ D.S →
    (∀ g : decomposition D.L (.inl p), ∀ y ∈ B0198.Moment.Lat D d.lattice,
      D.ρ g.1 y - y ∈ B0198.Moment.scaled D d.lattice (j + 3)) →
  ∀ τ φ : decomposition D.L (.inl p), τ.1 = B0198.Moment.selTau D.L p →
    φ.1 = B0198.Moment.selPhi D.L p →
  ∀ {N ι : Type} [AddCommGroup N], (∀ z : N, (2 ^ (j + 3) : ℕ) • z = 0) →
  ∀ A : decomposition D.L (.inl p) →* AddMonoid.End N, IsLocallyConstant A →
    (∀ g, A g ^ (2 ^ (j + 3)) = 1) →
  ∀ σ : N →+ N, Function.Involutive σ → ∀ t : Bool,
    (∀ z, A τ z = -σ z) → (∀ z, A φ z = if t then σ z else z) →
  ∀ (sel : ι → Bool) (a : ι → SquareClass D.F)
    (s : ι → N →+ B0198.Moment.Residue D d.lattice (j + 3)),
    (∀ ε g x, s ε (A g x) = B0198.Moment.twistedAction D d.lattice (j + 3) (a ε) g.1 (s ε x)) →
    (∀ ε z, s ε (σ z) = if sel ε then s ε z else -s ε z) →
    (∀ ε, quadraticCharacter D.L (a ε) τ.1 = if sel ε then -1 else 1) →
    (∀ ε, quadraticCharacter D.L (a ε) φ.1 = if sel ε || !t then 1 else -1) →
    (∀ ε, sel ε = false → Even (ord p (Quotient.out (a ε)))) →
  ∀ c : ι → decomposition D.L (.inl p) → B0198.Moment.Residue D d.lattice j,
    (∀ ε, c ε ∈ B0198.Moment.localAllowed d j (a ε) (.inl p)) →
  ∀ Tτ Tφ : N, (∀ ε, B0198.Moment.residueMap D d.lattice (j + 3) j (s ε (Tτ + σ Tτ)) = c ε τ ∧
      B0198.Moment.residueMap D d.lattice (j + 3) j (s ε (Tφ - σ Tφ)) = c ε φ) →
  ∃ C : decomposition D.L (.inl p) → N, IsLocallyConstant C ∧
    (∀ g h, C (g * h) = C g + A g (C h)) ∧ C τ = Tτ + σ Tτ ∧ C φ = Tφ - σ Tφ ∧
    (∀ π : decomposition D.L (.inl p) →* InertiaProduct (j + 3), IsLocallyConstant π →
      π τ = inertiaBasis (j + 3) → π φ = frobeniusBasis (j + 3) →
      ∀ g h, π g = π h → C g = C h) ∧
    ∀ ε, (fun g => s ε (C g)) ∈ B0198.Moment.localAllowed d (j + 3) (a ε) (.inl p) ∧
      ∀ g, B0198.Moment.residueMap D d.lattice (j + 3) j (s ε (C g)) = c ε g

open B0198.RamifiedCharacters in
def UnramifiedLocalCoboundary : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F), (2 : 𝓞 F) ∉ p.asIdeal →
  ∀ (u : decomposition L (.inl p) → R)
    (z : decomposition L (.inl p) → decomposition L (.inl p) → R),
    IsLocallyConstant u → IsLocallyConstant (Function.uncurry z) →
    (∀ g h, u (g * h) = u g * u h) → (∀ g, 2 * u g = 2) →
    (∀ g i : decomposition L (.inl p), i.1 ∈ (primeAbove L p).inertia Gal(L/F) →
      u (g * i) = u g) →
    (∀ g h i : decomposition L (.inl p), i.1 ∈ (primeAbove L p).inertia Gal(L/F) →
      z (g * i) h = z g h ∧ z g (h * i) = z g h) →
    (∀ g h k, u g * z h k - z (g * h) k + z g (h * k) - z g h = 0) →
    ∃ b : decomposition L (.inl p) → R, IsLocallyConstant b ∧
      ∀ g h, z g h = b g + u g * b h - b (g * h)

def LocalInterpolants : Prop :=
  UnramifiedLocalInterpolant ∧ ConstantLocalInterpolant ∧ EndpointLocalInterpolant ∧
    UnramifiedLocalCoboundary

open B0198.RamifiedCharacters in
def UnramifiedFiniteLocalCoboundary : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (u : decomposition L (.inl p) → R)
    (z : decomposition L (.inl p) → decomposition L (.inl p) → R),
    IsLocallyConstant u → IsLocallyConstant (Function.uncurry z) →
    (∀ g h, u (g * h) = u g * u h) → (∀ g, 2 * u g = 2) →
    (∀ g i : decomposition L (.inl p), i.1 ∈ (primeAbove L p).inertia Gal(L/F) →
      u (g * i) = u g) →
    (∀ g h i : decomposition L (.inl p), i.1 ∈ (primeAbove L p).inertia Gal(L/F) →
      z (g * i) h = z g h ∧ z g (h * i) = z g h) →
    (∀ g h k, u g * z h k - z (g * h) k + z g (h * k) - z g h = 0) →
    ∃ b : decomposition L (.inl p) → R, IsLocallyConstant b ∧
      ∀ g h, z g h = b g + u g * b h - b (g * h)

abbrev Corner (k : ℕ) := (Fin k → Bool) × Bool × Bool

abbrev CubeGroup (k : ℕ) := (Fin k → ZMod 2) × ZMod 2 × ZMod 2

abbrev GroupRing (D : B0198.Moment.Datum) (T : Set (Space D.n)) (k n : ℕ) :=
  CubeGroup k → B0198.Moment.Residue D T n

abbrev LevelModule (D : B0198.Moment.Datum) (T : Set (Space D.n)) (k : ℕ) :=
  (Fin k → ZMod 2) → B0198.Moment.Residue D T 2

def cornerSign {k : ℕ} (ε : Corner k) (e : CubeGroup k) : ℤ :=
  if (∑ i, if ε.1 i then e.1 i else 0) + (if ε.2.1 then e.2.1 else 0) +
      (if ε.2.2 then e.2.2 else 0) = 0 then 1 else -1

noncomputable def specialization {D : B0198.Moment.Datum} {T : Set (Space D.n)} {k n : ℕ}
    (ε : Corner k) (x : GroupRing D T k n) : B0198.Moment.Residue D T n :=
  ∑ e, cornerSign ε e • x e

def differenceVector {G : Type} {k : ℕ} (η : Fin k → G → ZMod 2) (u a : G → ZMod 2) (g : G) :
    CubeGroup k :=
  (fun i => η i g, u g, a g)

noncomputable def groupRingAction {D : B0198.Moment.Datum} {T : Set (Space D.n)} {k n : ℕ}
    (a₀ : SquareClass D.F) (w : CubeGroup k) (g : Gal(D.L/D.F)) (x : GroupRing D T k n) :
    GroupRing D T k n :=
  fun e => B0198.Moment.twistedAction D T n a₀ g (x (e + w))

open B0198.RamifiedCharacters in
noncomputable def components {D : B0198.Moment.Datum} {T : Set (Space D.n)} {k n : ℕ}
    (x : GroupRing D T k n) : Coefficients (LevelModule D T k) :=
  (fun e => B0198.Moment.residueMap D T n 2 (x (e, 0, 0) + x (e, 1, 0) + x (e, 0, 1) + x (e, 1, 1)),
    fun e => B0198.Moment.residueMap D T n 2 (x (e, 1, 0) + x (e, 1, 1)),
    fun e => B0198.Moment.residueMap D T n 2 (x (e, 0, 1) + x (e, 1, 1)),
    fun e => B0198.Moment.residueMap D T n 2 (x (e, 1, 1)))

open B0198.RamifiedCharacters in
noncomputable def betaFour (D : B0198.Moment.Datum) (T : Set (Space D.n))
    (x y : B0198.Moment.Residue D T 2) : R :=
  Classical.epsilon fun b : R => ∃ x₁ y₁ : B0198.Moment.Lat D T,
    x = B0198.Moment.toResidue D T 2 x₁ ∧ y = B0198.Moment.toResidue D T 2 y₁ ∧
    ∃ t : ℤ_[2], (t : ℚ_[2]) = B0198.Moment.normalScale D T * D.β x₁ y₁ ∧
      b = ((PadicInt.toZModPow 2 t).val : R)

open B0198.RamifiedCharacters in
noncomputable def levelPairing (D : B0198.Moment.Datum) (T : Set (Space D.n)) {k : ℕ}
    (s t : LevelModule D T k) : R :=
  ∑ e, betaFour D T (s e) (t (e + 1))

open B0198.RamifiedCharacters in
noncomputable def levelQuadratic (D : B0198.Moment.Datum) (T : Set (Space D.n)) {k : ℕ}
    (s : LevelModule D T k) : R :=
  if h : 0 < k then
    ∑ e ∈ Finset.univ.filter (fun e : Fin k → ZMod 2 => e ⟨0, h⟩ = 0),
      betaFour D T (s e) (s (e + 1))
  else 0

noncomputable def levelAction (D : B0198.Moment.Datum) (T : Set (Space D.n)) {k : ℕ}
    (a₀ : SquareClass D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2) (g : Gal(D.L/D.F))
    (t : LevelModule D T k) : LevelModule D T k :=
  fun e => B0198.Moment.twistedAction D T 2 a₀ g (t (e + fun i => η i g))

open B0198.RamifiedCharacters in
noncomputable def levelCochain {D : B0198.Moment.Datum} {T : Set (Space D.n)} {k n : ℕ}
    {G : Type} [Group G] (q : Refinement (LevelModule D T k))
    (Tm : G → LevelModule D T k →+ LevelModule D T k)
    (u a α : G → ZMod 2) (C Cl : G → GroupRing D T k n) (g h : G) : R :=
  transportedCochain q Tm (fun g => (⟨decide (u g = 1), decide (a g = 1)⟩ : Bits))
    (fun g => components (C g)) (fun g => components (Cl g)) (fun g => ((α g).val : R)) g h

open B0198.RamifiedCharacters in
def IsLocalData {D : B0198.Moment.Datum} (d : B0198.Moment.LowDatum D) (k : ℕ) (v : Place D.F)
    (a₀ : SquareClass D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → B0198.Moment.PrefixRing D d.lattice k)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (B0198.Moment.PrefixRing D d.lattice k))
    (a : Corner k → SquareClass D.F)
    (c : Corner k → decomposition D.L v → B0198.Moment.Residue D d.lattice (k + 1))
    (C : decomposition D.L v → GroupRing D d.lattice k (k + 4)) : Prop :=
  (∀ i, IsLocallyConstant fun g : decomposition D.L v => η i g.1) ∧
  (IsLocallyConstant fun g : decomposition D.L v => f g.1) ∧
  (IsLocallyConstant fun g : decomposition D.L v => Z₁ g.1) ∧
  (IsLocallyConstant fun g : decomposition D.L v => Z₂ g.1) ∧
  (∀ (g h : decomposition D.L v) i, η i (g * h).1 = η i g.1 + η i h.1) ∧
  (∀ g h : decomposition D.L v,
    f (g * h).1 = f g.1 + B0198.Moment.prefixAction D d.lattice η g.1 (f h.1)) ∧
  (∀ g h : decomposition D.L v,
    Z₁ (g * h).1 = Z₁ g.1 + B0198.Moment.extensionAction d η f g.1 (Z₁ h.1)) ∧
  (∀ g h : decomposition D.L v,
    Z₂ (g * h).1 = Z₂ g.1 + B0198.Moment.extensionAction d η f g.1 (Z₂ h.1)) ∧
  (∀ ε, c ε ∈ B0198.Moment.localAllowed d (k + 1) (a ε) v) ∧
  (∀ ε (g : decomposition D.L v), ((quadraticCharacter D.L (a ε) g.1 : ℤˣ) : ℤ) =
    ((quadraticCharacter D.L a₀ g.1 : ℤˣ) : ℤ) *
      cornerSign ε (differenceVector η (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2) g.1)) ∧
  IsLocallyConstant C ∧
  (∀ ε g, B0198.Moment.residueMap D d.lattice (k + 4) (k + 1) (specialization ε (C g)) = c ε g) ∧
  (∀ g e, B0198.Moment.residueMap D d.lattice 2 1 ((components (C g)).1 e) = f g.1 e) ∧
  (∀ g e, B0198.Moment.residueMap D d.lattice 2 1 ((components (C g)).2.1 e) =
    (Z₁ g.1).2.1 e + (Z₁ g.1).2.2 • f g.1 e) ∧
  ∀ g e, B0198.Moment.residueMap D d.lattice 2 1 ((components (C g)).2.2.1 e) =
    (Z₂ g.1).2.1 e + (Z₂ g.1).2.2 • f g.1 e

def IsLocalInterpolant {D : B0198.Moment.Datum} (d : B0198.Moment.LowDatum D) (k : ℕ)
    (v : Place D.F) (a₀ : SquareClass D.F) (w : Gal(D.L/D.F) → CubeGroup k)
    (a : Corner k → SquareClass D.F)
    (c : Corner k → decomposition D.L v → B0198.Moment.Residue D d.lattice (k + 1))
    (Cl : decomposition D.L v → GroupRing D d.lattice k (k + 4)) : Prop :=
  IsLocallyConstant Cl ∧ (∀ g h, Cl (g * h) = Cl g + groupRingAction a₀ (w g.1) g.1 (Cl h)) ∧
  ∀ ε, (fun g => specialization ε (Cl g)) ∈ B0198.Moment.localAllowed d (k + 4) (a ε) v ∧
    ∀ g, B0198.Moment.residueMap D d.lattice (k + 4) (k + 1) (specialization ε (Cl g)) = c ε g

open B0198.RamifiedCharacters in
def IsLevelStructure {D : B0198.Moment.Datum} (T : Set (Space D.n)) {k : ℕ} (v : Place D.F)
    (a₀ : SquareClass D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (q : Refinement (LevelModule D T k))
    (Tm : decomposition D.L v → LevelModule D T k →+ LevelModule D T k) : Prop :=
  (∀ s t, q.B s t = levelPairing D T s t) ∧ (∀ s, q.Q s = levelQuadratic D T s) ∧
    ∀ g t, Tm g t = levelAction D T a₀ η g.1 t

noncomputable def unitCochain (D : B0198.Moment.Datum) (v : Place D.F)
    (z : decomposition D.L v → decomposition D.L v → B0198.RamifiedCharacters.R) :
    ((B0198.Cohomology.unitsModule D.F D.L).restrict (decomposition D.L v)).Two :=
  fun g h => Additive.ofMul (B0198.Moment.rootSystem D.L 2 ^ (z g h).val)

open B0198.RamifiedCharacters in
def ConstantLocalEntryAtLevel : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (k : ℕ), 7 ≤ k →
  ∀ (v : Place D.F) (a₀ : SquareClass D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → B0198.Moment.PrefixRing D d.lattice k)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (B0198.Moment.PrefixRing D d.lattice k))
    (a : Corner k → SquareClass D.F)
    (c : Corner k → decomposition D.L v → B0198.Moment.Residue D d.lattice (k + 1))
    (C : decomposition D.L v → GroupRing D d.lattice k (k + 4)),
    IsLocalData d k v a₀ η f Z₁ Z₂ a c C →
    (∀ g : decomposition D.L v, (∀ i, η i g.1 = 0) ∧ Z₁ g.1 = 0 ∧ Z₂ g.1 = 0) →
    (∀ ε ε' g, c ε g = c ε' g) →
  ∃ Cl, IsLocalInterpolant d k v a₀
      (differenceVector η (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2)) a c Cl ∧
    ∀ q Tm, IsLevelStructure d.lattice v a₀ η q Tm →
      let z := unitCochain D v
        (levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2)
          (fun g => (Z₁ g.1).1) C Cl)
      B0198.Cohomology.IsTwoCocycle z ∧ B0198.Cohomology.IsBoundary z

open B0198.RamifiedCharacters in
def UnramifiedLocalEntryAtLevel : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (k : ℕ), 7 ≤ k →
  ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ D.S →
  ∀ (a₀ : SquareClass D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → B0198.Moment.PrefixRing D d.lattice k)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (B0198.Moment.PrefixRing D d.lattice k))
    (a : Corner k → SquareClass D.F)
    (c : Corner k → decomposition D.L (.inl p) → B0198.Moment.Residue D d.lattice (k + 1))
    (C : decomposition D.L (.inl p) → GroupRing D d.lattice k (k + 4)),
    IsLocalData d k (.inl p) a₀ η f Z₁ Z₂ a c C →
    (∀ ε, Even (ord p (Quotient.out (a ε)))) →
    (∀ g i : decomposition D.L (.inl p), i.1 ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) →
      Z₁ (g * i).1 = Z₁ g.1 ∧ Z₁ (i * g).1 = Z₁ g.1 ∧ Z₂ (g * i).1 = Z₂ g.1 ∧
        Z₂ (i * g).1 = Z₂ g.1) →
    (∀ g h : decomposition D.L (.inl p), (∀ ε, c ε g = c ε h) → Z₁ g.1 = Z₁ h.1 →
      Z₂ g.1 = Z₂ h.1 → C g = C h) →
  ∃ Cl, IsLocalInterpolant d k (.inl p) a₀
      (differenceVector η (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2)) a c Cl ∧
    ∀ q Tm, IsLevelStructure d.lattice (.inl p) a₀ η q Tm →
      let z := unitCochain D (.inl p)
        (levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2)
          (fun g => (Z₁ g.1).1) C Cl)
      B0198.Cohomology.IsTwoCocycle z ∧ B0198.Cohomology.IsBoundary z

open B0198.RamifiedCharacters in
def PrefixPlaceEntry : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (k : ℕ), 7 ≤ k →
  ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ D.S →
    (∀ g : decomposition D.L (.inl p), ∀ y ∈ B0198.Moment.Lat D d.lattice,
      D.ρ g.1 y - y ∈ B0198.Moment.scaled D d.lattice (k + 4)) →
  ∀ τ φ : decomposition D.L (.inl p), τ.1 = B0198.Moment.selTau D.L p →
    φ.1 = B0198.Moment.selPhi D.L p →
  ∀ (i₀ : Fin k) (lam t : Bool) (a₀ : SquareClass D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → B0198.Moment.PrefixRing D d.lattice k)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (B0198.Moment.PrefixRing D d.lattice k))
    (a : Corner k → SquareClass D.F)
    (c : Corner k → decomposition D.L (.inl p) → B0198.Moment.Residue D d.lattice (k + 1))
    (C : decomposition D.L (.inl p) → GroupRing D d.lattice k (k + 4)),
    IsLocalData d k (.inl p) a₀ η f Z₁ Z₂ a c C →
    (∀ g : decomposition D.L (.inl p), ∀ i, i ≠ i₀ → η i g.1 = 0) →
    η i₀ τ.1 = 1 → η i₀ φ.1 = (if t then 1 else 0) →
    quadraticCharacter D.L a₀ τ.1 = (if lam then 1 else -1) →
    quadraticCharacter D.L a₀ φ.1 = (if lam && t then -1 else 1) →
    (∀ g : decomposition D.L (.inl p), Z₁ g.1 = 0 ∧ Z₂ g.1 = 0) →
    (∀ ε : Corner k, ε.1 i₀ ≠ lam → Even (ord p (Quotient.out (a ε)))) →
    (∃ w : B0198.Moment.Lat D d.lattice, ∀ ε : Corner k, ε.1 i₀ = lam →
      c ε τ = B0198.Moment.toResidue D d.lattice (k + 1) (2 • w)) →
    (∀ ε : Corner k, ε.1 i₀ = lam → c ε φ = 0) →
  ∃ Cl, IsLocalInterpolant d k (.inl p) a₀
      (differenceVector η (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2)) a c Cl ∧
    ∀ q Tm, IsLevelStructure d.lattice (.inl p) a₀ η q Tm →
      let z := unitCochain D (.inl p)
        (levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2)
          (fun g => (Z₁ g.1).1) C Cl)
      B0198.Cohomology.IsTwoCocycle z ∧ B0198.Cohomology.IsBoundary z

open B0198.RamifiedCharacters in
def EndpointEntry : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (k : ℕ), 7 ≤ k →
  ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ D.S →
    (∀ g : decomposition D.L (.inl p), ∀ y ∈ B0198.Moment.Lat D d.lattice,
      D.ρ g.1 y - y ∈ B0198.Moment.scaled D d.lattice (k + 4)) →
  ∀ τ φ : decomposition D.L (.inl p), τ.1 = B0198.Moment.selTau D.L p →
    φ.1 = B0198.Moment.selPhi D.L p →
  ∀ (b lam t : Bool) (s : B0198.Moment.Residue D d.lattice 1) (a₀ : SquareClass D.F)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → B0198.Moment.PrefixRing D d.lattice k)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (B0198.Moment.PrefixRing D d.lattice k))
    (a : Corner k → SquareClass D.F)
    (c : Corner k → decomposition D.L (.inl p) → B0198.Moment.Residue D d.lattice (k + 1))
    (C : decomposition D.L (.inl p) → GroupRing D d.lattice k (k + 4)),
    IsLocalData d k (.inl p) a₀ η f Z₁ Z₂ a c C →
    let Z := if b then Z₂ else Z₁
    let Z' := if b then Z₁ else Z₂
    let sel := fun ε : Corner k => decide ((if b then ε.2.2 else ε.2.1) = lam)
    (∀ g : decomposition D.L (.inl p), (∀ i, η i g.1 = 0) ∧ (Z' g.1).2.2 = 0) →
    (Z τ.1).2.2 = 1 → (Z φ.1).2.2 = (if t then 1 else 0) → Z' τ.1 = 0 →
    (Z τ.1).2.1 = Pi.single 0 s → f τ.1 = 0 → f φ.1 = 0 →
    quadraticCharacter D.L a₀ τ.1 = (if lam then 1 else -1) →
    quadraticCharacter D.L a₀ φ.1 = (if lam && t then -1 else 1) →
    (∀ ε, sel ε = false → Even (ord p (Quotient.out (a ε)))) →
    (∃ w : B0198.Moment.Lat D d.lattice, B0198.Moment.toResidue D d.lattice 1 w = s ∧
      ∀ ε, sel ε = true → c ε τ = B0198.Moment.toResidue D d.lattice (k + 1) (2 • w)) →
    (∀ ε, sel ε = true → c ε φ = 0) →
  ∃ Cl, IsLocalInterpolant d k (.inl p) a₀
      (differenceVector η (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2)) a c Cl ∧
    ∀ q Tm, IsLevelStructure d.lattice (.inl p) a₀ η q Tm →
      let z := unitCochain D (.inl p)
        (levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2)
          (fun g => (Z₁ g.1).1) C Cl)
      B0198.Cohomology.IsTwoCocycle z ∧ B0198.Cohomology.IsBoundary (2 • z) ∧
        (B0198.Cohomology.IsBoundary z ↔ b = false ∨
          (Z₁ φ.1).1 + B0198.Moment.prefixPairing D d.lattice (Z₁ φ.1).2.1 (Pi.single 0 s) = 0)

def LocalEntriesAtLevel : Prop :=
  ConstantLocalEntryAtLevel ∧ UnramifiedLocalEntryAtLevel ∧ PrefixPlaceEntry ∧ EndpointEntry

open B0198.RamifiedCharacters in
def LevelStructures : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (k : ℕ), 1 ≤ k →
    (∃ q : Refinement (LevelModule D d.lattice k), (∀ s t, q.B s t = levelPairing D d.lattice s t) ∧
      ∀ s, q.Q s = levelQuadratic D d.lattice s) ∧
    ∀ (a₀ : SquareClass D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2) (g : Gal(D.L/D.F)),
      ∃ m : LevelModule D d.lattice k →+ LevelModule D d.lattice k,
        ∀ t, m t = levelAction D d.lattice a₀ η g t

open B0198.RamifiedCharacters in
def PrefixPlaceEntryFrobenius : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (k : ℕ), 7 ≤ k →
  ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ D.S →
    (∀ g : decomposition D.L (.inl p), ∀ y ∈ B0198.Moment.Lat D d.lattice,
      D.ρ g.1 y - y ∈ B0198.Moment.scaled D d.lattice (k + 4)) →
  ∀ τ φ : decomposition D.L (.inl p), τ.1 = B0198.Moment.selTau D.L p →
    (φ.1 = B0198.Moment.selPhi D.L p ∨
      φ.1 = B0198.Moment.selPhi D.L p * B0198.Moment.selTau D.L p) →
  ∀ (i₀ : Fin k) (lam t : Bool) (a₀ : SquareClass D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → B0198.Moment.PrefixRing D d.lattice k)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (B0198.Moment.PrefixRing D d.lattice k))
    (a : Corner k → SquareClass D.F)
    (c : Corner k → decomposition D.L (.inl p) → B0198.Moment.Residue D d.lattice (k + 1))
    (C : decomposition D.L (.inl p) → GroupRing D d.lattice k (k + 4)),
    IsLocalData d k (.inl p) a₀ η f Z₁ Z₂ a c C →
    (∀ g : decomposition D.L (.inl p), ∀ i, i ≠ i₀ → η i g.1 = 0) →
    η i₀ τ.1 = 1 → η i₀ φ.1 = (if t then 1 else 0) →
    quadraticCharacter D.L a₀ τ.1 = (if lam then 1 else -1) →
    quadraticCharacter D.L a₀ φ.1 = (if lam && t then -1 else 1) →
    (∀ g : decomposition D.L (.inl p), Z₁ g.1 = 0 ∧ Z₂ g.1 = 0) →
    (∀ ε : Corner k, ε.1 i₀ ≠ lam → Even (ord p (Quotient.out (a ε)))) →
    (∃ w : B0198.Moment.Lat D d.lattice, ∀ ε : Corner k, ε.1 i₀ = lam →
      c ε τ = B0198.Moment.toResidue D d.lattice (k + 1) (2 • w)) →
    (∀ ε : Corner k, ε.1 i₀ = lam → c ε φ = 0) →
  ∃ Cl, IsLocalInterpolant d k (.inl p) a₀
      (differenceVector η (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2)) a c Cl ∧
    ∀ q Tm, IsLevelStructure d.lattice (.inl p) a₀ η q Tm →
      let z := unitCochain D (.inl p)
        (levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2)
          (fun g => (Z₁ g.1).1) C Cl)
      B0198.Cohomology.IsTwoCocycle z ∧ B0198.Cohomology.IsBoundary z

open B0198.RamifiedCharacters in
def EndpointEntryFrobenius : Prop :=
  ∀ (D : B0198.Moment.Datum) (d : B0198.Moment.LowDatum D) (k : ℕ), 7 ≤ k →
  ∀ p : PrimeIdeal D.F, (2 : 𝓞 D.F) ∉ p.asIdeal → p ∉ D.S →
    (∀ g : decomposition D.L (.inl p), ∀ y ∈ B0198.Moment.Lat D d.lattice,
      D.ρ g.1 y - y ∈ B0198.Moment.scaled D d.lattice (k + 4)) →
  ∀ τ φ : decomposition D.L (.inl p), τ.1 = B0198.Moment.selTau D.L p →
    (φ.1 = B0198.Moment.selPhi D.L p ∨
      φ.1 = B0198.Moment.selPhi D.L p * B0198.Moment.selTau D.L p) →
  ∀ (b lam t : Bool) (s : B0198.Moment.Residue D d.lattice 1) (a₀ : SquareClass D.F)
    (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → B0198.Moment.PrefixRing D d.lattice k)
    (Z₁ Z₂ : Gal(D.L/D.F) → Extension (B0198.Moment.PrefixRing D d.lattice k))
    (a : Corner k → SquareClass D.F)
    (c : Corner k → decomposition D.L (.inl p) → B0198.Moment.Residue D d.lattice (k + 1))
    (C : decomposition D.L (.inl p) → GroupRing D d.lattice k (k + 4)),
    IsLocalData d k (.inl p) a₀ η f Z₁ Z₂ a c C →
    let Z := if b then Z₂ else Z₁
    let Z' := if b then Z₁ else Z₂
    let sel := fun ε : Corner k => decide ((if b then ε.2.2 else ε.2.1) = lam)
    (∀ g : decomposition D.L (.inl p), (∀ i, η i g.1 = 0) ∧ (Z' g.1).2.2 = 0) →
    (Z τ.1).2.2 = 1 → (Z φ.1).2.2 = (if t then 1 else 0) → Z' τ.1 = 0 →
    (Z τ.1).2.1 = Pi.single 0 s → f τ.1 = 0 → f φ.1 = 0 →
    quadraticCharacter D.L a₀ τ.1 = (if lam then 1 else -1) →
    quadraticCharacter D.L a₀ φ.1 = (if lam && t then -1 else 1) →
    (∀ ε, sel ε = false → Even (ord p (Quotient.out (a ε)))) →
    (∃ w : B0198.Moment.Lat D d.lattice, B0198.Moment.toResidue D d.lattice 1 w = s ∧
      ∀ ε, sel ε = true → c ε τ = B0198.Moment.toResidue D d.lattice (k + 1) (2 • w)) →
    (∀ ε, sel ε = true → c ε φ = 0) →
  ∃ Cl, IsLocalInterpolant d k (.inl p) a₀
      (differenceVector η (fun g => (Z₁ g).2.2) (fun g => (Z₂ g).2.2)) a c Cl ∧
    ∀ q Tm, IsLevelStructure d.lattice (.inl p) a₀ η q Tm →
      let z := unitCochain D (.inl p)
        (levelCochain q Tm (fun g => (Z₁ g.1).2.2) (fun g => (Z₂ g.1).2.2)
          (fun g => (Z₁ g.1).1) C Cl)
      B0198.Cohomology.IsTwoCocycle z ∧ B0198.Cohomology.IsBoundary (2 • z) ∧
        (B0198.Cohomology.IsBoundary z ↔ b = false ∨
          (Z₁ φ.1).1 + B0198.Moment.prefixPairing D d.lattice (Z₁ φ.1).2.1 (Pi.single 0 s) = 0)

def LocalEntriesAtLevelFrobenius : Prop :=
  ConstantLocalEntryAtLevel ∧ UnramifiedLocalEntryAtLevel ∧ PrefixPlaceEntryFrobenius ∧
    EndpointEntryFrobenius

end B0198.Moment.Local
