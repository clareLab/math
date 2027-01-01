module

public import B0198.Statements.Main

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField Filter Topology

structure LatticeTheorems (𝒜 : RealizationClass) (w : RootNumbers) : Prop
    extends ExternalTheorems 𝒜 w where
  /-- The Tate module is a Galois-stable lattice of rank 2 dim A: Milne, Abelian Varieties
  (v2.00, 2008), I, Proposition 10.5 and Remark 7.3. -/
  torsion : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, Torsion A

def LocalFamilyMass : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (PrimeIdeal F))
    (Ω : Set (LocalClasses S)), Ω.Nonempty →
    PositiveLowerDensity (localFamily S Ω) ∧ ∀ P : LocalClasses S → Prop,
      Tendsto (mass (localFamily S Ω) fun a => P (localize S a)) atTop
        (𝓝 (localProbability S Ω P))

def EllipticMinimalRankOfFullSpan : Prop :=
  ∀ (𝒜 : RealizationClass) (w : RootNumbers), LatticeTheorems 𝒜 w →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (E : WeierstrassCurve F) [E.IsElliptic] (U : Set (SquareClass F)), PositiveLowerDensity U →
    (HasFullSpan L E → Vanishes U (fun a => rank (quadraticTwist E a) - 1) ∧
      ∀ A ∈ 𝒜 F L, Realizes A E → Vanishes U fun a => A.selmerCorank a - 1) ∧
    (ComplexMultiplication E → Vanishes U (fun a => rank (quadraticTwist E a)) ∧
      (ComplexMultiplicationFieldAtTwo E → ∀ A ∈ 𝒜 F L, Realizes A E →
        Vanishes U A.selmerCorank))

def ComplexMultiplicationRanks : Prop :=
  ∀ (𝒜 : RealizationClass) (w : RootNumbers), ExternalTheorems 𝒜 w →
  ∀ (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
    (U : Set (SquareClass F)), ComplexMultiplication E → PositiveLowerDensity U →
    Tendsto (mass U fun a => rank (quadraticTwist E a) = 0) atTop (𝓝 1) ∧
      Vanishes U fun a => rank (quadraticTwist E a)

def SelmerCoranks : Prop :=
  ∀ (𝒜 : RealizationClass) (w : RootNumbers), LatticeTheorems 𝒜 w →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (E : WeierstrassCurve F) [E.IsElliptic] (U : Set (SquareClass F)), HasFullSpan L E →
    PositiveLowerDensity U → ∀ A ∈ 𝒜 F L, Realizes A E →
    Tendsto (mass U fun a => A.selmerCorank a ≤ 1) atTop (𝓝 1) ∧
      Vanishes U fun a => A.selmerCorank a - 1

def GaussianCurve : Prop :=
  ∀ (𝒜 : RealizationClass) (w : RootNumbers), ExternalTheorems 𝒜 w →
  ∀ (L : Type) [Field L] [Algebra (CyclotomicField 4 ℚ) L] [IsAlgClosure (CyclotomicField 4 ℚ) L]
    (U : Set (SquareClass (CyclotomicField 4 ℚ))), PositiveLowerDensity U →
    let E : WeierstrassCurve (CyclotomicField 4 ℚ) := ⟨0, 0, 0, -1, 0⟩
    Vanishes U (fun a => rank (quadraticTwist E a)) ∧
      ∀ A ∈ 𝒜 (CyclotomicField 4 ℚ) L, Realizes A E → Vanishes U A.selmerCorank

end B0198.Twists

namespace B0198.Criteria

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

abbrev PruferGroup := ℚ_[2] ⧸ (PadicInt.subring 2).toAddSubgroup

def corank (M : Type) [AddCommGroup M] : ℕ :=
  sSup {r | ∃ f : (Fin r → PruferGroup) →+ M, Function.Injective f}

section QuotientCohomology

variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℚ_[2] V]

def quotientCocycles (ρ : G → V →ₗ[ℚ_[2]] V) (T : AddSubgroup V) : AddSubgroup (G → V) where
  carrier := {u | IsLocallyConstant (fun g => (u g : V ⧸ T)) ∧
    ∀ g h, u (g * h) - u g - ρ g (u h) ∈ T}
  add_mem' := by
    rintro u w ⟨hu, eu⟩ ⟨hw, ew⟩
    refine ⟨?_, fun g h => ?_⟩
    · convert hu.add hw using 1
      funext g
      simp
    · have := T.add_mem (eu g h) (ew g h)
      convert this using 1
      simp only [Pi.add_apply, map_add]
      abel
  zero_mem' := ⟨by
    convert IsLocallyConstant.const (0 : V ⧸ T) using 1
    funext g
    simp, by simp⟩
  neg_mem' := by
    rintro u ⟨hu, eu⟩
    refine ⟨?_, fun g h => ?_⟩
    · convert hu.neg using 1
      funext g
      simp
    · have := T.neg_mem (eu g h)
      convert this using 1
      simp only [Pi.neg_apply, map_neg]
      abel

def quotientCoboundaries (ρ : G → V →ₗ[ℚ_[2]] V) (T : AddSubgroup V) :
    AddSubgroup (G → V) where
  carrier := {u | ∃ x, ∀ g, u g - (ρ g x - x) ∈ T}
  add_mem' := by
    rintro u w ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, fun g => ?_⟩
    have := T.add_mem (hx g) (hy g)
    convert this using 1
    simp only [Pi.add_apply, map_add]
    abel
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro u ⟨x, hx⟩
    refine ⟨-x, fun g => ?_⟩
    have := T.neg_mem (hx g)
    convert this using 1
    simp only [Pi.neg_apply, map_neg]
    abel

end QuotientCohomology

section PrimarySelmer

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

open scoped Classical in
def primarySelmerCocycles (A : AbelianRealization F L) (a : SquareClass F) :
    AddSubgroup (Gal(L/F) → Space (2 * A.dimension)) where
  carrier := {u | u ∈ quotientCocycles (twist A.rep (quadraticCharacter L a)) A.lattice ∧
    ∀ v : Place F, ∃ w : cocycles (localTwist L A.rep v
      ((quadraticCharacter L a).comp (decomposition L v).subtype)),
      Submodule.Quotient.mk w ∈ (if IsOld A.badPrimes v then A.localKummer v _ else ⊥) ∧
      ∃ x, ∀ d : decomposition L v,
        u d - w.1 d - (twist A.rep (quadraticCharacter L a) d x - x) ∈ A.lattice}
  add_mem' := by
    rintro u u' ⟨hu, eu⟩ ⟨hu', eu'⟩
    refine ⟨add_mem hu hu', fun v => ?_⟩
    obtain ⟨w, hw, x, hx⟩ := eu v
    obtain ⟨w', hw', x', hx'⟩ := eu' v
    refine ⟨w + w', by simpa using add_mem hw hw', x + x', fun d => ?_⟩
    have := A.lattice.add_mem (hx d) (hx' d)
    convert this using 1
    simp only [Pi.add_apply, Submodule.coe_add, map_add]
    abel
  zero_mem' := ⟨zero_mem _, fun v => ⟨0, by simp, 0, by simp⟩⟩
  neg_mem' := by
    rintro u ⟨hu, eu⟩
    refine ⟨neg_mem hu, fun v => ?_⟩
    obtain ⟨w, hw, x, hx⟩ := eu v
    refine ⟨-w, by simpa using neg_mem hw, -x, fun d => ?_⟩
    have := A.lattice.neg_mem (hx d)
    convert this using 1
    simp only [Pi.neg_apply, Submodule.coe_neg, map_neg]
    abel

abbrev primarySelmer (A : AbelianRealization F L) (a : SquareClass F) :=
  ↥(primarySelmerCocycles A a) ⧸ (quotientCoboundaries (twist A.rep (quadraticCharacter L a))
    A.lattice).addSubgroupOf (primarySelmerCocycles A a)

end PrimarySelmer

def splitCubic (F : Type) [Field F] (a b : ℚ) : WeierstrassCurve F :=
  ⟨0, -((a + b : ℚ) : F), 0, ((a * b : ℚ) : F), 0⟩

def IndependentSquareClasses {n : ℕ} (d : Fin n → ℚ) : Prop :=
  ∀ J : Finset (Fin n), J.Nonempty → ¬ IsSquare (∏ i ∈ J, d i)

def ResidualSymmetricImage : Prop :=
  ∀ (𝒜 : RealizationClass) (w : RootNumbers), LatticeTheorems 𝒜 w →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (E : WeierstrassCurve F) [E.IsElliptic] (U : Set (SquareClass F)), PositiveLowerDensity U →
    (∀ f : torsion L E 1 ≃+ torsion L E 1, ∃ σ : Gal(L/F), ∀ P, torsionAction L E 1 σ P = f P) →
    (∀ (k : ℕ) (f : torsion L E k →+ torsion L E k),
      f ∈ AddSubgroup.closure (Set.range (torsionAction L E k))) ∧
    Vanishes U (fun a => rank (quadraticTwist E a) - 1) ∧
    ∀ A ∈ 𝒜 F L, Realizes A E →
      Tendsto (mass U fun a => A.selmerCorank a ≤ 1) atTop (𝓝 1) ∧
        Vanishes U fun a => A.selmerCorank a - 1

def CubeRootCurve : Prop :=
  ∀ (𝒜 : RealizationClass) (w : RootNumbers), LatticeTheorems 𝒜 w →
  ∀ (L : Type) [Field L] [Algebra ℚ L] [IsAlgClosure ℚ L] (U : Set (SquareClass ℚ)),
    PositiveLowerDensity U →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, -2⟩
    (∀ f : torsion L E 1 ≃+ torsion L E 1, ∃ σ : Gal(L/ℚ), ∀ P, torsionAction L E 1 σ P = f P) ∧
    (∀ (k : ℕ) (f : torsion L E k →+ torsion L E k),
      f ∈ AddSubgroup.closure (Set.range (torsionAction L E k))) ∧
    Vanishes U (fun a => rank (quadraticTwist E a) - 1) ∧
    ∀ A ∈ 𝒜 ℚ L, Realizes A E →
      Tendsto (mass U fun a => A.selmerCorank a ≤ 1) atTop (𝓝 1) ∧
        Vanishes U fun a => A.selmerCorank a - 1

def SelmerCorankComparison : Prop :=
  ∀ (𝒜 : RealizationClass) (w : RootNumbers), LatticeTheorems 𝒜 w →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L],
  ∀ A ∈ 𝒜 F L, (∀ (a : SquareClass F) (v : Place F), FiniteDimensional ℚ_[2]
      (A.localKummer v ((quadraticCharacter L a).comp (decomposition L v).subtype))) →
    ∀ a, A.selmerCorank a = corank (primarySelmer A a)

def ComplexMultiplicationRanksOfRealizations : Prop :=
  ∀ (𝒜 : RealizationClass), RealizationHypotheses 𝒜 →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (E : WeierstrassCurve F) [E.IsElliptic] (U : Set (SquareClass F)), PositiveLowerDensity U →
    ComplexMultiplication E → Vanishes U (fun a => rank (quadraticTwist E a)) ∧
      (ComplexMultiplicationFieldAtTwo E → ∀ A ∈ 𝒜 F L, Realizes A E →
        Vanishes U A.selmerCorank)

def SplitCubicCurves : Prop :=
  ∀ (𝒜 : RealizationClass) (w : RootNumbers), LatticeTheorems 𝒜 w →
  ∀ a b : ℚ, IndependentSquareClasses ![-1, a, b, b - a] →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (U : Set (SquareClass F)), PositiveLowerDensity U →
    let E := splitCubic F a b
    E.IsElliptic ∧ HasFullSpan L E ∧ Vanishes U (fun c => rank (quadraticTwist E c) - 1) ∧
    ∀ A ∈ 𝒜 F L, Realizes A E →
      Tendsto (mass U fun c => A.selmerCorank c ≤ 1) atTop (𝓝 1) ∧
        Vanishes U fun c => A.selmerCorank c - 1

def CurveThreeFive : Prop :=
  ∀ (𝒜 : RealizationClass) (w : RootNumbers), LatticeTheorems 𝒜 w →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (U : Set (SquareClass F)), PositiveLowerDensity U →
    let E := splitCubic F 3 5
    E.IsElliptic ∧ HasFullSpan L E ∧ Vanishes U (fun c => rank (quadraticTwist E c) - 1) ∧
    ∀ A ∈ 𝒜 F L, Realizes A E →
      Tendsto (mass U fun c => A.selmerCorank c ≤ 1) atTop (𝓝 1) ∧
        Vanishes U fun c => A.selmerCorank c - 1

end B0198.Criteria
