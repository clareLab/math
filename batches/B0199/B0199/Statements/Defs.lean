module

public import B0198.Statements.Main
public import B0198.Arithmetic.Defs
public import B0198.Cohomology.Defs
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.RootsOfUnity.Basic

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

section Vocabulary

variable (p : ℕ) [Fact p.Prime]

abbrev SpaceP (n : ℕ) := Fin n → ℚ_[p]

abbrev PChar (F L : Type) [Field F] [Field L] [Algebra F L] :=
  {χ : Gal(L/F) →* Multiplicative (ZMod p) // IsLocallyConstant χ}

def twistP {G : Type} [Group G] {n : ℕ} (ρ : G → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n)
    (Z : Module.End ℚ_[p] (SpaceP p n)) (χ : G → Multiplicative (ZMod p)) (g : G) :
    SpaceP p n →ₗ[ℚ_[p]] SpaceP p n :=
  Z ^ (Multiplicative.toAdd (χ g)).val * ρ g

section Cohomology

variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℚ_[p] V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V]

def cocyclesP (ρ : G → V →ₗ[ℚ_[p]] V) : Submodule ℚ_[p] (G → V) where
  carrier := {u | Continuous u ∧ ∀ g h, u (g * h) = u g + ρ g (u h)}
  add_mem' := by
    rintro u w ⟨hu, eu⟩ ⟨hw, ew⟩
    refine ⟨hu.add hw, fun g h => ?_⟩
    simp only [Pi.add_apply, eu, ew, map_add]
    abel
  zero_mem' := ⟨continuous_const, by simp⟩
  smul_mem' := by
    rintro c u ⟨hu, eu⟩
    refine ⟨hu.const_smul c, fun g h => ?_⟩
    simp only [Pi.smul_apply, eu, map_smul, smul_add]

def coboundariesP (ρ : G → V →ₗ[ℚ_[p]] V) : Submodule ℚ_[p] (G → V) where
  carrier := {u | ∃ x, ∀ g, u g = ρ g x - x}
  add_mem' := by
    rintro u w ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, fun g => ?_⟩
    simp only [Pi.add_apply, hx, hy, map_add]
    abel
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c u ⟨x, hx⟩
    refine ⟨c • x, fun g => ?_⟩
    simp only [Pi.smul_apply, hx, map_smul, smul_sub]

abbrev H1P (ρ : G → V →ₗ[ℚ_[p]] V) :=
  cocyclesP p ρ ⧸ (coboundariesP p ρ).comap (cocyclesP p ρ).subtype

def restrictionP (H : Subgroup G) (ρ : G → V →ₗ[ℚ_[p]] V) (σ : H → V →ₗ[ℚ_[p]] V)
    (hσ : ∀ h, σ h = ρ h) : cocyclesP p ρ →ₗ[ℚ_[p]] cocyclesP p σ where
  toFun u := ⟨fun h => u.1 h, u.2.1.comp continuous_subtype_val, fun g h => by
    rw [hσ]
    exact u.2.2 g h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictionH1P (H : Subgroup G) (ρ : G → V →ₗ[ℚ_[p]] V) (σ : H → V →ₗ[ℚ_[p]] V)
    (hσ : ∀ h, σ h = ρ h) : H1P p ρ →ₗ[ℚ_[p]] H1P p σ :=
  Submodule.mapQ _ _ (restrictionP p H ρ σ hσ) (by
    intro u hu
    obtain ⟨x, hx⟩ := hu
    exact ⟨x, fun g => by
      rw [hσ]
      exact hx g⟩)

end Cohomology

section Selmer

variable {F : Type} [Field F] [NumberField F] (L : Type) [Field L] [Algebra F L]
  [IsAlgClosure F L] {n : ℕ}

def localTwistP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (v : Place F)
    (ψ : decomposition L v →* Multiplicative (ZMod p)) :
    decomposition L v → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n :=
  twistP p (fun d => ρ d) Z ψ

abbrev LocalConditionsP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) :=
  ∀ (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p)),
    Submodule ℚ_[p] (H1P p (localTwistP p L ρ Z v ψ))

open scoped Classical in
def selmerP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (χ : PChar p F L) :
    Submodule ℚ_[p] (H1P p (twistP p ρ Z χ.1)) :=
  ⨅ v : Place F, Submodule.comap
    (restrictionH1P p (decomposition L v) (twistP p ρ Z χ.1)
      (localTwistP p L ρ Z v (χ.1.comp (decomposition L v).subtype)) (fun _ => rfl))
    (if IsOld S v then C v _ else ⊥)

def selmerRankP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (χ : PChar p F L) : ℕ :=
  Module.finrank ℚ_[p] (selmerP p L ρ Z S C χ)

def IsGeneratingP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (χ : PChar p F L) : Prop :=
  ∃ u : cocyclesP p (twistP p ρ Z χ.1), Submodule.Quotient.mk u ∈ selmerP p L ρ Z S C χ ∧
    ∀ e : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n, (∀ g x, e (ρ g x) = ρ g (e x)) →
      (∀ x, e (Z x) = Z (e x)) → e * e = e → e ≠ 0 →
      ¬ ∃ x, ∀ g, e (u.1 g) = twistP p ρ Z χ.1 g x - x

def SemisimpleP {G : Type} [Group G] (ρ : Representation ℚ_[p] G (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) : Prop :=
  ∀ W : Submodule ℚ_[p] (SpaceP p n), (∀ g, ∀ x ∈ W, ρ g x ∈ W) → (∀ x ∈ W, Z x ∈ W) →
    ∃ W' : Submodule ℚ_[p] (SpaceP p n), IsCompl W W' ∧ (∀ g, ∀ x ∈ W', ρ g x ∈ W') ∧
      ∀ x ∈ W', Z x ∈ W'

def UnramifiedOutsideP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (S : Finset (PrimeIdeal F)) : Prop :=
  ∀ q : PrimeIdeal F, q ∉ S → ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver q.asIdeal →
    ∀ g ∈ P.inertia Gal(L/F), ρ g = 1

def NoRootFrobenius (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F)) : Prop :=
  ∀ q : PrimeIdeal F, q ∉ S → ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver q.asIdeal →
    ∀ φ : Gal(L/F), IsFrobenius L q P φ → ∀ (i : ℕ) x, ρ φ x = (Z ^ i) x → x = 0

def StableP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (C : LocalConditionsP p L ρ Z) : Prop :=
  ∀ e : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n, (∀ g x, e (ρ g x) = ρ g (e x)) →
    (∀ x, e (Z x) = Z (e x)) →
    ∀ (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p))
      (u w : cocyclesP p (localTwistP p L ρ Z v ψ)), (∀ d, w.1 d = e (u.1 d)) →
      Submodule.Quotient.mk u ∈ C v ψ → Submodule.Quotient.mk w ∈ C v ψ

def cyclotomicP (g : Gal(L/F)) : ℤ_[p] :=
  (cyclotomicCharacter L p g.toRingEquiv : ℤ_[p])

def IsCyclotomicP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)) : Prop :=
  ∀ g x y, β (ρ g x) (ρ g y) = (cyclotomicP p L g : ℚ_[p]) * β x y

def IsStableLatticeP {G : Type} [Group G] (ρ : Representation ℚ_[p] G (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (T : Set (SpaceP p n)) : Prop :=
  (∃ M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n, T = M '' {x | ∀ i, ‖x i‖ ≤ 1}) ∧
    (∀ g, ∀ x ∈ T, ρ g x ∈ T) ∧ ∀ x ∈ T, Z x ∈ T

def reductionP (k : ℕ) (q : ℚ_[p]) : ZMod (p ^ k) :=
  if h : ‖q‖ ≤ 1 then PadicInt.toZModPow k ⟨q, h⟩ else 0

def IsotropicP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)) : Prop :=
  ∃ T : Set (SpaceP p n), IsStableLatticeP p ρ Z T ∧ ∃ c : ℚ_[p], c ≠ 0 ∧
    (∀ x ∈ T, ∀ y ∈ T, ‖c * β x y‖ ≤ 1) ∧
    ∀ v : Place F, IsOld S v → ∀ (ψ : decomposition L v →* Multiplicative (ZMod p))
      (u w : cocyclesP p (localTwistP p L ρ Z v ψ)), (∀ d, u.1 d ∈ T) → (∀ d, w.1 d ∈ T) →
      Submodule.Quotient.mk u ∈ C v ψ → Submodule.Quotient.mk w ∈ C v ψ →
      ∀ k : ℕ, 0 < k → ∃ b : decomposition L v → ZMod (p ^ k), IsLocallyConstant b ∧
        ∀ g h, reductionP p k (c * β (u.1 g) (localTwistP p L ρ Z v ψ g (w.1 h))) =
          b g + PadicInt.toZModPow k (cyclotomicP p L g.val) * b h - b (g * h)

end Selmer

section Family

variable {F : Type} [Field F] [NumberField F] (L : Type) [Field L] [Algebra F L]

def ramifiedAt (χ : PChar p F L) (q : PrimeIdeal F) : Prop :=
  ∃ g ∈ (primeAbove L q).inertia Gal(L/F), χ.1 g ≠ 1

def supportSet (S : Finset (PrimeIdeal F)) (χ : PChar p F L) : Set (PrimeIdeal F) :=
  {q | q ∉ S ∧ ramifiedAt p L χ q}

def supportNorm (S : Finset (PrimeIdeal F)) (χ : PChar p F L) : ℝ :=
  ∏ᶠ q ∈ supportSet p L S χ, primeNorm q

def charSample (S : Finset (PrimeIdeal F)) (H : ℝ) : Set (PChar p F L) :=
  {χ | χ.1 ≠ 1 ∧ supportNorm p L S χ ≤ H}

variable (F) in
def kappa : ℝ :=
  ((p : ℝ) - 1) / Module.finrank F (IntermediateField.adjoin F {x : L | x ^ p = 1})

variable (F) in
def scale (H : ℝ) : ℝ := H * Real.log H ^ (kappa p F L - 1)

end Family

end Vocabulary

section CoreInputs

variable (p : ℕ) [Fact p.Prime]

def muAction (K L : Type) [Field K] [Field L] [Algebra K L] (g : Gal(L/K)) :
    Additive (rootsOfUnity p L) →+ Additive (rootsOfUnity p L) :=
  MonoidHom.toAdditive (restrictRootsOfUnity g p)

instance muDistribMulAction (K L : Type) [Field K] [Field L] [Algebra K L] :
    DistribMulAction Gal(L/K) (Additive (rootsOfUnity p L)) where
  smul g a := muAction p K L g a
  one_smul a := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    rfl
  mul_smul g h a := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    rfl
  smul_zero g := map_zero (muAction p K L g)
  smul_add g := map_add (muAction p K L g)

omit [Fact p.Prime] in
theorem muAction_val (K L : Type) [Field K] [Field L] [Algebra K L] (g : Gal(L/K))
    (a : Additive (rootsOfUnity p L)) :
    (((g • a).toMul : L ˣ) : L) = g ((a.toMul : Lˣ) : L) :=
  rfl

omit [Fact p.Prime] in
theorem muAction_locallyConstant (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (a : Additive (rootsOfUnity p L)) :
    IsLocallyConstant (fun g : Gal(L/K) => g • a) := by
  set x : L := ((a.toMul : Lˣ) : L)
  have hx : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional hx
  have hopen := (IntermediateField.adjoin K {x}).fixingSubgroup_isOpen
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun h => g * h) '' ((IntermediateField.adjoin K {x}).fixingSubgroup : Set _),
    ?_, hopen.leftCoset g, ⟨1, one_mem _, mul_one g⟩⟩
  rintro _ ⟨h, hh, rfl⟩
  have hfix : h x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hh x
    (IntermediateField.mem_adjoin_simple_self K x)
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg ⊢
  rw [← hg]
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change g (h x) = g x
  rw [hfix]

def muModule (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    B0198.Cohomology.DiscreteModule where
  G := Gal(L/K)
  A := Additive (rootsOfUnity p L)
  orbit := muAction_locallyConstant p K L

def kummerCocycle (K L : Type) [Field K] [Field L] [Algebra K L] (π : K) :
    Gal(L/K) → Additive (rootsOfUnity p L) :=
  fun g => Classical.epsilon fun a : Additive (rootsOfUnity p L) =>
    ∃ r : L, r ^ p = algebraMap K L π ∧ r ≠ 0 ∧ g r = ((a.toMul : Lˣ) : L) * r

def cupKummer (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosure K L] (v : Place K) (x : decomposition L v → ZMod p) (π : K) :
    ((muModule p K L).restrict (decomposition L v)).Two :=
  fun g h => (x g).val • kummerCocycle p K L π h.1

def localDegree (K : Type) [Field K] [NumberField K] (w : PrimeIdeal K) : ℕ :=
  Ideal.ramificationIdx w.asIdeal ℤ * Ideal.inertiaDeg w.asIdeal ℤ

open scoped Classical in
def CoreInputs : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L],
  ∃ inv : ∀ v : Place K, ((muModule p K L).restrict (decomposition L v)).Two →+ ZMod p,
    (∀ v (b : ((muModule p K L).restrict (decomposition L v)).One), IsLocallyConstant b →
      inv v (((muModule p K L).restrict (decomposition L v)).d₁ b) = 0) ∧
    (∀ ω : (muModule p K L).Two, (muModule p K L).Continuous₂ ω → (muModule p K L).d₂ ω = 0 →
      {v : Place K | inv v (fun g h => ω g.1 h.1) ≠ 0}.Finite ∧
        ∑ᶠ v : Place K, inv v (fun g h => ω g.1 h.1) = 0) ∧
    (∃ c : (ZMod p)ˣ, ∀ (q : PrimeIdeal K)
        (x : decomposition L (.inl q) →* Multiplicative (ZMod p)) (π : Kˣ)
        (φ : decomposition L (.inl q)),
      (p : 𝓞 K) ∉ q.asIdeal → Ideal.absNorm q.asIdeal ≡ 1 [MOD p] → IsLocallyConstant x →
      (∀ g : decomposition L (.inl q), g.1 ∈ (primeAbove L q).inertia Gal(L/K) → x g = 1) →
      ord q π = 1 →
      IsFrobenius L q (primeAbove L q) φ.1 →
      inv (.inl q) (cupKummer p K L (.inl q) (fun g => Multiplicative.toAdd (x g)) (π : K)) =
        (c : ZMod p) * Multiplicative.toAdd (x φ)) ∧
    (∀ w : PrimeIdeal K, (∃ ζ : K, IsPrimitiveRoot ζ p) →
      (∀ a : decomposition L (.inl w) →* Multiplicative (ZMod p), IsLocallyConstant a →
        (∀ b : decomposition L (.inl w) →* rootsOfUnity p L, IsLocallyConstant b →
          inv (.inl w) (fun g h => (Multiplicative.toAdd (a g)).val • Additive.ofMul (b h)) = 0) →
        a = 1) ∧
      (∀ b : decomposition L (.inl w) →* rootsOfUnity p L, IsLocallyConstant b →
        (∀ a : decomposition L (.inl w) →* Multiplicative (ZMod p), IsLocallyConstant a →
          inv (.inl w) (fun g h => (Multiplicative.toAdd (a g)).val • Additive.ofMul (b h)) = 0) →
        b = 1) ∧
      Nat.card {a : decomposition L (.inl w) →* Multiplicative (ZMod p) // IsLocallyConstant a} =
        p ^ (2 + if (p : 𝓞 K) ∈ w.asIdeal then localDegree K w else 0))

end CoreInputs

end B0199.Cyclic

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

section Fields

variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] (L : Type) [Field L]
  [Algebra F L]

def fieldOf (χ : PChar p F L) : IntermediateField F L :=
  IntermediateField.fixedField χ.1.ker

open scoped Classical in
def discAbs (B : IntermediateField F L) : ℝ :=
  if _ : FiniteDimensional F B then
    letI := NumberField.of_module_finite F B
    absoluteDiscriminant B
  else 0

def discSample (X : ℝ) : Set (PChar p F L) :=
  {χ | χ.1 ≠ 1 ∧ discAbs L (fieldOf p L χ) ≤ X}

def massIn (s : ℝ → Set (PChar p F L)) (U : Set (PChar p F L)) (P : PChar p F L → Prop)
    (X : ℝ) : ℝ :=
  ({χ | χ ∈ s X ∧ χ ∈ U ∧ P χ}.ncard : ℝ) / ({χ | χ ∈ s X ∧ χ ∈ U}.ncard : ℝ)

def PositiveLowerDensityP (s : ℝ → Set (PChar p F L)) (U : Set (PChar p F L)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop, c ≤ massIn p L s Set.univ (· ∈ U) X

variable (F) in
def cyclicFields (X : ℝ) : Set (IntermediateField F L) :=
  {B | FiniteDimensional F B ∧ IsGalois F B ∧ Module.finrank F B = p ∧ discAbs L B ≤ X}

variable (F) in
def fieldMass (P : IntermediateField F L → Prop) (X : ℝ) : ℝ :=
  ({B | B ∈ cyclicFields p F L X ∧ P B}.ncard : ℝ) / ((cyclicFields p F L X).ncard : ℝ)

variable (F) in
def fieldAverage (f : IntermediateField F L → ℝ) (X : ℝ) : ℝ :=
  (∑ᶠ B ∈ cyclicFields p F L X, f B) / ((cyclicFields p F L X).ncard : ℝ)

end Fields

def BrauerInjectivityP : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (c : (B0198.Cohomology.unitsModule K L).Two),
    (B0198.Cohomology.unitsModule K L).Continuous₂ c →
    (B0198.Cohomology.unitsModule K L).d₂ c = 0 →
    (∀ v : Place K, ∃ b : ((B0198.Cohomology.unitsModule K L).restrict
        (decomposition L v)).One, IsLocallyConstant b ∧
      ((B0198.Cohomology.unitsModule K L).restrict (decomposition L v)).d₁ b =
        fun g h => c g.1 h.1) →
    ∃ b : (B0198.Cohomology.unitsModule K L).One, IsLocallyConstant b ∧
      (B0198.Cohomology.unitsModule K L).d₁ b = c

end B0199.Cyclic
