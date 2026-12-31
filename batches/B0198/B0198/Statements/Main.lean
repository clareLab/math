module

public import B0198.Arithmetic.Defs
public import B0198.Sums.Defs
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField Filter Topology
open scoped Pointwise

section Counting

variable {F : Type} [Field F] [NumberField F]

def sample (U : Set (SquareClass F)) (X : ℕ) : Set (SquareClass F) :=
  {a | a ∈ U ∧ discriminantNorm a ≤ X}

def average (U : Set (SquareClass F)) (f : SquareClass F → ℝ) (X : ℕ) : ℝ :=
  (∑ᶠ a ∈ sample U X, f a) / Nat.card (sample U X)

def mass (U : Set (SquareClass F)) (P : SquareClass F → Prop) (X : ℕ) : ℝ :=
  average U (fun a => B0198.Sums.indicator (P a)) X

def moment (U : Set (SquareClass F)) (r : SquareClass F → ℕ) (h X : ℕ) : ℝ :=
  average U (fun a => (r a : ℝ) ^ h) X

def Vanishes (U : Set (SquareClass F)) (r : SquareClass F → ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → Tendsto (moment U r h) atTop (𝓝 0)

def PositiveLowerDensity (U : Set (SquareClass F)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop, c ≤ mass Set.univ (· ∈ U) X

def localFamily (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) :
    Set (SquareClass F) :=
  {a | localize S a ∈ Ω}

def localProbability (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S))
    (P : LocalClasses S → Prop) : ℝ :=
  (∑ᶠ ξ ∈ Ω ∩ {ξ | P ξ}, localWeight S ξ) / ∑ᶠ ξ ∈ Ω, localWeight S ξ

end Counting

section Characters

variable {F : Type} [Field F] (L : Type) [Field L] [Algebra F L]

def squareRoot (a : SquareClass F) : L :=
  Classical.epsilon fun t : L => t ^ 2 = algebraMap F L (Quotient.out a).val

theorem squareRoot_sq [IsAlgClosure F L] (a : SquareClass F) :
    squareRoot L a ^ 2 = algebraMap F L (Quotient.out a).val := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed (R := F)
  exact Classical.epsilon_spec (p := fun t : L => t ^ 2 = algebraMap F L (Quotient.out a).val)
    (IsAlgClosed.exists_pow_nat_eq _ two_pos)

theorem squareRoot_ne_zero [IsAlgClosure F L] (a : SquareClass F) : squareRoot L a ≠ 0 := by
  intro h
  have e := squareRoot_sq L a
  rw [h, zero_pow two_ne_zero] at e
  exact (Units.ne_zero (Quotient.out a))
    ((algebraMap F L).injective (e.symm.trans (map_zero _).symm))

theorem squareRoot_conj [IsAlgClosure F L] (a : SquareClass F) (σ : Gal(L/F)) :
    σ (squareRoot L a) = squareRoot L a ∨ σ (squareRoot L a) = -squareRoot L a := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, squareRoot_sq, AlgEquiv.commutes]

theorem squareRoot_ne_neg [CharZero F] [IsAlgClosure F L] (a : SquareClass F) :
    squareRoot L a ≠ -squareRoot L a := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  intro h
  have h2 : (2 : L) * squareRoot L a = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact two_ne_zero h3
  · exact squareRoot_ne_zero L a h3

open scoped Classical in
def quadraticCharacter [CharZero F] [IsAlgClosure F L] (a : SquareClass F) :
    Gal(L/F) →* ℤˣ where
  toFun σ := if σ (squareRoot L a) = squareRoot L a then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hn := squareRoot_ne_neg L a
    change (if (σ * τ) (squareRoot L a) = squareRoot L a then (1 : ℤˣ) else -1) =
      (if σ (squareRoot L a) = squareRoot L a then 1 else -1) *
        (if τ (squareRoot L a) = squareRoot L a then 1 else -1)
    rcases squareRoot_conj L a τ with h | h <;> rcases squareRoot_conj L a σ with k | k <;>
      simp [AlgEquiv.mul_apply, h, k, hn.symm]

end Characters

section Places

variable {F : Type} [Field F] [NumberField F] (L : Type) [Field L] [Algebra F L]

def primeAbove (p : PrimeIdeal F) : Ideal (𝓞 L) :=
  Classical.epsilon fun P : Ideal (𝓞 L) => P.IsPrime ∧ P.LiesOver p.asIdeal

def embeddingAbove (v : InfinitePlace F) : Option (L →+* ℂ) :=
  Classical.epsilon fun ι : Option (L →+* ℂ) =>
    ∃ j, ι = some j ∧ InfinitePlace.mk (j.comp (algebraMap F L)) = v

def infiniteDecomposition (ι : L →+* ℂ) : Subgroup Gal(L/F) where
  carrier := {g | ∀ x, ‖ι (g x)‖ = ‖ι x‖}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro g h hg hh x
    change ‖ι (g (h x))‖ = ‖ι x‖
    rw [hg, hh]
  inv_mem' := by
    intro g hg x
    change ‖ι (g.symm x)‖ = ‖ι x‖
    rw [← hg (g.symm x), AlgEquiv.apply_symm_apply]

def decomposition : Place F → Subgroup Gal(L/F)
  | .inl p => MulAction.stabilizer Gal(L/F) (primeAbove L p)
  | .inr v => (embeddingAbove L v).elim ⊤ (infiniteDecomposition L)

def IsOld (S : Finset (PrimeIdeal F)) : Place F → Prop
  | .inl p => p ∈ S
  | .inr _ => True

def IsFrobenius (p : PrimeIdeal F) (P : Ideal (𝓞 L)) (φ : Gal(L/F)) : Prop :=
  ∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P

def cyclotomic (g : Gal(L/F)) : ℤ_[2] :=
  (cyclotomicCharacter L 2 g.toRingEquiv : ℤ_[2])

end Places

section Cohomology

variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℚ_[2] V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[2] V]

def twist (ρ : G → V →ₗ[ℚ_[2]] V) (χ : G → ℤˣ) (g : G) : V →ₗ[ℚ_[2]] V :=
  ((χ g : ℤ) : ℚ_[2]) • ρ g

def cocycles (ρ : G → V →ₗ[ℚ_[2]] V) : Submodule ℚ_[2] (G → V) where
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

def coboundaries (ρ : G → V →ₗ[ℚ_[2]] V) : Submodule ℚ_[2] (G → V) where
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

abbrev H1 (ρ : G → V →ₗ[ℚ_[2]] V) :=
  cocycles ρ ⧸ (coboundaries ρ).comap (cocycles ρ).subtype

def restriction (H : Subgroup G) (ρ : G → V →ₗ[ℚ_[2]] V) (σ : H → V →ₗ[ℚ_[2]] V)
    (hσ : ∀ h, σ h = ρ h) : cocycles ρ →ₗ[ℚ_[2]] cocycles σ where
  toFun u := ⟨fun h => u.1 h, u.2.1.comp continuous_subtype_val, fun g h => by
    rw [hσ]
    exact u.2.2 g h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictionH1 (H : Subgroup G) (ρ : G → V →ₗ[ℚ_[2]] V) (σ : H → V →ₗ[ℚ_[2]] V)
    (hσ : ∀ h, σ h = ρ h) : H1 ρ →ₗ[ℚ_[2]] H1 σ :=
  Submodule.mapQ _ _ (restriction H ρ σ hσ) (by
    intro u hu
    obtain ⟨x, hx⟩ := hu
    exact ⟨x, fun g => by
      rw [hσ]
      exact hx g⟩)

end Cohomology

section Selmer

variable {F : Type} [Field F] [NumberField F] (L : Type) [Field L] [Algebra F L]
  [IsAlgClosure F L] {n : ℕ}

abbrev Space (n : ℕ) := Fin n → ℚ_[2]

def localTwist (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (v : Place F)
    (ψ : decomposition L v →* ℤˣ) : decomposition L v → Space n →ₗ[ℚ_[2]] Space n :=
  twist (fun d => ρ d) ψ

abbrev LocalConditions (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) :=
  ∀ (v : Place F) (ψ : decomposition L v →* ℤˣ), Submodule ℚ_[2] (H1 (localTwist L ρ v ψ))

open scoped Classical in
def selmer (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditions L ρ) (a : SquareClass F) :
    Submodule ℚ_[2] (H1 (twist ρ (quadraticCharacter L a))) :=
  ⨅ v : Place F, Submodule.comap
    (restrictionH1 (decomposition L v) (twist ρ (quadraticCharacter L a))
      (localTwist L ρ v ((quadraticCharacter L a).comp (decomposition L v).subtype))
      (fun _ => rfl))
    (if IsOld S v then C v _ else ⊥)

def selmerRank (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditions L ρ) (a : SquareClass F) : ℕ :=
  Module.finrank ℚ_[2] (selmer L ρ S C a)

def IsGenerating (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditions L ρ) (a : SquareClass F) : Prop :=
  ∃ u : cocycles (twist ρ (quadraticCharacter L a)),
    Submodule.Quotient.mk u ∈ selmer L ρ S C a ∧
    ∀ e : Space n →ₗ[ℚ_[2]] Space n, (∀ g x, e (ρ g x) = ρ g (e x)) → e * e = e → e ≠ 0 →
      ¬ ∃ x, ∀ g, e (u.1 g) = twist ρ (quadraticCharacter L a) g x - x

def Semisimple {G : Type} [Group G] (ρ : Representation ℚ_[2] G (Space n)) : Prop :=
  ∀ W : Submodule ℚ_[2] (Space n), (∀ g, ∀ x ∈ W, ρ g x ∈ W) →
    ∃ W' : Submodule ℚ_[2] (Space n), IsCompl W W' ∧ ∀ g, ∀ x ∈ W', ρ g x ∈ W'

def UnramifiedOutside (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (S : Finset (PrimeIdeal F)) : Prop :=
  ∀ p : PrimeIdeal F, p ∉ S → ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p.asIdeal →
    ∀ g ∈ P.inertia Gal(L/F), ρ g = 1

def NoFrobeniusSigns (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (S : Finset (PrimeIdeal F)) : Prop :=
  ∀ p : PrimeIdeal F, p ∉ S → ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p.asIdeal →
    ∀ φ : Gal(L/F), IsFrobenius L p P φ → ∀ x, (ρ φ x = x ∨ ρ φ x = -x) → x = 0

def Stable (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (C : LocalConditions L ρ) : Prop :=
  ∀ e : Space n ≃ₗ[ℚ_[2]] Space n, (∀ g x, e (ρ g x) = ρ g (e x)) →
    ∀ (v : Place F) (ψ : decomposition L v →* ℤˣ) (u w : cocycles (localTwist L ρ v ψ)),
      (∀ d, w.1 d = e (u.1 d)) →
      Submodule.Quotient.mk u ∈ C v ψ → Submodule.Quotient.mk w ∈ C v ψ

def IsCyclotomic (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (β : LinearMap.BilinForm ℚ_[2] (Space n)) : Prop :=
  ∀ g x y, β (ρ g x) (ρ g y) = (cyclotomic L g : ℚ_[2]) * β x y

def integralPoints (n : ℕ) : Set (Space n) := {x | ∀ i, ‖x i‖ ≤ 1}

def IsStableLattice {G : Type} [Group G] (ρ : Representation ℚ_[2] G (Space n))
    (T : Set (Space n)) : Prop :=
  (∃ M : Space n ≃ₗ[ℚ_[2]] Space n, T = M '' integralPoints n) ∧ ∀ g, ∀ x ∈ T, ρ g x ∈ T

def reduction (k : ℕ) (q : ℚ_[2]) : ZMod (2 ^ k) :=
  if h : ‖q‖ ≤ 1 then PadicInt.toZModPow k ⟨q, h⟩ else 0

def Isotropic (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditions L ρ) (β : LinearMap.BilinForm ℚ_[2] (Space n)) : Prop :=
  ∃ T : Set (Space n), IsStableLattice ρ T ∧ ∃ c : ℚ_[2], c ≠ 0 ∧
    (∀ x ∈ T, ∀ y ∈ T, ‖c * β x y‖ ≤ 1) ∧
    ∀ v : Place F, IsOld S v → ∀ (ψ : decomposition L v →* ℤˣ)
      (u w : cocycles (localTwist L ρ v ψ)), (∀ d, u.1 d ∈ T) → (∀ d, w.1 d ∈ T) →
      Submodule.Quotient.mk u ∈ C v ψ → Submodule.Quotient.mk w ∈ C v ψ →
      ∀ k : ℕ, 0 < k → ∃ b : decomposition L v → ZMod (2 ^ k), IsLocallyConstant b ∧
        ∀ g h, reduction k (c * β (u.1 g) (localTwist L ρ v ψ g (w.1 h))) =
          b g + PadicInt.toZModPow k (cyclotomic L g.val) * b h - b (g * h)

end Selmer

end B0198.Twists

namespace B0198.Statements

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

open scoped Classical in
/-- R0540 Generating Selmer classes: let F be a number field with algebraic closure L, G = Gal(L/F)
  and V = ℚ₂ⁿ a continuous semisimple G-module unramified outside a finite set S of primes
  containing those above 2, with no Frobenius eigenvalue ±1 outside S. For each place v and
  homomorphism ψ : G_v → {±1} on its decomposition group choose an Aut_G(V)-stable subspace of
  H¹(G_v, V ⊗ ψ); use these conditions at S and infinity and zero elsewhere. Suppose a nonzero
  symmetric G-equivariant bilinear form V × V → ℚ₂(1) admits a nonzero rescaling integral on a
  G-stable lattice T such that at S and infinity, for every ψ, any two T-valued cocycles
  representing allowed classes have zero cup product under the rescaled form in H²(G_v, μ_{2^k}) for
  every integer k ≥ 1. Then each quadratic twist has finite Selmer dimension r over ℚ₂, and for
  every integer h ≥ 0 the mean over quadratic characters of relative discriminant norm at most X of
  (1 + r)^h, counted as zero unless some Selmer class is killed by no nonzero idempotent in
  End_G(V), tends to zero. -/
def GeneratingClasses : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditions L ρ) (β : LinearMap.BilinForm ℚ_[2] (Space n)),
    Continuous (fun p : Gal(L/F) × Space n => ρ p.1 p.2) →
    (∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) →
    Semisimple ρ → UnramifiedOutside L ρ S → NoFrobeniusSigns L ρ S → Stable L ρ C →
    β ≠ 0 → (∀ x y, β x y = β y x) → IsCyclotomic L ρ β → Isotropic L ρ S C β →
    (∀ a, FiniteDimensional ℚ_[2] (selmer L ρ S C a)) ∧
    ∀ h : ℕ, Tendsto (average Set.univ fun a =>
      if IsGenerating L ρ S C a then (1 + (selmerRank L ρ S C a : ℝ)) ^ h else 0)
      atTop (𝓝 0)

end B0198.Statements

namespace B0198.Twists

open B0198.Arithmetic NumberField Filter Topology TensorProduct
open scoped Pointwise Classical

section Realization

variable (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

structure AbelianRealization where
  dimension : ℕ
  rep : Representation ℚ_[2] Gal(L/F) (Space (2 * dimension))
  lattice : AddSubgroup (Space (2 * dimension))
  badPrimes : Finset (PrimeIdeal F)
  Endomorphisms : Type
  [divisionRing : DivisionRing Endomorphisms]
  [algebra : Algebra ℚ Endomorphisms]
  endAction : Endomorphisms →+* Module.End ℚ_[2] (Space (2 * dimension))
  rosati : Endomorphisms → Endomorphisms
  weil : LinearMap.BilinForm ℚ_[2] (Space (2 * dimension))
  Points : SquareClass F → Type
  [addCommGroup : ∀ a, AddCommGroup (Points a)]
  [rational : ∀ a, Module ℚ (Points a)]
  [module : ∀ a, Module Endomorphisms (Points a)]
  [tower : ∀ a, IsScalarTower ℚ Endomorphisms (Points a)]
  kummer : ∀ a, Points a →+ H1 (twist rep (quadraticCharacter L a))
  localKummer : LocalConditions L rep

attribute [instance] AbelianRealization.divisionRing AbelianRealization.algebra
  AbelianRealization.addCommGroup AbelianRealization.rational AbelianRealization.module
  AbelianRealization.tower

abbrev RealizationClass :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L],
    Set (AbelianRealization F L)

variable {F L}

def AbelianRealization.rankOver (A : AbelianRealization F L) (a : SquareClass F) : ℕ :=
  Module.finrank A.Endomorphisms (A.Points a)

def IsTotallyRealField (D : Type) [DivisionRing D] : Prop :=
  (∀ x y : D, x * y = y * x) ∧ ∀ f : D →+* ℂ, ∀ x, (f x).im = 0

open scoped Classical in
def AbelianRealization.minimalRank (A : AbelianRealization F L) : ℕ :=
  if IsTotallyRealField A.Endomorphisms then 1 else 0

def AbelianRealization.selmerCorank (A : AbelianRealization F L) (a : SquareClass F) : ℕ :=
  selmerRank L A.rep A.badPrimes A.localKummer a

def Equivariance (A : AbelianRealization F L) : Prop :=
  ∀ u g, A.endAction u * A.rep g = A.rep g * A.endAction u

def Faltings (A : AbelianRealization F L) : Prop :=
  Semisimple A.rep ∧
  (∀ f : Module.End ℚ_[2] (Space (2 * A.dimension)), (∀ g, f * A.rep g = A.rep g * f) →
    f ∈ Submodule.span ℚ_[2] (Set.range A.endAction)) ∧
  ∀ (k : ℕ) (u : Fin k → A.Endomorphisms), LinearIndependent ℚ u →
    LinearIndependent ℚ_[2] fun i => A.endAction (u i)

def MordellWeil (A : AbelianRealization F L) : Prop :=
  ∀ a, FiniteDimensional ℚ (A.Points a)

def Polarisation (A : AbelianRealization F L) : Prop :=
  (∀ x, A.weil x x = 0) ∧ (∀ x, (∀ y, A.weil x y = 0) → x = 0) ∧
  IsCyclotomic L A.rep A.weil ∧ (∀ x ∈ A.lattice, ∀ y ∈ A.lattice, ‖A.weil x y‖ ≤ 1) ∧
  ∀ u x y, A.weil (A.endAction u x) y = A.weil x (A.endAction (A.rosati u) y)

def RosatiPositive (A : AbelianRealization F L) : Prop :=
  ∀ u : A.Endomorphisms, u ≠ 0 →
    0 < LinearMap.trace ℚ A.Endomorphisms (LinearMap.mulLeft ℚ (u * A.rosati u))

def NeronOggShafarevich (A : AbelianRealization F L) : Prop :=
  (∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ A.badPrimes) ∧
    UnramifiedOutside L A.rep A.badPrimes

def WeilBound (A : AbelianRealization F L) : Prop :=
  ∀ p : PrimeIdeal F, p ∉ A.badPrimes → ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p.asIdeal →
    ∀ φ : Gal(L/F), IsFrobenius L p P φ → ∃ f : Polynomial ℤ,
      LinearMap.charpoly (A.rep φ) = f.map (Int.castRingHom ℚ_[2]) ∧
      ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, ‖z‖ = Real.sqrt (Ideal.absNorm p.asIdeal)

def Torsion (A : AbelianRealization F L) : Prop :=
  IsStableLattice A.rep (A.lattice : Set (Space (2 * A.dimension)))

def KummerIsotropy (A : AbelianRealization F L) : Prop :=
  Isotropic L A.rep A.badPrimes A.localKummer A.weil

def KummerDescent (A : AbelianRealization F L) : Prop :=
  (∀ a P, A.kummer a P ∈ selmer L A.rep A.badPrimes A.localKummer a) ∧
  (∀ a (k : ℕ) (P : Fin k → A.Points a), LinearIndependent ℚ P →
    LinearIndependent ℚ_[2] fun i => A.kummer a (P i)) ∧
  (∀ a (u : A.Endomorphisms) (P : A.Points a)
    (z z' : cocycles (twist A.rep (quadraticCharacter L a))),
    Submodule.Quotient.mk z = A.kummer a P → (∀ g, z'.1 g = A.endAction u (z.1 g)) →
      Submodule.Quotient.mk z' = A.kummer a (u • P)) ∧
  ∀ (u : A.Endomorphisms) (v : Place F) (ψ : decomposition L v →* ℤˣ)
    (z z' : cocycles (localTwist L A.rep v ψ)), (∀ d, z'.1 d = A.endAction u (z.1 d)) →
    Submodule.Quotient.mk z ∈ A.localKummer v ψ → Submodule.Quotient.mk z' ∈ A.localKummer v ψ

end Realization

section Elliptic

variable {F : Type} [Field F]

def quadraticTwist (E : WeierstrassCurve F) (a : SquareClass F) : WeierstrassCurve F :=
  ⟨0, (Quotient.out a).val * E.b₂ / 4, 0, (Quotient.out a).val ^ 2 * E.b₄ / 2,
    (Quotient.out a).val ^ 3 * E.b₆ / 4⟩

def rank (E : WeierstrassCurve F) : ℕ := Module.finrank ℚ (ℚ ⊗[ℤ] E.toAffine.Point)

variable (L : Type) [Field L] [Algebra F L]

abbrev geometricPoints (E : WeierstrassCurve F) := (E.baseChange L).toAffine.Point

def galoisAction (E : WeierstrassCurve F) (σ : Gal(L/F)) :
    geometricPoints L E →+ geometricPoints L E :=
  WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom

def torsion (E : WeierstrassCurve F) (k : ℕ) : AddSubgroup (geometricPoints L E) where
  carrier := {P | 2 ^ k • P = 0}
  add_mem' {P Q} hP hQ := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, hP, hQ, add_zero]
  zero_mem' := smul_zero _
  neg_mem' {P} hP := by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, hP, neg_zero]

def torsionAction (E : WeierstrassCurve F) (k : ℕ) (σ : Gal(L/F)) :
    torsion L E k →+ torsion L E k where
  toFun P := ⟨galoisAction L E σ P, by
    have h : 2 ^ k • P.1 = 0 := P.2
    change 2 ^ k • galoisAction L E σ P.1 = 0
    rw [← map_nsmul, h, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ _ _)

def HasFullSpan (E : WeierstrassCurve F) : Prop :=
  ∃ m : ℕ, ∀ (k : ℕ) (f : torsion L E k →+ torsion L E k),
    2 ^ m • f ∈ AddSubgroup.closure (Set.range (torsionAction L E k))

structure PointEndomorphism (E : WeierstrassCurve F) where
  map : ∀ (K : Type) [Field K] [Algebra F K],
    (E.baseChange K).toAffine.Point →+ (E.baseChange K).toAffine.Point
  natural : ∀ (K M : Type) [Field K] [Field M] [Algebra F K] [Algebra F M] (f : K →ₐ[F] M)
    (P : (E.baseChange K).toAffine.Point),
    WeierstrassCurve.Affine.Point.map (W' := E) f (map K P) =
      map M (WeierstrassCurve.Affine.Point.map (W' := E) f P)

def HasComplexMultiplication (E : WeierstrassCurve F) (t n : ℤ) : Prop :=
  t ^ 2 < 4 * n ∧ ∃ φ : PointEndomorphism E, ∀ (K : Type) [Field K] [Algebra F K]
    (P : (E.baseChange K).toAffine.Point), φ.map K (φ.map K P) = t • φ.map K P - n • P

def ComplexMultiplication (E : WeierstrassCurve F) : Prop :=
  ∃ t n : ℤ, HasComplexMultiplication E t n

def ComplexMultiplicationFieldAtTwo (E : WeierstrassCurve F) : Prop :=
  ∃ t n : ℤ, HasComplexMultiplication E t n ∧ ¬ IsSquare ((t ^ 2 - 4 * n : ℤ) : ℚ_[2])

variable {L} [NumberField F] [IsAlgClosure F L]

def Realizes (A : AbelianRealization F L) (E : WeierstrassCurve F) : Prop :=
  A.dimension = 1 ∧
  (∀ a, Nonempty (A.Points a ≃ₗ[ℚ] ℚ ⊗[ℤ] (quadraticTwist E a).toAffine.Point)) ∧
  ∀ k : ℕ, ∃ π : A.lattice →+ torsion L E k, Function.Surjective π ∧
    (∀ x, π x = 0 ↔ ∃ y : A.lattice, x = 2 ^ k • y) ∧
    ∀ (σ : Gal(L/F)) (x : A.lattice) (h : A.rep σ x.1 ∈ A.lattice),
      π ⟨A.rep σ x.1, h⟩ = torsionAction L E k σ (π x)

end Elliptic

section Sha

variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L] (C : WeierstrassCurve K)

def discreteCocycles : AddSubgroup (Gal(L/K) → geometricPoints L C) where
  carrier := {z | IsLocallyConstant z ∧ ∀ g h, z (g * h) = z g + galoisAction L C g (z h)}
  add_mem' := by
    rintro z w ⟨hz, ez⟩ ⟨hw, ew⟩
    refine ⟨hz.add hw, fun g h => ?_⟩
    simp only [Pi.add_apply, ez, ew, map_add]
    abel
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp⟩
  neg_mem' := by
    rintro z ⟨hz, ez⟩
    refine ⟨hz.neg, fun g h => ?_⟩
    simp only [Pi.neg_apply, ez, map_neg]
    abel

def discreteCoboundaries : AddSubgroup (discreteCocycles L C) where
  carrier := {z | ∃ P, ∀ g, z.1 g = galoisAction L C g P - P}
  add_mem' := by
    rintro z w ⟨P, hP⟩ ⟨Q, hQ⟩
    refine ⟨P + Q, fun g => ?_⟩
    change z.1 g + w.1 g = _
    rw [hP, hQ, map_add]
    abel
  zero_mem' := ⟨0, fun g => by simp⟩
  neg_mem' := by
    rintro z ⟨P, hP⟩
    refine ⟨-P, fun g => ?_⟩
    change -z.1 g = _
    rw [hP, map_neg]
    abel

abbrev galoisH1 := discreteCocycles L C ⧸ discreteCoboundaries L C

def LocallyTrivial (M : Type) [Field M] [Algebra K M] (z : Gal(L/K) → geometricPoints L C) :
    Prop :=
  ∀ ι : L →ₐ[K] AlgebraicClosure M, ∃ Q : geometricPoints (AlgebraicClosure M) C,
    ∀ (σ : AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M) (τ : Gal(L/K)),
      (∀ x, σ (ι x) = ι (τ x)) →
      WeierstrassCurve.Affine.Point.map (W' := C) ι (z τ) =
        WeierstrassCurve.Affine.Point.map (W' := C)
          ((σ : AlgebraicClosure M →ₐ[M] AlgebraicClosure M).restrictScalars K) Q - Q

def sha [NumberField K] : AddSubgroup (galoisH1 L C) :=
  AddSubgroup.closure {c | ∃ z : discreteCocycles L C,
    (QuotientAddGroup.mk z : galoisH1 L C) = c ∧
    (∀ p : PrimeIdeal K, LocallyTrivial L C (p.adicCompletion K) z.1) ∧
    ∀ v : InfinitePlace K, LocallyTrivial L C v.Completion z.1}

def twoDivisionField : IntermediateField K L :=
  IntermediateField.adjoin K {t | ∃ (x y : L) (h : (C.baseChange L).toAffine.Nonsingular x y),
    (2 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h : geometricPoints L C) = 0 ∧
      (t = x ∨ t = y)}

end Sha

section LFunction

variable {K : Type} [Field K] [NumberField K]

def IntegralAt (p : PrimeIdeal K) (W : WeierstrassCurve K) : Prop :=
  p.valuation K W.a₁ ≤ 1 ∧ p.valuation K W.a₂ ≤ 1 ∧ p.valuation K W.a₃ ≤ 1 ∧
    p.valuation K W.a₄ ≤ 1 ∧ p.valuation K W.a₆ ≤ 1

def GoodModelAt (E : WeierstrassCurve K) (p : PrimeIdeal K) : Prop :=
  IntegralAt p E ∧ p.valuation K E.Δ = 1

def Covers (E : WeierstrassCurve K) (S : Finset (PrimeIdeal K)) : Prop :=
  (∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S) ∧ ∀ p, p ∉ S → GoodModelAt E p

def IsMinimalAt (p : PrimeIdeal K) (W : WeierstrassCurve K) : Prop :=
  IntegralAt p W ∧ ∀ C : WeierstrassCurve.VariableChange K, IntegralAt p (C • W) →
    p.valuation K (C • W).Δ ≤ p.valuation K W.Δ

def minimalModel (p : PrimeIdeal K) (E : WeierstrassCurve K) : WeierstrassCurve K :=
  @Classical.epsilon _ ⟨E⟩ fun W =>
    IsMinimalAt p W ∧ ∃ C : WeierstrassCurve.VariableChange K, W = C • E

open scoped Classical in
def residue (p : PrimeIdeal K) (x : K) :
    IsLocalRing.ResidueField (p.adicCompletionIntegers K) :=
  if h : (x : p.adicCompletion K) ∈ p.adicCompletionIntegers K then
    IsLocalRing.residue _ ⟨_, h⟩ else 0

def reducedCurve (p : PrimeIdeal K) (W : WeierstrassCurve K) :
    WeierstrassCurve (IsLocalRing.ResidueField (p.adicCompletionIntegers K)) :=
  ⟨residue p W.a₁, residue p W.a₂, residue p W.a₃, residue p W.a₄, residue p W.a₆⟩

def frobeniusTrace (p : PrimeIdeal K) (E : WeierstrassCurve K) : ℤ :=
  (Ideal.absNorm p.asIdeal : ℤ) + 1 -
    ((Nat.card {xy : _ × _ // (reducedCurve p (minimalModel p E)).toAffine.Equation xy.1 xy.2} :
      ℕ) + 1 : ℕ)

open scoped Classical in
def eulerFactor (E : WeierstrassCurve K) (p : PrimeIdeal K) (s : ℂ) : ℂ :=
  1 - (frobeniusTrace p E : ℂ) * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s) +
    (if (reducedCurve p (minimalModel p E)).Δ ≠ 0 then (Ideal.absNorm p.asIdeal : ℂ) else 0) *
      (Ideal.absNorm p.asIdeal : ℂ) ^ (-2 * s)

def IsHasseWeilLFunction (E : WeierstrassCurve K) (Λ : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Λ {s | 1 < s.re ∨ s = 1} ∧
    ∀ s : ℂ, 3 / 2 < s.re → Λ s = ∏' p : PrimeIdeal K, (eulerFactor E p s)⁻¹

def analyticRank (E : WeierstrassCurve K) : ℕ∞ :=
  analyticOrderAt (Classical.epsilon (IsHasseWeilLFunction E)) 1

end LFunction

section RootNumbers

structure RootNumbers where
  global : ∀ (K : Type) [Field K] [NumberField K], WeierstrassCurve K → ℤˣ
  finite : ∀ (K : Type) [Field K] [NumberField K], WeierstrassCurve K →
    ∀ p : PrimeIdeal K, SquareClass (p.adicCompletion K) → ℤˣ
  infinite : ∀ (K : Type) [Field K] [NumberField K], WeierstrassCurve K →
    ∀ v : InfinitePlace K, SquareClass v.Completion → ℤˣ

open scoped Classical in
def localSign {k : Type} [Field k] (ξ : SquareClass k) : ℤˣ :=
  if quadraticNorm (Quotient.out ξ).val (-1) then 1 else -1

def signAt (w : RootNumbers) {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F)
    (S : Finset (PrimeIdeal F)) (ξ : LocalClasses S) : ℤˣ :=
  (∏ p : S, w.finite F E p.val (ξ.1 p) * localSign (ξ.1 p)) *
    ∏ v : InfinitePlace F, w.infinite F E v (ξ.2 v) * localSign (ξ.2 v)

def RootProduct (w : RootNumbers) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
    (a : SquareClass K), w.global K (quadraticTwist E a) =
      (∏ᶠ p : PrimeIdeal K, w.finite K E p (localClass (p.adicCompletion K) a)) *
        ∏ v : InfinitePlace K, w.infinite K E v (localClass v.Completion a)

def RootGood (w : RootNumbers) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
    (p : PrimeIdeal K), (2 : 𝓞 K) ∉ p.asIdeal → GoodModelAt E p →
      ∀ ξ, w.finite K E p ξ = localSign ξ

def ShaFinite : Prop :=
  ∀ (K M L : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [Field L]
    [Algebra M L] [IsAlgClosure M L] (C : WeierstrassCurve K) [C.IsElliptic],
    Finite (sha L (C.baseChange M))

def PointParity (w : RootNumbers) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (C : WeierstrassCurve K) [C.IsElliptic] [NumberField (twoDivisionField L C)],
    Finite (AddCommGroup.primaryComponent (sha L (C.baseChange (twoDivisionField L C))) 2) →
    Finite (AddCommGroup.primaryComponent (sha L (C.baseChange (twoDivisionField L C))) 3) →
    (-1 : ℤ) ^ rank C = w.global K C

def CentralOrder : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (C : WeierstrassCurve K) [C.IsElliptic],
    (∃ Λ, IsHasseWeilLFunction C Λ) ∧
      ∀ Λ, IsHasseWeilLFunction C Λ → analyticOrderAt Λ 1 = rank C

def WeierstrassRealizations (𝒜 : RealizationClass) : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (E : WeierstrassCurve F) [E.IsElliptic], ∃ A ∈ 𝒜 F L, Realizes A E

def EllipticEndomorphisms (𝒜 : RealizationClass) : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (E : WeierstrassCurve F) [E.IsElliptic], ∀ A ∈ 𝒜 F L, Realizes A E →
    ((Module.finrank ℚ A.Endomorphisms = 1 ∧ ¬ ComplexMultiplication E) ∨
      (Module.finrank ℚ A.Endomorphisms = 2 ∧ ¬ IsTotallyRealField A.Endomorphisms ∧
        ComplexMultiplication E)) ∧
    ∀ t n : ℤ, HasComplexMultiplication E t n →
      ∃ u : A.Endomorphisms, u * u = (t : A.Endomorphisms) * u - n

end RootNumbers

structure AbelianHypotheses (𝒜 : RealizationClass) : Prop where
  /-- Continuity of the Galois action on the 2-adic Tate module: Milne, Abelian Varieties
  (v2.00, 2008), IV §3, p. 141. -/
  continuity : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L,
      Continuous fun p : Gal(L/F) × Space (2 * A.dimension) => A.rep p.1 p.2
  /-- Endomorphisms defined over the base field commute with the Galois action on the Tate
  module: Milne, Abelian Varieties (v2.00, 2008), I, Remark 10.17. -/
  equivariance : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, Equivariance A
  /-- Mordell–Weil theorem: google-deepmind/formal-papers at
  7f25530861ff70bbdf0eaaf1e2710275dd63c378,
  PaperLib/AlgebraicGeometry/AbelianVariety/MordellWeil.lean,
  TauCeti.AlgebraicGeometry.AbelianVariety.mordellWeil_fg. That declaration states that the
  group of rational points is finitely generated; the field is the finite dimension over ℚ of
  the point space of every quadratic twist, which follows from it. -/
  mordellWeil : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, MordellWeil A
  /-- Existence of a polarisation over the base field: openai/math at
  0364b3e06d1c3b91010358658966a9ae79491f15,
  lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/AV/PolarizationExists.lean,
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.exists_isPolarization. That declaration
  gives only the existence of a polarisation; the properties of its Weil pairing (alternating,
  nondegenerate, Galois-equivariant up to the cyclotomic character, integral on the Tate module)
  and the Rosati adjoint formula are classical: Milne, Abelian Varieties (v2.00, 2008), I, §13
  (opening paragraphs and Proposition 13.2) and §14 (opening display). -/
  polarisation : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, Polarisation A
  /-- Positivity of the Rosati involution: constantterm/gln at
  9924a353b78b2920c20fdf585ae0e302d6206451,
  Motives/AbelianVarieties/ClassicalResults/AbelianVarieties/Rosati/Main.lean,
  AbelianMotives.ClassicalResults₂.rosati. That declaration takes the trace on the Tate module;
  the field takes the regular trace of left multiplication on the endomorphism algebra, which
  differs by a positive factor because the rational Tate module is free over that algebra:
  Milne, Abelian Varieties (v2.00, 2008), I, Theorem 14.3 and Proposition 10.23 with its proof
  for division algebras. -/
  rosatiPositive : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, RosatiPositive A
  /-- Néron–Ogg–Shafarevich criterion: openai/math at 0364b3e06d1c3b91010358658966a9ae79491f15,
  lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/AV/NOSGlobal.lean,
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.goodAt_iff_inertia; printed: Milne,
  Abelian Varieties (v2.00, 2008), IV, Theorem 3.5. The field uses one direction of the criterion
  (good reduction gives an unramified Tate module) and puts the primes above 2 among the bad
  primes. -/
  neronOggShafarevich : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, NeronOggShafarevich A
  /-- Weil's Riemann hypothesis at primes of good reduction: openai/math at
  0364b3e06d1c3b91010358658966a9ae79491f15,
  lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/GS/TracePlusTate.lean,
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.pureAt_tateRep. That declaration gives the
  absolute values of the Frobenius eigenvalues; that the characteristic polynomial of Frobenius
  has integer coefficients is the comparison with the reduction: Milne, Abelian Varieties
  (v2.00, 2008), IV §3, paragraph before Theorem 3.7, with II, Theorem 1.1. -/
  weilBound : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, WeilBound A
  /-- Isotropy of the local Kummer images under the Weil pairing: openai/math at
  0364b3e06d1c3b91010358658966a9ae79491f15,
  lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/Biext/Standard.lean,
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.cup_kummer. That declaration is the
  vanishing of the cup product of two Kummer classes at one finite level; the field states it at
  every level 2^k for the rational local images, a stable lattice and all integral
  representatives, which is Tate local duality: Milne, Arithmetic Duality Theorems (2nd ed.,
  2006), I, Corollary 3.4 with Remarks 3.5 and 3.7. -/
  kummerIsotropy : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, KummerIsotropy A
  /-- Kummer theory and descent: the Kummer map embeds the points into the Selmer group, Milne,
  Arithmetic Duality Theorems (2nd ed., 2006), I, Proposition 6.4; its rational 2-adic form, the
  compatibility with endomorphisms and the stability of the local conditions follow by
  functoriality. -/
  kummerDescent : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, KummerDescent A

structure SemisimpleAbelianHypotheses (𝒜 : RealizationClass) : Prop
    extends AbelianHypotheses 𝒜 where
  /-- Faltings's theorem (semisimplicity and the Tate conjecture): constantterm/gln at
  9924a353b78b2920c20fdf585ae0e302d6206451,
  Motives/AbelianVarieties/ClassicalResults/AbelianVarieties/PeriodTheorem/Main.lean,
  AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings; printed: Milne, Abelian Varieties
  (v2.00, 2008), IV, Theorems 1.2 and 1.3. That declaration gives the semisimplicity and the
  span of the commutant by the endomorphisms; the third clause, that rationally independent
  endomorphisms stay independent on the Tate module, is the injectivity in I, Theorem 10.15. -/
  faltings : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L], ∀ A ∈ 𝒜 F L, Faltings A

structure RealizationHypotheses (𝒜 : RealizationClass) : Prop
    extends AbelianHypotheses 𝒜 where
  /-- An elliptic curve is an abelian variety: openai/math at
  0364b3e06d1c3b91010358658966a9ae79491f15,
  lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/Cubic/Basic.lean,
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.isAV. That declaration gives only the
  abelian variety structure of the cubic; the realization (the Tate module of rank 2 with its
  Galois action, the maps onto the 2-power torsion and the rational points of the twists) is
  built from it as in Milne, Abelian Varieties (v2.00, 2008), I, Remark 7.3 and
  Proposition 10.5. -/
  weierstrass : WeierstrassRealizations 𝒜
  /-- The endomorphism ring of an elliptic curve in characteristic zero is ℤ or an order in an
  imaginary quadratic field: Milne, Elliptic Curves (2006), III, Proposition 3.17 and
  Remark 3.18, over ℂ, which contains the base field; the field carries this over to the
  endomorphism algebra of a realization. -/
  ellipticEndomorphisms : EllipticEndomorphisms 𝒜

structure SemisimpleRealizationHypotheses (𝒜 : RealizationClass) : Prop
    extends SemisimpleAbelianHypotheses 𝒜, RealizationHypotheses 𝒜

structure ExternalTheorems (𝒜 : RealizationClass) (w : RootNumbers) : Prop
    extends SemisimpleRealizationHypotheses 𝒜 where
  /-- Finiteness of Tate–Shafarevich groups after finite base change: openai/math at
  0364b3e06d1c3b91010358658966a9ae79491f15, lean/OAI/NumberTheory/ShaAV/Finiteness.lean,
  SAV.afterBaseChange. Its objects are abelian varieties; the field is the case of an elliptic
  curve, with the points, cocycles and localizations identified with those defined here. -/
  shaFinite : ShaFinite
  /-- Birch–Swinnerton-Dyer rank formula: openai/math at
  0364b3e06d1c3b91010358658966a9ae79491f15,
  lean/OAI/AlgebraicGeometry/AbelianVariety/BirchSwinnertonDyer.lean,
  OAI.AlgebraicGeometry.AbelianVariety.birchSwinnertonDyer, which gives a Hasse–Weil L-function
  and the order at 1 of every one equal to the rank. Its Euler factors come from the Tate
  module; the field uses those of minimal models, which agree with them at every prime:
  T. Dokchitser, Notes on the parity conjecture, arXiv:1009.5389v2, §3.1, after Remark 3.6. -/
  centralOrder : CentralOrder
  /-- Parity of ranks given finite 2- and 3-primary parts of Ш over the 2-division field:
  T. and V. Dokchitser, Root numbers and parity of ranks of elliptic curves, arXiv:0906.1815v1,
  Theorem 1.2. -/
  pointParity : PointParity w
  /-- The global root number of a quadratic twist is the product of its local root numbers:
  Cowland Kellock and Dokchitser, Root numbers and parity phenomena, arXiv:2303.07883v1,
  Definition 2.1; each local factor depends only on the local square class of the twist. -/
  rootProduct : RootProduct w
  /-- At a finite place of good reduction the local root number of the twist by a quadratic
  character χ is χ(−1): Rohrlich, Galois theory, elliptic curves, and root numbers, Compositio
  Math. 100 (1996), Proposition 8(i). -/
  rootGood : RootGood w

end B0198.Twists

namespace B0198.Statements

open B0198.Arithmetic B0198.Twists NumberField Filter Topology TensorProduct
open scoped Pointwise Classical

/-- R0541 Twist ranks of 2-adic realizations: given the semisimple abelian hypotheses
  (SemisimpleAbelianHypotheses 𝒜) for a class 𝒜 of 2-adic realizations, take a number field F
  with algebraic closure L, a finite list (A_i) in 𝒜(F, L) and a set U of quadratic characters of F
  of positive lower density by relative discriminant norm. For each twist let r_i be the rank of
  its point space over the endomorphism algebra D_i of A_i and s_i its Selmer dimension over ℚ₂,
  and put d_i = 1 for D_i a totally real field and d_i = 0 otherwise. In this ordering on U all
  positive integer moments of ∑_i max(r_i − d_i, 0) tend to zero, the inequalities r_i ≤ d_i hold
  simultaneously with relative density one, and all positive integer moments of
  ∑_{i with dim_ℚ D_i = 1} max(s_i − 1, 0) tend to zero. -/
def MinimalRank : Prop :=
  ∀ 𝒜 : RealizationClass, SemisimpleAbelianHypotheses 𝒜 →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (k : ℕ) (A : Fin k → AbelianRealization F L) (U : Set (SquareClass F)),
    (∀ i, A i ∈ 𝒜 F L) → PositiveLowerDensity U →
    Vanishes U (fun a => ∑ i, ((A i).rankOver a - (A i).minimalRank)) ∧
    Tendsto (mass U fun a => ∀ i, (A i).rankOver a ≤ (A i).minimalRank) atTop (𝓝 1) ∧
    Vanishes U fun a => ∑ i,
      if Module.finrank ℚ (A i).Endomorphisms = 1 then (A i).selmerCorank a - 1 else 0

/-- R0542 Minimal ranks of elliptic twists: given the realization hypotheses (RealizationHypotheses
  𝒜) for a class 𝒜 of 2-adic realizations, take a number field F with algebraic closure L, an
  elliptic curve E over F and a set U of quadratic characters of F of positive lower density by
  relative discriminant norm, with moments taken on U in this ordering. Let r be the rank of the
  twist and s_A the Selmer dimension over ℚ₂ of the twist for A ∈ 𝒜(F, L) with Realizes A E. If E
  has complex multiplication (CM) over F, all positive integer moments of r tend to zero, as do
  those of s_A for every such A if the CM discriminant is not a square in ℚ₂. Given the semisimple
  realization hypotheses (SemisimpleRealizationHypotheses 𝒜), all positive integer moments of
  max(r − 1, 0) tend to zero, as do those of max(s_A − 1, 0) for every such A if E has no CM
  over F. -/
def EllipticMinimalRank : Prop :=
  ∀ 𝒜 : RealizationClass, RealizationHypotheses 𝒜 →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (E : WeierstrassCurve F) [E.IsElliptic] (U : Set (SquareClass F)), PositiveLowerDensity U →
    (ComplexMultiplication E → Vanishes U (fun a => rank (quadraticTwist E a)) ∧
      (ComplexMultiplicationFieldAtTwo E → ∀ A ∈ 𝒜 F L, Realizes A E →
        Vanishes U A.selmerCorank)) ∧
    (SemisimpleRealizationHypotheses 𝒜 →
      Vanishes U (fun a => rank (quadraticTwist E a) - 1) ∧
      (¬ ComplexMultiplication E → ∀ A ∈ 𝒜 F L, Realizes A E →
        Vanishes U fun a => A.selmerCorank a - 1))

/-- R0543 Quadratic twist ranks with local conditions: given the external theorems (ExternalTheorems
  𝒜 w) for a class 𝒜 of 2-adic realizations and root number data w, including finiteness of Ш and
  the BSD rank formula, let E be an elliptic curve over a number field F, S a finite set of primes
  containing those above 2 and all primes where the given model fails to be integral with unit
  discriminant, and Ω a nonempty set of tuples of local square classes at S and all infinite places.
  For every quadratic twist the Hasse–Weil L-function admits analytic continuation to a
  neighbourhood of {Re s > 1} ∪ {1}, with order at 1 independent of the continuation. Among
  quadratic characters of F localizing into Ω, ordered by relative discriminant norm, the rank and
  the analytic rank both equal (1 − W)/2 with relative density one, where W is the global root
  number of the twist. The frequency of W = −1 tends to the proportion ρ in Ω of tuples for which
  ∏_v w_v(E, ξ_v)·(ξ_v, −1)_v = −1, with the product over S and infinity and weights ∏_{v∈S}
  N(𝔡(ξ_v))⁻¹. All positive integer moments of either rank tend to ρ, and the frequencies of rank 0,
  1 and at least 2 tend to 1 − ρ, ρ and 0. -/
def GoldfeldConjecture : Prop :=
  ∀ (𝒜 : RealizationClass) (w : RootNumbers), ExternalTheorems 𝒜 w →
  ∀ (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
    (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)), Covers E S → Ω.Nonempty →
    let U := localFamily S Ω
    let ρ := localProbability S Ω fun ξ => signAt w E S ξ = -1
    let r := fun a => rank (quadraticTwist E a)
    (∀ a, (∃ Λ, IsHasseWeilLFunction (quadraticTwist E a) Λ) ∧
      ∀ Λ Λ', IsHasseWeilLFunction (quadraticTwist E a) Λ →
        IsHasseWeilLFunction (quadraticTwist E a) Λ' → analyticOrderAt Λ 1 = analyticOrderAt Λ' 1) ∧
    Tendsto (mass U fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
      2 * (r a : ℤ) = 1 - (w.global F (quadraticTwist E a) : ℤ)) atTop (𝓝 1) ∧
    Tendsto (mass U fun a => w.global F (quadraticTwist E a) = -1) atTop (𝓝 ρ) ∧
    (∀ h : ℕ, 0 < h → Tendsto (moment U r h) atTop (𝓝 ρ) ∧
      Tendsto (moment U (fun a => (analyticRank (quadraticTwist E a)).toNat) h) atTop (𝓝 ρ)) ∧
    Tendsto (mass U fun a => r a = 0) atTop (𝓝 (1 - ρ)) ∧
    Tendsto (mass U fun a => r a = 1) atTop (𝓝 ρ) ∧
    Tendsto (mass U fun a => 2 ≤ r a) atTop (𝓝 0)

end B0198.Statements
