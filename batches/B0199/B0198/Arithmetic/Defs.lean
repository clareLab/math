module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

namespace B0198.Arithmetic

variable {G : Type*} [AddCommGroup G]

noncomputable def homologyOrder (d n : G →+ G) : ℕ :=
  n.range.relIndex d.ker

noncomputable def subgroupHomologyOrder (A : AddSubgroup G) (d n : G →+ G) : ℕ :=
  (A.map n).relIndex (A ⊓ d.ker)

noncomputable def quotientHomologyOrder (A : AddSubgroup G) (d n : G →+ G) : ℕ :=
  (A ⊔ n.range).relIndex (A.comap d)

namespace Statements

def HerbrandQuotient : Prop :=
  ∀ {G : Type*} [AddCommGroup G] (d n : G →+ G) (A : AddSubgroup G),
    n.range ≤ d.ker → d.range ≤ n.ker → A.map d ≤ A → A.map n ≤ A →
    homologyOrder d n * subgroupHomologyOrder A n d * quotientHomologyOrder A n d =
      homologyOrder n d * subgroupHomologyOrder A d n * quotientHomologyOrder A d n

def HerbrandQuotientRank : Prop :=
  ∀ {G : Type*} [AddCommGroup G] [Module.Finite ℤ G] (d n : G →+ G),
    n.range ≤ d.ker → d.range ≤ n.ker → (∀ x, d x + n x = 2 • x) →
    0 < homologyOrder d n ∧ 0 < homologyOrder n d ∧
    homologyOrder d n * 2 ^ Module.finrank ℤ n.ker =
      homologyOrder n d * 2 ^ Module.finrank ℤ d.ker

end Statements

open NumberField
open scoped nonZeroDivisors ContDiff

abbrev IntegralIdeal (K : Type*) [Field K] [NumberField K] := (Ideal (𝓞 K))⁰

abbrev PrimeIdeal (K : Type*) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)

variable {K : Type*} [Field K] [NumberField K]

noncomputable def idealNorm (I : IntegralIdeal K) : ℝ :=
  Ideal.absNorm I.val

noncomputable def primeNorm (p : PrimeIdeal K) : ℝ :=
  Ideal.absNorm p.asIdeal

noncomputable def idealsUpTo (K : Type*) [Field K] [NumberField K] (Y : ℝ) :
    Finset (IntegralIdeal K) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le₀ ⌊Y⌋₊).toFinset

noncomputable def primesUpTo (K : Type*) [Field K] [NumberField K] (Y : ℝ) :
    Finset (PrimeIdeal K) :=
  (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le ⌊Y⌋₊).toFinset

structure RayCharacter (K : Type*) [Field K] [NumberField K] where
  modulus : IntegralIdeal K
  value : Ideal (𝓞 K) →*₀ ℂ
  norm_eq : ∀ I : IntegralIdeal K, IsCoprime I.val modulus.val → ‖value I.val‖ = 1
  vanishes : ∀ I : IntegralIdeal K, ¬ IsCoprime I.val modulus.val → value I.val = 0
  principal : ∀ x : 𝓞 K, x ≠ 0 → x - 1 ∈ modulus.val →
    (∀ σ : K →+* ℝ, 0 < σ x.val) → value (Ideal.span {x}) = 1

def RayCharacter.Nonprincipal (χ : RayCharacter K) : Prop :=
  ∃ I : IntegralIdeal K, IsCoprime I.val χ.modulus.val ∧ χ.value I.val ≠ 1

def RayCharacter.Quadratic (χ : RayCharacter K) : Prop :=
  ∀ I : IntegralIdeal K, IsCoprime I.val χ.modulus.val → χ.value I.val ^ 2 = 1

def RayCharacter.Distinct (χ ψ : RayCharacter K) : Prop :=
  ∃ I : IntegralIdeal K, IsCoprime I.val χ.modulus.val ∧
    IsCoprime I.val ψ.modulus.val ∧ χ.value I.val ≠ ψ.value I.val

noncomputable def absoluteDiscriminant (K : Type*) [Field K] [NumberField K] : ℝ :=
  |(NumberField.discr K : ℝ)|

noncomputable def rayBound (n : ℕ) (χ : RayCharacter K) : ℝ :=
  (2 * absoluteDiscriminant K * idealNorm χ.modulus) ^ (10 * (n + 1))

namespace Statements

def SmoothRaySum : Prop :=
  ∀ (n : ℕ) (W : ℝ → ℂ), ContDiff ℝ ∞ W → HasCompactSupport W →
    tsupport W ⊆ Set.Ioi 0 → ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type*) [Field K] [NumberField K], Module.finrank ℚ K ≤ n →
    ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ Y : ℝ, 1 ≤ Y →
      ‖∑ᶠ I : IntegralIdeal K, W (idealNorm I / Y) * χ.value I.val‖ ≤
        C * rayBound n χ * Real.sqrt Y

def SharpRaySum : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type*) [Field K] [NumberField K], Module.finrank ℚ K = n →
    ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ Y : ℝ, 1 ≤ Y →
      ‖∑ I ∈ idealsUpTo K Y, χ.value I.val‖ ≤
        C * rayBound n χ * Y ^ (1 - 1 / (n : ℝ))

def SharpIdealCount : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K], ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    ∀ Y : ℝ, 1 ≤ Y → |((idealsUpTo K Y).card : ℝ) - κ * Y| ≤
      C * Y ^ (1 - 1 / (Module.finrank ℚ K : ℝ))

def QuadraticRectangle : Prop :=
  ∀ (n : ℕ) (c : ℝ), 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type*) [Field K] [NumberField K], Module.finrank ℚ K ≤ n →
    ∀ (A B C₀ : ℝ), 1 ≤ A → 1 ≤ B → 0 ≤ C₀ →
    ∀ (r : ℕ) (s : Finset (IntegralIdeal K)) (χ : Fin r → RayCharacter K)
      (u : Fin r → ℂ) (v : IntegralIdeal K → ℂ),
    r ≤ c * A → s.card ≤ c * B →
    (∀ I ∈ s, idealNorm I ∈ Set.Icc B (2 * B)) →
    (∀ i, (χ i).Quadratic ∧ idealNorm (χ i).modulus ≤ A ^ C₀) →
    (∀ i j, i ≠ j → (χ i).Distinct (χ j)) →
    (∀ i, ‖u i‖ ≤ 1) → (∀ I ∈ s, ‖v I‖ ≤ 1) →
    ‖∑ i, ∑ I ∈ s, u i * v I * (χ i).value I.val‖ ≤
      C * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
        (absoluteDiscriminant K * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) /
          B ^ (1 / 4 : ℝ))

end Statements

open Filter
open scoped Classical Topology

noncomputable def reciprocalSum (P : PrimeIdeal K → Prop) (Y : ℝ) : ℝ :=
  ∑ p ∈ primesUpTo K Y with P p, (primeNorm p)⁻¹

def splitsCompletely (L : Type*) [Field L] [NumberField L] [Algebra K L]
    (p : PrimeIdeal K) : Prop :=
  (p.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L

def detects {F : Type*} [Field F] [NumberField F] [Algebra F K]
    (χ : RayCharacter K) (p : PrimeIdeal F) : Prop :=
  splitsCompletely K p ∧ ∃ q : PrimeIdeal K,
    q.asIdeal ∈ p.asIdeal.primesOver (𝓞 K) ∧ χ.value q.asIdeal = -1

noncomputable def excludedReciprocals (m : IntegralIdeal K) : ℝ :=
  reciprocalSum (fun p : PrimeIdeal K => p.asIdeal ∣ m.val) (idealNorm m)

namespace Statements

def SplitReciprocals : Prop :=
  ∀ (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L], ∃ C : ℝ, 0 < C ∧
    ∀ Y : ℝ, 3 ≤ Y →
    |reciprocalSum (K := K) (splitsCompletely L) Y -
      Real.log (Real.log Y) / Module.finrank K L| ≤ C

def NegativeReciprocals : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K], ∃ C : ℝ, 0 < C ∧
    ∀ χ : RayCharacter K, χ.Nonprincipal → χ.Quadratic → ∀ Y : ℝ, 3 ≤ Y →
      Real.log (Real.log Y) - C * (1 + Real.log (1 + Real.log (2 * idealNorm χ.modulus))) -
        excludedReciprocals χ.modulus ≤
          2 * reciprocalSum (fun p : PrimeIdeal K => χ.value p.asIdeal = -1) Y

def JointReciprocals : Prop :=
  ∀ (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [FiniteDimensional F K] [IsGalois F K] (D : ℝ), 0 < D →
    ∀ᶠ b : ℝ in atTop, ∀ χ : RayCharacter K, χ.Nonprincipal → χ.Quadratic →
      Real.log (idealNorm χ.modulus) ≤ D * b ^ 9 →
      reciprocalSum (detects (F := F) χ) (Real.exp (Real.exp (b / 2))) -
        reciprocalSum (detects (F := F) χ) (Real.exp (b ^ 8)) ∈
          Set.Icc (b / (8 * Module.finrank F K)) b

end Statements

abbrev Place (K : Type*) [Field K] [NumberField K] :=
  PrimeIdeal K ⊕ InfinitePlace K

noncomputable def ord (p : PrimeIdeal K) (x : Kˣ) : ℤ :=
  -(p.valuationOfNeZero x).toAdd

def quadraticNorm {k : Type*} [Field k] (a b : k) : Prop :=
  ∃ x y : k, b = x ^ 2 - a * y ^ 2

def localNorm (a b : Kˣ) : Place K → Prop
  | .inl p => quadraticNorm (algebraMap K (p.adicCompletion K) a.val)
      (algebraMap K (p.adicCompletion K) b.val)
  | .inr v => quadraticNorm (algebraMap K v.Completion a.val)
      (algebraMap K v.Completion b.val)

noncomputable def hilbertSymbol (a b : Kˣ) (v : Place K) : ZMod 2 :=
  if localNorm a b v then 0 else 1

def outsidePrincipal (S : Finset (PrimeIdeal K)) : Prop :=
  ∀ p : PrimeIdeal K, p ∉ S → ∃ x : Kˣ,
    ∀ q : PrimeIdeal K, q ∉ S → ord q x = if q = p then 1 else 0

def isSUnit (S : Finset (PrimeIdeal K)) (a : Kˣ) : Prop :=
  ∀ p : PrimeIdeal K, p ∉ S → ord p a = 0

def nonsplit (a : Kˣ) : Place K → Prop
  | .inl p => ¬ IsSquare (algebraMap K (p.adicCompletion K) a.val)
  | .inr v => ¬ IsSquare (algebraMap K v.Completion a.val)

noncomputable def placesAbove (L : Type*) [Field L] [NumberField L] [Algebra K L]
    (S : Finset (PrimeIdeal K)) : Set (PrimeIdeal L) :=
  {q | ∃ p ∈ S, q.asIdeal ∈ p.asIdeal.primesOver (𝓞 L)}

noncomputable def allPlaces (S : Finset (PrimeIdeal K)) : Finset (Place K) :=
  S.disjSum Finset.univ

namespace Statements

def QuadraticReciprocity : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (a b : Kˣ),
    (Function.support (hilbertSymbol a b)).Finite ∧ ∑ᶠ v, hilbertSymbol a b v = 0

def QuadraticNormTheorem : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (a b : Kˣ),
    quadraticNorm a.val b.val ↔ ∀ v, localNorm a b v

end Statements

noncomputable def sUnits (S : Finset (PrimeIdeal K)) : Subgroup Kˣ :=
  ⨅ p : PrimeIdeal K, ⨅ _ : p ∉ S, (p.valuationOfNeZero (K := K)).ker

noncomputable def rayModulus (S : Finset (PrimeIdeal K)) : Ideal (𝓞 K) :=
  ∏ p ∈ S, p.asIdeal ^ (2 * (ord p (Units.mk0 2 (by simp))).toNat + 1)

namespace Statements

def QuadraticRayCharacter : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (a : Kˣ), ¬ IsSquare a.val →
    ∀ S : Finset (PrimeIdeal K),
    (∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S) →
    ∃ χ : RayCharacter K, χ.Nonprincipal ∧ χ.Quadratic ∧ χ.modulus.val = rayModulus S ∧
      ∀ p : PrimeIdeal K, p ∉ S →
        χ.value p.asIdeal = if nonsplit a (.inl p) then -1 else 1

def NormIndex : Prop :=
  ∀ (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L], Module.finrank K L = 2 →
    ∀ a : Kˣ, ¬ IsSquare a.val → IsSquare (algebraMap K L a.val) →
    ∀ (S : Finset (PrimeIdeal K)) (T : Finset (PrimeIdeal L)),
    (∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S) →
    ↑T = placesAbove L S → outsidePrincipal S → outsidePrincipal T →
    let m := ((allPlaces S).filter (nonsplit a)).card
    0 < m ∧ ((sUnits T).map (Units.map (Algebra.norm K : L →* K))).relIndex
      (sUnits S) = 2 ^ (m - 1)

end Statements

abbrev SquareClass (k : Type*) [Field k] :=
  kˣ ⧸ (powMonoidHom 2 : kˣ →* kˣ).range

abbrev LocalClasses (S : Finset (PrimeIdeal K)) :=
  (∀ p : S, SquareClass (p.val.adicCompletion K)) ×
    (∀ v : InfinitePlace K, SquareClass v.Completion)

noncomputable def localClass (k : Type*) [Field k] [Algebra K k] (a : SquareClass K) :
    SquareClass k :=
  QuotientGroup.mk (Units.map (algebraMap K k : K →* k) (Quotient.out a))

noncomputable def localize (S : Finset (PrimeIdeal K)) (a : SquareClass K) :
    LocalClasses S :=
  ⟨fun p => localClass (p.val.adicCompletion K) a, fun v => localClass v.Completion a⟩

noncomputable def discriminantExponent (p : PrimeIdeal K)
    (a : SquareClass (p.adicCompletion K)) : ℕ :=
  sInf {d : ℕ | ∃ t u : p.adicCompletionIntegers K, ∃ z : (p.adicCompletion K)ˣ,
    z.val = t.val ^ 2 - 4 * u.val ∧ QuotientGroup.mk z = a ∧
      IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuation K p z.val =
        (Multiplicative.ofAdd (-(d : ℤ)) : Multiplicative ℤ)}

noncomputable def discriminantNorm (a : SquareClass K) : ℕ :=
  ∏ᶠ p : PrimeIdeal K, Ideal.absNorm p.asIdeal ^
    discriminantExponent p (localClass (p.adicCompletion K) a)

noncomputable def localWeight (S : Finset (PrimeIdeal K)) (ξ : LocalClasses S) : ℝ :=
  (∏ p : S, primeNorm p.val ^ discriminantExponent p.val (ξ.1 p))⁻¹

noncomputable def twistCount (S : Finset (PrimeIdeal K)) (Ω : Set (LocalClasses S))
    (X : ℕ) : ℝ :=
  Nat.card {a : SquareClass K // discriminantNorm a ≤ X ∧ localize S a ∈ Ω}

namespace Statements

def LocalMass : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K],
    (∀ X : ℕ, {a : SquareClass K | discriminantNorm a ≤ X}.Finite) ∧
    ∀ S : Finset (PrimeIdeal K), Finite (LocalClasses S) ∧
    ∀ Ω : Set (LocalClasses S), Ω.Nonempty →
    (∃ c : ℝ, 0 < c ∧
      Tendsto (fun X => twistCount S Ω X / twistCount S Set.univ X) atTop (𝓝 c)) ∧
    ∀ ξ : LocalClasses S,
    Tendsto (fun X => twistCount S (Ω ∩ {ξ}) X / twistCount S Ω X) atTop
      (𝓝 (Ω.indicator (localWeight S) ξ / ∑ᶠ η, Ω.indicator (localWeight S) η))

end Statements

def rayEquivalent (m I J : IntegralIdeal K) : Prop :=
  ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧ x - 1 ∈ m.val ∧ y - 1 ∈ m.val ∧
    (∀ σ : K →+* ℝ, 0 < σ x.val ∧ 0 < σ y.val) ∧
    Ideal.span {x} * I.val = Ideal.span {y} * J.val

noncomputable def rayCount (m J : IntegralIdeal K) (P : IntegralIdeal K → Prop)
    (Y : ℝ) : ℝ :=
  ((idealsUpTo K Y).filter (fun I => P I ∧ rayEquivalent m I J)).card

noncomputable def smallPart (b : ℝ) (s : Finset (PrimeIdeal K)) : Finset (PrimeIdeal K) :=
  s.filter (fun p => primeNorm p ≤ Real.exp (b ^ 8))

def missesPrime {F : Type*} [Field F] [NumberField F] [Algebra F K]
    (b : ℝ) (s : Finset (PrimeIdeal F)) (χ : RayCharacter K) : Prop :=
  ∀ p ∈ s, Real.exp (b ^ 8) < primeNorm p → ¬ detects χ p

namespace Statements

def RayClassCount : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (m : IntegralIdeal K),
    ∃ κ c C : ℝ, 0 < κ ∧ 0 < c ∧ 0 < C ∧
    ∀ J : IntegralIdeal K, IsCoprime J.val m.val →
      (∀ Y : ℝ, 1 ≤ Y → |rayCount m J (fun _ => True) Y - κ * Y| ≤
        C * Y ^ (1 - 1 / (Module.finrank ℚ K : ℝ))) ∧
      Tendsto (fun Y => rayCount m J (fun I => Squarefree I.val) Y / Y) atTop (𝓝 c)

def SupportSieve : Prop :=
  ∀ (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [FiniteDimensional F K] [IsGalois F K] (D : ℝ), 1 ≤ D →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    let b := Real.log (Real.log X)
    ∀ H : Finset (PrimeIdeal F) → Finset (RayCharacter K),
      (∀ t, (H t).card ≤ D ^ (1 + t.card) ∧
        ∀ χ ∈ H t, χ.Nonprincipal ∧ χ.Quadratic ∧
          Real.log (idealNorm χ.modulus) ≤ D * b ^ 9) →
      (((primesUpTo F X).powerset.filter fun s =>
        (∏ p ∈ s, primeNorm p) ≤ X ∧ ((smallPart b s).card : ℝ) ≤ b ^ (1 / 10 : ℝ) ∧
        ∃ χ ∈ H (smallPart b s), missesPrime b s χ).card : ℝ) ≤
          C * X * Real.exp (-c * b)

end Statements

namespace Statements

def DiscriminantExponents : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K], discriminantNorm (1 : SquareClass K) = 1 ∧
    ∀ a : Kˣ,
    let d := fun p : PrimeIdeal K =>
      discriminantExponent p (localClass (p.adicCompletion K) (QuotientGroup.mk a))
    (Function.support d).Finite ∧ ∀ p : PrimeIdeal K,
      d p ≤ 2 * (ord p (Units.mk0 2 (by simp))).toNat + 1 ∧
      ((2 : 𝓞 K) ∉ p.asIdeal → d p = (ord p a % 2).toNat)

end Statements

namespace Statements

def DiscriminantSupport : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (S : Finset (PrimeIdeal K)),
    (∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal → p ∈ S) →
    ∀ a : Kˣ, let x : SquareClass K := QuotientGroup.mk a
    0 < discriminantNorm x ∧ ∃ s : Finset (PrimeIdeal K),
      (∀ p, p ∈ s ↔ p ∉ S ∧ ¬ Even (ord p a)) ∧
      (discriminantNorm x : ℝ) * localWeight S (localize S x) = ∏ p ∈ s, primeNorm p

end Statements

end B0198.Arithmetic

namespace B0198.Arithmetic.Statements

open NumberField

def PrincipalOutsideFinite : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (S : Finset (PrimeIdeal K)),
    ∃ T : Finset (PrimeIdeal K), S ⊆ T ∧ outsidePrincipal T

def FiniteGenerationSUnits : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (S : Finset (PrimeIdeal K)), Group.FG (sUnits S)

def FinitePowerClasses : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (n : ℕ), 0 < n →
    ∀ S : Finset (PrimeIdeal K),
      {a : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range | ∃ x : Kˣ,
        QuotientGroup.mk x = a ∧ ∀ p : PrimeIdeal K, p ∉ S → (n : ℤ) ∣ ord p x}.Finite

def FiniteDiscriminantSublevels : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (X : ℕ),
    {a : SquareClass K | discriminantNorm a ≤ X}.Finite

end B0198.Arithmetic.Statements

namespace B0198.Arithmetic.Statements

def LocalPowerClasses : Prop :=
  ∀ (k : Type*) [NontriviallyNormedField k] [LocallyCompactSpace k] (n : ℕ),
    (n : k) ≠ 0 → Finite (kˣ ⧸ (powMonoidHom n : kˣ →* kˣ).range)

def FiniteLocalClasses : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (S : Finset (PrimeIdeal K)), Finite (LocalClasses S)

end B0198.Arithmetic.Statements

namespace B0198.Arithmetic.Statements

def SurjectiveLocalization : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (S : Finset (PrimeIdeal K)),
    Function.Surjective (localize S)

end B0198.Arithmetic.Statements

namespace B0198.Arithmetic.Statements

open NumberField

def LocalSquareCriterion : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (p : PrimeIdeal K) (x : 𝓞 K),
    x - 1 ∈ p.asIdeal ^ (2 * (ord p (Units.mk0 2 (by simp))).toNat + 1) →
    IsSquare (algebraMap K (p.adicCompletion K) x.val)

def FiniteHilbertSupport : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (a b : Kˣ),
    (Function.support (hilbertSymbol a b)).Finite

end B0198.Arithmetic.Statements

namespace B0198.Arithmetic.Statements

open NumberField

def UnramifiedNormCriterion : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K] (p : PrimeIdeal K),
    (2 : 𝓞 K) ∉ p.asIdeal → ∀ a b : Kˣ, Even (ord p a) →
    (localNorm a b (.inl p) ↔ ¬ nonsplit a (.inl p) ∨ Even (ord p b))

end B0198.Arithmetic.Statements

namespace B0198.Arithmetic.Statements

open scoped ContDiff

def SharpRaySumFixedField : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K], ∃ C : ℝ, 0 < C ∧
    ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ Y : ℝ, 1 ≤ Y →
      ‖∑ I ∈ idealsUpTo K Y, χ.value I.val‖ ≤
        C * idealNorm χ.modulus * Y ^ (1 - 1 / (Module.finrank ℚ K : ℝ))

def RapidDecayRaySum : Prop :=
  ∀ (d : ℕ) (W : ℝ → ℂ), ContDiff ℝ ∞ W → HasCompactSupport W →
    tsupport W ⊆ Set.Ioi 0 → ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type*) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ Y : ℝ, 1 ≤ Y →
      ‖∑ᶠ I : IntegralIdeal K, W (idealNorm I / Y) * χ.value I.val‖ ≤
        C * (2 * absoluteDiscriminant K * idealNorm χ.modulus) ^ (4 * d + 2) *
          Y ^ (-1 - 2 / (d : ℝ))

def NegativeReciprocalsDegree : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K], ∃ C : ℝ, 0 < C ∧
    ∀ χ : RayCharacter K, χ.Nonprincipal → χ.Quadratic → ∀ Y : ℝ, 3 ≤ Y →
      Real.log (Real.log Y) - C - Module.finrank ℚ K *
        Real.log (1 + Real.log (2 * absoluteDiscriminant K * idealNorm χ.modulus)) -
        excludedReciprocals χ.modulus ≤
          2 * reciprocalSum (fun p : PrimeIdeal K => χ.value p.asIdeal = -1) Y

end B0198.Arithmetic.Statements

namespace B0198.Arithmetic.Statements

def LocalNormIndexBound : Prop :=
  ∀ (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L], Module.finrank K L = 2 →
    ∀ a : Kˣ, ¬ IsSquare a.val → IsSquare (algebraMap K L a.val) →
    ∀ (S : Finset (PrimeIdeal K)) (T : Finset (PrimeIdeal L)),
    ↑T = placesAbove L S → outsidePrincipal S → outsidePrincipal T →
    ∀ H : Subgroup (LocalClasses S),
      (∀ b : Kˣ, isSUnit S b ∨ quadraticNorm a.val b.val →
        localize S (QuotientGroup.mk b) ∈ H) → H.index ≤ 2

end B0198.Arithmetic.Statements

namespace B0198.Arithmetic.Statements

open NumberField
open scoped Classical

def NormRelations : Prop :=
  ∀ (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L], Module.finrank K L = 2 →
    ∀ a : Kˣ, ¬ IsSquare a.val → IsSquare (algebraMap K L a.val) →
    ∀ (S : Finset (PrimeIdeal K)) (T : Finset (PrimeIdeal L)),
    (∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S) →
    ↑T = placesAbove L S → outsidePrincipal S → outsidePrincipal T →
    let U := (allPlaces S).filter (nonsplit a)
    ∀ V : Finset (Place K), V ⊆ U →
      ((∀ b : Kˣ, isSUnit S b → ∑ v ∈ V, hilbertSymbol a b v = 0) ↔ V = ∅ ∨ V = U)

end B0198.Arithmetic.Statements
