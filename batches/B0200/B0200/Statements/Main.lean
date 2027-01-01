module

public import B0198.Statements.Main
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

@[expose] public section

noncomputable section

namespace B0200

open B0198.Arithmetic B0198.Twists NumberField IntermediateField Filter Topology

section Definitions

variable {F : Type} [Field F] [NumberField F]

def relativeDiscriminant (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] : Ideal (𝓞 F) :=
  Ideal.relNorm (𝓞 F) (differentIdeal (𝓞 F) (𝓞 K))

abbrev quadraticExtension (a : SquareClass F) : IntermediateField F (AlgebraicClosure F) :=
  F⟮squareRoot (AlgebraicClosure F) a⟯

instance (a : SquareClass F) : NumberField (quadraticExtension a) :=
  have : FiniteDimensional F (quadraticExtension a) :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  NumberField.of_module_finite F _

def relativeDiscriminantNorm (a : SquareClass F) : ℕ :=
  Ideal.absNorm (relativeDiscriminant F (quadraticExtension a))

def sampleBy (N : SquareClass F → ℕ) (U : Set (SquareClass F)) (X : ℕ) :
    Set (SquareClass F) :=
  {a | a ∈ U ∧ N a ≤ X}

def averageBy (N : SquareClass F → ℕ) (U : Set (SquareClass F)) (f : SquareClass F → ℝ)
    (X : ℕ) : ℝ :=
  (∑ᶠ a ∈ sampleBy N U X, f a) / Nat.card (sampleBy N U X)

def massBy (N : SquareClass F → ℕ) (U : Set (SquareClass F)) (P : SquareClass F → Prop)
    (X : ℕ) : ℝ :=
  averageBy N U (fun a => B0198.Sums.indicator (P a)) X

def momentBy (N : SquareClass F → ℕ) (U : Set (SquareClass F)) (r : SquareClass F → ℕ)
    (h X : ℕ) : ℝ :=
  averageBy N U (fun a => (r a : ℝ) ^ h) X

def FreeAt {S : Finset (PrimeIdeal F)} (Ω : Set (LocalClasses S)) (v : InfinitePlace F) :
    Prop :=
  ∀ ξ ∈ Ω, ∀ η : LocalClasses S, η.1 = ξ.1 → (∀ u, u ≠ v → η.2 u = ξ.2 u) → η ∈ Ω

end Definitions

structure RealPlaceTheorems (w : RootNumbers) : Prop where
  /-- For every number field K, every elliptic curve E over K, every real place v of K and every
  square class ξ of the completion K_v: w.infinite K E v ξ = −1. Read as the local root number at v
  of the twist of E by ξ, this is the archimedean local root number −1 of every elliptic curve:
  Cowland Kellock and Dokchitser, Root numbers and parity phenomena, arXiv:2303.07883v1,
  Theorem 2.3(i), page 5. -/
  rootReal : ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
    (v : InfinitePlace K), v.IsReal → ∀ ξ : SquareClass v.Completion, w.infinite K E v ξ = -1

end B0200

namespace B0200.Statements

open B0198.Arithmetic B0198.Twists B0200 NumberField Filter Topology
open scoped Classical

/-- R0547 Relative discriminant ordering of quadratic characters: let F be a number field. Every
  field K with [K : F] = 2 contains a square root of a nonsquare x ∈ Fˣ, and all such x have the
  same square class. If K is a number field, then for every such x, with square class a, and every
  prime p of F the exact power of p dividing the relative discriminant 𝔡_{K/F} = N_{K/F}(𝔇_{K/F}) is
  p^{d_p}, where d_p is the least valuation of an element t² − 4u, t and u integral in the
  completion F_p, in the square class of a in F_p; hence N(𝔡_{K/F}) = N(𝔇_{K/F}) = ∏_p N(p)^{d_p},
  the norm used in R0540 to R0543, and |d_K| = |d_F|² ∏_p N(p)^{d_p}. Every quadratic intermediate
  field of F̄/F is F(√a) for exactly one nontrivial square class a. For every square class a,
  [F(√a) : F] is 1 if a is trivial and 2 otherwise, the exact power of p dividing 𝔡_{F(√a)/F} is
  p^{d_p} for every prime p, N(𝔡_{F(√a)/F}) = ∏_p N(p)^{d_p}, |d_{F(√a)}| = |d_F|^{[F(√a) : F]}
  ∏_p N(p)^{d_p}, and for every finite set S of primes there are exponents e_p ∈ ℕ for all primes p
  such that p^{e_p} exactly divides 𝔡_{F(√a)/F} for every p and the R0543 weight of the localization
  of a at S and infinity is (∏_{p ∈ S} N(p)^{e_p})⁻¹. -/
def QuadraticDiscriminantOrder : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ (K : Type) [Field K] [Algebra F K], Module.finrank F K = 2 →
      ∃ x : Fˣ, ¬ IsSquare x.val ∧ IsSquare (algebraMap F K x.val) ∧
        ∀ y : Fˣ, ¬ IsSquare y.val → IsSquare (algebraMap F K y.val) →
          (QuotientGroup.mk y : SquareClass F) = QuotientGroup.mk x) ∧
    (∀ (K : Type) [Field K] [NumberField K] [Algebra F K],
      Module.finrank F K = 2 → ∀ x : Fˣ, ¬ IsSquare x.val → IsSquare (algebraMap F K x.val) →
      let a : SquareClass F := QuotientGroup.mk x
      (∀ p : PrimeIdeal F, p.maxPowDividing (relativeDiscriminant F K) =
        p.asIdeal ^ discriminantExponent p (localClass (p.adicCompletion F) a)) ∧
      Ideal.absNorm (relativeDiscriminant F K) = discriminantNorm a ∧
      Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) = discriminantNorm a ∧
      (discr K).natAbs = (discr F).natAbs ^ 2 * discriminantNorm a) ∧
    (∀ K : IntermediateField F (AlgebraicClosure F), Module.finrank F K = 2 →
      ∃! a : SquareClass F, a ≠ 1 ∧ quadraticExtension a = K) ∧
    ∀ a : SquareClass F,
      Module.finrank F (quadraticExtension a) = (if a = 1 then 1 else 2) ∧
      (∀ p : PrimeIdeal F, p.maxPowDividing (relativeDiscriminant F (quadraticExtension a)) =
        p.asIdeal ^ discriminantExponent p (localClass (p.adicCompletion F) a)) ∧
      relativeDiscriminantNorm a = discriminantNorm a ∧
      (discr (quadraticExtension a)).natAbs =
        (discr F).natAbs ^ Module.finrank F (quadraticExtension a) * discriminantNorm a ∧
      ∀ S : Finset (PrimeIdeal F), ∃ e : PrimeIdeal F → ℕ,
        (∀ p, p.maxPowDividing (relativeDiscriminant F (quadraticExtension a)) =
          p.asIdeal ^ e p) ∧
        localWeight S (localize S a) = (∏ p : S, primeNorm p.val ^ e p.val)⁻¹

/-- R0548 Quadratic twist ranks in the relative discriminant ordering: given the external theorems
  (ExternalTheorems 𝒜 w) of R0543, let E be an elliptic curve over a number field F, S a finite set
  of primes containing those above 2 and all primes where the given model fails to be integral with
  unit discriminant, and Ω a nonempty set of tuples of local square classes at S and all infinite
  places. Among square classes a of F localizing into Ω, ordered by the absolute norm of the
  relative discriminant of F(√a)/F, the rank and the analytic rank of the twist both equal (1 − W)/2
  with relative density one, where W is its global root number; the frequency of W = −1 tends to the
  proportion ρ of R0543; all positive integer moments of either rank tend to ρ; and the frequencies
  of rank 0, 1 and at least 2 tend to 1 − ρ, ρ and 0. If moreover w gives local root number −1 to
  every elliptic curve over every number field at every real place and every local square class
  (RealPlaceTheorems w), and F has a real place v such that Ω is closed under changes at v, then
  ρ = 1/2. Under ExternalTheorems 𝒜 w and RealPlaceTheorems w, for every elliptic curve E over ℚ,
  among the nontrivial square classes a of ℚ ordered by |d_{ℚ(√a)}|, rank and analytic rank of the
  twist equal (1 − W)/2 with relative density one, W = −1 has density 1/2, all positive integer
  moments of either rank tend to 1/2, and ranks 0, 1 and at least 2 have densities 1/2, 1/2 and
  0. -/
def QuadraticTwistRanks : Prop :=
  ∀ (𝒜 : RealizationClass) (w : RootNumbers), ExternalTheorems 𝒜 w →
  (∀ (F : Type) [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
    (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)), Covers E S → Ω.Nonempty →
    let N := fun a : SquareClass F => relativeDiscriminantNorm a
    let U := localFamily S Ω
    let ρ := localProbability S Ω fun ξ => signAt w E S ξ = -1
    let r := fun a => rank (quadraticTwist E a)
    Tendsto (massBy N U fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
      2 * (r a : ℤ) = 1 - (w.global F (quadraticTwist E a) : ℤ)) atTop (𝓝 1) ∧
    Tendsto (massBy N U fun a => w.global F (quadraticTwist E a) = -1) atTop (𝓝 ρ) ∧
    (∀ h : ℕ, 0 < h → Tendsto (momentBy N U r h) atTop (𝓝 ρ) ∧
      Tendsto (momentBy N U (fun a => (analyticRank (quadraticTwist E a)).toNat) h) atTop
        (𝓝 ρ)) ∧
    Tendsto (massBy N U fun a => r a = 0) atTop (𝓝 (1 - ρ)) ∧
    Tendsto (massBy N U fun a => r a = 1) atTop (𝓝 ρ) ∧
    Tendsto (massBy N U fun a => 2 ≤ r a) atTop (𝓝 0) ∧
    (RealPlaceTheorems w → (∃ v : InfinitePlace F, v.IsReal ∧ FreeAt Ω v) → ρ = 1 / 2)) ∧
  (RealPlaceTheorems w → ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    let N := fun a : SquareClass ℚ => (discr (quadraticExtension a)).natAbs
    let U := {a : SquareClass ℚ | a ≠ 1}
    let r := fun a => rank (quadraticTwist E a)
    Tendsto (massBy N U fun a => (r a : ℕ∞) = analyticRank (quadraticTwist E a) ∧
      2 * (r a : ℤ) = 1 - (w.global ℚ (quadraticTwist E a) : ℤ)) atTop (𝓝 1) ∧
    Tendsto (massBy N U fun a => w.global ℚ (quadraticTwist E a) = -1) atTop (𝓝 (1 / 2)) ∧
    (∀ h : ℕ, 0 < h → Tendsto (momentBy N U r h) atTop (𝓝 (1 / 2)) ∧
      Tendsto (momentBy N U (fun a => (analyticRank (quadraticTwist E a)).toNat) h) atTop
        (𝓝 (1 / 2))) ∧
    Tendsto (massBy N U fun a => r a = 0) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy N U fun a => r a = 1) atTop (𝓝 (1 / 2)) ∧
    Tendsto (massBy N U fun a => 2 ≤ r a) atTop (𝓝 0))

end B0200.Statements
