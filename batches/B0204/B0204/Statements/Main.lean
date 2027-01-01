module

public import B0198.Statements.Main

@[expose] public section

noncomputable section

namespace B0204

open B0198.Arithmetic B0198.Twists NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

def IsCommutantIdempotent (A : AbelianRealization F L)
    (e : Module.End ℚ_[2] (Space (2 * A.dimension))) : Prop :=
  e * e = e ∧ ∀ g, e * A.rep g = A.rep g * e

def componentSelmer (A : AbelianRealization F L)
    (e : Module.End ℚ_[2] (Space (2 * A.dimension))) (a : SquareClass F) :
    Submodule ℚ_[2] (H1 (twist A.rep (quadraticCharacter L a))) :=
  Submodule.span ℚ_[2] {c | c ∈ selmer L A.rep A.badPrimes A.localKummer a ∧
    ∃ z : cocycles (twist A.rep (quadraticCharacter L a)),
      Submodule.Quotient.mk z = c ∧ ∀ g, e (z.1 g) = z.1 g}

def componentRank (A : AbelianRealization F L)
    (e : Module.End ℚ_[2] (Space (2 * A.dimension))) (a : SquareClass F) : ℕ :=
  Module.finrank ℚ_[2] (componentSelmer A e a)

def componentDegree (A : AbelianRealization F L)
    (e : Module.End ℚ_[2] (Space (2 * A.dimension))) : ℕ :=
  Module.finrank ℚ_[2] (Submodule.span ℚ_[2] (Set.range fun u => e * A.endAction u))

def IsPrimitiveIdempotent (A : AbelianRealization F L)
    (e : Module.End ℚ_[2] (Space (2 * A.dimension))) : Prop :=
  IsCommutantIdempotent A e ∧ e ≠ 0 ∧
    ∀ f, IsCommutantIdempotent A f → f * e = e ∨ f * e = 0

def IsWeilAdjoint (A : AbelianRealization F L)
    (e e' : Module.End ℚ_[2] (Space (2 * A.dimension))) : Prop :=
  ∀ x y, A.weil (e x) y = A.weil x (e' y)

end B0204

namespace B0204.Statements

open B0198.Arithmetic B0198.Twists B0204 NumberField Filter Topology

/-- R0556 Selmer excess for totally real endomorphism fields: given the semisimple abelian
  hypotheses (SemisimpleAbelianHypotheses 𝒜) for a class 𝒜 of 2-adic realizations, take a number
  field F with algebraic closure L, G = Gal(L/F), a finite list (A_i) in 𝒜(F, L) whose endomorphism
  algebras D_i are totally real fields, for each i an idempotent e_i of End_G(V_i), where V_i is the
  2-adic space of A_i, and a set U of quadratic characters of F of positive lower density by
  relative discriminant norm. For an idempotent e of End_G(V_i) and each twist let s_i(e) be the
  dimension over ℚ₂ of the image under e of the Selmer space of the twist of A_i, s_i = s_i(1), and
  d_i(e) the dimension over ℚ₂ of e R_i, where R_i is the ℚ₂-span of the image of D_i in End(V_i).
  In this ordering on U all positive integer moments of ∑_i max(s_i(e_i) − d_i(e_i), 0) and of ∑_i
  max(s_i − dim_ℚ D_i, 0) tend to zero, and with relative density one s_i(e) ≤ d_i(e) holds
  simultaneously for all i and all idempotents e of End_G(V_i). It extends the Selmer clause of
  R0541 to totally real D_i -/
def TotallyRealSelmerExcess : Prop :=
  ∀ 𝒜 : RealizationClass, SemisimpleAbelianHypotheses 𝒜 →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (k : ℕ) (A : Fin k → AbelianRealization F L)
    (e : ∀ i, Module.End ℚ_[2] (Space (2 * (A i).dimension))) (U : Set (SquareClass F)),
    (∀ i, A i ∈ 𝒜 F L) → (∀ i, IsTotallyRealField (A i).Endomorphisms) →
    (∀ i, IsCommutantIdempotent (A i) (e i)) → PositiveLowerDensity U →
    Vanishes U (fun a => ∑ i, (componentRank (A i) (e i) a - componentDegree (A i) (e i))) ∧
    Vanishes U (fun a => ∑ i,
      ((A i).selmerCorank a - Module.finrank ℚ (A i).Endomorphisms)) ∧
    Tendsto (mass U fun a => ∀ i, ∀ f, IsCommutantIdempotent (A i) f →
      componentRank (A i) f a ≤ componentDegree (A i) f) atTop (𝓝 1)

/-- R0557 Selmer components of twists with commutative endomorphism algebras: given the semisimple
  abelian hypotheses (SemisimpleAbelianHypotheses 𝒜) for a class 𝒜 of 2-adic realizations, take a
  number field F with algebraic closure L, G = Gal(L/F), A ∈ 𝒜(F, L) with endomorphism field D, a
  primitive idempotent e of the commutant End_G(V) of the Galois action on the 2-adic space V of A,
  and a set U of quadratic characters of F of positive lower density by relative discriminant norm,
  with moments taken on U in this ordering. For each twist with Selmer space S put s(f) = dim_ℚ₂(fS)
  for each idempotent f of End_G(V), and let d(e) be the dimension over ℚ₂ of e R, where R is the
  ℚ₂-span of the image of D in End(V). If e is self-adjoint for the Weil pairing, all positive
  integer moments of max(s(e) − d(e), 0) tend to zero, and if moreover e u is not self-adjoint for
  some u in the image of D, all positive integer moments of s(e) tend to zero. If the Weil adjoint
  e' of e differs from e, all positive integer moments of min(s(e), s(e')) tend to zero. It extends
  the Selmer clause of R0542 for complex multiplication -/
def CommutativeSelmerComponents : Prop :=
  ∀ 𝒜 : RealizationClass, SemisimpleAbelianHypotheses 𝒜 →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (A : AbelianRealization F L) (e : Module.End ℚ_[2] (Space (2 * A.dimension)))
    (U : Set (SquareClass F)), A ∈ 𝒜 F L → (∀ x y : A.Endomorphisms, x * y = y * x) →
    IsPrimitiveIdempotent A e → PositiveLowerDensity U →
    (IsWeilAdjoint A e e → Vanishes U fun a => componentRank A e a - componentDegree A e) ∧
    (IsWeilAdjoint A e e →
      (∃ u, ¬ IsWeilAdjoint A (e * A.endAction u) (e * A.endAction u)) →
      Vanishes U (componentRank A e)) ∧
    (∀ e', IsWeilAdjoint A e e' → e' ≠ e →
      Vanishes U fun a => min (componentRank A e a) (componentRank A e' a))

end B0204.Statements
