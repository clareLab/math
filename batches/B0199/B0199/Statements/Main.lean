module

public import B0199.Statements.Formulas

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

section Conclusions

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

def CyclicRealization.SelmerVanishesAlmostAlways (A : CyclicRealization p F L) : Prop :=
  (∀ U, PositiveLowerDensityP p L (charSample p L A.badPrimes) U →
    Tendsto (massIn p L (charSample p L A.badPrimes) U fun χ => A.selmerTwist χ = ⊥)
      atTop (𝓝 1)) ∧
  ∀ U, PositiveLowerDensityP p L (discSample p L) U →
    Tendsto (massIn p L (discSample p L) U fun χ => A.selmerTwist χ = ⊥) atTop (𝓝 1)

def StableAlmostAlways {k l : ℕ} (A : Fin k → CyclicRealization p F L)
    (X : Fin l → CurveRealization p F L) : Prop :=
  Tendsto (fieldMass p F L fun B => (∀ i, (A i).pointsOver B = (A i).pointsOver ⊥ ∧
    (A i).corank B = (A i).corank ⊥) ∧
    ∀ j, {x : (X j).Pts | ∀ g ∈ B.fixingSubgroup, g • x = x} = {x | ∀ g : Gal(L/F), g • x = x})
    atTop (𝓝 1)

end Conclusions

structure SelmerHypotheses (𝒜 : CyclicRealizationClass) : Prop where
  /-- For every odd prime p and every number field K with algebraic closure L, the field asks for
  additive maps inv_v from the μ_p-valued 2-cochains of the decomposition group G_v to ℤ/p, one
  for every place v, finite or infinite, with the properties below; the local invariants through
  H²(K_v, μ_p) → Br(K_v)[p] have them. Reciprocity: at every place inv_v vanishes on coboundaries
  of locally constant cochains, and a continuous global 2-cocycle has finitely many nonzero local
  invariants with sum zero, Neukirch, Schmidt and Wingberg, Cohomology of Number Fields (2nd ed.,
  electronic edition 2.3), Theorem 8.1.17, through H²(K, μ_p) → Br(K)[p]. Frobenius normalisation
  up to a common unit per field: there is one unit c of ℤ/p, the same for all q, such that at
  every prime q ∤ p of norm ≡ 1 mod p, for every continuous homomorphism x : G_q → ℤ/p trivial on
  inertia, every π ∈ Kˣ with ord_q π = 1 and every arithmetic Frobenius φ in G_q, the invariant of
  the cup product of x with the Kummer cocycle of π is c x(φ), ibid. Proposition 7.2.12. Local
  conditions when μ_p ⊂ K, at every finite prime w: the pairing of the continuous homomorphisms
  G_w → ℤ/p with the continuous homomorphisms G_w → μ_p by inv_w of the cup product is
  nondegenerate on both sides, Tate duality, ibid. Theorem 7.2.6, and there are p^(2 + [K_w : ℚ_p])
  continuous homomorphisms G_w → ℤ/p if w | p and p² otherwise, ibid. Corollary 7.3.9. -/
  coreInputs : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → CoreInputs p
  /-- Local–global principle for the Brauer group: Br(K) → ⊕_v Br(K_v) is injective, Neukirch,
  Schmidt and Wingberg, Cohomology of Number Fields (2nd ed., electronic edition 2.3), Theorem
  8.1.17. The field states it for every number field K with algebraic closure L: a continuous
  2-cocycle of Gal(L/K) in Lˣ whose restriction to the decomposition group at every place, finite
  or infinite, is the coboundary of a locally constant cochain is itself the coboundary of a
  locally constant cochain. -/
  brauerInjectivity : BrauerInjectivityP
  /-- Continuity of the Galois action on the rational p-adic Tate module: the field asks that
  (g, x) ↦ A.rep g x be jointly continuous on Gal(L/F) × ℚ_p^(2 dim A). Milne, Abelian Varieties
  (v2.00, 2008), IV §3, p. 141. -/
  continuity : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, ContinuityP A
  /-- Endomorphisms defined over the base field commute with the Galois action on the rational Tate
  module: every element of A.Endomorphisms, acting on ℚ_p^(2 dim A) through A.endAction, commutes
  with A.rep g for every g ∈ Gal(L/F). Milne, Abelian Varieties (v2.00, 2008), I, Remark 10.17. -/
  equivariance : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, EquivarianceP A
  /-- Faltings's theorem (semisimplicity and the Tate conjecture): constantterm/gln at
  9924a353b78b2920c20fdf585ae0e302d6206451,
  Motives/AbelianVarieties/ClassicalResults/AbelianVarieties/PeriodTheorem/Main.lean,
  AbelianMotives.ClassicalResults₂.PeriodTheorem.faltings; printed: Milne, Abelian Varieties
  (v2.00, 2008), IV, Theorems 1.2 and 1.3. The field asks that A.rep be semisimple, that every
  ℚ_p-linear endomorphism of ℚ_p^(2 dim A) commuting with A.rep lie in the ℚ_p-span of the image
  of A.endAction, and that ℚ-linearly independent elements of A.Endomorphisms have ℚ_p-linearly
  independent images under A.endAction. That declaration gives the semisimplicity and the
  span of the commutant by the endomorphisms; the third clause, that rationally independent
  endomorphisms stay independent on the Tate module, is the injectivity in I, Theorem 10.15. -/
  faltings : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, FaltingsP A
  /-- Existence of a polarisation over the base field: openai/math at
  0364b3e06d1c3b91010358658966a9ae79491f15,
  lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/AV/PolarizationExists.lean,
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.exists_isPolarization. That declaration
  gives only the existence of a polarisation; the properties of its Weil pairing and the Rosati
  adjoint formula are classical: Milne, Abelian Varieties (v2.00, 2008), I, §13 (opening
  paragraphs and Proposition 13.2) and §14 (opening display). The field asks that A.weil be
  alternating with zero left kernel, satisfy A.weil (g x) (g y) = χ(g) A.weil x y for the p-adic
  cyclotomic character χ and every g ∈ Gal(L/F), take values in ℤ_p on A.lattice, and satisfy
  A.weil (A.endAction u x) y = A.weil x (A.endAction (A.rosati u) y). -/
  polarisation : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, PolarisationP A
  /-- Néron–Ogg–Shafarevich criterion: openai/math at 0364b3e06d1c3b91010358658966a9ae79491f15,
  lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/AV/NOSGlobal.lean,
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.goodAt_iff_inertia; printed: Milne,
  Abelian Varieties (v2.00, 2008), IV, Theorem 3.5. The field asks that A.badPrimes contain the
  primes above p and that, for every prime q outside A.badPrimes, the inertia group of every prime
  of L above q act trivially through A.rep; this is one direction of the criterion (good reduction
  gives an unramified Tate module) when A.badPrimes contains the primes of bad reduction. -/
  neronOggShafarevich : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, NeronOggShafarevichP A
  /-- Weil's Riemann hypothesis at primes of good reduction: openai/math at
  0364b3e06d1c3b91010358658966a9ae79491f15,
  lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/GS/TracePlusTate.lean,
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.pureAt_tateRep. That declaration gives the
  absolute values of the Frobenius eigenvalues; that the characteristic polynomial of Frobenius
  has integer coefficients is the comparison with the reduction: Milne, Abelian Varieties
  (v2.00, 2008), IV §3, paragraph before Theorem 3.7, with II, Theorem 1.1. The field asks, at
  every prime q outside A.badPrimes and for every arithmetic Frobenius φ at every prime of L above
  q, that the characteristic polynomial of A.rep φ have integer coefficients and all its complex
  roots of absolute value √N(q). -/
  weilBound : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, WeilBoundP A
  /-- The field asks that A.lattice be the image of ℤ_p^(2 dim A) under a ℚ_p-linear automorphism
  of ℚ_p^(2 dim A), hence a full ℤ_p-lattice, and be stable under A.rep. For the Tate module T_pA
  in V_pA: Milne, Abelian Varieties (v2.00, 2008), I, Remark 7.3 (A[pⁿ] is free of rank 2 dim A
  over ℤ/pⁿ). -/
  torsion : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, TorsionP A
  /-- At every place v, finite or infinite, and for every homomorphism ψ : G_v → ℤ/p, continuous or
  not, the field asks that the subspace A.twistKummer v ψ of H¹(G_v, (ℚ_p^(2 dim A) ⊗ ℚ_p(μ_p))_ψ)
  be stable under the maps induced by A.endAction u ⊗ 1 for every u and by 1 ⊗ ζ_p. For the
  rational local Kummer images of the twist of A ⊗ ℤ[ζ_p] by a local character, End⁰(A) and ζ_p
  act on the twist by Mazur, Rubin and Silverberg, Twisting commutative algebraic groups
  (arXiv:math/0609066v2), Theorem 5.5(iv), and the Kummer map is natural in the variety (the
  Kummer sequence of Milne, Arithmetic Duality Theorems (2nd ed., 2006), I, §6, before
  Proposition 6.4). -/
  twistKummerEnd : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, TwistKummerEndP A
  /-- Tate local duality at finite levels: the level-pⁿ Kummer images of the twist and of its dual
  are exact annihilators under the cup product with the Weil pairing, Milne, Arithmetic Duality
  Theorems (2nd ed., 2006), I, Corollary 3.4 with Remark 3.7 at the archimedean places; the dual
  images are transported to the dual lattice of the twisted Weil form by the element of
  ℚ_p(μ_p)ˣ relating that form to the Weil pairing of the induced polarisation. The field asks, at
  every place v, for every continuous ψ : G_v → ℤ/p and every n ≥ 1, that A.kummerLevel n v ψ
  consist of level-pⁿ cocycles in A.latticeO and A.dualKummerLevel n v ψ of level-pⁿ cocycles in
  A.dualLatticeO (locally constant cochains with values in the lattice satisfying the cocycle
  relation modulo pⁿ times the lattice), and that each of the two sets be exactly the set of
  level-pⁿ cocycles in its lattice whose cup product under weilD with every member of the other set
  is a coboundary modulo pⁿ. -/
  tateDuality : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, TateDualityP A
  /-- For each realization, one integer N ≥ 0 works for both lattices, every place, every continuous
  local character and every n ≥ 1. Each level-pⁿ Kummer cocycle lifts up to a coboundary to an
  integral cocycle with rational Kummer class. Conversely, p^N times any such integral cocycle
  agrees modulo pⁿ with a level-pⁿ Kummer cocycle. Use the compatible Kummer sequences and Milne,
  Arithmetic Duality Theorems (2nd ed., 2006), I, Lemma 3.3 at finite places and Remark 3.7 at real
  places. At complex places H¹ vanishes. -/
  kummerLevels : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, KummerLevelsP A
  /-- Lower bound c X^(1/(p-1)) (log X)^(κ-1) for the number of cyclic extensions of degree p
  with absolute discriminant at most X, from the count of abelian extensions by discriminant:
  Frei, Loughran and Newton, The Hasse norm principle for abelian extensions (arXiv:1508.02518),
  Theorem 1.7 with all local conditions allowed (relative discriminant norm at most B, exponent
  1/(p - 1), polynomial in log B of degree κ - 1 with positive leading coefficient); the field
  uses |disc B| = |disc F|^p N(𝔡_{B/F}). The field asks, for every prime p and every number field
  F with algebraic closure L, for one c > 0 such that for all sufficiently large X at least
  c X^(1/(p-1)) (log X)^(κ-1) subfields B ⊂ L Galois of degree p over F have |disc B| ≤ X, where
  κ = (p - 1)/[F(μ_p) : F]. -/
  cyclicFieldCount : CyclicFieldsLowerBound

structure MomentHypotheses (𝒜 : CyclicRealizationClass) : Prop extends SelmerHypotheses 𝒜 where
  /-- For a nontrivial continuous character χ cutting out B/F, Res_{B/F} A is isogenous to A times
  the twist of A ⊗ ℤ[ζ_p] by χ, Mazur, Rubin and Silverberg, Twisting commutative algebraic groups
  (arXiv:math/0609066v2), Theorem 5.2, whose Tate module is the twisted one, ibid. Theorem 2.2(iii);
  with Shapiro's lemma, Neukirch, Schmidt and Wingberg, Cohomology of Number Fields (2nd ed.,
  electronic edition 2.3), Proposition 1.6.4, the p^∞-Selmer corank over B is that over F plus the
  dimension of the rational Selmer space of the twist. The field asks that A.corank B equal
  A.corank F plus the ℚ_p-dimension of that Selmer space for every such χ, where A.corank is the
  assigned corank and the Selmer space has the subspaces A.twistKummer at A.badPrimes and at the
  infinite places and zero elsewhere. -/
  selmerShapiro : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, SelmerShapiroP A

structure StabilityHypotheses (𝒜 : CyclicRealizationClass) (𝒞 : CurveRealizationClass) : Prop
    extends MomentHypotheses 𝒜 where
  /-- Mordell–Weil theorem: google-deepmind/formal-papers at
  7f25530861ff70bbdf0eaaf1e2710275dd63c378,
  PaperLib/AlgebraicGeometry/AbelianVariety/MordellWeil.lean,
  TauCeti.AlgebraicGeometry.AbelianVariety.mordellWeil_fg. That declaration states that the
  group of rational points over a number field is finitely generated; the field applies it to the
  finite extensions of F inside L: for each such K it asks that the Gal(L/K)-fixed subgroup of
  A.Geo be finitely generated. -/
  mordellWeil : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, MordellWeilP A
  /-- Every geometric point is defined over some finite extension K/F in L. Its stabilizer contains
  the open subgroup Gal(L/K) of Gal(L/F). See Milne, Abelian Varieties (v2.00, 2008), IV §3,
  p. 141. The field asks only that the stabilizer in Gal(L/F) of every element of A.Geo be open. -/
  geoDiscrete : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, GeoDiscreteP A
  /-- For every integer N ≥ 1 the field requires finite N-torsion in A.Geo. For an abelian variety
  in characteristic zero the geometric N-torsion has order N^(2 dim A) by Milne, Abelian Varieties
  (v2.00, 2008), I, Remark 7.3. -/
  torsionFinite : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, TorsionFiniteP A
  /-- One positive integer kills all torsion over extensions of degree at most p. At a prime of good
  reduction the reduction map is bijective on ℓⁿ-torsion for ℓ different from the residue
  characteristic, Milne, Abelian Varieties (v2.00, 2008), IV, proof of Theorem 3.5, and the
  reduction has at most (1 + √q)^(2 dim A) points over a field with q elements, ibid. II, Theorem
  1.1. Two good primes of distinct residue characteristics bound all torsion. -/
  torsionBoundedDegree : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, TorsionBoundedDegreeP A
  /-- For every nontrivial continuous character χ cutting out B/F the field asks only the
  inequality rank A(B) ≤ rank A(F) + the ℚ_p-dimension of the rational Selmer space of the twist
  by χ, with A.twistKummer at A.badPrimes and at the infinite places and zero elsewhere; here
  rank A(K) is the ℚ-dimension of ℚ ⊗_ℤ of the Gal(L/K)-fixed subgroup of A.Geo. For an abelian
  variety A with twist A^χ, rank A(B) = rank A(F) + rank A^χ(F), from the isogeny of Mazur, Rubin
  and Silverberg, Twisting commutative algebraic groups (arXiv:math/0609066v2), Theorem 5.2, and
  the Kummer map embeds A^χ(F) ⊗_ℤ ℚ_p into the rational Selmer space of A^χ, Milne, Arithmetic
  Duality Theorems (2nd ed., 2006), I, Proposition 6.4. -/
  rankShapiro : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, RankShapiroP A
  /-- The field asks that X.jacobian lie in 𝒜, that X.abel : X.Pts → Pic₁ be injective and
  Galois-equivariant, that Gal(L/F) act on Pic₁ and Picₚ compatibly with their torsor structures
  under X.jacobian.Geo, that X.sum from p-tuples in Pic₁ to Picₚ be Galois-equivariant, symmetric
  and satisfy X.sum (aᵢ + yᵢ) = (∑ aᵢ) + X.sum (yᵢ), and that every element of X.Pts have open
  stabilizer. A smooth projective geometrically integral curve of positive genus embeds
  Galois-equivariantly in its degree-one Picard torsor: Milne, Abelian Varieties (v2.00, 2008),
  III, Theorem 1.6 (the Jacobian) and Proposition 2.3 (the Abel–Jacobi map is a closed immersion
  after choosing a geometric base point). -/
  abelJacobi : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ X ∈ 𝒞 p F L, X.jacobian ∈ 𝒜 p F L ∧ AbelJacobiP X

structure GeneralSelmerHypotheses (𝒜 : CyclicRealizationClass) : Prop
    extends SelmerHypotheses 𝒜 where
  /-- Greenberg–Wiles formula for Selmer groups of a finite Galois module and its dual: Darmon,
  Diamond and Taylor, Fermat's Last Theorem (Current Developments in Mathematics 1995),
  Theorem 2.19, over every number field. The field states it for every prime p and every n:
  finite discrete Gal(L/F)-modules X and Y with a pairing X × Y → ℤ/pⁿ nondegenerate on both sides
  and multiplied by the cyclotomic character, a finite set S of primes containing those above p
  with X unramified at each finite v ∉ S, and subgroups C_v of H¹(G_v, X) at every place, equal to
  the unramified subgroup at each finite v ∉ S. Use the annihilators of the C_v for Y. Both Selmer
  groups are finite and #Sel(X) #Y^G ∏_{v ∈ S ∪ ∞} #X^(G_v) = #Sel(Y) #X^G ∏_{v ∈ S ∪ ∞} #C_v. -/
  greenbergWiles : GreenbergWilesFormula
  /-- At each finite place, the twist of A ⊗ ℤ[ζ_p] by a continuous local character has finite
  p-primary torsion over the completion, equivalently no nonzero invariants in its rational Tate
  module. Apply Milne, Arithmetic Duality Theorems (2nd ed., 2006), I, Lemma 3.3 to the twist of
  Mazur, Rubin and Silverberg (arXiv:math/0609066v2), Theorems 2.2(iii) and 5.5(i). -/
  localTorsionFinite : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, LocalTorsionFiniteP A
  /-- Tate's local Euler characteristic formula with local duality for H²: Neukirch, Schmidt and
  Wingberg, Cohomology of Number Fields (2nd ed., electronic edition 2.3), Theorems 7.3.1 and
  7.2.6; Milne, Arithmetic Duality Theorems (2nd ed., 2006), I, Theorem 2.8 and Corollary 2.3. The
  field asks, for every prime p, every n and finite discrete modules X and Y with a pairing
  X × Y → ℤ/pⁿ nondegenerate on both sides and multiplied by the cyclotomic character, at every
  finite prime q: #H¹(G_q, X) = #X^(G_q) #Y^(G_q) N(q)^(v_q(#X)). -/
  localEulerCharacteristic : LocalEulerCharacteristicFormula
  /-- For finite Galois modules X and Y with a perfect pairing X × Y → ℤ/pⁿ equivariant up to the
  cyclotomic character, at every prime not above p at which X and Y are unramified, the
  annihilator of the unramified classes of X under the local cup product pairing is the group of
  unramified classes of Y: Neukirch, Schmidt and Wingberg, Cohomology of Number Fields (2nd ed.,
  electronic edition 2.3), Theorem 7.2.15; Milne, Arithmetic Duality Theorems (2nd ed., 2006), I,
  Theorem 2.6. -/
  unramifiedOrthogonal : UnramifiedOrthogonalFormula
  /-- The field asks, for every family of continuous homomorphisms ψ_q : G_q → ℤ/p at the finite
  primes q, all a ∈ A.Endomorphisms and k ∈ ℕ, that the sum over q ∈ A.badPrimes above p of the
  traces of (A.endAction a ⊗ 1)(1 ⊗ ζ_p)^k on A.twistKummer q ψ_q (taken as zero unless this map
  commutes with the twisted action and preserves that subspace) equal Tr_{F/ℚ} of the trace of
  A.lie a on F^(dim A) times the trace of ζ_p^k on ℚ_p(μ_p). At the primes above p the rational
  Kummer image of the twist is its Lie algebra through the logarithm, which gives an open subgroup
  of finite index of the local points isomorphic to a power of the valuation ring, Milne,
  Arithmetic Duality Theorems (2nd ed., 2006), I, Lemma 3.3 and its proof; the twist is
  isomorphic to a power of A over the field cut out by the character, Mazur, Rubin and
  Silverberg (arXiv:math/0609066v2), Theorem 5.5(iii), compatibly with End⁰(A) by Theorem
  5.5(iv); and the sum over q | p of Tr_{F_q/ℚ_p} is Tr_{F/ℚ}, as F ⊗ ℚ_p is the product of the
  completions. -/
  lieComparison : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, LieComparisonP A
  /-- For an embedding L ↪ ℂ, the exponential map Lie(A) ⊗_F ℂ → A(ℂ) is surjective with kernel a
  full lattice Λ satisfying Λ ⊗_ℤ ℤ_p ≃ T_pA. See Milne, Abelian Varieties (v2.00, 2008), I,
  Proposition 2.1 and Remark 7.3. At a real place complex conjugation fixes Lie(A) ⊗_F ℝ. The sum of
  the archimedean local traces is Tr_{F/ℚ}. The field asks, for every choice at each infinite
  place v of c_v ∈ G_v with c_v² = 1 and G_v ⊆ {1, c_v}, and every a ∈ A.Endomorphisms, that the
  sum over v of half the trace of A.endAction a (1 + A.rep c_v) equal Tr_{F/ℚ} of the trace of
  A.lie a on F^(dim A). -/
  lieComparisonInfinity : ∀ (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F]
    [Field L] [Algebra F L] [IsAlgClosure F L], ∀ A ∈ 𝒜 p F L, LieComparisonInfinityP A

structure GeneralMomentHypotheses (𝒜 : CyclicRealizationClass) : Prop
    extends GeneralSelmerHypotheses 𝒜, MomentHypotheses 𝒜

structure GeneralStabilityHypotheses (𝒜 : CyclicRealizationClass) (𝒞 : CurveRealizationClass) :
    Prop extends GeneralMomentHypotheses 𝒜, StabilityHypotheses 𝒜 𝒞

end B0199.Cyclic

namespace B0199.Statements

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Filter Topology

open scoped Classical in
/-- R0544 Generating Selmer classes for odd primes: assume Brauer injectivity over every number
  field (BrauerInjectivityP) and, for the odd prime p, the local invariant hypotheses CoreInputs p
  (reciprocity, Frobenius normalisation up to a common unit per field, and nondegenerate local
  pairings and local character counts over fields containing μ_p). Let F be a number field with
  algebraic closure L, G = Gal(L/F) and V = ℚ_pⁿ a continuous G-module with a G-equivariant
  operator Z killed by the p-th cyclotomic polynomial, semisimple for G and Z together,
  unramified outside a finite set S of primes containing those above p, such that φx = Zⁱx for a
  Frobenius φ at a prime outside S and i ≥ 0 only for x = 0. For each place v and homomorphism
  ψ : G_v → ℤ/p on its decomposition group choose a subspace of H¹(G_v, V_ψ), where g acts on V_ψ
  by Z^ψ(g) g, stable under the automorphisms of V commuting with G and Z; use these conditions at
  S and infinity and zero elsewhere. Suppose a nonzero symmetric or alternating Z-invariant
  bilinear form V × V → ℚ_p(1) equivariant for G admits a nonzero rescaling integral on a lattice
  T stable under G and Z such that at S and infinity, for every ψ, any two T-valued cocycles
  representing allowed classes have zero cup product under the rescaled form in H²(G_v, μ_{p^k})
  for every integer k ≥ 1. Then for every continuous homomorphism χ : G → ℤ/p the Selmer space of
  the twist by χ has finite dimension r over ℚ_p, and for every real H only finitely many nontrivial
  χ have product of norms of ramified primes outside S at most H. Put s(H) = H (log H)^(κ - 1) with
  κ = (p - 1)/[F(μ_p) : F] and b = log log H. For each h ∈ ℕ the sum over these χ of (1 + r)^h,
  counted as zero unless some Selmer class is killed by no nonzero idempotent commuting with G
  and Z, is o(s(H)); there are families of ramification supports outside S depending on H
  outside which lie O_M(s(H) b^(-M)) of these χ for every integer M ≥ 0 and on which the sum of
  p^(r/(p - 1)) over the χ carrying such a class is O(s(H)); and for each h ∈ ℕ the sum of
  (1 + r)^(2h) over all these χ is O((1 + b)^(2h) s(H)). It is the odd-prime counterpart of
  R0540 -/
def GeneratingClassesOdd : Prop :=
  BrauerInjectivityP → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → CoreInputs p →
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)),
    Continuous (fun x : Gal(L/F) × SpaceP p n => ρ x.1 x.2) →
    (∀ g, Z * ρ g = ρ g * Z) → Polynomial.aeval Z (Polynomial.cyclotomic p ℚ_[p]) = 0 →
    (∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S) →
    SemisimpleP p ρ Z → UnramifiedOutsideP p L ρ S → NoRootFrobenius p L ρ Z S →
    StableP p L ρ Z C → β ≠ 0 → ((∀ x y, β x y = β y x) ∨ ∀ x y, β x y = -β y x) →
    (∀ x y, β (Z x) (Z y) = β x y) → IsCyclotomicP p L ρ β → IsotropicP p L ρ Z S C β →
    let r := selmerRankP p L ρ Z S C
    let gen := IsGeneratingP p L ρ Z S C
    let b := fun H : ℝ => Real.log (Real.log H)
    (∀ χ, FiniteDimensional ℚ_[p] (selmerP p L ρ Z S C χ)) ∧
    (∀ H, (charSample p L S H).Finite) ∧
    (∀ h : ℕ, Tendsto (fun H => (∑ᶠ χ ∈ charSample p L S H,
        if gen χ then (1 + (r χ : ℝ)) ^ h else 0) / scale p F L H) atTop (𝓝 0)) ∧
    (∃ (G : ℝ → Set (Set (PrimeIdeal F))) (K : ℝ),
      (∀ M : ℕ, ∃ C₁ : ℝ, ∀ᶠ H in atTop,
        ({χ | χ ∈ charSample p L S H ∧ supportSet p L S χ ∉ G H}.ncard : ℝ) * b H ^ M ≤
          C₁ * scale p F L H) ∧
      ∀ᶠ H in atTop, (∑ᶠ χ ∈ charSample p L S H,
        if supportSet p L S χ ∈ G H ∧ gen χ then (p : ℝ) ^ ((r χ : ℝ) / (p - 1)) else 0) ≤
          K * scale p F L H) ∧
    ∀ h : ℕ, ∃ C₂ : ℝ, ∀ᶠ H in atTop,
      (∑ᶠ χ ∈ charSample p L S H, (1 + (r χ : ℝ)) ^ (2 * h)) ≤
        C₂ * (1 + b H) ^ (2 * h) * scale p F L H

/-- R0545 Selmer vanishing in cyclic twists of odd prime degree: let 𝒜 be a class of abstract
  abelian variety realizations (CyclicRealizationClass). For an odd prime p, a number field F with
  algebraic closure L and A ∈ 𝒜 p F L put G = Gal(L/F), S = A.badPrimes, D = ℚ_p(μ_p) and
  V = A.rep ⊗ D. Say A has self-dual constituents if for every simple D[G]-submodule U of V some
  D[G]-endomorphism f of V pairs U with f(U) nontrivially under weilD p A.weil.
  For continuous homomorphism χ : G → ℤ/p take the rational Selmer space of V twisted by ζ_p^χ, with
  the prescribed Kummer subspaces at S and infinity and zero elsewhere. Under SelmerHypotheses 𝒜
  with A having self-dual constituents, or under GeneralSelmerHypotheses 𝒜 without this restriction,
  this space vanishes with limiting proportion one in every set of nontrivial χ of positive lower
  density, separately by the product of norms of ramified primes outside S and by the absolute
  discriminant of the field cut out by χ -/
def SelmerVanishing : Prop :=
  (∀ 𝒜 : CyclicRealizationClass, SelmerHypotheses 𝒜 → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L],
    ∀ A ∈ 𝒜 p F L, A.SelfDualConstituents → A.SelmerVanishesAlmostAlways) ∧
  ∀ 𝒜 : CyclicRealizationClass, GeneralSelmerHypotheses 𝒜 → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L],
    ∀ A ∈ 𝒜 p F L, A.SelmerVanishesAlmostAlways

/-- R0546 Diophantine stability in cyclic extensions of odd prime degree: let 𝒜 and 𝒞 be classes
  of abstract abelian variety and curve realizations (CyclicRealizationClass and
  CurveRealizationClass). For an odd prime p and a number field F with algebraic closure L take
  finite lists A_i ∈ 𝒜 p F L and X_j ∈ 𝒞 p F L. Assume StabilityHypotheses 𝒜 𝒞 with every A_i
  and every X_j.jacobian having self-dual constituents as in R0545, or GeneralStabilityHypotheses
  𝒜 𝒞 without this restriction. Among cyclic extensions B ⊂ L of F of degree p with |disc B| ≤ X,
  the proportion for which the Gal(L/B)-fixed points in every A_i.Geo and X_j.Pts equal the
  Gal(L/F)-fixed points and every A_i has the same assigned p^∞-Selmer corank over B as over F
  tends to one as X → ∞ -/
def DiophantineStability : Prop :=
  (∀ (𝒜 : CyclicRealizationClass) (𝒞 : CurveRealizationClass), StabilityHypotheses 𝒜 𝒞 →
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
      (k l : ℕ) (A : Fin k → CyclicRealization p F L) (X : Fin l → CurveRealization p F L),
      (∀ i, A i ∈ 𝒜 p F L) → (∀ i, (A i).SelfDualConstituents) → (∀ j, X j ∈ 𝒞 p F L) →
      (∀ j, (X j).jacobian.SelfDualConstituents) → StableAlmostAlways A X) ∧
  ∀ (𝒜 : CyclicRealizationClass) (𝒞 : CurveRealizationClass), GeneralStabilityHypotheses 𝒜 𝒞 →
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
      (k l : ℕ) (A : Fin k → CyclicRealization p F L) (X : Fin l → CurveRealization p F L),
      (∀ i, A i ∈ 𝒜 p F L) → (∀ j, X j ∈ 𝒞 p F L) → StableAlmostAlways A X

end B0199.Statements
