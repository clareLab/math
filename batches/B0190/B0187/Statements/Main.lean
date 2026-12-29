module

public import B0187.Statements.Definitions

@[expose] public section

namespace B0187.Statements

open B0062.Statements (EL HasPropertyT IsLinearSofic)

universe u v

def HasCommonKazhdanGroup (k : Type v) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (d : ∀ j, G j → G j → ℝ) : Prop :=
  ∃ (S : Type) (_ : Group S) (e : S → S → ℝ) (ι : ∀ j, G j →* S),
    Infinite S ∧ IsSimpleGroup S ∧ Group.FG S ∧ HasPropertyT S ∧
    (∀ m : ℕ, 2 ≤ m → ∃ π : EL 5 (FreeAlgebra ℤ (Fin m)) →* S, Function.Surjective π) ∧
    IsRankMetric k S e ∧ ∀ j, Function.Injective (ι j) ∧
      ∀ g h, 8 / 25 * d j g h ≤ e (ι j g) (ι j h) ∧ e (ι j g) (ι j h) ≤ 2 / 5 * d j g h

def HasCommonUnitGroup (k : Type v) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)]
    (d : ∀ j, G j → G j → ℝ) : Prop :=
  ∃ (D : Type v) (_ : Ring D) (r : RankFunction D) (f : ∀ j, G j →* Dˣ),
    Countable D ∧ Infinite D ∧ IsSimpleRing D ∧ IsGeneratedAsRing 2 D ∧
    r.IsUnique ∧ r.IsFaithful ∧
    IsMatrixRealizable k r ∧
    ∃ (B : Type v) (_ : Ring B) (i : B →+* D) (b : Bˣ), IsRegularSubring i r ∧
      ∀ j, Function.Injective (f j) ∧
        (∀ g h, r 1 1 (Matrix.of fun _ _ => (f j g).val - (f j h).val) = d j g h) ∧
        ∀ g, ∃ a : Bˣ, Units.map i.toMonoidHom (a * b * a⁻¹ * b⁻¹) = f j g

def CommonEmbedding (P : ∀ (k : Type v) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)],
    (∀ j, G j → G j → ℝ) → Prop) : Prop :=
  ∀ (k : Type v) [Field k] (G : ℕ → Type u) [∀ j, Group (G j)], (∀ j, Countable (G j)) →
    (∀ d : ∀ j, G j → G j → ℝ, (∀ j, IsRankMetric k (G j) (d j)) → P k G d) ∧
    ((∀ j, IsLinearSofic k (G j)) → ∃ d : ∀ j, G j → G j → ℝ,
      (∀ j, IsRankMetric k (G j) (d j) ∧ ∀ g, g ≠ 1 → 1 / 3 ≤ d j g 1) ∧ P k G d)

/-- R0491 Two-generated envelopes preserving all ranks: every unital algebra A of countable
  dimension over a field k embeds unitally in a two-generated k-algebra D, infinite if A ≠ 0 and
  two-generated as a ring if A is countable. Restriction is an affine homeomorphism of normalized
  Sylvester matrix rank spaces preserving and reflecting faithfulness and rank-preserving k-algebra
  realizability in matrix rank ultraproducts over k indexed by ℕ. Compatible unital embeddings of
  M_{2^m}(A) under diagonal doubling extend the inclusion with the induced normalized ranks and
  approximate each finite rectangular matrix over D uniformly over all ranks as m → ∞. The centres
  agree. Contraction of two-sided ideals is surjective and reflects zero. Simplicity, linear
  soficity over k and locally subexponential growth each hold for D iff they hold for A. For
  countable unital rings the same holds with two ring generators and ring realizability over each
  field, omitting soficity and growth. Over every field k, no singly generated unital k-algebra
  contains M₂(k) as a unital k-subalgebra -/
def TwoGeneratedEnvelopes : Prop :=
  AlgebraEnvelope.{u,v} ∧ RingEnvelope.{u,v} ∧
  ∀ (k : Type v) [Field k] (D : Type u) [Ring D] [Algebra k D], IsGeneratedAsAlgebra k 1 D →
    ∀ f : Matrix (Fin 2) (Fin 2) k →ₐ[k] D, ¬ Function.Injective f

/-- R0492 Two-generated envelopes without a unit assumption: every associative algebra A of
  countable dimension over a field k embeds multiplicatively and k-linearly in an infinite
  two-generated unital k-algebra D, two-generated as a ring if k is countable. D is linear sofic
  over k exactly when A is linear sofic over k without a unit requirement, and has locally
  subexponential growth exactly when A does -/
def NonUnitalAlgebras : Prop :=
  ∀ (k : Type v) [Field k] (A : Type u) [NonUnitalRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A],
    HasCountableDimension k A →
    ∃ (D : Type (max u v)) (_ : Ring D) (_ : Algebra k D) (f : A →ₙₐ[k] D),
      Function.Injective f ∧ Infinite D ∧ IsGeneratedAsAlgebra k 2 D ∧
      (IsLinearSoficAlgebra k D ↔ IsLinearSoficNonUnital k A) ∧
      (Countable k → IsGeneratedAsRing 2 D) ∧
      (HasLocallySubexponentialGrowth k D ↔ HasLocallySubexponentialGrowthNonUnital k A)

/-- R0493 Simple extensions with a unique rank: for every field k and countable unital ring A with a
  faithful matrix rank r realized in a matrix rank ultraproduct over k indexed by ℕ, there are
  unital embeddings A ⊆ B ⊆ D with B countable, simple and von Neumann regular and D countably
  infinite, simple and two-generated. B and D have a unique normalized Sylvester matrix rank,
  faithful, realizable over k and extending r. Over B, r(X) < r(Y) implies X = PYQ for some P,Q. B ⊆
  D has the centre and dyadic matrix properties of R0491. For a k-algebra A with a k-linear
  realization all embeddings and realizations can be k-linear, with two ring generators for D -/
def UniqueRankExtensions : Prop :=
  UniqueRankRing.{u,v} ∧ UniqueRankAlgebra.{u,v}

/-- R0494 Common simple Kazhdan envelopes for linear sofic groups: for every field k and sequence of
  countable groups G_j with metrics d_j induced by embeddings in ℕ-indexed metric ultraproducts of
  GL_n(k) with normalized rank distance, there are an infinite finitely generated simple Kazhdan
  group S, a quotient of EL₅(ℤ⟨X₁,…,X_m⟩) for every m ≥ 2, such a metric e on S and embeddings ι_j
  into S with 8d_j(g,h)/25 ≤ e(ι_j(g),ι_j(h)) ≤ 2d_j(g,h)/5 for all g,h. For groups linear sofic
  over k one can choose d_j with d_j(g,1) ≥ 1/3 for g ≠ 1. For A_n = diag(−1,1,…,1) in GL_n(ℚ), n ≥
  1, the normalized rank of A_n − I is 1/n and that of Ad(A_{5n}) − I on M_{5n}(ℚ) divided by 1/n is
  (10 − 2/n)/25 -/
def SimpleKazhdanGroups : Prop :=
  CommonEmbedding.{u,v} HasCommonKazhdanGroup ∧ ConjugationConstants

/-- R0495 Isometric embeddings by single commutators: for every field k and sequence of countable
  groups G_j with rank metrics d_j as in R0494 there are a countably infinite two-generated simple
  unital ring D with a unique normalized Sylvester matrix rank r, faithful and realizable in a
  matrix rank ultraproduct over k indexed by ℕ, and embeddings f_j into Dˣ with r(f_j(g) − f_j(h)) =
  d_j(g,h) for all g,h. There is a countable simple von Neumann regular unital subring B ⊆ D with
  unique normalized Sylvester matrix rank r|B and comparison as in R0493, and a fixed b ∈ Bˣ such
  that for every j,g there is an a ∈ Bˣ with f_j(g) = aba⁻¹b⁻¹. For groups linear sofic over k one
  can choose d_j with d_j(g,1) ≥ 1/3 for g ≠ 1 -/
def IsometricCommutators : Prop :=
  CommonEmbedding.{u,v} HasCommonUnitGroup

end B0187.Statements
