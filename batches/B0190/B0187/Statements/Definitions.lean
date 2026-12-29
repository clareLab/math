module

public import B0187.Statements.Ranks
public import B0187.Statements.Groups
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace B0187.Statements

noncomputable section

open B0062.Statements (HasPropertyT EL)

universe u v

def signFlip (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.diagonal fun i => if i.val = 0 then -1 else 1

def rankLength {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : ℝ :=
  ((A - 1).rank : ℝ) / n

def conjugationDefect {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] Matrix (Fin n) (Fin n) ℚ :=
  LinearMap.mulLeft ℚ A ∘ₗ LinearMap.mulRight ℚ A⁻¹ - LinearMap.id

def adjointLength {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : ℝ :=
  (Module.finrank ℚ (LinearMap.range (conjugationDefect A)) : ℝ) / (n : ℝ) ^ 2

def HasIdealIntersectionAndSurjectiveContraction {A D : Type u} [Ring A] [Ring D]
    (f : A →+* D) : Prop :=
  Function.Surjective (TwoSidedIdeal.comap f) ∧
  ∀ I : TwoSidedIdeal D, I ≠ ⊥ → ∃ a : A, a ≠ 0 ∧ f a ∈ I

def AlgebraEnvelope : Prop :=
  ∀ (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A], HasCountableDimension k A →
    ∃ (D : Type u) (_ : Ring D) (_ : Algebra k D) (f : A →ₐ[k] D),
      Function.Injective f ∧ (Nontrivial A → Infinite D) ∧ IsGeneratedAsAlgebra k 2 D ∧
      (Countable A → IsGeneratedAsRing 2 D) ∧ IsRankHomeomorphism (f : A →+* D) ∧
      (∀ r : RankFunction D, IsSylvesterRank r →
        (r.IsFaithful ↔ (RankFunction.comap (f : A →+* D) r).IsFaithful) ∧
        (IsAlgebraRealizable k r ↔
          IsAlgebraRealizable k (RankFunction.comap (f : A →+* D) r))) ∧
      IsDyadicMatrixCompletion (f : A →+* D) ∧ HasSameCentre (f : A →+* D) ∧
      HasIdealIntersectionAndSurjectiveContraction (f : A →+* D) ∧
      (IsSimpleRing D ↔ IsSimpleRing A) ∧
      (IsLinearSoficAlgebra k D ↔ IsLinearSoficAlgebra k A) ∧
      (HasLocallySubexponentialGrowth k D ↔ HasLocallySubexponentialGrowth k A)

def RingEnvelope : Prop :=
  ∀ (A : Type u) [Ring A], Countable A →
    ∃ (D : Type u) (_ : Ring D) (f : A →+* D),
      Function.Injective f ∧ (Nontrivial A → Infinite D) ∧ IsGeneratedAsRing 2 D ∧
      IsRankHomeomorphism f ∧
      (∀ r : RankFunction D, IsSylvesterRank r →
        (r.IsFaithful ↔ (RankFunction.comap f r).IsFaithful) ∧
        ∀ (k : Type v) [Field k],
          IsMatrixRealizable k r ↔ IsMatrixRealizable k (RankFunction.comap f r)) ∧
      IsDyadicMatrixCompletion f ∧ HasSameCentre f ∧
      HasIdealIntersectionAndSurjectiveContraction f ∧
      (IsSimpleRing D ↔ IsSimpleRing A)

def UniqueRankRing : Prop :=
  ∀ (k : Type v) [Field k] (A : Type u) [Ring A] (r : RankFunction A),
    Countable A → r.IsFaithful → IsMatrixRealizable k r →
    ∃ (B : Type v) (_ : Ring B) (D : Type v) (_ : Ring D)
      (i : A →+* B) (j : B →+* D) (t : RankFunction D),
      Function.Injective i ∧ Function.Injective j ∧ Countable B ∧
      IsVonNeumannRegular B ∧ IsSimpleRing B ∧ (RankFunction.comap j t).IsUnique ∧
      StrictRankComparison (RankFunction.comap j t) ∧
      (RankFunction.comap j t).IsFaithful ∧ IsMatrixRealizable k (RankFunction.comap j t) ∧
      HasSameCentre j ∧ IsDyadicMatrixCompletion j ∧
      Countable D ∧ Infinite D ∧ IsSimpleRing D ∧ IsGeneratedAsRing 2 D ∧
      t.IsUnique ∧ t.IsFaithful ∧
      IsMatrixRealizable k t ∧ RankFunction.comap (j.comp i) t = r

def UniqueRankAlgebra : Prop :=
  ∀ (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A] (r : RankFunction A),
    Countable A → r.IsFaithful → IsAlgebraRealizable k r →
    ∃ (B : Type v) (_ : Ring B) (_ : Algebra k B) (D : Type v) (_ : Ring D) (_ : Algebra k D)
      (i : A →ₐ[k] B) (j : B →ₐ[k] D) (t : RankFunction D),
      Function.Injective i ∧ Function.Injective j ∧ Countable B ∧
      IsVonNeumannRegular B ∧ IsSimpleRing B ∧ (RankFunction.comap (j : B →+* D) t).IsUnique ∧
      StrictRankComparison (RankFunction.comap (j : B →+* D) t) ∧
      (RankFunction.comap (j : B →+* D) t).IsFaithful ∧
      IsAlgebraRealizable k (RankFunction.comap (j : B →+* D) t) ∧
      HasSameCentre (j : B →+* D) ∧ IsDyadicMatrixCompletion (j : B →+* D) ∧
      Countable D ∧ Infinite D ∧ IsSimpleRing D ∧ IsGeneratedAsRing 2 D ∧
      t.IsUnique ∧ t.IsFaithful ∧
      IsAlgebraRealizable k t ∧ RankFunction.comap ((j.comp i : A →ₐ[k] D) : A →+* D) t = r

def SimpleKazhdanEnvelope : Prop :=
  ∀ (k : Type v) [Field k] (G : Type u) [Group G] (d : G → G → ℝ),
    Countable G → IsRankMetric k G d →
    ∃ (S : Type) (_ : Group S) (e : S → S → ℝ) (ι : G →* S),
      Infinite S ∧ IsSimpleGroup S ∧ Group.FG S ∧ HasPropertyT S ∧
      (∃ π : EL 5 (FreeAlgebra ℤ (Fin 4)) →* S, Function.Surjective π) ∧
      (∃ π : EL 5 (FreeAlgebra ℤ (Fin 2)) →* S, Function.Surjective π) ∧
      IsRankMetric k S e ∧ Function.Injective ι ∧
      ∀ g h, 8 / 25 * d g h ≤ e (ι g) (ι h) ∧ e (ι g) (ι h) ≤ 2 / 5 * d g h

def ConjugationConstants : Prop :=
  ∀ n : ℕ, 0 < n →
    rankLength (signFlip n) = 1 / (n : ℝ) ∧
    adjointLength (signFlip (5 * n)) / rankLength (signFlip n) = (10 - 2 / (n : ℝ)) / 25

def IsRegularSubring {B D : Type v} [Ring B] [Ring D] (j : B →+* D) (r : RankFunction D) :
    Prop :=
  Function.Injective j ∧ Countable B ∧ IsSimpleRing B ∧ IsVonNeumannRegular B ∧
  (RankFunction.comap j r).IsUnique ∧ StrictRankComparison (RankFunction.comap j r)

def IsometricCommutatorEmbedding : Prop :=
  ∀ (k : Type v) [Field k] (G : Type u) [Group G] (d : G → G → ℝ),
    Countable G → IsRankMetric k G d →
    ∃ (D : Type v) (_ : Ring D) (r : RankFunction D) (f : G →* Dˣ),
      Countable D ∧ Infinite D ∧ IsSimpleRing D ∧ IsGeneratedAsRing 2 D ∧
      r.IsUnique ∧ r.IsFaithful ∧
      IsMatrixRealizable k r ∧ Function.Injective f ∧
      (∀ g h, r 1 1 (Matrix.of fun _ _ => (f g).val - (f h).val) = d g h) ∧
      ∃ (B : Type v) (_ : Ring B) (j : B →+* D) (b : Bˣ), IsRegularSubring j r ∧
        ∀ g, ∃ a : Bˣ, Units.map j.toMonoidHom (a * b * a⁻¹ * b⁻¹) = f g

end

end B0187.Statements
