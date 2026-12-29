module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.SimpleRing.Defs

@[expose] public section

namespace B0177

universe u v

abbrev RM (R : Type u) (m n : ℕ) := Matrix (Fin m) (Fin n) R

section Blocks

variable {R : Type u} [Zero R]

def directSum {m n s t : ℕ} (A : RM R m n) (B : RM R s t) : RM R (m + s) (n + t) :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

def upperTriangular {m n s t : ℕ} (A : RM R m n) (C : RM R m t) (B : RM R s t) :
    RM R (m + s) (n + t) :=
  (Matrix.fromBlocks A C 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

def concatCols {m n k : ℕ} (A : RM R m n) (B : RM R m k) : RM R m (n + k) :=
  (Matrix.fromCols A B).submatrix id finSumFinEquiv.symm

end Blocks

structure SylvesterRank (R : Type u) [Ring R] where
  rank : ∀ {m n : ℕ}, RM R m n → ℝ
  rank_nonneg : ∀ {m n : ℕ} (A : RM R m n), 0 ≤ rank A
  rank_zero : ∀ m n : ℕ, rank (0 : RM R m n) = 0
  rank_one : rank (1 : RM R 1 1) = 1
  rank_mul_le_left : ∀ {l m n : ℕ} (A : RM R l m) (B : RM R m n), rank (A * B) ≤ rank A
  rank_mul_le_right : ∀ {l m n : ℕ} (A : RM R l m) (B : RM R m n), rank (A * B) ≤ rank B
  rank_directSum : ∀ {m n s t : ℕ} (A : RM R m n) (B : RM R s t),
    rank (directSum A B) = rank A + rank B
  le_rank_upperTriangular : ∀ {m n s t : ℕ} (A : RM R m n) (C : RM R m t) (B : RM R s t),
    rank A + rank B ≤ rank (upperTriangular A C B)

def IsVonNeumannRegular (R : Type u) [Ring R] : Prop :=
  ∀ a : R, ∃ b : R, a * b * a = a

def IsRingEpi {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S) : Prop :=
  ∀ (W : Type v) [Ring W] (g h : S →+* W), g.comp f = h.comp f → g = h

namespace SylvesterRank

variable {R : Type u} [Ring R]

instance : Preorder (SylvesterRank R) where
  le s t := ∀ (m n : ℕ) (A : RM R m n), s.rank A ≤ t.rank A
  le_refl s _ _ _ := le_rfl
  le_trans _ _ _ hst htw m n A := (hst m n A).trans (htw m n A)

def rankOf (r : SylvesterRank R) (a : R) : ℝ :=
  r.rank (Matrix.of fun _ _ => a : RM R 1 1)

def IsFaithful (r : SylvesterRank R) : Prop :=
  ∀ {m n : ℕ} (A : RM R m n), r.rank A = 0 → A = 0

def InducedBy {U : Type v} [Ring U] (r : SylvesterRank R) (f : R →+* U)
    (s : SylvesterRank U) : Prop :=
  ∀ {m n : ℕ} (A : RM R m n), s.rank (A.map f) = r.rank A

def IsRegular (r : SylvesterRank R) : Prop :=
  ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U) (f : R →+* U),
    IsVonNeumannRegular U ∧ r.InducedBy f s

def SatisfiesMatrixTest (r : SylvesterRank R) (n : ℕ) : Prop :=
  ∀ X J₁ J₂ : RM R n n,
    r.rank (concatCols (J₁ * X) (J₂ * X)) ≤ r.rank X + r.rank (X ^ 2) +
      2 * r.rank ((X + 1) * J₁ - J₁ * X) + 2 * r.rank ((X + 1) * J₂ - J₂ * X)

end SylvesterRank

structure ProjectiveState (R : Type u) [Ring R] where
  val : ∀ {n : ℕ}, RM R n n → ℝ
  val_nonneg : ∀ {n : ℕ} (e : RM R n n), e * e = e → 0 ≤ val e
  val_one : val (1 : RM R 1 1) = 1
  val_directSum : ∀ {m n : ℕ} (e : RM R m m) (f : RM R n n), e * e = e → f * f = f →
    val (directSum e f) = val e + val f
  val_eq_of_equiv : ∀ {m n : ℕ} (e : RM R m m) (f : RM R n n) (x : RM R m n) (y : RM R n m),
    e * e = e → f * f = f → x * y = e → y * x = f → val e = val f

namespace SylvesterRank

variable {R : Type u} [Ring R]

def HasValuesIn (r : SylvesterRank R) (d : ℕ) : Prop :=
  ∀ (m n : ℕ) (A : RM R m n), ∃ z : ℤ, (d : ℝ) * r.rank A = z

def IsRealization {U : Type u} [Ring U] (r : SylvesterRank R) (f : R →+* U)
    (s : SylvesterRank U) : Prop :=
  IsVonNeumannRegular U ∧ s.IsFaithful ∧ r.InducedBy f s ∧
    (Function.Injective f ↔ r.IsFaithful) ∧ (Countable R → Countable U) ∧
    ∀ d : ℕ, 0 < d → r.HasValuesIn d → s.HasValuesIn d

end SylvesterRank

namespace MatrixTest

abbrev size (p : ℕ) := 2 ^ (p + 1) - 1

def level (R : Type u) [Ring R] (p : ℕ) : RM R (size p) (size p) :=
  Matrix.diagonal fun i => ((p - Nat.log 2 ((i : ℕ) + 1) : ℕ) : R)

def dyadic (R : Type u) [Ring R] (p b : ℕ) : RM R (size p) (size p) :=
  Matrix.of fun i j => if (i : ℕ) + 1 = 2 * ((j : ℕ) + 1) + b then 1 else 0

end MatrixTest

namespace Statements

/-- R0453 Regular realisation of Sylvester matrix ranks: a Sylvester matrix rank r on a unital
  ring R is regular if and only if r(p²) = r(p) for every prime p, and then r(c²) = r(c) for
  every natural number c. Every regular r is induced by a ring homomorphism f from R to a
  von Neumann regular ring U with a faithful Sylvester matrix rank s, with f injective exactly
  when r is faithful, U countable if R is countable and s valued in (1/d)ℤ for every positive
  integer d for which r is. For every field k and k-algebra R, every r has such a realisation
  by a k-algebra homomorphism. A Sylvester matrix rank induced by a unital ring homomorphism
  from a Sylvester matrix rank s is regular if and only if s is -/
def RegularRealization : Prop :=
  (∀ (R : Type u) [Ring R] (r : SylvesterRank R),
    (r.IsRegular ↔ ∀ p : ℕ, p.Prime → r.rankOf ((p : R) ^ 2) = r.rankOf (p : R)) ∧
    (r.IsRegular → ∀ c : ℕ, r.rankOf ((c : R) ^ 2) = r.rankOf (c : R)) ∧
    (r.IsRegular → ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U) (f : R →+* U),
      r.IsRealization f s)) ∧
  (∀ (k : Type v) [Field k] (R : Type u) [Ring R] [Algebra k R] (r : SylvesterRank R),
    ∃ (U : Type u) (_ : Ring U) (_ : Algebra k U) (s : SylvesterRank U) (f : R →ₐ[k] U),
      r.IsRealization f.toRingHom s) ∧
  ∀ (R U : Type u) [Ring R] [Ring U] (r : SylvesterRank R) (s : SylvesterRank U) (f : R →+* U),
    r.InducedBy f s → (r.IsRegular ↔ s.IsRegular)

/-- R0454 Factorisation through a ring epimorphism and uniqueness of epic regular envelopes:
  let fᵢ ∶ R → Uᵢ be unital ring homomorphisms inducing the same Sylvester matrix rank from
  ranks sᵢ on Uᵢ, with f₁ epic, U₂ von Neumann regular and s₂ faithful. There is a unique
  ring homomorphism g ∶ U₁ → U₂ with gf₁ = f₂. It preserves matrix ranks, is injective
  exactly when s₁ is faithful and is surjective if U₁ is von Neumann regular and f₂ epic.
  For any involution-preserving ring maps f₁, f₂ with f₁ epic, every ring map g with gf₁ = f₂
  preserves involutions. The first projection ℚ × ℚ → ℚ and the identity on ℚ × ℚ are epic
  with von Neumann regular targets and induce the same rank from the faithful ordinary rank and
  the nonfaithful first-coordinate rank respectively. The identity does not factor through the
  projection, even with the positive definite identity involution on ℚ -/
def EpicFactorization : Prop :=
  (∀ (R U₁ U₂ : Type u) [Ring R] [Ring U₁] [Ring U₂] (r : SylvesterRank R)
    (s₁ : SylvesterRank U₁) (s₂ : SylvesterRank U₂) (f₁ : R →+* U₁) (f₂ : R →+* U₂),
    r.InducedBy f₁ s₁ → r.InducedBy f₂ s₂ → IsRingEpi f₁ →
    IsVonNeumannRegular U₂ → s₂.IsFaithful →
    (∃! g : U₁ →+* U₂, g.comp f₁ = f₂) ∧
      ∀ g : U₁ →+* U₂, g.comp f₁ = f₂ →
        s₁.InducedBy g s₂ ∧ (Function.Injective g ↔ s₁.IsFaithful) ∧
          (IsVonNeumannRegular U₁ → IsRingEpi f₂ → Function.Surjective g)) ∧
  (∀ (R U₁ U₂ : Type u) [Ring R] [StarRing R] [Ring U₁] [StarRing U₁] [Ring U₂] [StarRing U₂]
    (f₁ : R →+* U₁) (f₂ : R →+* U₂), IsRingEpi f₁ →
    (∀ x, f₁ (star x) = star (f₁ x)) → (∀ x, f₂ (star x) = star (f₂ x)) →
    ∀ g : U₁ →+* U₂, g.comp f₁ = f₂ → ∀ y, g (star y) = star (g y)) ∧
  ∃ (r : SylvesterRank (ℚ × ℚ)) (s : SylvesterRank ℚ),
    (∀ (m n : ℕ) (M : RM (ℚ × ℚ) m n), r.rank M = ((M.map Prod.fst).rank : ℝ)) ∧
    (∀ (m n : ℕ) (M : RM ℚ m n), s.rank M = (M.rank : ℝ)) ∧
    s.IsFaithful ∧ ¬ r.IsFaithful ∧ r.InducedBy (RingHom.fst ℚ ℚ) s ∧
    r.InducedBy (RingHom.id (ℚ × ℚ)) r ∧
    IsVonNeumannRegular ℚ ∧ IsVonNeumannRegular (ℚ × ℚ) ∧
    IsRingEpi (RingHom.fst ℚ ℚ) ∧ IsRingEpi (RingHom.id (ℚ × ℚ)) ∧
    (∀ n : ℕ, ∀ x : Fin n → ℚ, (∑ i, x i * x i) = 0 → ∀ i, x i = 0) ∧
    ¬ ∃ g : ℚ →+* ℚ × ℚ, g.comp (RingHom.fst ℚ ℚ) = RingHom.id (ℚ × ℚ)

open MatrixTest

/-- R0455 A matrix inequality characterising regular Sylvester matrix ranks and its first
  failure: a Sylvester matrix rank r on a unital ring R is regular if and only if
  r([J₀X, J₁X]) ≤ r(X) + r(X²) + 2r((X + I)J₀ − J₀X) + 2r((X + I)J₁ − J₁X) for all
  n ∈ ℕ and X, J₀, J₁ ∈ Mₙ(R), with horizontal concatenation. Equivalently it suffices
  to test, for each prime p, n = 2^(p+1) − 1, X diagonal with entries p − ⌊log₂ j⌋ and
  J_b e_j = e_(2j+b) for b = 0, 1, indexing from 1 and taking e_i = 0 for i > n. For
  every prime p, r(M) = log |im M|/(2 log p) on ℤ/p²ℤ is a nonregular Sylvester matrix rank
  and the least size of a violation is 2^(p+1) − 1 -/
def MatrixInequality : Prop :=
  (∀ (R : Type u) [Ring R] (r : SylvesterRank R),
    (r.IsRegular ↔ ∀ n : ℕ, r.SatisfiesMatrixTest n) ∧
    (r.IsRegular ↔ ∀ p : ℕ, p.Prime →
      let X := level R p
      let J := dyadic R p 0
      let K := dyadic R p 1
      r.rank (concatCols (J * X) (K * X)) ≤ r.rank X + r.rank (X ^ 2) +
        2 * r.rank ((X + 1) * J - J * X) + 2 * r.rank ((X + 1) * K - K * X))) ∧
  ∀ p : ℕ, p.Prime → ∃ r : SylvesterRank (ZMod (p ^ 2)),
    (∀ (m n : ℕ) (M : RM (ZMod (p ^ 2)) m n),
      r.rank M = Real.log (Nat.card (Set.range M.mulVec)) / (2 * Real.log p)) ∧
    ¬ r.IsRegular ∧ IsLeast {n : ℕ | ¬ r.SatisfiesMatrixTest n} (2 ^ (p + 1) - 1)

/-- R0456 The rank condition and minimal regular extensions of projective states: a unital
  ring R satisfies the rank condition if and only if it admits a unital homomorphism to a
  von Neumann regular ring with a faithful Sylvester matrix rank, and then admits an embedding
  into such a ring if R is simple. Every nonzero stably finite R admits such a homomorphism.
  Every normalised state on the monoid of finitely generated projective right R-modules
  extends on idempotents to a regular Sylvester matrix rank minimal among all Sylvester matrix
  ranks in pointwise order. Every Sylvester matrix rank dominates such a minimal regular rank
  agreeing with it on all idempotent matrices. Every minimal Sylvester matrix rank is regular
  and any two comparable Sylvester matrix ranks agree on all idempotent matrices -/
def RegularExtensions : Prop :=
  ∀ (R : Type u) [Ring R],
    (RankCondition R ↔ ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U),
      IsVonNeumannRegular U ∧ s.IsFaithful ∧ Nonempty (R →+* U)) ∧
    (IsSimpleRing R → RankCondition R →
      ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U) (f : R →+* U),
        IsVonNeumannRegular U ∧ s.IsFaithful ∧ Function.Injective f) ∧
    (Nontrivial R → IsStablyFiniteRing R → ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U),
      IsVonNeumannRegular U ∧ s.IsFaithful ∧ Nonempty (R →+* U)) ∧
    (∀ χ : ProjectiveState R, ∃ s : SylvesterRank R, s.IsRegular ∧
      (∀ t : SylvesterRank R, t ≤ s → s ≤ t) ∧
      ∀ (n : ℕ) (e : RM R n n), e * e = e → s.rank e = χ.val e) ∧
    (∀ r : SylvesterRank R, ∃ s : SylvesterRank R, s.IsRegular ∧ s ≤ r ∧
      (∀ t : SylvesterRank R, t ≤ s → s ≤ t) ∧
      ∀ (n : ℕ) (e : RM R n n), e * e = e → s.rank e = r.rank e) ∧
    (∀ s : SylvesterRank R, (∀ t : SylvesterRank R, t ≤ s → s ≤ t) → s.IsRegular) ∧
    ∀ s t : SylvesterRank R, s ≤ t →
      ∀ (n : ℕ) (e : RM R n n), e * e = e → s.rank e = t.rank e

end Statements

end B0177
