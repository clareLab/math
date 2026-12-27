module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.SetTheory.Cardinal.Defs

@[expose] public section

namespace B0163.Statements

open Matrix Module Cardinal
open scoped Classical

universe u v w

def AddLinearRankStable (k : Type u) [Field k] (Γ : Type v) [AddCommGroup Γ] (C : ℕ) : Prop :=
  ∀ (d r : ℕ) (f : Γ → GL (Fin d) k),
    (∀ x y, ((f (x + y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r) →
    ∃ ρ : Multiplicative Γ →* GL (Fin d) k,
      ∀ x, ((f x : Matrix (Fin d) (Fin d) k) - ρ (Multiplicative.ofAdd x)).rank ≤ C * r

def LinearRankStable (k : Type u) [Field k] (Γ : Type v) [Group Γ] (C : ℕ) : Prop :=
  ∀ (d r : ℕ) (f : Γ → GL (Fin d) k),
    (∀ x y, ((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r) →
    ∃ ρ : Γ →* GL (Fin d) k, ∀ x, ((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank ≤ C * r

/-- R0401 Linear uniform rank stability over algebraically closed fields for finitely generated
  abelian groups and, over uncountable such fields, for countable abelian groups: for every
  algebraically closed field k, every abelian group Γ that is finitely generated, or countable with
  k uncountable, all natural numbers d and r and every map f from Γ to GL_d(k) with rank(f(x + y) −
  f(x)f(y)) ≤ r for all x and y in Γ, there is a homomorphism ρ from Γ to GL_d(k) with rank(f(x) −
  ρ(x)) ≤ 148616·r for every x in Γ, and with 49538·r in place of 148616·r if Γ is finitely
  generated with torsion subgroup of order invertible in k, or countable with k uncountable of
  characteristic zero -/
def AbelianUniformRankStable : Prop :=
  (∀ (k : Type u) [Field k] [IsAlgClosed k] (Γ : Type v) [AddCommGroup Γ] [AddGroup.FG Γ],
    AddLinearRankStable k Γ 148616 ∧
      ((Nat.card (AddCommGroup.torsion Γ) : k) ≠ 0 → AddLinearRankStable k Γ 49538)) ∧
  (∀ (k : Type u) [Field k] [IsAlgClosed k] (Γ : Type u) [AddCommGroup Γ] [Countable Γ],
    ℵ₀ < #k → AddLinearRankStable k Γ 148616 ∧ (CharZero k → AddLinearRankStable k Γ 49538))

/-- R0402 Transfer of linear uniform rank stability from a finite-index abelian subgroup: let k be
  an algebraically closed field and H an abelian subgroup of finite index a in a group Γ. For a
  group G and a natural number C, let P(G, C) mean that for all natural numbers d and r every map f
  from G to GL_d(k) with rank(f(xy) − f(x)f(y)) ≤ r for all x and y in G admits a homomorphism ρ
  from G to GL_d(k) with rank(f(x) − ρ(x)) ≤ C·r for every x in G. For every natural number C, P(H,
  C) implies P(Γ, (9C + 20)·a). If H is finitely generated or if H is countable and k is
  uncountable, then P(Γ, 1337564·a) holds. In these cases P(Γ, 445862·a) also holds if k has
  characteristic zero or H is finitely generated with torsion subgroup of order invertible in k -/
def VirtuallyAbelianUniformRankStable : Prop :=
  (∀ (k : Type u) [Field k] [IsAlgClosed k] (Γ : Type v) [Group Γ] (H : Subgroup Γ),
    (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → H.index ≠ 0 → ∀ C : ℕ,
      LinearRankStable k H C → LinearRankStable k Γ ((9 * C + 20) * H.index)) ∧
  (∀ (k : Type u) [Field k] [IsAlgClosed k] (Γ : Type v) [Group Γ] (H : Subgroup Γ),
    (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → H.FG → H.index ≠ 0 →
      LinearRankStable k Γ (1337564 * H.index) ∧
        (CharZero k ∨ (Nat.card {x : H // IsOfFinOrder x} : k) ≠ 0 →
          LinearRankStable k Γ (445862 * H.index))) ∧
  (∀ (k : Type u) [Field k] [IsAlgClosed k] (Γ : Type u) [Group Γ] (H : Subgroup Γ),
    (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → Countable H → H.index ≠ 0 → ℵ₀ < #k →
      LinearRankStable k Γ (1337564 * H.index) ∧
        (CharZero k → LinearRankStable k Γ (445862 * H.index)))

def NormalisedUniformRankStable (k : Type u) [Field k] (Γ : Type v) [Group Γ] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℕ, 0 < d → ∀ f : Γ → GL (Fin d) k,
    (∀ x y, (((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank : ℝ) ≤ δ * d) →
    ∃ ρ : Γ →* GL (Fin d) k, ∀ x, (((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank : ℝ) ≤ ε * d

/-- R0403 Uniform rank stability characterises virtually abelian groups among finitely generated
  residually finite groups: for every finitely generated residually finite group Γ and every
  algebraically closed field k of characteristic zero the following are equivalent: Γ has an
  abelian subgroup of finite index; for every ε > 0 there is δ > 0 such that for every positive
  integer d every map f from Γ to GL_d(k) with rank(f(xy) − f(x)f(y)) ≤ δ·d for all x and y has a
  homomorphism ρ from Γ to GL_d(k) with rank(f(x) − ρ(x)) ≤ ε·d for every x; there is a natural
  number C such that for all natural numbers d and r every map f from Γ to GL_d(k) with rank(f(xy)
  − f(x)f(y)) ≤ r for all x and y has a homomorphism ρ from Γ to GL_d(k) with rank(f(x) − ρ(x)) ≤
  C·r for every x -/
def VirtuallyAbelianIffUniformRankStable : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (Γ : Type v) [Group Γ] [Group.FG Γ]
    [Group.ResiduallyFinite Γ],
    ((∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ↔
      NormalisedUniformRankStable k Γ) ∧
    (NormalisedUniformRankStable k Γ ↔ ∃ C : ℕ, LinearRankStable k Γ C)

/-- R0404 Rank bounds for differences of powers and a multiplicative counterpart of R0160: let k be
  a field and d and h natural numbers. For every natural number n, every map f from ℕ to GL_d(k)
  with rank(f(1) − I) ≤ h and rank(f(a + b) − f(a)f(b)) ≤ h for all natural numbers a and b with a +
  b ≤ n satisfies rank(f(n) − I) ≤ 7510·h, and all U, V ∈ GL_d(k) with rank(U − V) ≤ h and rank(U^a
  V^b − V^b U^a) ≤ h for all natural numbers a and b with a + b ≤ n satisfy rank(U^n − V^n) ≤
  7510·h. Every map f from ℤ to GL_d(k) with rank(f(a + b) − f(a)f(b)) ≤ h for all integers a and b
  and rank(f(1) − I) ≤ h satisfies rank(f(j) − I) ≤ 7512·h for every integer j -/
def PowersOfAlmostCommuting : Prop :=
  (∀ (k : Type u) [Field k] (n d h : ℕ) (f : ℕ → GL (Fin d) k),
    (∀ a b : ℕ, a + b ≤ n → ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ h) →
    ((f 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h →
    ((f n : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7510 * h) ∧
  (∀ (k : Type u) [Field k] (n d h : ℕ) (U V : GL (Fin d) k),
    ((U : Matrix (Fin d) (Fin d) k) - V).rank ≤ h →
    (∀ a b : ℕ, a + b ≤ n →
      (((U ^ a * V ^ b : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) -
        ((V ^ b * U ^ a : GL (Fin d) k) : Matrix (Fin d) (Fin d) k)).rank ≤ h) →
    (((U ^ n : GL (Fin d) k) : Matrix (Fin d) (Fin d) k) -
      ((V ^ n : GL (Fin d) k) : Matrix (Fin d) (Fin d) k)).rank ≤ 7510 * h) ∧
  (∀ (k : Type u) [Field k] (d h : ℕ) (f : ℤ → GL (Fin d) k),
    (∀ a b, ((f (a + b) : Matrix (Fin d) (Fin d) k) - f a * f b).rank ≤ h) →
    ((f 1 : Matrix (Fin d) (Fin d) k) - 1).rank ≤ h →
    ∀ n, ((f n : Matrix (Fin d) (Fin d) k) - 1).rank ≤ 7512 * h)

structure NormalisedCocycle (G : Type v) [Group G] where
  α : G → G → ℂˣ
  cocycle : ∀ g h l, α g h * α (g * h) l = α h l * α g (h * l)
  one_left : ∀ g, α 1 g = 1
  one_right : ∀ g, α g 1 = 1

def NormalisedCocycle.restrict {G : Type v} [Group G] (α : NormalisedCocycle G)
    (N : Subgroup G) : NormalisedCocycle N :=
  ⟨fun g h => α.α g h, fun g h l => α.cocycle g h l, fun g => α.one_left g,
    fun g => α.one_right g⟩

def IsProjectiveRepresentation {G : Type v} [Group G] (α : NormalisedCocycle G) {N : ℕ}
    (ρ : G → GL (Fin N) ℂ) : Prop :=
  ∀ g h, (ρ g : Matrix (Fin N) (Fin N) ℂ) * ρ h =
    ((α.α g h : ℂˣ) : ℂ) • (ρ (g * h) : Matrix (Fin N) (Fin N) ℂ)

noncomputable def averageDefect {G : Type v} [Group G] [Fintype G] (α : NormalisedCocycle G)
    {n : ℕ} (f : G → GL (Fin n) ℂ) : ℝ :=
  (∑ g, ∑ l, (((f g : Matrix (Fin n) (Fin n) ℂ) * f l -
    ((α.α g l : ℂˣ) : ℂ) • (f (g * l) : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ)) /
    (Fintype.card G : ℝ) ^ 2

noncomputable def nullityAddCorank {N n : ℕ} (J : Matrix (Fin N) (Fin n) ℂ) : ℕ :=
  (n - J.rank) + (N - J.rank)

def IsAdmissible (G : Type v) [Group G] [Fintype G] (α : NormalisedCocycle G) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (f : G → GL (Fin n) ℂ), ∃ (N : ℕ) (ρ : G → GL (Fin N) ℂ)
    (J : Matrix (Fin N) (Fin n) ℂ), IsProjectiveRepresentation α ρ ∧
      (nullityAddCorank J : ℝ) + (∑ g, (((ρ g : Matrix (Fin N) (Fin N) ℂ) * J -
        J * (f g : Matrix (Fin n) (Fin n) ℂ)).rank : ℝ)) / (Fintype.card G : ℝ) ≤
        C * averageDefect α f

def padMatrix {n : ℕ} (M : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  fun i j => if h : (i : ℕ) < n ∧ (j : ℕ) < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

end B0163.Statements
