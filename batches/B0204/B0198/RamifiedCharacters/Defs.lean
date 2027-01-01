module

public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
public import B0198.Arithmetic.Defs
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import B0198.Sums.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.BilinearMap
public import B0198.Statements.Main

@[expose] public section

namespace B0198.RamifiedCharacters

abbrev R := ZMod 4
abbrev Coefficients (V : Type) := V × V × V × V

structure Bits where
  u : Bool
  a : Bool

def bit (u : Bool) : R := if u then 1 else 0

def compose (i j : Bits) : Bits := ⟨i.u ^^ j.u, i.a ^^ j.a⟩

variable {V : Type} [AddCommGroup V]

structure Refinement (V : Type) [AddCommGroup V] where
  B : V → V → R
  Q : V → R
  symm : ∀ x y, B x y = B y x
  add : ∀ x y z, B (x + y) z = B x z + B y z
  diagonal : ∀ x, B x x = 2 * Q x
  polar : ∀ x y, Q (x + y) = Q x + Q y + B x y

def translate (i : Bits) (x : Coefficients V) : Coefficients V :=
  let (f, y, z, d) := x
  (f, if i.u then f - y else y, if i.a then f - z else z,
    if i.a then if i.u then f - y - (z - d) else y - d
    else if i.u then z - d else d)

variable (q : Refinement V)

def pair (x y : Coefficients V) : R :=
  q.B x.2.2.2 y.1 + q.B x.2.2.1 y.2.1

def contraction (x y : Coefficients V) : R :=
  pair q x y + 2 * q.B x.2.2.2 (y.2.1 + y.2.2.1)

def top (x y : Coefficients V) : R :=
  pair q x y + pair q y x -
    2 * (q.B x.2.2.2 (y.2.1 + y.2.2.1) + q.B y.2.2.2 (x.2.1 + x.2.2.1))

def correction (i : Bits) (y : Coefficients V) : R :=
  let (f, v, z, _) := y
  2 * bit i.u * q.Q z + bit i.a * (2 * q.B v z - q.B f v + 2 * q.Q v) +
    2 * bit i.u * bit i.a * q.B f z

def central (i j : Bits) (x y : Coefficients V) (α : R) : R :=
  (bit i.a + bit j.a) * (q.B x.1 y.2.1 + bit i.u * q.B x.1 y.1) +
    bit i.u * bit j.a * (q.Q x.1 + q.Q y.1) + bit j.a * α

def cochain (i j : Bits) (x y p : Coefficients V) (α : R) : R :=
  contraction q x (translate i y) + pair q (x + translate i y) p +
    correction q i y + 2 * central q i j x y α

def centre (j : Bits) (x y : Coefficients V) (α β : R) : R :=
  α + β - q.B x.1 y.2.1 - bit j.u * (q.B x.1 y.1 + q.Q x.1)

def Isotropic (L : AddSubgroup V) : Prop := ∀ v ∈ L, q.Q v = 0

def Defect (L : AddSubgroup V) (p : Coefficients V) : Prop :=
  p.1 ∈ L ∧ p.2.1 ∈ L ∧ p.2.2.1 ∈ L ∧ p.2.2.2 ∈ L ∧
  p.1 + p.1 = 0 ∧ p.2.1 + p.2.1 = 0 ∧ p.2.2.1 + p.2.2.1 = 0

def sign (b : Bool) (x : V) : V := if b then -x else x

def interchange (b : Bool) (x : Coefficients V) : Coefficients V :=
  if b then (x.1, x.2.2.1, x.2.1, x.2.2.2) else x

def endpoint (b lam t : Bool) (p m l n : V) (α : R) : R :=
  let e := sign lam (V := V)
  let i : Bits := ⟨!b, b⟩
  let j : Bits := ⟨!b && t, b && t⟩
  let T := interchange b (p + e p, e p, 0, 0)
  let F := interchange b (m - e m, -e m, l - e l, -e l)
  let K := interchange b (0, 0, n, 0)
  let U := sign (lam && t) T
  let P := translate i (sign (!lam) K) - K
  (-cochain q i j T (sign (!lam) (F + K)) P 0 - top q K (translate j U) +
    cochain q j i (F + K) U 0 α)

namespace Statements

def Coboundary : Prop :=
  ∀ {V : Type} [AddCommGroup V] (q : Refinement V) (L : AddSubgroup V), Isotropic q L →
    ∀ (i j k : Bits) (x y z p r s : Coefficients V) (α β : R),
    Defect L p → Defect L r → Defect L s →
    cochain q j k y z r β -
      cochain q (compose i j) k (x + translate i y - p) z s (centre q j x y α β) +
      cochain q i (compose j k) x (y + translate j z - r) (p + s - translate i r) α -
      cochain q i j x y p α = top q p (translate (compose i j) z)

def ChangeOfLifts : Prop :=
  ∀ {V : Type} [AddCommGroup V] (q : Refinement V) (L : AddSubgroup V), Isotropic q L →
    ∀ (i j : Bits) (x y p e h l : Coefficients V) (α : R),
    Defect L p → Defect L e → Defect L h → Defect L l →
    cochain q i j x y p α -
      cochain q i j (x - e) (y - h) (p - e - translate i h + l) α =
    top q e (translate i y) + pair q x e + pair q y h - pair q (x + translate i y - p) l

def EndpointValues : Prop :=
  ∀ {V : Type} [AddCommGroup V] (q : Refinement V) (lam t : Bool) (p m l n : V) (α : R),
    2 * q.Q n = 0 → endpoint q false lam t p m l n α = 0 ∧
      endpoint q true lam t p m l n α = 2 * (q.B p n + α)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def permutePairs {I V : Type} (σ : Equiv.Perm I) (ε : I → Bool) (x : I → V × V) :
    I → V × V := fun i => if ε i then (x (σ i)).swap else x (σ i)

abbrev Binary := ZMod 2

def evaluation (s : Binary) (m : Binary × Binary) : Binary := m.1 + s * m.2

def orbitSpan {I Γ M : Type} [AddCommGroup M] [Module Binary M]
    (m : I → M) (ρ : Γ → M → M) (S : Finset I) : Submodule Binary M :=
  Submodule.span Binary {v | ∃ i ∈ S, ∃ g, ρ g (m i) = v}

def Matching {I Γ M D : Type} [Group Γ] [AddCommGroup M] [Module Binary M]
    (m : I → M) (ρ : Γ → M → M) (φ : I → D → M →ₗ[Binary] Binary)
    (far : I → I → Prop) (a : I → D) : Prop :=
  ∀ i j, far i j → ∀ g, φ j (a j) (ρ g (m i)) = φ i (a i) (ρ g⁻¹ (m j))

namespace Statements

def MatchingBound : Prop :=
  ∀ {I Γ M D : Type} [Group Γ] [AddCommGroup M] [Module Binary M] [Fintype D]
    (m : I → M) (ρ : Γ → M → M) (φ : I → D → M →ₗ[Binary] Binary)
    (far : I → I → Prop) (A : Finset (I → D)),
    (∀ i, Function.Injective (φ i)) → (∀ a ∈ A, Matching m ρ φ far a) →
    ∀ S : Finset I, orbitSpan m ρ S = ⊤ →
    (∀ T : Finset I, orbitSpan m ρ T = ⊤ →
      (∀ j, (∀ i ∈ S, far i j) ∨ (∀ i ∈ T, far i j)) →
      A.card ≤ Fintype.card D ^ (S.card + T.card)) ∧
    (∀ N : Finset I, (∀ j, j ∉ N → ∀ i ∈ S, far i j) →
      A.card ≤ Fintype.card D ^ (S.card + N.card))

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

abbrev Extension (M : Type) := Binary × M × Binary

structure AffineAction (G M : Type) [AddCommGroup M] [Module Binary M] where
  ρ : G → M →+ M
  f : G → M
  B : M →+ M →+ Binary
  Q : M → Binary
  zero : Q 0 = 0

variable {G M : Type} [AddCommGroup M] [Module Binary M]

def AffineAction.act (a : AffineAction G M) (g : G) (v : Extension M) : Extension M :=
  (v.1 + a.B (a.f g) (a.ρ g v.2.1) + v.2.2 * a.Q (a.f g),
   a.ρ g v.2.1 + v.2.2 • a.f g, v.2.2)

def AffineAction.TrivialAt (a : AffineAction G M) (g : G) : Prop :=
  a.f g = 0 ∧ ∀ x, a.ρ g x = x

def AffineAction.Crossed [Group G] (a : AffineAction G M) (z : G → Extension M) : Prop :=
  ∀ g h, z (g * h) = z g + a.act g (z h)

def difference [Group G] (L : G → Binary) : List G → G → Binary
  | [], g => L g
  | s :: t, g => difference L t (g * s) - difference L t g

namespace Statements

def Restriction : Prop :=
  ∀ {G H N : Type} [Group G] [Group H] [Fintype N] (ι : H →* G)
    (M : N → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module Binary (M n)]
    (a : ∀ n, AffineAction G (M n)) (z : ∀ n, G → Extension (M n))
    (p : ∀ n, Extension (M n) →+ Binary),
    (∀ n, (a n).Crossed (z n)) → (∀ n h, (a n).TrivialAt (ι h)) →
    (∀ n h k, z n (ι (h * k)) = z n (ι h) + z n (ι k)) ∧
    (∀ n h v, z n (ι h) + (a n).act (ι h) v - v = z n (ι h)) ∧
    (∀ n g h, z n (g * ι h * g⁻¹) = (a n).act g (z n (ι h))) ∧
    ∀ h k, (∑ n, p n (z n (ι (h * k)))) =
      (∑ n, p n (z n (ι h))) + ∑ n, p n (z n (ι k))

def ConjugateSeparation : Prop :=
  ∀ {G I : Type} [Group G] (r : I → G → Binary) (τ : I → G),
    (∀ i j, i ≠ j → ∀ g, r j (g * τ i * g⁻¹) = 0) →
    (∀ i, ∃ t, difference (fun g => r i (g * τ i * g⁻¹)) t 1 ≠ 0) →
    ∀ i j, i ≠ j → ∃ h, r i h + r j h ≠ 0

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open scoped ComplexConjugate

noncomputable def correlation {J : Type} (U : Finset J) (W : J → ℝ) (x y : J → ℂ) : ℂ :=
  ∑ j ∈ U, (W j : ℂ) * (x j * conj (y j))

namespace Statements

def Rectangle : Prop :=
  ∀ {I J : Type} (S : Finset I) (T U : Finset J) (x : I → J → ℂ) (W : J → ℝ)
    (A B L K : ℝ), T ⊆ U → (S.card : ℝ) ≤ A → (T.card : ℝ) ≤ B → 0 ≤ L → 0 ≤ K →
    (∀ j ∈ U, 0 ≤ W j) → (∀ j ∈ T, 1 ≤ W j) →
    (∀ i ∈ S, ∑ j ∈ U, W j * ‖x i j‖ ^ 2 ≤ L) →
    (∀ i ∈ S, ∀ k ∈ S, i ≠ k → ‖correlation U W (x i) (x k)‖ ≤ K) →
    ∀ (u : I → ℂ) (v : J → ℂ), (∀ i ∈ S, ‖u i‖ ≤ 1) → (∀ j ∈ T, ‖v j‖ ≤ 1) →
    ‖∑ j ∈ T, v j * ∑ i ∈ S, u i * x i j‖ ^ 2 ≤ B * (A * L + A ^ 2 * K)

def RepeatedRows : Prop :=
  ∀ {I J : Type} (S : Finset I) (T : Finset J) (x : I → J → ℂ) (C : Finset (J → ℂ)),
    C.Nonempty → (∀ i ∈ S, x i ∈ C) → (∀ a ∈ C, ∀ j ∈ T, ‖a j‖ = 1) →
    ∃ (u : I → ℂ) (v : J → ℂ), (∀ i, ‖u i‖ ≤ 1) ∧ (∀ j ∈ T, ‖v j‖ ≤ 1) ∧
      (S.card : ℝ) * T.card ≤ C.card * ‖∑ j ∈ T, v j * ∑ i ∈ S, u i * x i j‖

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open Filter Topology

noncomputable def averageOn {I : Type} (S A : Finset I) (f : I → ℝ) : ℝ :=
  (∑ i ∈ A, f i) / S.card

noncomputable def proportion {I : Type} (S A : Finset I) : ℝ :=
  (A.card : ℝ) / S.card

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def corner {I A : Type} [CommRing A] (c : Finset I → A) (s : Finset I) : A :=
  ∑ t ∈ s.powerset, (-2 : A) ^ t.card * c t

def expansion {I A : Type} [CommRing A] (X : I → A) (c : Finset I → A) (s : Finset I) : A :=
  ∑ t ∈ s.powerset, c t * ∏ i ∈ t, (X i - 1)

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

variable {I V : Type} [AddCommGroup V]

def alternatingSum (c : Finset I → V) (s : Finset I) : V :=
  ∑ t ∈ s.powerset, ((-1 : ℤ) ^ t.card) • c t

def twist [DecidableEq I] : List I → (Finset I → V) → Finset I → V
  | [], c, t => c t
  | i :: l, c, t => if i ∈ t then -twist l c t else twist l c t

def DivisibleDifferences (c : Finset I → V) (s : Finset I) : Prop :=
  ∀ t ⊆ s, ∃ v, alternatingSum c t = (2 ^ t.card : ℕ) • v

namespace Statements

def SignChanges : Prop :=
  ∀ {I V : Type} [DecidableEq I] [AddCommGroup V] (s : Finset I) (c : Finset I → V),
    DivisibleDifferences c s → ∀ l, DivisibleDifferences (twist l c) s

def CrossedEquation : Prop :=
  ∀ {G I V : Type} [Group G] [DecidableEq I] [AddCommGroup V]
    (s : Finset I) (ρ : G → V →+ V) (l : G → List I) (c : Finset I → G → V),
    (∀ v : V, (2 ^ s.card : ℕ) • v = 0) →
    (∀ g t, t ⊂ s → ∃ v, alternatingSum (fun u => c u g) t = (2 ^ t.card : ℕ) • v) →
    (∀ g, alternatingSum (fun t => c t g) s = 0) →
    (∀ t, t ⊂ s → ∀ g h, c t (g * h) = c t g + ρ g (twist (l g) (fun u => c u h) t)) →
    ∀ g h, c s (g * h) = c s g + ρ g (twist (l g) (fun u => c u h) s)

def ConstantFace : Prop :=
  ∀ {I V : Type} [DecidableEq I] [AddCommGroup V] (s : Finset I) (i : I)
    (c : Finset I → V) (v : V), s.Nonempty → i ∉ s →
    (∀ w : V, (2 ^ s.card : ℕ) • w = 0) →
    (∃ w, alternatingSum c s = (2 ^ s.card : ℕ) • w) →
    alternatingSum c (insert i s) = 0 →
    (∀ t, t ⊂ s → c (insert i t) = v) → c (insert i s) = v

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open Filter Topology

namespace Statements

def ParityMoments : Prop :=
  ∀ {I : Type} (S : ℕ → Finset I) (r b : ℕ → I → ℕ) (h : ℕ) (p : ℝ),
    0 < h → (∀ n i, b n i ≤ 1) →
    Tendsto (fun n => averageOn (S n) (S n) (fun i => (b n i : ℝ))) atTop (𝓝 p) →
    Tendsto (fun n => averageOn (S n) (S n)
      (fun i => if r n i % 2 = b n i then 0 else 1)) atTop (𝓝 0) →
    Tendsto (fun n => averageOn (S n) (S n)
      (fun i => ((r n i - 1 : ℕ) : ℝ) ^ h)) atTop (𝓝 0) →
    Tendsto (fun n => averageOn (S n) (S n) (fun i => (r n i : ℝ) ^ h)) atTop (𝓝 p)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

variable {M : Type} [AddCommGroup M]

def inertia (σ : M →+ M) (a x : M) : M := -σ x + (a + σ a)

def frobenius (σ : M →+ M) (t : Bool) (b x : M) : M :=
  (if t then σ x else x) + (b - σ b)

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

def SpanningOrbits : Prop :=
  ∀ {I Γ H C V M : Type} [AddCommGroup H] [AddCommGroup C] [AddCommGroup V]
    [Module Binary V] [AddCommGroup M] [Module Binary M] [Fintype H] [Fintype V]
    (ι : H →+ C) (x : C) (s : C → I → V) (t : I → H →+ V)
    (m : I → V → M) (ρ : Γ → M → M) (S : Finset I),
    Function.Injective ι → (∀ h i, s (x + ι h) i = s x i + t i h) →
    orbitSpan (fun i => m i (s x i)) ρ S = ⊤ →
    Fintype.card H ≤ Fintype.card V ^ S.card *
      Nat.card {y : C // (∃ h, y = x + ι h) ∧ orbitSpan (fun i => m i (s y i)) ρ S = ⊤}

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

def signEvaluation {I V : Type} [AddCommGroup V] (r : ℕ) (d : Finset I → V) :=
  alternatingSum (fun t => (2 ^ (r + t.card) : ℕ) • d t)

namespace Statements

def SignInterpolation : Prop :=
  ∀ {I V : Type} [AddCommGroup V] (s : Finset I) (r j : ℕ)
    (c p : Finset I → V), (∀ x : V, (2 ^ j : ℕ) • x = 0) →
    ((∀ t ⊆ s, ∃ v, alternatingSum c t = (2 ^ (r + t.card) : ℕ) • v) ↔
      ∃ d : Finset I → V, (∀ t ⊆ s, signEvaluation r d t = c t) ∧
        ∀ t, j ≤ r + t.card → d t = p t)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

variable {G M : Type} [AddCommGroup M] [Module Binary M]

def AffineAction.form (a : AffineAction G M) (x y : Extension M) : Binary :=
  x.1 * y.2.2 + y.1 * x.2.2 + a.B x.2.1 y.2.1

def AffineAction.component (a : AffineAction G M) (z : G → Extension M) (g : G) : M :=
  (z g).2.1 + (z g).2.2 • a.f g

namespace Statements

def AffineIsometries : Prop :=
  ∀ {G M : Type} [Group G] [AddCommGroup M] [Module Binary M] (a : AffineAction G M),
    (∀ x, a.ρ 1 x = x) → (∀ g h x, a.ρ (g * h) x = a.ρ g (a.ρ h x)) →
    (∀ g h, a.f (g * h) = a.f g + a.ρ g (a.f h)) →
    (∀ x y, a.B x y = a.B y x) → (∀ x, a.B x x = 0) →
    (∀ x y, a.Q (x + y) = a.Q x + a.Q y + a.B x y) →
    (∀ g x, a.Q (a.ρ g x) = a.Q x) →
    (∀ x, a.act 1 x = x) ∧ (∀ g h x, a.act (g * h) x = a.act g (a.act h x)) ∧
    ∀ g x y, a.form (a.act g x) (a.act g y) = a.form x y

def CrossedCoordinates : Prop :=
  ∀ {G M : Type} [Group G] [AddCommGroup M] [Module Binary M] (a : AffineAction G M)
    (z : G → Extension M), (∀ g h, a.f (g * h) = a.f g + a.ρ g (a.f h)) →
    a.Crossed z → ∀ g h,
    (z (g * h)).2.2 = (z g).2.2 + (z h).2.2 ∧
    a.component z (g * h) = a.component z g + a.ρ g (a.component z h) +
      (z g).2.2 • a.ρ g (a.f h) ∧
    (z (g * h)).1 = (z g).1 + (z h).1 +
      a.B (a.f g) (a.ρ g (a.component z h + (z h).2.2 • a.f h)) +
      (z h).2.2 * a.Q (a.f g)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

variable {G I M : Type} [Group G] [MulAction G I] [AddCommGroup M] [DistribMulAction G M]

def transition (r : I → G) (g : G) (i : I) := (r (g • i))⁻¹ * g * r i

def inducedCochain (r : I → G) (z : G → M) (g : G) (i : I) : M :=
  r (g • i) • z (transition r g i)

def transfer [Fintype I] (r : I → G) (z : G → M) (g : G) : M :=
  ∑ i, inducedCochain r z g i

namespace Statements

def Transfer : Prop :=
  ∀ {G I M : Type} [Group G] [MulAction G I] [Fintype I] [AddCommGroup M]
    [DistribMulAction G M] (H : Subgroup G) (r : I → G) (z : G → M),
    (∀ g i, transition r g i ∈ H) →
    (∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g + g • z h) →
    (∀ g h, transfer r z (g * h) = transfer r z g + g • transfer r z h) ∧
    ∀ (u : G) (i : I), (∀ j : I, u • j = j) →
      (∀ j, j ≠ i → z ((r j)⁻¹ * u * r j) = 0) →
      transfer r z u = r i • z ((r i)⁻¹ * u * r i)

def TransferRestriction : Prop :=
  ∀ {G I M : Type} [Group G] [MulAction G I] [Fintype I] [AddCommGroup M]
    [DistribMulAction G M] (H K : Subgroup G) (r : I → G) (z : G → M),
    (∀ g i, transition r g i ∈ H) →
    (∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g + g • z h) →
    (∀ k ∈ K, ∀ i : I, k • i = i → z ((r i)⁻¹ * k * r i) = 0) →
    ∃ b : M, ∀ k ∈ K, transfer r z k = k • b - b

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def binarySign (b : Binary) : ℤ := if b = 0 then 1 else -1

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

structure Reduction (C V : Type) [AddCommGroup C] [AddCommGroup V] where
  proj : C →+ V
  incl : V →+ C
  injective : Function.Injective incl
  twice : ∀ x, incl (proj x) = x + x

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

open Filter Topology Finset B0198.Sums
open scoped BigOperators

def ThreeLevelDescent : Prop :=
  ∀ (Ω I : ℕ → Type) [∀ X, Fintype (Ω X)] (P G : ∀ X, Ω X → Prop)
    (s : ℕ → ℕ → ∀ X, Finset (I X)) (z : ℕ → ℕ → ∀ X, I X → ℂ)
    (C : ℝ) (r : ∀ X, Ω X → ℕ) (b : ℕ → ℝ) (h : ℕ),
    let N := fun X => (Fintype.card (Ω X) : ℝ)
    let M := fun R j X => (s R j X).card / N X
    (∀ R ≥ 1, ∀ X, M R 8 X ≤ (R : ℝ) ^ 2) →
    (∀ R ≥ 1, ∀ j ≥ 8, upperBound (fun X => mass P X - M R j X) (C / R)) →
    (∀ R ≥ 1, ∀ j ≥ 8, ∀ X, s R (j+3) X ⊆ s R j X) →
    (∀ R ≥ 1, ∀ j ≥ 8, ∀ X i, i ∈ s R j X → ‖z R j X i‖ ≤ 1) →
    (∀ R ≥ 1, ∀ j ≥ 8, ∀ X i, i ∈ s R (j+3) X → z R j X i = 1) →
    (∀ R ≥ 1, ∀ j ≥ 8, Tendsto (fun X => (∑ i ∈ s R j X, z R j X i).re / N X)
      atTop (𝓝 0)) →
    Tendsto (mass P) atTop (𝓝 0) ∧
    (Tendsto b atTop atTop →
      (∃ D : ℝ, ∀ᶠ X in atTop, mass (fun n x => ¬ G n x) X * b X ^ (2*h+1) ≤ D) →
      (∃ D : ℝ, ∀ᶠ X in atTop,
        (𝔼 x, (1 + (r X x : ℝ)) ^ (2*h)) ≤ D * (1 + b X) ^ (2*h)) →
      (∃ D : ℝ, ∀ᶠ X in atTop,
        (𝔼 x, (2 : ℝ) ^ r X x * B0198.Sums.indicator (G X x ∧ P X x)) ≤ D) →
      ∀ T : ∀ X, Finset (Ω X), (∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop, c ≤ (T X).card / N X) →
      Tendsto (fun X => 𝔼 x ∈ T X, (1 + (r X x : ℝ)) ^ h *
        B0198.Sums.indicator (P X x)) atTop (𝓝 0))

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V]

def binaryCocycles (ρ : G → V →+ V) (T : Set G) : AddSubgroup (G → V) where
  carrier := {z | Continuous z ∧ (∀ g h, z (g * h) = z g + ρ g (z h)) ∧
    (∀ g, (2 : ℕ) • z g = 0) ∧ ∀ g ∈ T, z g = 0}
  zero_mem' := ⟨continuous_const, by simp, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, ca, da, ta⟩ ⟨hb, cb, db, tb⟩
    refine ⟨ha.add hb, ?_, ?_, ?_⟩
    · intro g h
      simp only [Pi.add_apply, ca, cb, map_add]
      exact add_add_add_comm _ _ _ _
    · simp [smul_add, da, db]
    · intro g hg
      simp [ta g hg, tb g hg]
  neg_mem' := by
    rintro a ⟨ha, ca, da, ta⟩
    exact ⟨ha.neg, by simp [ca, add_comm], by simp [da], by simp_all⟩

namespace Statements

def SeparatingEvaluations : Prop :=
  ∀ {I W : Type} [AddCommGroup W] (H : AddSubgroup (I → W)), Finite H →
    ∃ E : Finset I, 2 ^ E.card ≤ Nat.card H ∧
      ∀ z ∈ H, (∀ g ∈ E, z g = 0) → z = 0

def MixedDifferences : Prop :=
  ∀ {I : Type} [DecidableEq I] {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : G → V →+ V) (E T : Set G) (j : ℕ) (s : Finset I)
    (l : G → List I) (c : Finset I → G → V),
    (∀ v : V, (2 ^ j : ℕ) • v = 0) →
    (∀ z ∈ binaryCocycles ρ T, (∀ g ∈ E, z g = 0) → z = 0) →
    (∀ t ⊆ s, Continuous (c t)) →
    (∀ t ⊆ s, ∀ g h, c t (g * h) = c t g + ρ g (twist (l g) (fun u => c u h) t)) →
    (∀ g ∈ E ∪ T, ∀ t ⊆ s,
      (2 ^ (j - t.card) : ℕ) • alternatingSum (fun u => c u g) t = 0) →
    ∀ g, ∀ t ⊆ s, (2 ^ (j - t.card) : ℕ) • alternatingSum (fun u => c u g) t = 0

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

def UniformSeparation : Prop :=
  ∀ {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] (ρ : G → V →+ V) (T : Set G),
    Finite (binaryCocycles ρ T) →
    ∃ E : Finset G, 2 ^ E.card ≤ Nat.card (binaryCocycles ρ T) ∧
      ∀ {I : Type} [DecidableEq I] (j : ℕ) (s : Finset I)
        (l : G → List I) (c : Finset I → G → V),
        (∀ v : V, (2 ^ j : ℕ) • v = 0) →
        (∀ t ⊆ s, Continuous (c t)) →
        (∀ t ⊆ s, ∀ g h, c t (g * h) = c t g + ρ g (twist (l g) (fun u => c u h) t)) →
        (∀ g ∈ (E : Set G) ∪ T, ∃ a : Finset I, a.card ≤ 1 ∧
          ∀ u ⊆ s, ∀ v ⊆ s, ((∀ i ∈ a, i ∈ u ↔ i ∈ v) → c u g = c v g) ∧
            (2 ^ (j-1) : ℕ) • (c u g - c v g) = 0) →
        ∀ g, ∀ t ⊆ s, (2 ^ (j - t.card) : ℕ) • alternatingSum (fun u => c u g) t = 0

def CyclicDivisibility : Prop :=
  ∀ {I : Type} (j d : ℕ) (x : I → ZMod (2 ^ j)),
    (2 ^ (j-d) : ℕ) • x = 0 ↔ ∃ y, x = (2 ^ d : ℕ) • y

def RestrictionBound : Prop :=
  ∀ {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [Finite V] (ρ : G → V →+ V)
    (T : Set G) (K : Subgroup G) (S : Finset G),
    (∀ k : K, ∀ v, ρ k v = v) → (∀ g, ∃ r ∈ S, ∃ k : K, g = r * k.val) →
    let H := binaryCocycles (fun _ : K => AddMonoidHom.id V) (Subtype.val ⁻¹' T)
    Finite H → Finite (binaryCocycles ρ T) ∧
      Nat.card (binaryCocycles ρ T) ≤ Nat.card V ^ S.card * Nat.card H

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

def coordinateValues {I G V : Type} [AddCommGroup V] (j : ℕ) (s : Finset I)
    (c : Finset I → G → V) (U : Set G) : Prop :=
  ∀ g ∈ U, ∃ a : Finset I, a.card ≤ 1 ∧
    ∀ u ⊆ s, ∀ v ⊆ s, ((∀ i ∈ a, i ∈ u ↔ i ∈ v) → c u g = c v g) ∧
      (2 ^ (j-1) : ℕ) • (c u g - c v g) = 0

def completeCube {I G V : Type} [DecidableEq I] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] (ρ : G → V →+ V) (s : Finset I)
    (l : G → List I) (c : Finset I → G → V) (U : Set G) (x : G → V) : Prop :=
  Continuous x ∧ (∀ g ∈ U, x g = c s g) ∧
    ∀ g h, x (g * h) = x g + ρ g (twist (l g) (fun _ => x h) s)

namespace Statements

def MissingVertex : Prop :=
  ∀ {G B : Type} [Group G] [TopologicalSpace G] (j : ℕ)
    [TopologicalSpace (ZMod (2 ^ j))] [IsTopologicalAddGroup (ZMod (2 ^ j))]
    (ρ : G → (B → ZMod (2 ^ j)) →+ (B → ZMod (2 ^ j))) (T : Set G),
    Finite (binaryCocycles ρ T) →
    ∃ E : Finset G, 2 ^ E.card ≤ Nat.card (binaryCocycles ρ T) ∧
      ∀ {I : Type} [DecidableEq I] (s : Finset I) (l : G → List I)
        (c : Finset I → G → B → ZMod (2 ^ j)),
        j < s.card → 1 < s.card →
        (∀ t, t ⊂ s → Continuous (c t)) →
        (∀ t, t ⊂ s → ∀ g h, c t (g * h) = c t g + ρ g (twist (l g) (fun u => c u h) t)) →
        coordinateValues j s c ((E : Set G) ∪ T) →
        ∃! x, completeCube ρ s l c ((E : Set G) ∪ T) x

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

set_option linter.concreteInstances false in
def binaryCharacters {G : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace Binary] (T : Set G) :=
  {z : G → Binary // Continuous z ∧ (∀ g h, z (g * h) = z g + z h) ∧ ∀ g ∈ T, z g = 0}

namespace Statements

def CharacterBound : Prop :=
  ∀ {G B : Type} [Group G] [TopologicalSpace G] [Finite B] (j : ℕ)
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    [TopologicalSpace (ZMod (2 ^ j))] [DiscreteTopology (ZMod (2 ^ j))]
    [IsTopologicalAddGroup (ZMod (2 ^ j))]
    (ρ : G → (B → ZMod (2 ^ j)) →+ (B → ZMod (2 ^ j))) (T : Set G)
    (K : Subgroup G) (S : Finset G),
    (∀ k : K, ∀ v, ρ k v = v) → (∀ g, ∃ r ∈ S, ∃ k : K, g = r * k.val) →
    let H := binaryCharacters (Subtype.val ⁻¹' T : Set K)
    Finite H → Finite (binaryCocycles ρ T) ∧
      Nat.card (binaryCocycles ρ T) ≤ (2 ^ S.card * Nat.card H) ^ Nat.card B

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def conjugates {G : Type} [Group G] (T : Set G) : Set G :=
  {u | ∃ g, ∃ t ∈ T, u = g * t * g⁻¹}

namespace Statements

def ConjugateExtension : Prop :=
  ∀ {G B : Type} [Group G] [TopologicalSpace G] [Finite B] (j : ℕ)
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    [TopologicalSpace (ZMod (2 ^ j))] [DiscreteTopology (ZMod (2 ^ j))]
    [IsTopologicalAddGroup (ZMod (2 ^ j))]
    (ρ : G → (B → ZMod (2 ^ j)) →+ (B → ZMod (2 ^ j))) (T : Set G)
    (K : Subgroup G) (S : Finset G), T ⊆ K →
    (∀ k : K, ∀ v, (2 : ℕ) • v = 0 → ρ k v = v) →
    (∀ g, ∃ r ∈ S, ∃ k : K, g = r * k.val) →
    let H := binaryCharacters (Subtype.val ⁻¹' conjugates T : Set K)
    Finite H →
    ∃ E : Finset G, 2 ^ E.card ≤ (2 ^ S.card * Nat.card H) ^ Nat.card B ∧
      ∀ {I : Type} [DecidableEq I] (s : Finset I) (l : G → List I)
        (c : Finset I → G → B → ZMod (2 ^ j)),
        j < s.card → 1 < s.card →
        (∀ t, t ⊂ s → Continuous (c t)) →
        (∀ t, t ⊂ s → ∀ g h, c t (g * h) = c t g + ρ g (twist (l g) (fun u => c u h) t)) →
        coordinateValues j s c ((E : Set G) ∪ T) →
        ∃! x, completeCube ρ s l c ((E : Set G) ∪ T) x

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic

set_option linter.concreteInstances false in
abbrev QuadraticCharacter (K L : Type) [Field K] [Field L] [Algebra K L]
    [TopologicalSpace Binary] :=
  binaryCharacters (∅ : Set Gal(L/K))

def powerClasses (K : Type) [Field K] [NumberField K] (n : ℕ)
    (S : Finset (PrimeIdeal K)) :=
  {a : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range // ∃ x : Kˣ,
    QuotientGroup.mk x = a ∧ ∀ p : PrimeIdeal K, p ∉ S → (n : ℤ) ∣ ord p x}

namespace Statements

def QuadraticKummer : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
    [TopologicalSpace Binary] [DiscreteTopology Binary], (2 : K) ≠ 0 →
    ∃ e : QuadraticCharacter K L ≃ SquareClass K, ∀ χ a,
      e χ = QuotientGroup.mk a ↔ ∃ z : L, z ^ 2 = algebraMap K L (a : Kˣ).val ∧
        ∀ g : Gal(L/K), g z = z ↔ χ.val g = 0

open scoped Classical in
def PowerClassBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n →
    ∀ S T : Finset (PrimeIdeal K), S ⊆ T →
      Finite (powerClasses K n T) ∧ Nat.card (powerClasses K n T) ≤
        n ^ (T \ S).card * Nat.card (powerClasses K n S)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

def unramifiedOutside {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (T : Finset (PrimeIdeal K)) (χ : Gal(L/K) → Binary) : Prop :=
  ∀ p : PrimeIdeal K, p ∉ T →
    ∃ E : IntermediateField K L, ∃ _ : NumberField E,
      (∀ g ∈ E.fixingSubgroup, χ g = 0) ∧
        ∃ w : PrimeIdeal E, w.asIdeal.LiesOver p.asIdeal ∧ w.asIdeal.ramificationIdx (𝓞 K) = 1

namespace Statements

def RamificationDivisibility : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    (p : PrimeIdeal K) (w : PrimeIdeal E), w.asIdeal.LiesOver p.asIdeal →
    ∀ n : ℕ, 0 < n → ∀ a : Kˣ, (∃ z : E, z ^ n = algebraMap K E a.val) →
      let e := w.asIdeal.ramificationIdx (𝓞 K)
      (n : ℤ) ∣ e * ord p a ∧ (n.Coprime e → (n : ℤ) ∣ ord p a)

open scoped Classical in
def UnramifiedCharacterBound : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (S T : Finset (PrimeIdeal K)), S ⊆ T →
      let U := {χ : QuadraticCharacter K L // unramifiedOutside T χ.val}
      Finite U ∧ Nat.card U ≤ 2 ^ (T \ S).card * Nat.card (powerClasses K 2 S)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

def PermutationSeparation : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G]
    [TopologicalSpace Binary] [DiscreteTopology Binary] (T : Set G),
    Finite (binaryCharacters T) →
    ∃ D : Finset G, 2 ^ D.card ≤ Nat.card (binaryCharacters T) ∧
      ∀ (Q : Type) [Group Q] [Finite Q] (π : G →* Q), IsPGroup 2 Q →
        Function.Surjective π → ∀ c : G → Q → Binary, Continuous c →
        (∀ g h i, c (g * h) i = c g (π h * i) + c h i) →
        (∀ g ∈ T, c g = 0) → (∀ g ∈ D, c g = 0) → c = 0

def SchreierBound : Prop :=
  ∀ (G Q : Type) [Group G] [Group Q] [Finite Q] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace Q] [DiscreteTopology Q]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (π : G →* Q) (T : Set G), IsPGroup 2 Q → Function.Surjective π →
    Continuous π → T ⊆ π.ker → Finite (binaryCharacters T) →
    let H := binaryCharacters (Subtype.val ⁻¹' conjugates T : Set π.ker)
    Finite H ∧ 2 ^ Nat.card Q * Nat.card H ≤ 2 * Nat.card (binaryCharacters T) ^ Nat.card Q

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField

def chosenInertia {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (T : Finset (PrimeIdeal K)) (w : PrimeIdeal K → PrimeIdeal E) :
    Set Gal(E/K) :=
  {g | ∃ p, p ∉ T ∧ g ∈ (w p).asIdeal.inertia Gal(E/K)}

namespace Statements

def InertiaField : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    [IsGalois K E] (w : PrimeIdeal E),
    let F := fixedField (w.asIdeal.inertia Gal(E/K))
    (w.asIdeal.under (𝓞 F)).ramificationIdx (𝓞 K) = 1

open scoped Classical in
def GaloisCharacterBound : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (E : IntermediateField K L) [NumberField E] [IsGalois K E]
    (S T : Finset (PrimeIdeal K)) (w : PrimeIdeal K → PrimeIdeal E), S ⊆ T →
    (∀ p, (w p).asIdeal.LiesOver p.asIdeal) →
    ∀ (Q : Type) [Group Q] [Finite Q] (π : Gal(E/K) →* Q), IsPGroup 2 Q →
      Function.Surjective π → chosenInertia T w ⊆ π.ker →
      let H := binaryCharacters (Subtype.val ⁻¹' conjugates (chosenInertia T w) : Set π.ker)
      Finite H ∧ 2 ^ Nat.card Q * Nat.card H ≤
        2 * (2 ^ (T \ S).card * Nat.card (powerClasses K 2 S)) ^ Nat.card Q

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField

open scoped Classical in
def IntermediateCharacterBound : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] [TopologicalSpace Binary] [DiscreteTopology Binary]
    (K : IntermediateField F E) (A : Finset (PrimeIdeal F))
    (w : PrimeIdeal F → PrimeIdeal E) (S T : Finset (PrimeIdeal K)), S ⊆ T →
    (∀ p, (w p).asIdeal.LiesOver p.asIdeal) →
    (∀ p ∈ A, ∀ q : PrimeIdeal K, q.asIdeal.LiesOver p.asIdeal → q ∈ T) →
    let H := binaryCharacters (Subtype.val ⁻¹' conjugates (chosenInertia A w) :
      Set K.fixingSubgroup)
    Finite H ∧ Nat.card H ≤ 2 ^ (T \ S).card * Nat.card (powerClasses K 2 S)

open scoped Classical in
def GaloisCompletion : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] [TopologicalSpace Binary] [DiscreteTopology Binary]
    (K : IntermediateField F E) (A : Finset (PrimeIdeal F))
    (w : PrimeIdeal F → PrimeIdeal E) (S T : Finset (PrimeIdeal K)), S ⊆ T →
    (∀ p, (w p).asIdeal.LiesOver p.asIdeal) →
    (∀ p ∈ A, ∀ q : PrimeIdeal K, q.asIdeal.LiesOver p.asIdeal → q ∈ T) →
    chosenInertia A w ⊆ K.fixingSubgroup →
    ∀ (B : Type) [Finite B] (j : ℕ)
      [TopologicalSpace (ZMod (2 ^ j))] [DiscreteTopology (ZMod (2 ^ j))]
      [IsTopologicalAddGroup (ZMod (2 ^ j))]
      (ρ : Gal(E/F) → (B → ZMod (2 ^ j)) →+ (B → ZMod (2 ^ j))),
      (∀ k : K.fixingSubgroup, ∀ v, (2 : ℕ) • v = 0 → ρ k v = v) →
      ∃ D : Finset Gal(E/F), 2 ^ D.card ≤ (2 ^ Module.finrank F K *
        (2 ^ (T \ S).card * Nat.card (powerClasses K 2 S))) ^ Nat.card B ∧
        ∀ {I : Type} [DecidableEq I] (s : Finset I) (l : Gal(E/F) → List I)
          (c : Finset I → Gal(E/F) → B → ZMod (2 ^ j)),
          j < s.card → 1 < s.card →
          (∀ t, t ⊂ s → Continuous (c t)) →
          (∀ t, t ⊂ s → ∀ g h, c t (g * h) = c t g + ρ g (twist (l g) (fun u => c u h) t)) →
          coordinateValues j s c ((D : Set Gal(E/F)) ∪ chosenInertia A w) →
          ∃! x, completeCube ρ s l c ((D : Set Gal(E/F)) ∪ chosenInertia A w) x

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

def absoluteInertia {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (T : Finset (PrimeIdeal K)) (P : PrimeIdeal K → Ideal (𝓞 L)) : Set Gal(L/K) :=
  {g | ∃ p, p ∉ T ∧ g ∈ (P p).inertia Gal(L/K)}

namespace Statements

def FiniteInertiaDetection : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (P : Ideal (𝓞 L)), P.IsPrime → ∀ C : Set Gal(L/K), IsCompact C →
    (∀ g ∈ C, g ∉ P.inertia Gal(L/K)) →
    ∀ M : IntermediateField K L, FiniteDimensional K M →
      ∃ E : IntermediateField K L, FiniteDimensional K E ∧
        ∃ _ : IsGalois K E, M ≤ E ∧ ∀ g ∈ C,
          AlgEquiv.restrictNormalHom E g ∉ (P.under (𝓞 E)).inertia Gal(E/K)

open scoped Classical in
def AbsoluteCharacterBound : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (S T : Finset (PrimeIdeal K)) (P : PrimeIdeal K → Ideal (𝓞 L)), S ⊆ T →
    (∀ p, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal) →
    let H := binaryCharacters (absoluteInertia (K := K) T P)
    Finite H ∧ Nat.card H ≤ 2 ^ (T \ S).card * Nat.card (powerClasses K 2 S)

open scoped Classical in
def AbsoluteSchreierBound : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (S T : Finset (PrimeIdeal K)) (P : PrimeIdeal K → Ideal (𝓞 L)), S ⊆ T →
    (∀ p, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal) →
    ∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
      (π : Gal(L/K) →* Q), IsPGroup 2 Q → Function.Surjective π → Continuous π →
      absoluteInertia T P ⊆ π.ker →
      let H := binaryCharacters (Subtype.val ⁻¹' conjugates (absoluteInertia T P) : Set π.ker)
      Finite H ∧ 2 ^ Nat.card Q * Nat.card H ≤
        2 * (2 ^ (T \ S).card * Nat.card (powerClasses K 2 S)) ^ Nat.card Q

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField

open scoped Pointwise in
def ConjugatePrime : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (K : IntermediateField F L) [NumberField K] (p : PrimeIdeal F) (q : PrimeIdeal K)
    (P : Ideal (𝓞 L)), q.asIdeal.LiesOver p.asIdeal → P.IsPrime → P.LiesOver p.asIdeal →
      ∃ g : Gal(L/F), (g • P).LiesOver q.asIdeal

open scoped Classical in
def AbsoluteRestriction : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (K : IntermediateField F L) [NumberField K] (A : Finset (PrimeIdeal F))
    (P : PrimeIdeal F → Ideal (𝓞 L)) (S T : Finset (PrimeIdeal K)), S ⊆ T →
    (∀ p, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal) →
    (∀ p ∈ A, ∀ q : PrimeIdeal K, q.asIdeal.LiesOver p.asIdeal → q ∈ T) →
    let H := binaryCharacters (Subtype.val ⁻¹' conjugates (absoluteInertia A P) :
      Set K.fixingSubgroup)
    Finite H ∧ Nat.card H ≤ 2 ^ (T \ S).card * Nat.card (powerClasses K 2 S)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField

def UnramifiedSquareRoot : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
    (p : PrimeIdeal K) (P : Ideal (𝓞 L)), (2 : 𝓞 K) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ a : Kˣ, (2 : ℤ) ∣ ord p a →
    ∀ z : L, z ^ 2 = algebraMap K L a.val → ∀ g ∈ P.inertia Gal(L/K), g z = z

def RestrictedKummer : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (T : Finset (PrimeIdeal K)) (P : PrimeIdeal K → Ideal (𝓞 L)),
    (∀ p, p ∉ T → (2 : 𝓞 K) ∉ p.asIdeal) →
    (∀ p, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal) →
    ∃ e : binaryCharacters (absoluteInertia T P) ≃ powerClasses K 2 T, ∀ χ a,
      (e χ).val = QuotientGroup.mk a ↔ ∃ z : L, z ^ 2 = algebraMap K L (a : Kˣ).val ∧
        ∀ g : Gal(L/K), g z = z ↔ χ.val g = 0

def ClassGroupPowerBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n →
    let G := ClassGroup (𝓞 K)
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) ≤ Nat.card (powerClasses K n ∅)

open scoped Classical in
def ClassGroupExtensionBound : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (S T : Finset (PrimeIdeal F)), S ⊆ T → (∀ p, p ∉ T → (2 : 𝓞 F) ∉ p.asIdeal) →
    ∀ (K : IntermediateField F L) [NumberField K] [IsGalois F K],
      IsPGroup 2 Gal(K/F) →
      (∀ p : PrimeIdeal F, p ∉ T → ∀ q : PrimeIdeal K, q.asIdeal.LiesOver p.asIdeal →
        q.asIdeal.inertia Gal(K/F) = ⊥) →
      ∀ U : Finset (PrimeIdeal K),
        (∀ p : PrimeIdeal F, p ∉ T → ∀ q : PrimeIdeal K, q.asIdeal.LiesOver p.asIdeal →
          q ∉ U) →
        let G := ClassGroup (𝓞 K)
        let m := Module.finrank F K
        let N := Nat.card (powerClasses K 2 U)
        Nat.card (G ⧸ (powMonoidHom 2 : G →* G).range) ≤ N ∧
          2 ^ m * N ≤ 2 * (2 ^ (T \ S).card * Nat.card (powerClasses F 2 S)) ^ m

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

noncomputable def idealClassModSquares {K : Type} [Field K] [NumberField K]
    (I : IntegralIdeal K) :
    ClassGroup (𝓞 K) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range :=
  QuotientGroup.mk (ClassGroup.mk0 I)

def primeIntegralIdeal {K : Type} [Field K] [NumberField K] (p : PrimeIdeal K) :
    IntegralIdeal K := ⟨p.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr p.prime.ne_zero⟩

namespace Statements

def InertiaDivisibility : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (p : PrimeIdeal K) (P : Ideal (𝓞 L)), P.IsPrime → P.LiesOver p.asIdeal →
    ∀ n : ℕ, 0 < n → ∀ (a : Kˣ) (z : L), z ^ n = algebraMap K L a.val →
      (∀ g ∈ P.inertia Gal(L/K), g z = z) → (n : ℤ) ∣ ord p a

def IdealPairCharacter : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (I J : IntegralIdeal K), idealClassModSquares I = idealClassModSquares J →
    ∃ (D : IntegralIdeal K) (a : 𝓞 K), a ≠ 0 ∧ Ideal.span {a} = I.val * J.val * D.val ^ 2 ∧
      ∃ (z : L) (χ : QuadraticCharacter K L),
        z ^ 2 = algebraMap K L (algebraMap (𝓞 K) K a) ∧
        (∀ g : Gal(L/K), g z = z ↔ χ.val g = 0) ∧
        ∀ (p : PrimeIdeal K) (P : Ideal (𝓞 L)), (2 : 𝓞 K) ∉ p.asIdeal →
          P.IsPrime → P.LiesOver p.asIdeal →
          ((∀ g ∈ P.inertia Gal(L/K), χ.val g = 0) ↔
            2 ∣ multiplicity p.asIdeal (I.val * J.val))

def PrimePairCharacter : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (p q : PrimeIdeal K), (2 : 𝓞 K) ∉ p.asIdeal → (2 : 𝓞 K) ∉ q.asIdeal → p ≠ q →
    idealClassModSquares (primeIntegralIdeal p) = idealClassModSquares (primeIntegralIdeal q) →
    ∃ χ : QuadraticCharacter K L, ∀ (r : PrimeIdeal K) (P : Ideal (𝓞 L)),
      (2 : 𝓞 K) ∉ r.asIdeal → P.IsPrime → P.LiesOver r.asIdeal →
      ((∃ g ∈ P.inertia Gal(L/K), χ.val g ≠ 0) ↔ r = p ∨ r = q)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField

def SimultaneousInertia : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    ∃ g ∈ P.inertia Gal(L/F), ∀ (K : IntermediateField F L) [NumberField K]
      (q : PrimeIdeal K), P.LiesOver q.asIdeal → Odd (q.asIdeal.ramificationIdx (𝓞 F)) →
      ∀ h : g ∈ K.fixingSubgroup,
        (∀ (a : Kˣ) (z : L), z ^ 2 = algebraMap K L a.val → (g z = z ↔ (2 : ℤ) ∣ ord q a)) ∧
        ∀ χ : QuadraticCharacter K L, χ.val (K.fixingSubgroupEquiv ⟨g, h⟩) = 0 ↔
          ∀ t ∈ P.inertia Gal(L/K), χ.val t = 0

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def ContinuousTransfer : Prop :=
  ∀ {G I M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group I]
    [Finite I] [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M]
    [DiscreteTopology M] (π : G →* I) (H : Subgroup G) (z : G → M),
    Function.Surjective π → π.ker = H → IsOpen (H : Set G) →
    Continuous (fun h : H => z h) →
    (∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g + g • z h) →
    ∃ c : G → M, Continuous c ∧ (∀ g h, c (g * h) = c g + g • c h) ∧
      (∀ u ∈ H, (∀ g, π g ≠ 1 → z (g⁻¹ * u * g) = 0) → c u = z u) ∧
      ∀ K : Subgroup G, (∀ u ∈ K, u ∈ H → ∀ g, z (g⁻¹ * u * g) = 0) →
        ∃ b : M, ∀ u ∈ K, c u = u • b - b

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def SplitPrimeTransfer : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (K : IntermediateField F L) [NumberField K] [IsGalois F K]
    (p : Bool → PrimeIdeal F) (q : Bool → PrimeIdeal K),
    p false ≠ p true → (∀ i, (2 : 𝓞 F) ∉ (p i).asIdeal) →
    (∀ i, (q i).asIdeal.LiesOver (p i).asIdeal) →
    (∀ i, ∀ σ : Gal(K/F), σ • (q i).asIdeal = (q i).asIdeal → σ = 1) →
    idealClassModSquares (primeIntegralIdeal (q false)) =
      idealClassModSquares (primeIntegralIdeal (q true)) →
    ∀ (M : Type) [AddCommGroup M] [Module Binary M] [DistribMulAction Gal(L/F) M]
      [TopologicalSpace M] [DiscreteTopology M] (t : M),
      (∀ g ∈ K.fixingSubgroup, g • t = t) →
      ∃ (χ : QuadraticCharacter K L) (c : Gal(L/F) → M), Continuous c ∧
        (∀ g h, c (g * h) = c g + g • c h) ∧
        (∀ i (P : Ideal (𝓞 L)), P.IsPrime → P.LiesOver (q i).asIdeal →
          (∃ g ∈ P.inertia Gal(L/K), χ.val g ≠ 0) ∧
          ∀ g ∈ P.inertia Gal(L/F), ∃ h : g ∈ K.fixingSubgroup,
            c g = χ.val (K.fixingSubgroupEquiv ⟨g, h⟩) • t) ∧
        ∀ (r : PrimeIdeal F), (2 : 𝓞 F) ∉ r.asIdeal → (∀ i, r ≠ p i) →
          ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver r.asIdeal →
            ∃ b : M, ∀ g ∈ P.inertia Gal(L/F), c g = g • b - b

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField

def SubgroupQuadraticCharacter : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    [TopologicalSpace Binary] [DiscreteTopology Binary] (H : Subgroup Gal(L/F))
    (χ : binaryCharacters (∅ : Set H)), ∃ y : L, y ≠ 0 ∧
      ∀ h : H, h.val (y ^ 2) = y ^ 2 ∧ (h.val y = y ↔ χ.val h = 0)

def InertiaGenerator : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
      P.IsPrime → P.LiesOver p.asIdeal →
      let I := P.inertia Gal(L/F)
      let moves := fun τ : I => ∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ.val y ≠ y
      (∃ τ, moves τ) ∧ ∀ τ, moves τ →
        ∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
          (π : I →* Q), Continuous π → IsPGroup 2 Q →
          ∀ g : I, π g ∈ Subgroup.zpowers (π τ)

def InertiaCocycles : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
      P.IsPrime → P.LiesOver p.asIdeal →
      let I := P.inertia Gal(L/F)
      ∀ τ : I, (∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ.val y ≠ y) →
        ∀ (Q M : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
          [AddCommGroup M] [Finite M] [DistribMulAction Q M]
          [TopologicalSpace M] [DiscreteTopology M] (π : I →* Q), Continuous π →
          IsPGroup 2 Q → IsAddPGroup 2 M → ∀ c d : I → M, Continuous c → Continuous d →
          (∀ g h, c (g * h) = c g + π g • c h) →
          (∀ g h, d (g * h) = d g + π g • d h) → c τ = d τ → c = d

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def OpenSubgroupTransfer : Prop :=
  ∀ {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
    (H : Subgroup G) [Finite (G ⧸ H)] (z : G → M), IsOpen (H : Set G) →
    Continuous (fun h : H => z h) →
    (∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g + g • z h) →
    ∃ c : G → M, Continuous c ∧ (∀ g h, c (g * h) = c g + g • c h) ∧
      (∀ U : Subgroup G, U ≤ H →
        (∀ u ∈ U, ∀ g ∉ H, g⁻¹ * u * g ∈ H → z (g⁻¹ * u * g) = 0) →
        ∃ b : M, ∀ u ∈ U, c u = z u + (u • b - b)) ∧
      ∀ U : Subgroup G, (∀ u ∈ U, ∀ g : G, g⁻¹ * u * g ∈ H → z (g⁻¹ * u * g) = 0) →
        ∃ b : M, ∀ u ∈ U, c u = u • b - b

open B0198.Arithmetic NumberField
open scoped Pointwise

def DecompositionRestriction : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (K E : IntermediateField F L) [NumberField K] [NumberField E] [IsGalois F E]
    (i : K ≤ E) (q : PrimeIdeal K) (P : Ideal (𝓞 L)), P.IsPrime →
    P.LiesOver q.asIdeal →
    (∀ σ : Gal(E/F), σ • P.under (𝓞 E) = P.under (𝓞 E) →
      ∀ x : K, σ (IntermediateField.inclusion i x) = IntermediateField.inclusion i x) →
    ∀ g : Gal(L/F), (g⁻¹ • P).LiesOver q.asIdeal ↔ g ∈ K.fixingSubgroup

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def AuxiliaryPrimes : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L]
    [TopologicalSpace Binary] [DiscreteTopology Binary] {B : Type} (f : PrimeIdeal K → B),
    ∃ S : Finset B, S.card ≤ Nat.card
      (ClassGroup (𝓞 K) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range) ∧
      ∀ q : PrimeIdeal K, (2 : 𝓞 K) ∉ q.asIdeal → f q ∉ S →
        ∃ χ : QuadraticCharacter K L, ∀ (r : PrimeIdeal K) (P : Ideal (𝓞 L)),
          (2 : 𝓞 K) ∉ r.asIdeal → f r ∉ S → P.IsPrime → P.LiesOver r.asIdeal →
          ((∃ g ∈ P.inertia Gal(L/K), χ.val g ≠ 0) ↔ r = q)

def PrescribedInertia : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (K : IntermediateField F L) [NumberField K],
    ∃ S : Finset (PrimeIdeal F), S.card ≤ Nat.card
      (ClassGroup (𝓞 K) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range) ∧
      ∀ (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal → p ∉ S →
        P.IsPrime → P.LiesOver p.asIdeal →
        ∀ τ : P.inertia Gal(L/F), (∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ.val y ≠ y) →
        ∀ (E : IntermediateField F L) [NumberField E] [IsGalois F E] (i : K ≤ E),
        (∀ σ : Gal(E/F), σ • P.under (𝓞 E) = P.under (𝓞 E) →
          ∀ x : K, σ (IntermediateField.inclusion i x) = IntermediateField.inclusion i x) →
        ∀ (M : Type) [AddCommGroup M] [Module Binary M] [DistribMulAction Gal(L/F) M]
          [TopologicalSpace M] [DiscreteTopology M] (t : M),
          (∀ g ∈ K.fixingSubgroup, g • t = t) →
          (∀ g ∈ P.inertia Gal(L/F), ∀ x : M, g • x = x) →
          ∃ c : Gal(L/F) → M, Continuous c ∧ (∀ g h, c (g * h) = c g + g • c h) ∧
            c τ.val = t ∧ ∀ r : PrimeIdeal F, (2 : 𝓞 F) ∉ r.asIdeal → r ∉ S → r ≠ p →
              ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver r.asIdeal →
                ∃ b : M, ∀ g ∈ Q.inertia Gal(L/F), c g = g • b - b

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def supportedCocycle {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    (S : Finset (PrimeIdeal F)) (p : PrimeIdeal F)
    {M : Type} [AddCommGroup M] [DistribMulAction Gal(L/F) M] [TopologicalSpace M]
    (c : Gal(L/F) → M) : Prop :=
  Continuous c ∧ (∀ g h, c (g * h) = c g + g • c h) ∧
    ∀ r : PrimeIdeal F, (2 : 𝓞 F) ∉ r.asIdeal → r ∉ S → r ≠ p →
      ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver r.asIdeal →
        ∃ b : M, ∀ g ∈ Q.inertia Gal(L/F), c g = g • b - b

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

def continuousCrossed {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    [TopologicalSpace M] [DistribMulAction G M] (c : G → M) : Prop :=
  Continuous c ∧ ∀ g h, c (g * h) = c g + g • c h

variable {G : Type} [Group G]

def tameError {A : Type} [AddCommGroup A] (φ τ : G) (q : ℕ) (w : G → G → A) : A :=
  w φ τ - w (τ ^ (q + 1)) φ - ∑ i ∈ Finset.range q, w (τ ^ (i + 1)) τ

def pairedCup {M N : Type} [AddCommGroup M] [AddCommGroup N] [DistribMulAction G N]
    (B : M →+ N →+ Binary) (c : G → M) (d : G → N) (g h : G) : Binary :=
  B (c g) (g • d h)

namespace Statements

def TameCoboundary : Prop :=
  ∀ {G A : Type} [Group G] [AddCommGroup A] (φ τ : G) (q : ℕ), φ * τ = τ ^ (q + 1) * φ →
    ∀ (w : G → G → A) (b : G → A),
      tameError φ τ q (fun g h => w g h + (b g + b h - b (g * h))) =
        tameError φ τ q w - q • b τ

def TameCup : Prop :=
  ∀ {G M N : Type} [Group G] [AddCommGroup M] [AddCommGroup N]
    [Module Binary M] [Module Binary N] [DistribMulAction G M] [DistribMulAction G N]
    (φ τ : G) (n : ℕ), φ * τ = τ ^ (2 * n + 1) * φ →
    (∀ x : M, τ • x = x) → (∀ y : N, τ • y = y) →
    ∀ (B : M →+ N →+ Binary), (∀ (g : G) x y, B (g • x) (g • y) = B x y) →
    ∀ (c : G → M) (d : G → N), (∀ g h, c (g * h) = c g + g • c h) →
    (∀ g h, d (g * h) = d g + g • d h) →
      let w := pairedCup B c d
      (∀ g h k, w g h + w (g * h) k = w h k + w g (h * k)) ∧
        ∀ b : G → Binary, tameError φ τ (2 * n) (fun g h => w g h + (b g + b h - b (g * h))) =
          B (c φ) (d τ) + B (c τ) (d φ) + n • B (c τ) (d τ)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

open Multiplicative

def TameLifts : Prop :=
  ∀ {G E A : Type} [Group G] [Group E] [AddCommGroup A] (π : E →* G)
    (κ : Multiplicative A →* E) (s : G → E) (w : G → G → A),
    Function.Injective κ → (∀ r, π (κ r) = 1) →
    (∀ x, π x = 1 → ∃ r, x = κ r) → (∀ r x, κ r * x = x * κ r) →
    (∀ g, π (s g) = g) →
    (∀ g h, s g * s h = κ (ofAdd (w g h)) * s (g * h)) →
    ∀ (φ τ : G) (q : ℕ), φ * τ = τ ^ (q + 1) * φ → (∀ a : A, q • a = 0) →
      ∀ x y : E, π x = τ → π y = φ →
        y * x * y⁻¹ * (x ^ (q + 1))⁻¹ = κ (ofAdd (tameError φ τ q w))

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

def procyclicSubgroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (x : G) : Subgroup G := (Subgroup.zpowers x).topologicalClosure

def infiniteTwoPart {G : Type} [Group G] [TopologicalSpace G] (x : G) : Prop :=
  ∀ n : ℕ, ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ ∀ k : ℕ, x ^ k ∈ U → 2 ^ n ∣ k

namespace Statements

def ProcyclicLifting : Prop :=
  ∀ {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [ZeroDimensionalSpace E] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
    (π : E →* G), Continuous π → (∀ z, π z = 1 → z ^ 2 = 1) →
    ∀ x : E, infiniteTwoPart (π x) → Set.InjOn π (procyclicSubgroup x : Set E)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

def TameSection : Prop :=
  ∀ {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [ZeroDimensionalSpace E] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]
    (π : E →* G), Continuous π → Function.Surjective π → (∀ z, π z = 1 → z ^ 2 = 1) →
    ∀ (τ φ : G) (q : ℕ), infiniteTwoPart τ → infiniteTwoPart φ →
    Function.Bijective (fun p : procyclicSubgroup τ × procyclicSubgroup φ =>
      (p.1 : G) * (p.2 : G)) → φ * τ = τ ^ q * φ →
    ∀ x y : E, π x = τ → π y = φ →
      ((∃ s : G →* E, Continuous s ∧ (∀ g, π (s g) = g) ∧ s τ = x ∧ s φ = y) ↔
        y * x = x ^ q * y)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def TameVanishing : Prop :=
  ∀ {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [ZeroDimensionalSpace G] [AddCommGroup A] [Finite A],
    (∀ a : A, 2 • a = 0) →
    ∀ (τ φ : G) (n : ℕ), infiniteTwoPart τ → infiniteTwoPart φ →
    Function.Bijective (fun p : procyclicSubgroup τ × procyclicSubgroup φ =>
      (p.1 : G) * (p.2 : G)) → φ * τ = τ ^ (2 * n + 1) * φ →
    ∀ w : G → G → A, IsLocallyConstant (Function.uncurry w) →
    (∀ g h k, w g h + w (g * h) k = w h k + w g (h * k)) →
      ((∃ b : G → A, IsLocallyConstant b ∧ ∀ g h, w g h = b g + b h - b (g * h)) ↔
        tameError φ τ (2 * n) w = 0)

def TameRestriction : Prop :=
  ∀ {G A : Type} [Group G] [AddCommGroup A] (φ τ : G) (q : ℕ),
    φ * τ = τ ^ (q + 1) * φ → (∀ a : A, q • a = 0) →
    ∀ w : G → G → A, (∀ g h k, w g h + w (g * h) k = w h k + w g (h * k)) →
      tameError (φ ^ 2) τ (q ^ 2 + 2 * q) w = 2 • tameError φ τ q w

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def TameRepresentatives : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [ZeroDimensionalSpace G] (τ φ : G) (n : ℕ),
    infiniteTwoPart τ → infiniteTwoPart φ →
    Function.Bijective (fun p : procyclicSubgroup τ × procyclicSubgroup φ =>
      (p.1 : G) * (p.2 : G)) → φ * τ = τ ^ (2 * n + 1) * φ →
    ∃ u v : G → Binary, IsLocallyConstant u ∧ IsLocallyConstant v ∧
      (∀ g h, u (g * h) = u g + u h) ∧ (∀ g h, v (g * h) = v g + v h) ∧
      u τ = 0 ∧ u φ = 1 ∧ v τ = 1 ∧ v φ = 0 ∧
      ∀ {A : Type} [AddCommGroup A] [Finite A], (∀ a : A, 2 • a = 0) →
      ∀ a : A, let w := fun g h => if u g * v h = 1 then a else 0
        IsLocallyConstant (Function.uncurry w) ∧
        (∀ g h k, w g h + w (g * h) k = w h k + w g (h * k)) ∧ tameError φ τ (2 * n) w = a ∧
        ∀ z : G → G → A, IsLocallyConstant (Function.uncurry z) →
        (∀ g h k, z g h + z (g * h) k = z h k + z g (h * k)) →
          ((∃ b : G → A, IsLocallyConstant b ∧ ∀ g h, z g h - w g h = b g + b h - b (g * h)) ↔
            tameError φ τ (2 * n) z = a)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

def oddFiniteQuotients (K : Type) [Group K] [TopologicalSpace K] : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (f : K →* Q), IsLocallyConstant f →
    Function.Surjective f → Odd (Nat.card Q)

namespace Statements

def InflationSurjective : Prop :=
  ∀ {G H A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [ZeroDimensionalSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [AddCommGroup A] [DistribMulAction H A]
    (π : G →* H), Continuous π → Function.Surjective π → oddFiniteQuotients π.ker →
    (∀ n : ℕ, Odd n → Function.Bijective (fun a : A => n • a)) →
    (∀ a : A, IsLocallyConstant (fun x : H => x • a)) →
    ∀ w : G → G → A, IsLocallyConstant (Function.uncurry w) →
    (∀ g h k, w g h + w (g * h) k = π g • w h k + w g (h * k)) →
    ∃ (z : H → H → A) (b : G → A), IsLocallyConstant (Function.uncurry z) ∧
      IsLocallyConstant b ∧ (∀ x y t, z x y + z (x * y) t = x • z y t + z x (y * t)) ∧
      ∀ g h, w g h - z (π g) (π h) = b g + π g • b h - b (g * h)

def InflationInjective : Prop :=
  ∀ {G H A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [ZeroDimensionalSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [AddCommGroup A] [DistribMulAction H A]
    (π : G →* H), Continuous π → Function.Surjective π → oddFiniteQuotients π.ker →
    (∀ n : ℕ, Odd n → Function.Injective (fun a : A => n • a)) →
    ∀ z : H → H → A,
      (∃ b : G → A, IsLocallyConstant b ∧
        ∀ g h, z (π g) (π h) = b g + π g • b h - b (g * h)) ↔
      (∃ c : H → A, IsLocallyConstant c ∧
        ∀ x y, z x y = c x + x • c y - c (x * y))

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

def TameInflation : Prop :=
  ∀ {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [ZeroDimensionalSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [ZeroDimensionalSpace H]
    (π : G →* H), Continuous π → Function.Surjective π → oddFiniteQuotients π.ker →
    ∀ (τ φ : H) (n : ℕ), infiniteTwoPart τ → infiniteTwoPart φ →
    Function.Bijective (fun p : procyclicSubgroup τ × procyclicSubgroup φ =>
      (p.1 : H) * (p.2 : H)) → φ * τ = τ ^ (2 * n + 1) * φ →
    ∃ u v : H → Binary, IsLocallyConstant u ∧ IsLocallyConstant v ∧
      (∀ g h, u (g * h) = u g + u h) ∧ (∀ g h, v (g * h) = v g + v h) ∧
      u τ = 0 ∧ u φ = 1 ∧ v τ = 1 ∧ v φ = 0 ∧
      ∀ {A : Type} [AddCommGroup A] [Finite A], (∀ a : A, 2 • a = 0) →
      ∀ w : G → G → A, IsLocallyConstant (Function.uncurry w) →
      (∀ g h k, w g h + w (g * h) k = w h k + w g (h * k)) →
      (∃! a : A, ∃ b : G → A, IsLocallyConstant b ∧
        ∀ g h, w g h - (if u (π g) * v (π h) = 1 then a else 0) = b g + b h - b (g * h)) ∧
      ∃ c : G → A, IsLocallyConstant c ∧
        ∀ g h, u (π g) = 0 → u (π h) = 0 → w g h = c g + c h - c (g * h)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def InflatedCup : Prop :=
  ∀ {G H M N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [ZeroDimensionalSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [ZeroDimensionalSpace H]
    [AddCommGroup M] [AddCommGroup N] [Module Binary M] [Module Binary N]
    [DistribMulAction H M] [DistribMulAction H N]
    (π : G →* H), Continuous π → Function.Surjective π → oddFiniteQuotients π.ker →
    ∀ (τ φ : H) (n : ℕ), infiniteTwoPart τ → infiniteTwoPart φ →
    Function.Bijective (fun p : procyclicSubgroup τ × procyclicSubgroup φ =>
      (p.1 : H) * (p.2 : H)) → φ * τ = τ ^ (2 * n + 1) * φ →
    (∀ m : M, τ • m = m) → (∀ m : N, τ • m = m) →
    ∀ B : M →+ N →+ Binary, (∀ (h : H) m t, B (h • m) (h • t) = B m t) →
    ∀ x y : G, π x = τ → π y = φ →
    ∀ (c : G → M) (d : G → N), IsLocallyConstant c → IsLocallyConstant d →
    (∀ g h, c (g * h) = c g + π g • c h) → (∀ g h, d (g * h) = d g + π g • d h) →
    ((∃ b : G → Binary, IsLocallyConstant b ∧
        ∀ g h, B (c g) (π g • d h) = b g + b h - b (g * h)) ↔
      B (c y) (d x) + B (c x) (d y) + n • B (c x) (d x) = 0)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField

def FixedSquareRoots : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ u : Fˣ, ord p u ≠ 0 →
    ∀ g ∈ P.inertia Gal(L/F),
    (∀ n : ℕ, ∃ y : L, y ^ (2 ^ n) = algebraMap F L u.val ∧ g y = y) →
    ∀ z : L, g (z ^ 2) = z ^ 2 → g z = z

def OddInertiaQuotients : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ u : Fˣ, ord p u ≠ 0 →
    ∀ H : Subgroup Gal(L/F), H ≤ P.inertia Gal(L/F) →
    (∀ g ∈ H, ∀ n : ℕ, ∃ y : L, y ^ (2 ^ n) = algebraMap F L u.val ∧ g y = y) →
    oddFiniteQuotients H

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField

def InertiaOnRadicals : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ u : Fˣ, ¬ (2 : ℤ) ∣ ord p u →
    ∃ τ ∈ P.inertia Gal(L/F), infiniteTwoPart τ ∧
      (∀ n : ℕ, ∀ y : L, y ^ (2 ^ n) = algebraMap F L u.val →
        ∀ k : ℕ, (τ ^ k) y = y ↔ 2 ^ n ∣ k) ∧
      ∀ g ∈ P.inertia Gal(L/F), ∃ t ∈ procyclicSubgroup τ,
        ∀ n : ℕ, ∀ y : L, y ^ (2 ^ n) = algebraMap F L u.val → t y = g y

def FrobeniusOnRadicals : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ (φ : Gal(L/F)) (q : ℕ),
    (∀ x : 𝓞 L, φ • x - x ^ q ∈ P) → ∀ τ ∈ P.inertia Gal(L/F),
    ∀ (u : Fˣ) (n : ℕ) (y : L), y ^ (2 ^ n) = algebraMap F L u.val →
      (φ * τ) y = (τ ^ q * φ) y

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField

def AbsoluteFrobenius : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), P.IsPrime → P.LiesOver p.asIdeal →
    ∃ φ : Gal(L/F), ∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P

def FrobeniusFixingRadicals : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ u : Fˣ, ¬ (2 : ℤ) ∣ ord p u →
    ∀ y : ℕ → L, y 0 = algebraMap F L u.val → (∀ n, y (n + 1) ^ 2 = y n) →
    ∃ φ : Gal(L/F), (∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) ∧
      ∀ n, φ (y n) = y n

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField

def FrobeniusModuloInertia : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ φ : Gal(L/F),
    (∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    infiniteTwoPart φ ∧ ∀ n : ℕ, ∃ U : Subgroup Gal(L/F), IsOpen (U : Set Gal(L/F)) ∧
      P.inertia Gal(L/F) ≤ U ∧ ∀ k : ℕ, φ ^ k ∈ U → 2 ^ n ∣ k

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def DecompositionByFrobenius : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), P.IsPrime → P.LiesOver p.asIdeal →
    ∀ φ : Gal(L/F), (∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ g : Gal(L/F), g • P = P ↔
      ∃ s ∈ P.inertia Gal(L/F), ∃ t ∈ procyclicSubgroup φ, g = s * t

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def TameQuotient : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    let q := Nat.card (𝓞 F ⧸ p.asIdeal)
    ∃ (N : Subgroup D) (_ : N.Normal), IsClosed (N : Set D) ∧ oddFiniteQuotients N ∧
      ZeroDimensionalSpace (D ⧸ N) ∧
      ∃ x y : D, x.val ∈ P.inertia Gal(L/F) ∧ (∀ a : 𝓞 L, y.val • a - a ^ q ∈ P) ∧
        let τ := QuotientGroup.mk' N x
        let φ := QuotientGroup.mk' N y
        infiniteTwoPart τ ∧ infiniteTwoPart φ ∧
        Function.Bijective (fun z : procyclicSubgroup τ × procyclicSubgroup φ =>
          (z.1 : D ⧸ N) * (z.2 : D ⧸ N)) ∧ φ * τ = τ ^ q * φ

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def DecompositionCohomology : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∃ (x y : D) (u v : D → Binary), x.val ∈ P.inertia Gal(L/F) ∧
      (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) ∧
      IsLocallyConstant u ∧ IsLocallyConstant v ∧
      (∀ g h, u (g * h) = u g + u h) ∧ (∀ g h, v (g * h) = v g + v h) ∧
      u x = 0 ∧ u y = 1 ∧ v x = 1 ∧ v y = 0 ∧
      ∀ {A : Type} [AddCommGroup A] [Finite A], (∀ a : A, 2 • a = 0) →
      ∀ w : D → D → A, IsLocallyConstant (Function.uncurry w) →
      (∀ g h k, w g h + w (g * h) k = w h k + w g (h * k)) →
      (∃! a : A, ∃ b : D → A, IsLocallyConstant b ∧
        ∀ g h, w g h - (if u g * v h = 1 then a else 0) = b g + b h - b (g * h)) ∧
      ∃ c : D → A, IsLocallyConstant c ∧
        ∀ g h, u g = 0 → u h = 0 → w g h = c g + c h - c (g * h)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def RadicalQuotient : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ u : Fˣ, ¬ (2 : ℤ) ∣ ord p u →
    ∀ r : ℕ → L, r 0 = algebraMap F L u.val → (∀ n, r (n + 1) ^ 2 = r n) →
    let D := MulAction.stabilizer Gal(L/F) P
    let q := Nat.card (𝓞 F ⧸ p.asIdeal)
    ∃ (N : Subgroup D) (_ : N.Normal),
      (∀ g : D, g ∈ N ↔ g.val ∈ P.inertia Gal(L/F) ∧
        ∀ n : ℕ, ∀ z : L, z ^ (2 ^ n) = algebraMap F L u.val → g.val z = z) ∧
      IsClosed (N : Set D) ∧ oddFiniteQuotients N ∧ ZeroDimensionalSpace (D ⧸ N) ∧
      ∃ x y : D, x.val ∈ P.inertia Gal(L/F) ∧ x.val (r 1) ≠ r 1 ∧
        (∀ a : 𝓞 L, y.val • a - a ^ q ∈ P) ∧ (∀ n, y.val (r n) = r n) ∧
        let τ := QuotientGroup.mk' N x
        let φ := QuotientGroup.mk' N y
        infiniteTwoPart τ ∧ infiniteTwoPart φ ∧
        Function.Bijective (fun z : procyclicSubgroup τ × procyclicSubgroup φ =>
          (z.1 : D ⧸ N) * (z.2 : D ⧸ N)) ∧ φ * τ = τ ^ q * φ

def DecompositionCup : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    let q := Nat.card (𝓞 F ⧸ p.asIdeal)
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ q ∈ P) →
    ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module Binary M] [Module Binary N]
      [DistribMulAction D M] [DistribMulAction D N],
    (∀ g : D, g.val ∈ P.inertia Gal(L/F) → ∀ m : M, g • m = m) →
    (∀ g : D, g.val ∈ P.inertia Gal(L/F) → ∀ t : N, g • t = t) →
    ∀ B : M →+ N →+ Binary, (∀ (g : D) m t, B (g • m) (g • t) = B m t) →
    ∀ (c : D → M) (d : D → N), IsLocallyConstant c → IsLocallyConstant d →
    (∀ g h, c (g * h) = c g + g • c h) → (∀ g h, d (g * h) = d g + g • d h) →
    ((∃ b : D → Binary, IsLocallyConstant b ∧
        ∀ g h, B (c g) (g • d h) = b g + b h - b (g * h)) ↔
      B (c y) (d x) + B (c x) (d y) + ((q - 1) / 2) • B (c x) (d x) = 0)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def QuadraticRestriction : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (S : Finset (PrimeIdeal F)), (∀ p ∈ S, (2 : 𝓞 F) ∉ p.asIdeal) →
    ∃ χ : Gal(L/F) → Binary, IsLocallyConstant χ ∧ (∀ g h, χ (g * h) = χ g + χ h) ∧
      ∀ p ∈ S, ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p.asIdeal →
      (∀ g ∈ P.inertia Gal(L/F), χ g = 0) ∧
      (∀ y : Gal(L/F), (∀ a : 𝓞 L, y • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) → χ y = 1) ∧
      let D := MulAction.stabilizer Gal(L/F) P
      ∀ {A : Type} [AddCommGroup A] [Finite A], (∀ a : A, 2 • a = 0) →
      ∀ w : D → D → A, IsLocallyConstant (Function.uncurry w) →
      (∀ g h k, w g h + w (g * h) k = w h k + w g (h * k)) →
      ∃ c : D → A, IsLocallyConstant c ∧
        ∀ g h : D, χ g.val = 0 → χ h.val = 0 → w g h = c g + c h - c (g * h)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def PrescribedPrimitive : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [ZeroDimensionalSpace G] (τ φ : G) (n : ℕ),
    infiniteTwoPart τ → infiniteTwoPart φ →
    Function.Bijective (fun p : procyclicSubgroup τ × procyclicSubgroup φ =>
      (p.1 : G) * (p.2 : G)) → φ * τ = τ ^ (2 * n + 1) * φ →
    ∀ (m : ℕ) {A : Type} [AddCommGroup A] [Finite A], (∀ a : A, (2 ^ m : ℕ) • a = 0) →
    ∀ w : G → G → A, IsLocallyConstant (Function.uncurry w) →
    (∀ g h k, w g h + w (g * h) k = w h k + w g (h * k)) →
    ∀ a : A, ((∃ b : G → A, IsLocallyConstant b ∧ b τ = a ∧
        ∀ g h, w g h = b g + b h - b (g * h)) ↔ tameError φ τ (2 * n) w = -((2 * n) • a))

def QuadraticCupInflation : Prop :=
  ∀ {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [ZeroDimensionalSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [ZeroDimensionalSpace H]
    (π : G →* H), Continuous π → Function.Surjective π → oddFiniteQuotients π.ker →
    ∀ (τ φ : H) (n : ℕ), infiniteTwoPart τ → infiniteTwoPart φ →
    Function.Bijective (fun p : procyclicSubgroup τ × procyclicSubgroup φ =>
      (p.1 : H) * (p.2 : H)) → φ * τ = τ ^ (2 * n + 1) * φ →
    ∃ u v : H → Binary, IsLocallyConstant u ∧ IsLocallyConstant v ∧
      (∀ g h, u (g * h) = u g + u h) ∧ (∀ g h, v (g * h) = v g + v h) ∧
      u τ = 0 ∧ u φ = 1 ∧ v τ = 1 ∧ v φ = 0 ∧
      ∀ (m : ℕ) {A : Type} [AddCommGroup A] [Finite A], (∀ x : A, (2 ^ m : ℕ) • x = 0) →
      ∀ a : A, 2 • a = 0 → let t := fun g h => if u g * v h = 1 then a else 0
        IsLocallyConstant (Function.uncurry t) ∧
        (∀ g h k, t g h + t (g * h) k = t h k + t g (h * k)) ∧
        ∀ w : H → H → A, IsLocallyConstant (Function.uncurry w) →
        (∀ g h k, w g h + w (g * h) k = w h k + w g (h * k)) →
        ((∃ b : G → A, IsLocallyConstant b ∧ ∀ g h,
          w (π g) (π h) - t (π g) (π h) = b g + b h - b (g * h)) ↔
          ∃ x : A, tameError φ τ (2 * n) w = a + (2 * n) • x)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def PeriodicDiscrepancy : Prop :=
  ∀ {H A : Type} [Group H] [AddCommGroup A] (τ φ : H) (e d : ℕ),
    (∀ a : A, e • a = 0) → ∀ w : H → H → A,
    (∀ (i : ℕ) (g : H), w (τ ^ (i + d + 1)) g = w (τ ^ (i + 1)) g) →
    tameError φ τ (e * d) w = w φ τ - w τ φ

open B0198.Arithmetic NumberField
open scoped Pointwise

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def SubgroupHilbertNinety : Prop :=
  ∀ {K L : Type} [Field K] [Field L] [Algebra K L] [Normal K L]
    (H : Subgroup Gal(L/K)) (f : H → Lˣ), IsLocallyConstant f →
    (∀ g h : H, f (g * h) = f g * (g.val • f h)) →
    ∃ u : Lˣ, ∀ g : H, f g = u / (g.val • u)

def KummerInjectivity : Prop :=
  ∀ {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (H : Subgroup Gal(L/K)) (n : ℕ), 0 < n →
    ∀ b : H → Lˣ, IsLocallyConstant b →
    (∀ g h : H, (b g * (g.val • b h) / b (g * h)) ^ n = 1) →
    ∃ c : H → Lˣ, IsLocallyConstant c ∧ (∀ g, c g ^ n = 1) ∧
      ∀ g h : H, c g * (g.val • c h) / c (g * h) = b g * (g.val • b h) / b (g * h)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def CyclicKummerComparison : Prop :=
  ∀ {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (H : Subgroup Gal(L/K)) (n : ℕ) [NeZero n] (ζ : Lˣ), IsPrimitiveRoot ζ.val n →
    (∀ g : H, g.val • ζ = ζ) → ∀ w : H → H → ZMod n,
    (∃ b : H → Lˣ, IsLocallyConstant b ∧
      ∀ g h : H, ζ ^ (w g h).val = b g * (g.val • b h) / b (g * h)) ↔
    ∃ c : H → ZMod n, IsLocallyConstant c ∧
      ∀ g h : H, w g h = c g + c h - c (g * h)

open B0198.Arithmetic NumberField
open scoped Pointwise

def LocalMultiplicativeOrder : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ m d : ℕ, 0 < m →
    Nat.card (𝓞 F ⧸ p.asIdeal) = 2 ^ m * d + 1 →
    let D := MulAction.stabilizer Gal(L/F) P
    (∀ ζ : Lˣ, ζ ^ (2 ^ m : ℕ) = 1 → ∀ g : D, g.val • ζ = ζ) ∧
    ∃ x y : D, x.val ∈ P.inertia Gal(L/F) ∧
      (∀ a : 𝓞 L, y.val • a - a ^ (2 ^ m * d + 1) ∈ P) ∧
      ∀ (k : ℕ) {Q : Type} [Group Q], (∀ z : Q, z ^ (2 ^ k : ℕ) = 1) →
      ∀ ρ : D →* Q, IsLocallyConstant ρ → (ρ x) ^ d = 1 →
      ∀ w : Q → Q → ZMod (2 ^ m), (∀ g h t, w g h + w (g * h) t = w h t + w g (h * t)) →
      ∀ ζ : Lˣ, IsPrimitiveRoot ζ.val (2 ^ m) → ∀ r : ℕ,
        ((∃ b : D → Lˣ, IsLocallyConstant b ∧ ∀ g h : D,
          (ζ ^ (w (ρ g) (ρ h)).val) ^ r = b g * (g.val • b h) / b (g * h)) ↔
          r • (w (ρ y) (ρ x) - w (ρ x) (ρ y)) = 0)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def CyclicRepresentative : Prop :=
  ∀ {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (H : Subgroup Gal(L/K)) (n : ℕ) [NeZero n] (ζ : Lˣ), IsPrimitiveRoot ζ.val n →
    (∀ g : H, g.val • ζ = ζ) → ∀ w : H → H → Lˣ,
    IsLocallyConstant (Function.uncurry w) →
    (∀ g h k : H, w g h * w (g * h) k = (g.val • w h k) * w g (h * k)) →
    (∃ b : H → Lˣ, IsLocallyConstant b ∧
      ∀ g h : H, (w g h) ^ n = b g * (g.val • b h) / b (g * h)) →
    ∃ (z : H → H → ZMod n) (c : H → Lˣ),
      IsLocallyConstant (Function.uncurry z) ∧ IsLocallyConstant c ∧
      (∀ g h k, z g h + z (g * h) k = z h k + z g (h * k)) ∧
      ∀ g h : H, w g h / ζ ^ (z g h).val = c g * (g.val • c h) / c (g * h)

open B0198.Arithmetic NumberField
open scoped Pointwise

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def QuadraticCupNorm : Prop :=
  ∀ {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] [IsAlgClosure K L]
    (H : Subgroup Gal(L/K)) (u v : H → Binary), IsLocallyConstant u → IsLocallyConstant v →
    (∀ g h, u (g * h) = u g + u h) → (∀ g h, v (g * h) = v g + v h) →
    (∃ s, u s = 1) → ∀ z : Lˣ, (∀ g : H, g.val • z = (-1 : Lˣ) ^ (v g).val * z) →
    ((∃ b : H → Binary, IsLocallyConstant b ∧
        ∀ g h, v g * u h = b g + b h - b (g * h)) ↔
      ∃ t : Lˣ, ∀ g : H, (u g = 0 → g.val • t = t) ∧ (u g = 1 → t * (g.val • t) = z ^ 2))

open B0198.Arithmetic NumberField
open scoped Pointwise

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def QuadraticNormForm : Prop :=
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosure K L]
    (a b : K), ¬ IsSquare a → b ≠ 0 → ∀ r z : L,
    r ^ 2 = algebraMap K L a → z ^ 2 = algebraMap K L b →
    ∀ u v : Gal(L/K) → Binary, IsLocallyConstant u → IsLocallyConstant v →
    (∀ g h, u (g * h) = u g + u h) → (∀ g h, v (g * h) = v g + v h) →
    (∀ g, g r = (-1 : L) ^ (u g).val * r) → (∀ g, g z = (-1 : L) ^ (v g).val * z) →
    ((∃ c : Gal(L/K) → Binary, IsLocallyConstant c ∧
        ∀ g h, v g * u h = c g + c h - c (g * h)) ↔ ∃ x y : K, x ^ 2 - a * y ^ 2 = b)

open B0198.Arithmetic NumberField WithZero

def AdicNormObstruction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : PrimeIdeal F) (a : 𝓞 F) (π : F),
    ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a) → p.valuation F π = exp (-1 : ℤ) →
    let K := p.adicCompletion F
    ∀ x y : K, x ^ 2 - algebraMap F K a.val * y ^ 2 ≠ algebraMap F K π

def AdicQuadraticCup : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : PrimeIdeal F), (2 : 𝓞 F) ∉ p.asIdeal →
    let K := p.adicCompletion F
    ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L],
    ∃ u v : Gal(L/K) → Binary, IsLocallyConstant u ∧ IsLocallyConstant v ∧
      (∀ g h, u (g * h) = u g + u h) ∧ (∀ g h, v (g * h) = v g + v h) ∧
      ¬ ∃ c : Gal(L/K) → Binary, IsLocallyConstant c ∧
        ∀ g h, v g * u h = c g + c h - c (g * h)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def AdicLocalization : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let K := p.adicCompletion F
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ (M : Type) [Field M] [Algebra K M] [IsAlgClosure K M] (j : L →+* M),
    (∀ a : F, j (algebraMap F L a) = algebraMap K M (algebraMap F K a)) →
    ∀ ρ : Gal(M/K) →* D, Continuous ρ → (∀ g z, g (j z) = j ((ρ g).val z)) →
    ∀ w : D → D → Binary, IsLocallyConstant (Function.uncurry w) →
    (∀ g h k, w g h + w (g * h) k = w h k + w g (h * k)) →
    ((∃ c : Gal(M/K) → Binary, IsLocallyConstant c ∧
        ∀ g h, w (ρ g) (ρ h) = c g + c h - c (g * h)) ↔
      ∃ b : D → Binary, IsLocallyConstant b ∧ ∀ g h, w g h = b g + b h - b (g * h))

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def AbsolutePrimeConjugacy : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P Q : Ideal (𝓞 L)), P.IsPrime → P.LiesOver p.asIdeal →
    Q.IsPrime → Q.LiesOver p.asIdeal → ∃ g : Gal(L/F), g • P = Q

def AdicEmbedding : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), P.IsPrime → P.LiesOver p.asIdeal →
    let K := p.adicCompletion F
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ (M : Type) [Field M] [Algebra K M] [IsAlgClosure K M],
    ∃ (j : L →+* M) (ρ : Gal(M/K) →* D),
      (∀ a : F, j (algebraMap F L a) = algebraMap K M (algebraMap F K a)) ∧
      Continuous ρ ∧ ∀ g z, g (j z) = j ((ρ g).val z)

def AdicMultiplicativeOrder : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let K := p.adicCompletion F
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ (M : Type) [Field M] [Algebra K M] [IsAlgClosure K M] (j : L →+* M),
    (∀ a : F, j (algebraMap F L a) = algebraMap K M (algebraMap F K a)) →
    ∀ ρ : Gal(M/K) →* D, Continuous ρ → (∀ g z, g (j z) = j ((ρ g).val z)) →
    ∀ w : D → D → Lˣ, IsLocallyConstant (Function.uncurry w) →
    (∀ g h k : D, w g h * w (g * h) k = (g.val • w h k) * w g (h * k)) →
    (∃ (m : ℕ) (b : D → Lˣ), IsLocallyConstant b ∧
      ∀ g h : D, (w g h) ^ (2 ^ m : ℕ) = b g * (g.val • b h) / b (g * h)) →
    ∀ r : ℕ, ((∃ c : Gal(M/K) → Mˣ, IsLocallyConstant c ∧
      ∀ g h, Units.map j.toMonoidHom (w (ρ g) (ρ h) ^ r) = c g * (g • c h) / c (g * h)) ↔
      ∃ b : D → Lˣ, IsLocallyConstant b ∧
        ∀ g h : D, (w g h) ^ r = b g * (g.val • b h) / b (g * h))

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def CompletionOrderTest : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ m d : ℕ, 0 < m →
    Nat.card (𝓞 F ⧸ p.asIdeal) = 2 ^ m * d + 1 →
    let K := p.adicCompletion F
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ (M : Type) [Field M] [Algebra K M] [IsAlgClosure K M],
    ∃ (x y : D) (j : L →+* M) (σ : Gal(M/K) →* D), x.val ∈ P.inertia Gal(L/F) ∧
      (∀ a : 𝓞 L, y.val • a - a ^ (2 ^ m * d + 1) ∈ P) ∧
      (∀ a : F, j (algebraMap F L a) = algebraMap K M (algebraMap F K a)) ∧
      Continuous σ ∧ (∀ g z, g (j z) = j ((σ g).val z)) ∧
      ∀ (k : ℕ) {Q : Type} [Group Q], (∀ z : Q, z ^ (2 ^ k : ℕ) = 1) →
      ∀ ρ : D →* Q, IsLocallyConstant ρ → (ρ x) ^ d = 1 →
      ∀ w : Q → Q → ZMod (2 ^ m), (∀ g h t, w g h + w (g * h) t = w h t + w g (h * t)) →
      ∀ ζ : Lˣ, IsPrimitiveRoot ζ.val (2 ^ m) → ∀ r : ℕ,
        ((∃ c : Gal(M/K) → Mˣ, IsLocallyConstant c ∧ ∀ g h : Gal(M/K),
          Units.map j.toMonoidHom ((ζ ^ (w (ρ (σ g)) (ρ (σ h))).val) ^ r) =
            c g * (g • c h) / c (g * h)) ↔
          r • (w (ρ y) (ρ x) - w (ρ x) (ρ y)) = 0)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def DecompositionImage : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ (k : ℕ) {Q : Type} [Group Q], (∀ z : Q, z ^ (2 ^ k : ℕ) = 1) →
    ∀ ρ : D →* Q, IsLocallyConstant ρ →
      (∀ g : D, g.val ∈ P.inertia Gal(L/F) → ∃ i : ℕ, ρ g = ρ x ^ i) ∧
      ∀ g : D, ∃ i j : ℕ, ρ g = ρ x ^ i * ρ y ^ j

def QuadraticFrobenius : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ χ : D → Binary, IsLocallyConstant χ → (∀ g h, χ (g * h) = χ g + χ h) →
    (∃ g : D, g.val ∈ P.inertia Gal(L/F) ∧ χ g ≠ 0) →
      χ x = 1 ∧ ∃ s : D, (s = y ∨ s = x * y) ∧ χ s = 0 ∧
        ∀ a : 𝓞 L, s.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P

def CommutatorOrder : Prop :=
  ∀ {Q A : Type} [Group Q] [AddCommGroup A] (w : Q → Q → A),
    (∀ g h t, w g h + w (g * h) t = w h t + w g (h * t)) →
    ∀ x y t s : Q, Commute x y → (∃ i : ℕ, t = x ^ i) → (∃ j : ℕ, x = t ^ j) →
    (∃ l : ℕ, y = x ^ l * s) → ∀ r : ℕ,
    r • (w y x - w x y) = 0 ↔ r • (w s t - w t s) = 0

def PrescribedLocalOrder : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ m d : ℕ, 0 < m →
    Nat.card (𝓞 F ⧸ p.asIdeal) = 2 ^ m * d + 1 →
    let K := p.adicCompletion F
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ (M : Type) [Field M] [Algebra K M] [IsAlgClosure K M]
      (j : L →+* M) (σ : Gal(M/K) →* D),
    (∀ a : F, j (algebraMap F L a) = algebraMap K M (algebraMap F K a)) →
    Continuous σ → (∀ g z, g (j z) = j ((σ g).val z)) →
    ∀ (k : ℕ) {Q : Type} [Group Q], (∀ z : Q, z ^ (2 ^ k : ℕ) = 1) →
    ∀ ρ : D →* Q, IsLocallyConstant ρ → (ρ x) ^ d = 1 →
    ∀ w : Q → Q → ZMod (2 ^ m), (∀ g h t, w g h + w (g * h) t = w h t + w g (h * t)) →
    ∀ ζ : Lˣ, IsPrimitiveRoot ζ.val (2 ^ m) → ∀ r : ℕ,
      ((∃ c : Gal(M/K) → Mˣ, IsLocallyConstant c ∧ ∀ g h : Gal(M/K),
        Units.map j.toMonoidHom ((ζ ^ (w (ρ (σ g)) (ρ (σ h))).val) ^ r) =
          c g * (g • c h) / c (g * h)) ↔
        r • (w (ρ y) (ρ x) - w (ρ x) (ρ y)) = 0)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def QuadraticInertiaImage : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ (k : ℕ) {Q : Type} [Group Q], (∀ z : Q, z ^ (2 ^ k : ℕ) = 1) →
    ∀ ρ : D →* Q, IsLocallyConstant ρ → (ρ x) ^ 2 = 1 →
      (∀ g h : D, Commute (ρ g) (ρ h)) ∧
      ∀ g : D, ∃ n : ℕ, ρ g = ρ y ^ n ∨ ρ g = ρ x * ρ y ^ n

def QuadraticInertiaOrder : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ d : ℕ,
    Nat.card (𝓞 F ⧸ p.asIdeal) = 8 * d + 1 →
    let K := p.adicCompletion F
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ (M : Type) [Field M] [Algebra K M] [IsAlgClosure K M]
      (j : L →+* M) (σ : Gal(M/K) →* D),
    (∀ a : F, j (algebraMap F L a) = algebraMap K M (algebraMap F K a)) →
    Continuous σ → (∀ g z, g (j z) = j ((σ g).val z)) →
    ∀ (k : ℕ) {Q : Type} [Group Q], (∀ z : Q, z ^ (2 ^ k : ℕ) = 1) →
    ∀ ρ : D →* Q, IsLocallyConstant ρ → (ρ x) ^ 2 = 1 →
    ∀ z : D → D → R, (∀ g h t, z g h + z (g * h) t = z h t + z g (h * t)) →
    (∀ g h a b, ρ g = ρ a → ρ h = ρ b → z g h = z a b) →
    ∀ ζ : Lˣ, IsPrimitiveRoot ζ.val 4 →
      let trivial := fun r : ℕ => ∃ c : Gal(M/K) → Mˣ, IsLocallyConstant c ∧
        ∀ g h : Gal(M/K), Units.map j.toMonoidHom ((ζ ^ (z (σ g) (σ h)).val) ^ r) =
          c g * (g • c h) / c (g * h)
      trivial 2 ∧ (trivial 1 ↔ z y x = z x y)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

abbrev InertiaProduct (n : ℕ) := Multiplicative Binary × Multiplicative (ZMod (2 ^ n))

def inertiaBasis (n : ℕ) : InertiaProduct n := (Multiplicative.ofAdd 1, 1)

def frobeniusBasis (n : ℕ) : InertiaProduct n := (1, Multiplicative.ofAdd 1)

namespace Statements

def UnramifiedCyclicCharacter : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ y : D, (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ n : ℕ, ∃ a : D → ZMod (2 ^ n), IsLocallyConstant a ∧
      (∀ g h, a (g * h) = a g + a h) ∧ (∀ g : D, g.val ∈ P.inertia Gal(L/F) → a g = 0) ∧
      a y = 1

def QuadraticInertiaProduct : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ n : ℕ, 0 < n → ∃ π : D →* InertiaProduct n, IsLocallyConstant π ∧
      Function.Surjective π ∧ π x = inertiaBasis n ∧ π y = frobeniusBasis n ∧
      ∀ g : D, g.val ∈ P.inertia Gal(L/F) → (π g).2 = 1

def QuadraticInertiaFactorization : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ n : ℕ, 0 < n → ∀ π : D →* InertiaProduct n, IsLocallyConstant π →
    π x = inertiaBasis n → π y = frobeniusBasis n →
    ∀ {Q : Type} [Group Q], (∀ z : Q, z ^ (2 ^ n : ℕ) = 1) →
    ∀ ρ : D →* Q, IsLocallyConstant ρ →
      (∃! f : InertiaProduct n →* Q, f.comp π = ρ) ↔ ρ x ^ 2 = 1

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def PrescribedCrossedHomomorphism : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ n : ℕ, 0 < n → ∀ {Q M : Type} [Group Q] [AddCommGroup M] [DistribMulAction Q M],
    (∀ z : Q, z ^ (2 ^ n : ℕ) = 1) → (∀ z : M, (2 ^ n : ℕ) • z = 0) →
    ∀ ρ : D →* Q, IsLocallyConstant ρ → ρ x ^ 2 = 1 →
    ∀ σ : M →+ M, Function.Involutive σ → ∀ t : Bool,
    (∀ z : M, ρ x • z = -σ z) → (∀ z : M, ρ y • z = if t then σ z else z) →
    ∀ a b : M, ∃ c : D → M, IsLocallyConstant c ∧
      (∀ g h, c (g * h) = c g + ρ g • c h) ∧ c x = a + σ a ∧ c y = b - σ b ∧
      (∀ d : D → M, IsLocallyConstant d → (∀ g h, d (g * h) = d g + ρ g • d h) →
        d x = a + σ a → d y = b - σ b → d = c) ∧
      ∀ π : D →* InertiaProduct n, IsLocallyConstant π →
        π x = inertiaBasis n → π y = frobeniusBasis n → ∀ g h, π g = π h → c g = c h

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def DecompositionAutomaticContinuity : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ n : ℕ, ∀ {Q : Type} [Group Q], (∀ z : Q, z ^ (2 ^ n : ℕ) = 1) →
    ∀ ρ : D →* Q, IsLocallyConstant ρ

def AbstractInertiaFactorization : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ n : ℕ, 0 < n → ∀ π : D →* InertiaProduct n,
    π x = inertiaBasis n → π y = frobeniusBasis n →
    ∀ {Q : Type} [Group Q], (∀ z : Q, z ^ (2 ^ n : ℕ) = 1) →
    ∀ ρ : D →* Q, ((∃! f : InertiaProduct n →* Q, f.comp π = ρ) ↔ ρ x ^ 2 = 1)

def AffineLocalOrder : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ d : ℕ,
    Nat.card (𝓞 F ⧸ p.asIdeal) = 8 * d + 1 →
    let K := p.adicCompletion F
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ (M : Type) [Field M] [Algebra K M] [IsAlgClosure K M]
      (j : L →+* M) (σ : Gal(M/K) →* D),
    (∀ a : F, j (algebraMap F L a) = algebraMap K M (algebraMap F K a)) →
    Continuous σ → (∀ g z, g (j z) = j ((σ g).val z)) →
    ∀ n : ℕ, 0 < n → ∀ {Q V : Type} [Group Q] [AddCommGroup V] [DistribMulAction Q V],
    (∀ z : Q, z ^ (2 ^ n : ℕ) = 1) → (∀ z : V, (2 ^ n : ℕ) • z = 0) →
    ∀ ρ : D →* Q, ρ x ^ 2 = 1 → ∀ c : D → V,
    (∀ g h, c (g * h) = c g + ρ g • c h) → c x + ρ x • c x = 0 →
    ∀ z : D → D → R, (∀ g h t, z g h + z (g * h) t = z h t + z g (h * t)) →
    (∀ g h a b, c g = c a → ρ g = ρ a → c h = c b → ρ h = ρ b → z g h = z a b) →
    ∀ ζ : Lˣ, IsPrimitiveRoot ζ.val 4 →
      let trivial := fun r : ℕ => ∃ u : Gal(M/K) → Mˣ, IsLocallyConstant u ∧
        ∀ g h : Gal(M/K), Units.map j.toMonoidHom ((ζ ^ (z (σ g) (σ h)).val) ^ r) =
          u g * (g • u h) / u (g * h)
      trivial 2 ∧ (trivial 1 ↔ z y x = z x y)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

variable {G V : Type} [Group G] [AddCommGroup V]

structure SignedTranslation (G : Type) [Group G] where
  s : G → Bool
  i : G → Bits
  sign_mul : ∀ g h, s (g * h) = (s g ^^ s h)
  bits_mul : ∀ g h, i (g * h) = compose (i g) (i h)

def SignedTranslation.act (a : SignedTranslation G) (g : G) (x : Coefficients V) :=
  translate (a.i g) (sign (a.s g) x)

def SignedTranslation.diff (a : SignedTranslation G) (X : G → Coefficients V) (g h : G) :=
  X g + a.act g (X h) - X (g * h)

def localCochain (q : Refinement V) (a : SignedTranslation G) (X c : G → Coefficients V)
    (α : G → R) (g h : G) : R :=
  top q (X g - c g) (a.act g (X h)) -
    cochain q (a.i g) (a.i h) (X g) (sign (a.s g) (X h)) (a.diff X g h) (α g)

def coefficientsIn (L : AddSubgroup V) (x : Coefficients V) : Prop :=
  x.1 ∈ L ∧ x.2.1 ∈ L ∧ x.2.2.1 ∈ L ∧ x.2.2.2 ∈ L

namespace Statements

def SignedTranslationInvariance : Prop :=
  ∀ {G V : Type} [Group G] [AddCommGroup V] (q : Refinement V) (a : SignedTranslation G)
    (g : G) (x y : Coefficients V), top q (a.act g x) (a.act g y) = top q x y

def LocalCocycle : Prop :=
  ∀ {G V : Type} [Group G] [AddCommGroup V] (q : Refinement V) (a : SignedTranslation G)
    (L : AddSubgroup V), Isotropic q L → ∀ (X c : G → Coefficients V) (α : G → R),
    (∀ g h, c (g * h) = c g + a.act g (c h)) →
    (∀ g, coefficientsIn L (X g - c g)) → (∀ g h, Defect L (a.diff X g h)) →
    (∀ g h, 2 * α (g * h) =
      2 * centre q (a.i h) (X g) (sign (a.s g) (X h)) (α g) (α h)) →
    let z := localCochain q a X c α
    ∀ g h t, z g h + z (g * h) t = z h t + z g (h * t)

def LocalReplacement : Prop :=
  ∀ {G V : Type} [Group G] [AddCommGroup V] (q : Refinement V) (a : SignedTranslation G)
    (L : AddSubgroup V), Isotropic q L → ∀ (X c E : G → Coefficients V) (α : G → R),
    (∀ g, coefficientsIn L (X g - c g)) → (∀ g h, Defect L (a.diff X g h)) →
    (∀ g, Defect L (E g)) → ∀ g h,
    localCochain q a X c α g h - localCochain q a (X - E) c α g h =
      pair q (X (g * h)) (E (g * h)) - pair q (X g) (E g) - pair q (X h) (E h)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] {k : ℕ}

def transverse (b : Bool) (v : V) : Coefficients V := interchange b (0, 0, v, 0)

structure LocalValues (k : ℕ) (V : Type) [AddCommGroup V] where
  a : SignedTranslation (InertiaProduct k)
  c : InertiaProduct k → Coefficients V
  J : InertiaProduct k → V
  α : InertiaProduct k → R
  crossed : ∀ g h, c (g * h) = c g + a.act g (c h)
  additive : ∀ g h, J (g * h) = J g + J h
  unramified : J (inertiaBasis k) = 0
  central_add : ∀ g h, 2 * α (g * h) = 2 * (α g + α h)

def LocalValues.lift (v : LocalValues k V) (b : Bool) (g : InertiaProduct k) :=
  v.c g + transverse b (v.J g)

def LocalValues.value (v : LocalValues k V) (q : Refinement V) (b : Bool) :=
  localCochain q v.a (v.lift b) v.c v.α

def LocalValues.Prescribed (v : LocalValues k V) (b lam t : Bool) (p m l : V) : Prop :=
  let x := inertiaBasis k
  let y := frobeniusBasis k
  let e := sign lam (V := V)
  v.a.s x = (!lam) ∧ v.a.s y = (lam && t) ∧
  v.a.i x = ⟨!b, b⟩ ∧ v.a.i y = ⟨!b && t, b && t⟩ ∧
  v.c x = interchange b (p + e p, e p, 0, 0) ∧
  v.c y = interchange b (m - e m, -e m, l - e l, -e l) ∧
  (b = true → 2 * v.α x = 0)

namespace Statements

def LocalGeneratorFormula : Prop :=
  ∀ (k : ℕ) {V : Type} [AddCommGroup V], (∀ v : V, v + v + (v + v) = 0) →
    ∀ (q : Refinement V) (v : LocalValues k V) (b lam t : Bool) (p m l : V),
    v.Prescribed b lam t p m l → q.Q (v.J (frobeniusBasis k)) = 0 →
    let z := v.value q b
    let x := inertiaBasis k
    let y := frobeniusBasis k
    (∀ g h r, z g h + z (g * h) r = z h r + z g (h * r)) ∧
    z x y - z y x = if b then 2 * (q.B p (v.J y) + v.α y) else 0

open B0198.Arithmetic NumberField
open scoped Pointwise

def LocalGeneratorOrder : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal → ∀ d : ℕ,
    Nat.card (𝓞 F ⧸ p.asIdeal) = 8 * d + 1 →
    let K := p.adicCompletion F
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ (M : Type) [Field M] [Algebra K M] [IsAlgClosure K M]
      (j : L →+* M) (σ : Gal(M/K) →* D),
    (∀ a : F, j (algebraMap F L a) = algebraMap K M (algebraMap F K a)) →
    Continuous σ → (∀ g z, g (j z) = j ((σ g).val z)) →
    ∀ k : ℕ, 0 < k → ∀ π : D →* InertiaProduct k,
    π x = inertiaBasis k → π y = frobeniusBasis k →
    ∀ {V : Type} [AddCommGroup V], (∀ w : V, w + w + (w + w) = 0) →
    ∀ (q : Refinement V) (v : LocalValues k V) (b lam t : Bool) (u m l : V),
    v.Prescribed b lam t u m l → q.Q (v.J (frobeniusBasis k)) = 0 →
    ∀ ζ : Lˣ, IsPrimitiveRoot ζ.val 4 →
      let z := v.value q b
      let trivial := fun r : ℕ => ∃ c : Gal(M/K) → Mˣ, IsLocallyConstant c ∧
        ∀ g h : Gal(M/K), Units.map j.toMonoidHom
          ((ζ ^ (z (π (σ g)) (π (σ h))).val) ^ r) = c g * (g • c h) / c (g * h)
      trivial 2 ∧ (trivial 1 ↔ b = false ∨
        2 * (q.B u (v.J (frobeniusBasis k)) + v.α (frobeniusBasis k)) = 0)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

def PrescribedLocalValues : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ {V : Type} [AddCommGroup V], (∀ v : V, v + v + (v + v) = 0) →
    ∀ (b lam t : Bool) (p m l n : V) (δ α : R), (b = true → 2 * δ = 0) →
    let x := inertiaBasis k
    let y := frobeniusBasis k
    let data := fun v : LocalValues k V => v.Prescribed b lam t p m l ∧ v.J y = n ∧
      2 * v.α x = 2 * δ ∧ 2 * v.α y = 2 * α
    ∃ v, data v ∧ ∀ w, data w →
      (∀ g, w.a.s g = v.a.s g ∧ w.a.i g = v.a.i g ∧ w.c g = v.c g ∧
        w.J g = v.J g ∧ 2 * w.α g = 2 * v.α g) ∧
      ∀ q : Refinement V, w.value q b = v.value q b

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

variable {G H V : Type} [Group G] [Group H] [AddCommGroup V]

def SignedTranslation.pull (a : SignedTranslation H) (π : G →* H) : SignedTranslation G where
  s := a.s ∘ π
  i := a.i ∘ π
  sign_mul g h := by rw [Function.comp_apply, map_mul, a.sign_mul]; rfl
  bits_mul g h := by rw [Function.comp_apply, map_mul, a.bits_mul]; rfl

def doubleCoordinates (x : Coefficients V) : V × V × V :=
  (x.1 + x.1, x.2.1 + x.2.1, x.2.2.1 + x.2.2.1)

namespace Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def DoubleCoordinateTest : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ {V : Type} [AddCommGroup V], (∀ v : V, v + v + (v + v) = 0) →
    ∀ (a : SignedTranslation D) (E : D → Coefficients V),
    (∀ g h, doubleCoordinates (a.diff E g h) = 0) →
    ((∀ g, doubleCoordinates (E g) = 0) ↔
      doubleCoordinates (E x) = 0 ∧ doubleCoordinates (E y) = 0)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def coordinateFunctions (I V : Type) (d : ℕ) : Set ((I → Bool) → V) :=
  {x | ∃ s : Finset I, s.card ≤ d ∧ ∀ a b : I → Bool, (∀ i ∈ s, a i = b i) → x a = x b}

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

variable {I K V : Type} [AddCommGroup V]

def monomialCoefficient [DecidableEq K] (s t : Finset K) (v : V) (x : K → Bool) : V :=
  if ∀ i ∈ s \ t, x i = false then
    ((-1 : ℤ) ^ (t.filter fun i => x i = false).card) • v
  else 0

def groupCoefficients [DecidableEq K] (s : Finset K) (c : Finset K → V) (x : K → Bool) :=
  ∑ t ∈ s.powerset, monomialCoefficient s t (c t) x

def coordinateMap (r : (I → Bool) → K → Bool) : Prop :=
  ∃ l : K → I, ∀ i a b, a (l i) = b (l i) → r a i = r b i

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

abbrev PairFunctions (I V : Type) := (I → Bool) → V × V

def reducedPairs (I V : Type) [AddCommGroup V] : Set (PairFunctions I V) :=
  {x | ∃ (K L : Type) (_ : DecidableEq K) (_ : AddCommGroup L),
    Function.Injective (fun y : L => y + y) ∧
    ∃ (u s e : Finset K) (j : ℕ) (c : Finset K → L) (f : L →+ V)
      (r p : (I → Bool) → K → Bool),
      s ⊆ u ∧ e ⊆ u \ s ∧ u.card ≤ j + 1 ∧
      (∀ t ⊆ u, ∃ v, signEvaluation 0 c t = (2 ^ j : ℕ) • v) ∧
      coordinateMap r ∧ coordinateMap p ∧
      let g := groupCoefficients s (fun t => f (c (t ∪ e)))
      x = fun a => (g (r a), g (p a))}

def pairedSubgroup (I V : Type) [AddCommGroup V] :=
  AddSubgroup.closure (reducedPairs I V ∪ Set.range (fun v : V × V => fun _ : I → Bool => v))

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def LocalComparison : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ {V : Type} [AddCommGroup V], (∀ v : V, v + v + (v + v) = 0) →
    ∀ (a b : SignedTranslation D) (c d : D → Coefficients V) (J K : D → V) (α β : D → R),
    (∀ g h, c (g * h) = c g + a.act g (c h)) →
    (∀ g h, d (g * h) = d g + b.act g (d h)) →
    (∀ g h, J (g * h) = J g + J h) → (∀ g h, K (g * h) = K g + K h) →
    (∀ g h, 2 * α (g * h) = 2 * (α g + α h)) →
    (∀ g h, 2 * β (g * h) = 2 * (β g + β h)) →
    let agree := fun g => a.s g = b.s g ∧ a.i g = b.i g ∧ c g = d g ∧ J g = K g ∧
      2 * α g = 2 * β g
    agree x → agree y → (∀ g, agree g) ∧
      ∀ (q : Refinement V) (X : D → Coefficients V),
        localCochain q a X c α = localCochain q b X d β

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

def pairedCoefficients {I K L V : Type} [DecidableEq K] [AddCommGroup L] [AddCommGroup V]
    (s e : Finset K) (f : L →+ V) (r p : (I → Bool) → K → Bool)
    (c : Finset K → L) : PairFunctions I V :=
  let g := groupCoefficients s (fun t => f (c (t ∪ e)))
  fun a => (g (r a), g (p a))

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def pairedExpansion {I K L V : Type} [DecidableEq K] [AddCommGroup L] [AddCommGroup V]
    (s e h : Finset K) (f : L →+ V) (r p : (I → Bool) → K → Bool)
    (c : Finset K → L) : Coefficients (PairFunctions I V) :=
  let v := fun t => pairedCoefficients s t f r p c
  (v ∅, v e, v h, v (e ∪ h))

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def firstProjection {I V : Type} (i : I → Bool) (x : Coefficients (PairFunctions I V)) :
    Coefficients V :=
  ((x.1 i).1, (x.2.1 i).1, (x.2.2.1 i).1, (x.2.2.2 i).1)

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def leadingCoefficients {J U V : Type} [DecidableEq J] [AddCommGroup U] [AddCommGroup V]
    (s e h : Finset J) (f : U →+ V) (c : Finset J → U) : Coefficients V :=
  (f (c s), f (c (s ∪ e)), f (c (s ∪ h)), f (c (s ∪ (e ∪ h))))

namespace Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def faceExpansion {I L : Type} [DecidableEq I] [AddCommGroup L]
    (i : I) (b : Bool) (c : Finset I → L) (t : Finset I) : L :=
  if i ∈ t then c t else if b then (2 : ℕ) • c (insert i t) else 0

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def coefficientTranslation {I M : Type} [DecidableEq I] [AddCommGroup M] :
    List I → (Finset I → M) → Finset I → M
  | [], c, t => c t
  | i :: l, c, t =>
    if i ∈ t then coefficientTranslation l c (t.erase i) - coefficientTranslation l c t
    else coefficientTranslation l c t

namespace Statements

def CrossedSignReduction : Prop :=
  ∀ {I G L V M : Type} [DecidableEq I] [Group G] [AddCommGroup L] [AddCommGroup V]
    [AddCommGroup M] (π : L →+ V) (σ : L →+ M) (ι : M →+ V) (k : ℕ),
    Function.Injective ι → (∀ x, ι (σ x) = (2 ^ k : ℕ) • π x) →
    ∀ (ρ : G → V →+ V) (τ : G → M →+ M), (∀ g x, ι (τ g x) = ρ g (ι x)) →
    ∀ (s : Finset I) (l : G → List I) (c : G → Finset I → L),
    let v := fun g t => π (signEvaluation 0 (c g) t)
    (∀ g h, ∀ t ⊆ s, v (g * h) t = v g t + ρ g (twist (l g) (v h) t)) →
    ∀ g h, ∀ t ⊆ s, t.card ≤ k →
      σ (c (g * h) t) = σ (c g t) + τ g (coefficientTranslation (l g) (σ ∘ c h) t)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def signList {I : Type} (i : I) (b : Binary) (l : List I) : List I :=
  if b = 0 then l else i :: l

namespace Statements

def BinaryTranslation : Prop :=
  ∀ {I M : Type} [DecidableEq I] [AddCommGroup M] [Module Binary M]
    (l : List I) (c : Finset I → M) (t : Finset I),
    ((∀ u, u ⊂ t → c u = 0) → coefficientTranslation l c t = c t) ∧
    ∀ i : I, i ∉ l → i ∉ t → ∀ b : Binary,
      coefficientTranslation (signList i b l) c (insert i t) =
        coefficientTranslation l (fun u => c (insert i u)) t + b • coefficientTranslation l c t

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def IsCoefficientCocycle {I G M : Type} [DecidableEq I] [Group G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] (s : Finset I) (τ : G → M →+ M)
    (l : G → List I) (S : Set G) (v : G → M) (f : G → Finset I → M) : Prop :=
  (∀ g t, ¬t ⊆ s → f g t = 0) ∧ (∀ t ⊆ s, Continuous (fun g => f g t)) ∧
  (∀ g h, ∀ t ⊆ s, f (g * h) t = f g t + τ g (coefficientTranslation (l g) (f h) t)) ∧
  (∀ g, f g ∅ = v g) ∧ ∀ g ∈ S, ∀ t ⊆ s, t ≠ ∅ → f g t = 0

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def scaledDifference {I V : Type} [AddCommGroup V] (k : ℕ) (c : Finset I → V)
    (t : Finset I) : V :=
  (2 ^ (k - t.card) : ℕ) • alternatingSum c t

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def DecompositionVanishing : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ {I M V : Type} [DecidableEq I] [AddCommGroup M] [Module Binary M]
      [TopologicalSpace M] [AddCommGroup V] (s : Finset I) (τ : Gal(L/F) → M →+ M)
      (l : Gal(L/F) → List I) (S : Set Gal(L/F)) (v : Gal(L/F) → M)
      (f : Gal(L/F) → Finset I → M),
    IsCoefficientCocycle s τ l S v f → (∀ g : D, ∀ m, τ g.val m = m) →
    (∀ g : D, ∀ i ∈ l g.val, i ∉ s) → x.val ∈ S → v x.val = 0 →
    ∀ (ι : M →+ V), Function.Injective ι → ∀ c : Finset I → V,
    (∀ t ⊆ s, ι (f y.val t) = scaledDifference s.card c t) →
    (∀ t ⊆ s, c t = 0) → ∀ g : D, f g.val = 0

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

def IsInertiaTest {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    (P : Ideal (𝓞 L)) (x : Gal(L/F)) : Prop :=
  x ∈ P.inertia Gal(L/F) ∧ ∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x z ≠ z

def CongruentFaceValues {I G V : Type} [AddCommGroup V] (s : Finset I)
    (c : Finset I → G → V) (x : G) : Prop :=
  (∀ t ⊆ s, c t x = c ∅ x) ∨ ∃ i ∈ s, ∃ a b : V,
    ∀ t ⊆ s, (i ∉ t → c t x = a) ∧ (i ∈ t → c t x = a + (4 : ℕ) • b)

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

def CoefficientField : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (K : IntermediateField F L) [NumberField K] [IsGalois F K]
    {I B : Type} [DecidableEq I] [Finite B] (s : Finset I)
    (τ : Gal(L/F) → (B → Binary) →+ (B → Binary)) (l : Gal(L/F) → List I)
    (S : Set Gal(L/F)) (v : Gal(L/F) → B → Binary)
    (f : Gal(L/F) → Finset I → B → Binary),
    IsCoefficientCocycle s τ l S v f →
    (∀ g ∈ K.fixingSubgroup, ∀ m, τ g m = m) →
    (∀ g ∈ K.fixingSubgroup, ∀ i ∈ l g, i ∉ s) →
    ∃ E : IntermediateField F L, K ≤ E ∧ FiniteDimensional F E ∧ IsGalois F E ∧
      (∀ g, g ∈ E.fixingSubgroup ↔ g ∈ K.fixingSubgroup ∧ f g = 0) ∧
      ∃ r ≤ Nat.card B * 2 ^ s.card, Module.finrank F E = 2 ^ r * Module.finrank F K

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

def BinaryKernelField : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    [TopologicalSpace Binary] [DiscreteTopology Binary]
    (K : IntermediateField F L) [NumberField K] [IsGalois F K]
    {B : Type} [Finite B] (c : Gal(L/F) → B → Binary), Continuous c →
    (∀ g ∈ K.fixingSubgroup, ∀ h ∈ K.fixingSubgroup, c (g * h) = c g + c h) →
    (∀ g ∈ K.fixingSubgroup, c g = 0 → ∀ a, c (a * g * a⁻¹) = 0) →
    ∃ E : IntermediateField F L, K ≤ E ∧ FiniteDimensional F E ∧ IsGalois F E ∧
      (∀ g, g ∈ E.fixingSubgroup ↔ g ∈ K.fixingSubgroup ∧ c g = 0) ∧
      ∃ r ≤ Nat.card B, Module.finrank F E = 2 ^ r * Module.finrank F K

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

def IsTwistedCube {G I M V : Type} [Group G] [TopologicalSpace G] [DecidableEq I]
    [Fintype I] [AddCommGroup M] [AddCommGroup V] [TopologicalSpace V]
    (τ : G → M →+ M) (E U : Set G) (v : G → M) (l : G → List I)
    (ι : M →+ V) (ρ : G → V →+ V) (c : Finset I → G → V) : Prop :=
  Function.Injective ι ∧ (∀ w : V, (2 : ℕ) • w = 0 → ∃ m, ι m = w) ∧
  (∀ w : V, (2 ^ (Fintype.card I + 1) : ℕ) • w = 0) ∧
  (∀ g m, ι (τ g m) = ρ g (ι m)) ∧ (∀ t, Continuous (c t)) ∧
  (∀ t g h, c t (g * h) = c t g + ρ g (twist (l g) (fun u => c u h) t)) ∧
  (∀ g, (2 ^ Fintype.card I : ℕ) • c ∅ g = ι (v g)) ∧
  (∀ g ∈ E, ∀ t, c t g = c ∅ g) ∧ (∀ g ∈ U, CongruentFaceValues Finset.univ c g)

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def characterList {G I : Type} (l : G → List I) (χ : G → Bool × I → Binary)
    (j : I → Bool) (g : G) : List I :=
  (l g).filter fun i => decide (χ g (j i, i) ≠ 0)

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def IsChoiceField {F L I M : Type} [Field F] [Field L] [Algebra F L] [Zero M]
    (K : IntermediateField F L) (χ : Gal(L/F) → Bool × I → Binary)
    (j : I → Bool) (f : Gal(L/F) → M) (D : IntermediateField F L) : Prop :=
  K ≤ D ∧ FiniteDimensional F D ∧ IsGalois F D ∧
    ∀ g, g ∈ D.fixingSubgroup ↔ g ∈ K.fixingSubgroup ∧ (∀ i, χ g (j i, i) = 0) ∧ f g = 0

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def monomialCoefficients {I M : Type} [DecidableEq I] [Zero M] (x : M) (s t : Finset I) : M :=
  if t ⊆ s then x else 0

def centralEvaluation {I M : Type} [Fintype I] [AddCommGroup M] (q : M →+ Binary) :
    Extension (Finset I → M) →+ Binary where
  toFun w := w.1 + q (w.2.1 Finset.univ)
  map_zero' := by simp
  map_add' v w := by simp [add_add_add_comm]

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

noncomputable def classRepresentative {J C : Type} (f : J → C) (i : J) : J :=
  Classical.choose (show ∃ j, f j = f i from ⟨i, rfl⟩)

noncomputable def primeClass {K J : Type} [Field K] [NumberField K]
    (q : J → PrimeIdeal K) (j : J) := idealClassModSquares (primeIntegralIdeal (q j))

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

def IsPrimeCocycleFamily {F L A J M : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] [AddCommGroup M] [Module Binary M]
    (p : A → PrimeIdeal F) (u : A → Gal(L/F)) (ι : J → A) (b : J → J)
    (a : AffineAction Gal(L/F) M) (t : Extension M) (z : J → Gal(L/F) → Extension M) : Prop :=
  (∀ j, IsLocallyConstant (z j) ∧ a.Crossed (z j)) ∧ (∀ j, j = b j → z j = 0) ∧
  ∀ j, j ≠ b j → z j (u (ι j)) = t ∧ z j (u (ι (b j))) = t ∧
    (∀ i, i ≠ j → i ≠ b j → z j (u (ι i)) = 0) ∧
    ∀ (r : PrimeIdeal F), (2 : 𝓞 F) ∉ r.asIdeal → r ≠ p (ι j) → r ≠ p (ι (b j)) →
      ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver r.asIdeal →
        ∃ w, ∀ g ∈ Q.inertia Gal(L/F), z j g = a.act g w - w

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

abbrev ClassGroupModSquares (K : Type) [Field K] [NumberField K] :=
  ClassGroup (𝓞 K) ⧸ (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).range

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

variable {I M : Type} [DecidableEq I] [Fintype I] [AddCommGroup M]

def oppositeVertex (x : I → Bool) : I → Bool := fun i => !(x i)

def shiftVertex (b x : I → Bool) : I → Bool := fun i => x i ^^ b i

def oppositePairSum (i : I) (β : M →+ M →+ Binary) (c : Finset I → M) : Binary :=
  ∑ x : I → Bool with x i = false,
    β (groupCoefficients Finset.univ c x) (groupCoefficients Finset.univ c (oppositeVertex x))

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

noncomputable def primeCocycles {F L A J M : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] [AddCommGroup M] [Module Binary M]
    (p : A → PrimeIdeal F) (u : A → Gal(L/F)) (ι : J → A) (b : J → J)
    (a : AffineAction Gal(L/F) M) (t : Extension M) :=
  Classical.epsilon (IsPrimeCocycleFamily p u ι b a t)

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

set_option linter.concreteInstances false in
def IsScalarSection {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [TopologicalSpace Binary] (S : Finset (PrimeIdeal F))
    (c : PrimeIdeal F → QuadraticCharacter F L) : Prop :=
  ∀ p, (2 : 𝓞 F) ∉ p.asIdeal → p ∉ S → ∀ r : PrimeIdeal F,
    (2 : 𝓞 F) ∉ r.asIdeal → r ∉ S → ∀ P : Ideal (𝓞 L), P.IsPrime →
      P.LiesOver r.asIdeal →
      (r ≠ p → ∀ g ∈ P.inertia Gal(L/F), (c p).val g = 0) ∧
      ∀ g, IsInertiaTest P g → ((c p).val g ≠ 0 ↔ r = p)

def characterDifferences {G A I : Type} (c : A → G → Binary) (p : Option Bool × I → A)
    (g : G) (j : Bool × I) : Binary :=
  c (p (some j.1, j.2)) g + c (p (none, j.2)) g

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def DecompositionRestrictionImage : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), P.IsPrime → P.LiesOver p.asIdeal →
    let H := MulAction.stabilizer Gal(L/F) P
    (∀ (K : IntermediateField F L) [NumberField K] [IsGalois F K],
      let Q := P.under (𝓞 K)
      H.map (AlgEquiv.restrictNormalHom K) = MulAction.stabilizer Gal(K/F) Q ∧
        ((∀ g : Gal(K/F), g • Q = Q → g = 1) ↔ H ≤ K.fixingSubgroup)) ∧
    ∀ {I : Type} (D : I → IntermediateField F L) [∀ i, NumberField (D i)]
      [∀ i, IsGalois F (D i)],
      (∀ i, ∀ g : Gal((D i)/F), g • P.under (𝓞 (D i)) = P.under (𝓞 (D i)) → g = 1) ↔
        H ≤ (⨆ i, D i).fixingSubgroup

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

def HasInertiaValues {I G V A : Type} [DecidableEq I] [AddCommGroup V]
    (x : A → G) (U : Set A) (q : Bool × I → A) (c : Finset I → G → V) : Prop :=
  (∀ a ∈ U, a ∉ Set.range q → ∀ t, c t (x a) = c ∅ (x a)) ∧
    ∀ b i, ∃ z : V, ∀ t, c t (x (q (b, i))) =
      if (i ∈ t ↔ b = true) then (4 : ℕ) • z else 0

def IsSignedCube {I G M V A : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup V] [TopologicalSpace V]
    [DecidableEq I] [Fintype I] (τ : G → M →+ M) (E : Set G) (v : G → M)
    (x : A → G) (U : Set A) (q : Bool × I → A) (χ : G → I → Binary)
    (ι : M →+ V) (ρ : G → V →+ V) (c : Finset I → G → V) : Prop :=
  Function.Injective ι ∧ (∀ w : V, (2 : ℕ) • w = 0 → ∃ m, ι m = w) ∧
  (∀ w : V, (2 ^ (Fintype.card I + 1) : ℕ) • w = 0) ∧
  (∀ g m, ι (τ g m) = ρ g (ι m)) ∧ (∀ t, Continuous (c t)) ∧
  (∀ t g h, c t (g * h) = c t g + ρ g
    (if ∑ i ∈ t, χ g i = 0 then c t h else -c t h)) ∧
  (∀ g, (2 ^ Fintype.card I : ℕ) • c ∅ g = ι (v g)) ∧
  (∀ g ∈ E, ∀ t, c t g = c ∅ g) ∧ HasInertiaValues x U q c

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

def splitIndices {F L Y : Type} [Field F] [Field L] [Algebra F L]
    (P : Y → Ideal (𝓞 L)) (D : IntermediateField F L) : Set Y :=
  {y | MulAction.stabilizer Gal(L/F) (P y) ≤ D.fixingSubgroup}

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

def chosenPrimes {I A : Type} (q : Option Bool × I → A) (n : I → Bool)
    (j : Bool × I) : A := q (if j.1 then some (n j.2) else none, j.2)

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def subsetValue {I : Type} [DecidableEq I] (s : Finset I) (z : ℤ) (t : Finset I) : ℤ :=
  if s ⊆ t then z else 0

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

def HasPairedInertia {I G A M V : Type} [Fintype I] [AddCommGroup M] [AddCommGroup V]
    (x : A → G) (U : Set A) (p q : A) (ι : M →+ V) (w : M)
    (c d : Finset I → G → V) : Prop :=
  (∀ a ∈ U, a ≠ p → a ≠ q → ∀ t, c t (x a) = d t (x a)) ∧
  (∃ z, (2 ^ Fintype.card I : ℕ) • z = ι w ∧
    ∀ t, c t (x p) = (2 : ℕ) • z ∧ d t (x p) = 0) ∧
  (∃ z, (2 ^ Fintype.card I : ℕ) • z = ι w ∧
    ∀ t, c t (x q) = 0 ∧ d t (x q) = (2 : ℕ) • z)

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

def IsSignedFacePair {I G M V A : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [AddCommGroup V] [TopologicalSpace V] [DecidableEq I] [Fintype I]
    (τ : G → M →+ M) (E : Set G) (v : G → M) (x : A → G) (U : Set A)
    (q : Bool × I → A) (χ : G → I → Binary) (p r : A) (u : G → Binary) (w : M)
    (ι : M →+ V) (ρ : G → V →+ V) (c d : Finset I → G → V) : Prop :=
  IsSignedCube τ E v x U q χ ι ρ c ∧
  (∀ t, Continuous (d t)) ∧
  (∀ t g h, d t (g * h) = d t g + ρ g
    (if u g + ∑ i ∈ t, χ g i = 0 then d t h else -d t h)) ∧
  (∀ g ∈ E, ∀ t, c t g = d t g) ∧ HasPairedInertia x U p r ι w c d

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def cornerValue {V : Type} [AddCommGroup V] (b : Bits) (x : Coefficients V) : V :=
  let (f, y, z, d) := x
  f - (if b.u then (2 : ℕ) • y else 0) - (if b.a then (2 : ℕ) • z else 0) +
    if b.u && b.a then (4 : ℕ) • d else 0

def squareEvaluation {I V : Type} [AddCommGroup V]
    (C : Coefficients (Finset I → V)) (b : Bits) (t : Finset I) : V :=
  signEvaluation 0 (cornerValue b C) t

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

set_option linter.concreteInstances false in
def HasPrimeFaces {F L I B V : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] [TopologicalSpace Binary] [DecidableEq I] [Fintype I]
    [AddCommGroup V] [TopologicalSpace V] (ι : (B → Binary) →+ V)
    (c d : Finset I → Gal(L/F) → V) (f y : Gal(L/F) → Finset I → B → Binary) : Prop :=
  ∃ (K D : IntermediateField F L) (O : Finset (PrimeIdeal F))
    (r : PrimeIdeal F → QuadraticCharacter F L) (P : PrimeIdeal F → Ideal (𝓞 L))
    (x : PrimeIdeal F → Gal(L/F)) (q : Option Bool × I → PrimeIdeal F),
    IsScalarSection O r ∧ (∀ a, (P a).IsPrime ∧ (P a).LiesOver a.asIdeal) ∧
    (∀ a, a ∉ O → (2 : 𝓞 F) ∉ a.asIdeal) ∧ absoluteInertia O P ⊆ K.fixingSubgroup ∧
    (∀ a, a ∉ O → IsInertiaTest (P a) (x a)) ∧ Function.Injective q ∧ (∀ j, q j ∉ O) ∧
    let χ := characterDifferences (fun a => (r a).val) q
    let U := {a | a ∉ O}
    ∃ (n : I → Bool) (τ : Gal(L/F) → (B → Binary) →+ (B → Binary))
      (l : List I) (E : Set Gal(L/F)) (v : Gal(L/F) → B → Binary)
      (s : (Gal(L/F) → List I) → Option (Gal(L/F) → Finset I → B → Binary))
      (a : AffineAction Gal(L/F) (Finset I → B → Binary)),
      l.Nodup ∧ l.toFinset = Finset.univ ∧
      (∀ m h, s m = some h ↔ IsCoefficientCocycle Finset.univ τ m (E ∪ x '' U) v h) ∧
      let m := characterList (fun _ => l) χ n
      s m = some a.f ∧ (∀ g ∈ K.fixingSubgroup, ∀ t, τ g t = t) ∧
      (∀ g ∈ K.fixingSubgroup, v g = 0) ∧ IsChoiceField K χ n a.f D ∧
      (∀ g t u, a.ρ g t u = τ g (coefficientTranslation (m g) t u)) ∧
      ∃ (A J : Type) (p : A → PrimeIdeal F) (e : A → Gal(L/F)) (j : J → A) (b : J → J)
        (w : B → Binary) (z : J → Gal(L/F) → Extension (Finset I → B → Binary))
        (i h : J) (ρ : Gal(L/F) → V →+ V),
        Function.Injective (p ∘ j) ∧ (∀ t, p (j t) ∉ O) ∧
        (∀ t, e (j t) ∈ (P (p (j t))).inertia Gal(L/F)) ∧
        IsPrimeCocycleFamily p e j b a (0, monomialCoefficients w ∅, 1) z ∧
        i ≠ h ∧ b i = b h ∧
        (∀ g ∈ E ∪ x '' Set.range (chosenPrimes q n), z i g = z h g) ∧
        let Z := z i + z h
        let u := fun g => (r (p (j i))).val g + (r (p (j h))).val g
        (∀ g, (Z g).2.2 = u g) ∧
        IsSignedFacePair τ E v x U (chosenPrimes q n) (fun g t => χ g (n t, t))
          (p (j i)) (p (j h)) u w ι ρ c d ∧
        p (j i) ∉ Set.range (chosenPrimes q n) ∧ p (j h) ∉ Set.range (chosenPrimes q n) ∧
        f = a.f ∧ y = a.component Z

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

set_option linter.concreteInstances false in
def IsPrimeCoordinateOutside {F L I B : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] [TopologicalSpace Binary] [DecidableEq I] [Fintype I]
    (r : PrimeIdeal F) (y : Gal(L/F) → Finset I → B → Binary)
    (Z : Gal(L/F) → Extension (Finset I → B → Binary)) : Prop :=
  ∃ (K D : IntermediateField F L) (O : Finset (PrimeIdeal F))
    (c : PrimeIdeal F → QuadraticCharacter F L) (P : PrimeIdeal F → Ideal (𝓞 L))
    (q : Option Bool × I → PrimeIdeal F) (n : I → Bool),
    IsScalarSection O c ∧ (∀ s, (P s).IsPrime ∧ (P s).LiesOver s.asIdeal) ∧
    Function.Injective q ∧ (∀ i, (2 : 𝓞 F) ∉ (q i).asIdeal ∧ q i ∉ O) ∧
    (2 : 𝓞 F) ∉ r.asIdeal ∧ r ∉ O ∧ r ∉ Set.range (chosenPrimes q n) ∧
    (P r).inertia Gal(L/F) ≤ K.fixingSubgroup ∧
    let χ := characterDifferences (fun s => (c s).val) q
    ∃ (τ : Gal(L/F) → (B → Binary) →+ (B → Binary)) (l : Gal(L/F) → List I)
      (S : Set Gal(L/F)) (v : Gal(L/F) → B → Binary)
      (a : AffineAction Gal(L/F) (Finset I → B → Binary)),
      IsCoefficientCocycle Finset.univ τ (characterList l χ n) S v a.f ∧
      (∀ g ∈ K.fixingSubgroup, ∀ m, τ g m = m) ∧ (∀ g ∈ K.fixingSubgroup, v g = 0) ∧
      IsChoiceField K χ n a.f D ∧ (∃ x ∈ S, IsInertiaTest (P r) x) ∧
      (∀ g w t, a.ρ g w t = τ g (coefficientTranslation (characterList l χ n g) w t)) ∧
      ∃ (A J : Type) (p : A → PrimeIdeal F) (u : A → Gal(L/F)) (ι : J → A) (b : J → J)
        (t : Extension (Finset I → B → Binary))
        (z : J → Gal(L/F) → Extension (Finset I → B → Binary)) (i j : J),
        Function.Injective (p ∘ ι) ∧ (∀ m, (2 : 𝓞 F) ∉ (p (ι m)).asIdeal ∧ p (ι m) ∉ O) ∧
        (∀ m, u (ι m) ∈ (P (p (ι m))).inertia Gal(L/F)) ∧ t ≠ 0 ∧
        IsPrimeCocycleFamily p u ι b a t z ∧ i ≠ j ∧ b i = b j ∧
        r ≠ p (ι i) ∧ r ≠ p (ι j) ∧ Z = z i + z j ∧ y = a.component Z

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

def signTwist {G V : Type} [AddCommGroup V] (ρ : G → V →+ V) (a : G → Binary)
    (b : Bool) (g : G) : V →+ V :=
  if b && decide (a g ≠ 0) then -ρ g else ρ g

def IsSignedRow {I G V : Type} [Group G] [AddCommGroup V]
    (χ : G → I → Binary) (u : G → Binary) (ρ : G → V →+ V)
    (c d : Finset I → G → V) : Prop :=
  (∀ t g h, c t (g * h) = c t g + ρ g
    (if ∑ i ∈ t, χ g i = 0 then c t h else -c t h)) ∧
  ∀ t g h, d t (g * h) = d t g + ρ g
    (if u g + ∑ i ∈ t, χ g i = 0 then d t h else -d t h)

set_option linter.concreteInstances false in
def IsPrimeEdge {F L I B V : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] [TopologicalSpace Binary] [DecidableEq I] [Fintype I]
    [AddCommGroup V] [TopologicalSpace V] (ι : (B → Binary) →+ V)
    (c d : Finset I → Gal(L/F) → V) (f y : Gal(L/F) → Finset I → B → Binary)
    (S : Set (PrimeIdeal F)) (η : Gal(L/F) → I → Binary) (δ : Gal(L/F) → Binary)
    (R : Gal(L/F) → V →+ V) (Y : Gal(L/F) → Extension (Finset I → B → Binary)) : Prop :=
  ∃ (K D : IntermediateField F L) (O : Finset (PrimeIdeal F))
    (r : PrimeIdeal F → QuadraticCharacter F L) (P : PrimeIdeal F → Ideal (𝓞 L))
    (x : PrimeIdeal F → Gal(L/F)) (q : Option Bool × I → PrimeIdeal F),
    IsScalarSection O r ∧ (∀ a, (P a).IsPrime ∧ (P a).LiesOver a.asIdeal) ∧
    (∀ a, a ∉ O → (2 : 𝓞 F) ∉ a.asIdeal) ∧ absoluteInertia O P ⊆ K.fixingSubgroup ∧
    (∀ a, a ∉ O → IsInertiaTest (P a) (x a)) ∧ Function.Injective q ∧ (∀ j, q j ∉ O) ∧
    let χ := characterDifferences (fun a => (r a).val) q
    let U := {a | a ∉ O}
    ∃ (n : I → Bool) (τ : Gal(L/F) → (B → Binary) →+ (B → Binary))
      (l : List I) (E : Set Gal(L/F)) (v : Gal(L/F) → B → Binary)
      (s : (Gal(L/F) → List I) → Option (Gal(L/F) → Finset I → B → Binary))
      (a : AffineAction Gal(L/F) (Finset I → B → Binary)),
      l.Nodup ∧ l.toFinset = Finset.univ ∧
      (∀ m h, s m = some h ↔ IsCoefficientCocycle Finset.univ τ m (E ∪ x '' U) v h) ∧
      let m := characterList (fun _ => l) χ n
      s m = some a.f ∧ (∀ g ∈ K.fixingSubgroup, ∀ t, τ g t = t) ∧
      (∀ g ∈ K.fixingSubgroup, v g = 0) ∧ IsChoiceField K χ n a.f D ∧
      (∀ g t u, a.ρ g t u = τ g (coefficientTranslation (m g) t u)) ∧
      ∃ (A J : Type) (p : A → PrimeIdeal F) (e : A → Gal(L/F)) (j : J → A) (b : J → J)
        (w : B → Binary) (z : J → Gal(L/F) → Extension (Finset I → B → Binary))
        (i h : J) (ρ : Gal(L/F) → V →+ V),
        Function.Injective (p ∘ j) ∧ (∀ t, p (j t) ∉ O) ∧
        (∀ t, e (j t) ∈ (P (p (j t))).inertia Gal(L/F)) ∧
        IsPrimeCocycleFamily p e j b a (0, monomialCoefficients w ∅, 1) z ∧
        i ≠ h ∧ b i = b h ∧
        (∀ g ∈ E ∪ x '' Set.range (chosenPrimes q n), z i g = z h g) ∧
        let Z := z i + z h
        let u := fun g => (r (p (j i))).val g + (r (p (j h))).val g
        (∀ g, (Z g).2.2 = u g) ∧
        IsSignedFacePair τ E v x U (chosenPrimes q n) (fun g t => χ g (n t, t))
          (p (j i)) (p (j h)) u w ι ρ c d ∧
        p (j i) ∉ Set.range (chosenPrimes q n) ∧ p (j h) ∉ Set.range (chosenPrimes q n) ∧
        f = a.f ∧ y = a.component Z ∧ R = ρ ∧ η = (fun g t => χ g (n t, t)) ∧
        δ = u ∧ Y = Z ∧ ∀ s, s ∉ S → s ∉ O ∧ s ∉ Set.range (chosenPrimes q n) ∧
          s ≠ p (j i) ∧ s ≠ p (j h)

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

variable {I V : Type} [DecidableEq I] [AddCommGroup V]

def leftIndices (t : Finset I) : Finset (I ⊕ Bool) :=
  t.map Function.Embedding.inl

def squareIndices (t : Finset I) (b : Bits) : Finset (I ⊕ Bool) :=
  let s := leftIndices t
  let u := if b.u then insert (.inr false) s else s
  if b.a then insert (.inr true) u else u

def squareExpansion [Fintype I] (C : Coefficients (Finset I → V)) (s : Finset (I ⊕ Bool)) : V :=
  let t := Finset.univ.filter fun i => Sum.inl i ∈ s
  if Sum.inr false ∈ s then
    if Sum.inr true ∈ s then C.2.2.2 t else C.2.1 t
  else if Sum.inr true ∈ s then C.2.2.1 t else C.1 t

def squareList (l : List I) (b : Bits) : List (I ⊕ Bool) :=
  let s := l.map Sum.inl
  let u := if b.u then Sum.inr false :: s else s
  if b.a then Sum.inr true :: u else u

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def inertiaMultiplicity {n : ℕ} (g : InertiaProduct n) := g.1.toAdd.val

def frobeniusMultiplicity {n : ℕ} (t : Bool) (g : InertiaProduct n) :=
  if t then g.2.toAdd.val % 2 else g.2.toAdd.val

def cyclicSum {n : ℕ} {M : Type} [AddCommGroup M] (t : Bool) (u v : M)
    (g : InertiaProduct n) :=
  inertiaMultiplicity g • u + frobeniusMultiplicity t g • v

namespace Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def CyclicCrossedValues : Prop :=
  ∀ {G M : Type} [Group G] [AddCommGroup M] {n : ℕ} (π : G →* InertiaProduct n)
    (x y : G), π x = inertiaBasis n → π y = frobeniusBasis n →
    ∀ (a : G → M →+ M) (c : G → M) (t : Bool),
    (∀ g h, c (g * h) = c g + a g (c h)) → c 1 = 0 →
    (∀ g h, π g = π h → c g = c h) → a x (c y) = c y → a y (c y) = sign t (c y) →
    ∀ g, c g = cyclicSum t (c x) (c y) (π g)

def ExplicitLocalCrossedHomomorphism : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), (2 : 𝓞 F) ∉ p.asIdeal →
    P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ x y : D, x.val ∈ P.inertia Gal(L/F) →
    (∃ a : F, ∃ z : L, z ^ 2 = algebraMap F L a ∧ x.val z ≠ z) →
    (∀ a : 𝓞 L, y.val • a - a ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ n : ℕ, 0 < n → ∀ π : D →* InertiaProduct n, IsLocallyConstant π →
    π x = inertiaBasis n → π y = frobeniusBasis n →
    ∀ {Q M : Type} [Group Q] [AddCommGroup M] [DistribMulAction Q M],
    (∀ z : Q, z ^ (2 ^ n : ℕ) = 1) → (∀ z : M, (2 ^ n : ℕ) • z = 0) →
    ∀ ρ : D →* Q, IsLocallyConstant ρ → ρ x ^ 2 = 1 →
    ∀ σ : M →+ M, Function.Involutive σ → ∀ t : Bool,
    (∀ z : M, ρ x • z = -σ z) → (∀ z : M, ρ y • z = if t then σ z else z) →
    ∀ u v : M, let c := cyclicSum t (u + σ u) (v - σ v) ∘ π
    IsLocallyConstant c ∧ (∀ g h, c (g * h) = c g + ρ g • c h) ∧
      c x = u + σ u ∧ c y = v - σ v ∧
      ∀ d : D → M, (∀ g h, d (g * h) = d g + ρ g • d h) →
        d x = u + σ u → d y = v - σ v → d = c

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def inertiaExpansion {J N : Type} [DecidableEq J] [AddCommGroup N]
    (i : J) (lam : Bool) (u : N) (s : Finset J) :=
  if s = ∅ then u + sign lam u else if s = {i} then sign lam u else 0

def localExpansion {J N : Type} [DecidableEq J] [AddCommGroup N] {n : ℕ}
    (i : J) (lam t : Bool) (u : N) (c : Finset J → N) :=
  cyclicSum (n := n) t (inertiaExpansion i lam u) (faceExpansion i lam c)

namespace Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def signedCoefficientTranslation {J N : Type} [DecidableEq J] [AddCommGroup N]
    (i : J) (a b : Bool) (c : Finset J → N) :=
  sign a (if b then coefficientTranslation [i] c else c)

namespace Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def complementaryCoordinate {J : Type} [DecidableEq J] (s : Finset J) (i : J)
    (b : Bool) (z : ↥(s.erase i) → Bool) (j : J) : Bool :=
  if h : j ∈ s.erase i then
    if b then z ⟨j, h⟩ else !(z ⟨j, h⟩)
  else b

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def singleTranslation {D : Type} [Group D] (b : Bool) (s d : D → Bool)
    (hs : ∀ g h, s (g * h) = (s g ^^ s h)) (hd : ∀ g h, d (g * h) = (d g ^^ d h)) :
    SignedTranslation D where
  s := s
  i g := ⟨!b && d g, b && d g⟩
  sign_mul := hs
  bits_mul g h := by rw [hd]; cases b <;> rfl

namespace Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

variable {V G : Type} [AddCommGroup V] [Group G]

def diagonalAction (f : V →+ V) : Coefficients V →+ Coefficients V :=
  f.prodMap (f.prodMap (f.prodMap f))

def transportedCochain (q : Refinement V) (T : G → V →+ V) (i : G → Bits)
    (X c : G → Coefficients V) (α : G → R) (g h : G) : R :=
  let y := diagonalAction (T g) (X h)
  let z := translate (i g) y
  top q (X g - c g) z - cochain q (i g) (i h) (X g) y (X g + z - X (g * h)) (α g)

namespace Statements

def TransportedReplacement : Prop :=
  ∀ {V G : Type} [AddCommGroup V] [Group G] (q : Refinement V) (L : AddSubgroup V),
    Isotropic q L → ∀ T : G → V →+ V, (∀ g v, v ∈ L → T g v ∈ L) →
    (∀ g x y, q.B (T g x) (T g y) = q.B x y) →
    ∀ (i : G → Bits) (X c E : G → Coefficients V) (α : G → R),
    (∀ g, coefficientsIn L (X g - c g)) →
    (∀ g h, Defect L (X g + translate (i g) (diagonalAction (T g) (X h)) - X (g * h))) →
    (∀ g, Defect L (E g)) → ∀ g h,
    transportedCochain q T i X c α g h - transportedCochain q T i (X - E) c α g h =
      pair q (X (g * h)) (E (g * h)) - pair q (X g) (E g) - pair q (X h) (E h)

def InvolutionContraction : Prop :=
  ∀ {V : Type} [AddCommGroup V] (q : Refinement V) (σ : V →+ V),
    Function.Involutive σ → (∀ x y, q.B (σ x) (σ y) = q.B x y) →
    ∀ (u : V) (v : Coefficients V),
    let U : Coefficients V := (u, 0, 0, 0)
    let A := U + diagonalAction σ U
    let B := v - diagonalAction σ v
    ∀ a b c d : ℕ, contraction q (a • A + b • B) (c • A + d • B) =
      2 * b * d * contraction q v B

def FrobeniusSquare : Prop :=
  ∀ {G : Type} [Group G] {n : ℕ}, 0 < n → ∀ (π : G →* InertiaProduct n) (t : Bool),
    let b := fun g => (frobeniusMultiplicity t (π g) : R)
    ∀ g h, b g ^ 2 = (frobeniusMultiplicity true (π g) : R) ∧
      b g ^ 2 + b h ^ 2 - b (g * h) ^ 2 = -(2 * b g * (b (g * h) - b g))

def InvolutionPrimitive : Prop :=
  ∀ {V G : Type} [AddCommGroup V] [Group G] (q : Refinement V) (L : AddSubgroup V),
    Isotropic q L → ∀ T : G → V →+ V, (∀ g v, v ∈ L → T g v ∈ L) →
    (∀ g x y, q.B (T g x) (T g y) = q.B x y) →
    ∀ σ : V →+ V, Function.Involutive σ → (∀ x y, q.B (σ x) (σ y) = q.B x y) →
    ∀ {n : ℕ}, 0 < n → ∀ (π : G →* InertiaProduct n) (t : Bool)
      (u : V) (v : Coefficients V) (X : G → Coefficients V) (α : G → R),
    let U : Coefficients V := (u, 0, 0, 0)
    let A := U + diagonalAction σ U
    let B := v - diagonalAction σ v
    let c := cyclicSum t A B ∘ π
    (∀ g h, c (g * h) = c g + diagonalAction (T g) (c h)) →
    (∀ g, Defect L (X g - c g)) →
    let f := fun g => (frobeniusMultiplicity true (π g) : R) * contraction q v B -
      pair q (X g) (X g - c g)
    ∀ g h, transportedCochain q T (fun _ => ⟨false, false⟩) X c α g h =
      f g + f h - f (g * h)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def cubeTranslation {I V : Type} [AddCommGroup V] (r : I → Bool) (a b : Bool) :
    PairFunctions I V →+ PairFunctions I V where
  toFun x i := sign a (if b then (x (fun j => i j ^^ r j)).swap else x (fun j => i j ^^ r j))
  map_zero' := by cases a <;> cases b <;> funext i <;> simp [sign]
  map_add' := by
    intro x y
    cases a <;> cases b <;> funext i <;> ext <;> simp [sign, add_comm]

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def complementarySum {J V W M : Type} [DecidableEq J] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup M] (β : V →+ W →+ M) (s : Finset J) (c : Finset J → V) (d : Finset J → W) :=
  ∑ t ∈ s.powerset, β (groupCoefficients s c (fun j => decide (j ∈ t)))
    (groupCoefficients s d (fun j => !(decide (j ∈ t))))

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

def CochainSimilitude : Prop :=
  ∀ {V : Type} [AddCommGroup V] (q : Refinement V) (T : V →+ V) (u : R),
    2 * u = 2 → (∀ v, q.Q (T v) = u * q.Q v) →
    ∀ (i j : Bits) (x y p : Coefficients V) (α : R),
    cochain q i j (diagonalAction T x) (diagonalAction T y) (diagonalAction T p) α =
      u * cochain q i j x y p α

def SimilitudeCoboundary : Prop :=
  ∀ {V G : Type} [AddCommGroup V] [Group G] (q : Refinement V) (L : AddSubgroup V),
    Isotropic q L → ∀ (i : G → Bits) (T : G → V →+ V) (u : G → R),
    (∀ g h, i (g * h) = compose (i g) (i h)) →
    (∀ g h v, T (g * h) v = T g (T h v)) →
    (∀ g, 2 * u g = 2) → (∀ g v, q.Q (T g v) = u g * q.Q v) →
    ∀ (X : G → Coefficients V) (α : G → R),
    let D := fun g => diagonalAction (T g)
    let P := fun g h => X g + translate (i g) (D g (X h)) - X (g * h)
    let H := fun g h => cochain q (i g) (i h) (X g) (D g (X h)) (P g h) (α g)
    (∀ g h, Defect L (P g h)) → (∀ g h k, Defect L (D g (P h k))) →
    (∀ g h, 2 * α (g * h) = 2 * centre q (i h) (X g) (D g (X h)) (α g) (α h)) →
    ∀ g h k, u g * H h k - H (g * h) k + H g (h * k) - H g h =
      top q (P g h) (translate (i (g * h)) (D (g * h) (X k)))

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

def occurrenceParity {J : Type} [DecidableEq J] : List J → J → Bool
  | [], _ => false
  | i :: l, j => decide (j = i) ^^ occurrenceParity l j

def endpointIndices {J : Type} (e a : J) (i : Bits) : List J :=
  (if i.u then [e] else []) ++ (if i.a then [a] else [])

def pairTransport {I V : Type} [AddCommGroup V] (r : I → Bool) (b : Bool) (T : V →+ V) :
    PairFunctions I V →+ PairFunctions I V where
  toFun x z := T.prodMap T (cubeTranslation r false b x z)
  map_zero' := by funext z; simp only [map_zero, Pi.zero_apply]
  map_add' x y := by funext z; simp only [map_add, Pi.add_apply]

def complementaryAction {J V : Type} [DecidableEq J] [AddCommGroup V]
    (s : Finset J) (d : J) (l : List J) (T : V →+ V) :
    PairFunctions ↥(s.erase d) V →+ PairFunctions ↥(s.erase d) V :=
  pairTransport (fun j => occurrenceParity l j.val ^^ occurrenceParity l d)
    (occurrenceParity l d) T

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def reductionTwo : R →+* Binary := ZMod.castHom (show 2 ∣ 4 by decide) Binary

def affineCoordinates {G W M : Type} [AddCommGroup W] [AddCommGroup M] [Module Binary M]
    (π : W →+ M) (X : G → Coefficients W) (u : G → Bool) (y : G → W) (α : G → R)
    (g : G) : Extension M :=
  (reductionTwo (α g), π (y g) + if u g then π (X g).1 else 0, if u g then 1 else 0)

def CompatibleReduction {G W M : Type} [AddCommGroup W] [AddCommGroup M] [Module Binary M]
    (π : W →+ M) (X : G → Coefficients W) (T : G → W →+ W) (a : AffineAction G M) : Prop :=
  (∀ g, a.f g = π (X g).1) ∧ (∀ g w, a.ρ g (π w) = π (T g w))

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters

def affineDifferenceSpan {A G I V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (ρ : G → V →ₗ[A] V) (c : G → V) (w : I → V) : Submodule A V :=
  Submodule.span A {x | ∃ g i j, x = ρ g (w i) - c g - w j}

namespace Statements

def AffineDifferenceSpan : Prop :=
  ∀ {A G I V : Type} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
    (ρ : G → V →ₗ[A] V), (∀ x, ρ 1 x = x) → (∀ g h x, ρ (g * h) x = ρ g (ρ h x)) →
    ∀ c : G → V, (∀ g h, c (g * h) = c g + ρ g (c h)) →
    ∀ (w : I → V) (b : I),
    let L := affineDifferenceSpan ρ c w
    let y := fun i => w i - w b
    let z := fun g => c g - (ρ g (w b) - w b)
    (∀ g x, x ∈ L → ρ g x ∈ L) ∧ L = affineDifferenceSpan ρ z y ∧
      (∀ i, y i ∈ L) ∧ (∀ g, z g ∈ L) ∧ (∀ g h, z (g * h) = z g + ρ g (z h))

def GeneratingSpan : Prop :=
  ∀ {K G I V : Type} [Field K] [Group G] [Nonempty I] [AddCommGroup V] [Module K V]
    (ρ : G → V →ₗ[K] V), (∀ x, ρ 1 x = x) → (∀ g h x, ρ (g * h) x = ρ g (ρ h x)) →
    (∀ L : Submodule K V, (∀ g x, x ∈ L → ρ g x ∈ L) →
      ∃ U : Submodule K V, IsCompl U L ∧ ∀ g x, x ∈ U → ρ g x ∈ U) →
    ∀ c : G → V, (∀ g h, c (g * h) = c g + ρ g (c h)) →
    (∀ p : V →ₗ[K] V, (∀ x, p (p x) = p x) → (∀ g x, p (ρ g x) = ρ g (p x)) →
      (∃ v, ∀ g, p (c g) = ρ g v - v) → p = 0) →
    ∀ w : I → V, affineDifferenceSpan ρ c w = ⊤

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

def TwistedGeneratingSpan : Prop :=
  ∀ {K G I V : Type} [Field K] [Group G] [Nonempty I] [AddCommGroup V] [Module K V]
    (ρ : G →* V →ₗ[K] V) (χ : G →* ℤˣ),
    (∀ W : Submodule K V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) →
      ∃ U : Submodule K V, IsCompl W U ∧ ∀ g, ∀ x ∈ U, ρ g x ∈ U) →
    let T := fun g => ((χ g : ℤ) : K) • ρ g
    ∀ c : G → V, (∀ g h, c (g * h) = c g + T g (c h)) →
    (∀ e : V →ₗ[K] V, (∀ g x, e (ρ g x) = ρ g (e x)) → e * e = e → e ≠ 0 →
      ¬ ∃ x, ∀ g, e (c g) = T g x - x) →
    ∀ w : I → V, affineDifferenceSpan T c w = ⊤

def CompactSpan : Prop :=
  ∀ {A V : Type} [CommRing A] [IsNoetherianRing A] [AddCommGroup V] [Module A V]
    [TopologicalSpace V] [IsTopologicalAddGroup V],
    (∃ L : Submodule A V, IsOpen (L : Set V) ∧ L.FG) →
    ∀ s : Set V, IsCompact s → (Submodule.span A s).FG

def PadicLatticeBasis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
    let V := Fin n → ℚ_[p]
    let B : Set V := {x | ∀ i, ‖x i‖ ≤ 1}
    (∃ L : Submodule ℤ_[p] V, (L : Set V) = B ∧ IsOpen (L : Set V) ∧ L.FG) ∧
    ∀ M : Submodule ℤ_[p] V, M.FG → Submodule.span ℚ_[p] (M : Set V) = ⊤ →
      ∃ e : V ≃ₗ[ℚ_[p]] V, (M : Set V) = e '' B

def TwistedLattice : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) {G I : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Finite I] [Nonempty I],
    let V := Fin n → ℚ_[p]
    ∀ (ρ : G →* V →ₗ[ℚ_[p]] V) (χ : G →* ℤˣ),
    Continuous (fun t : G × V => ρ t.1 t.2) →
    (∀ W : Submodule ℚ_[p] V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) →
      ∃ U : Submodule ℚ_[p] V, IsCompl W U ∧ ∀ g, ∀ x ∈ U, ρ g x ∈ U) →
    let T := fun g => ((χ g : ℤ) : ℚ_[p]) • ρ g
    ∀ c : G → V, Continuous c → (∀ g h, c (g * h) = c g + T g (c h)) →
    (∀ e : V →ₗ[ℚ_[p]] V, (∀ g x, e (ρ g x) = ρ g (e x)) → e * e = e → e ≠ 0 →
      ¬ ∃ x, ∀ g, e (c g) = T g x - x) →
    ∀ (w : I → V) (b : I),
    let L := affineDifferenceSpan (fun g => (T g).restrictScalars ℤ_[p]) c w
    (∃ e : V ≃ₗ[ℚ_[p]] V, (L : Set V) = e '' {x | ∀ i, ‖x i‖ ≤ 1}) ∧
      (∀ g, ∀ x ∈ L, ρ g x ∈ L) ∧ (∀ i, w i - w b ∈ L) ∧
      ∀ g, c g - (T g (w b) - w b) ∈ L

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters

noncomputable def reduction (k : ℕ) (q : ℚ_[2]) : ZMod (2 ^ k) :=
  if h : ‖q‖ ≤ 1 then PadicInt.toZModPow k ⟨q, h⟩ else 0

namespace Statements

def KummerLifting : Prop :=
  ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (D : Subgroup Gal(Ω/F)) (m k : ℕ) (b : D → ZMod (2 ^ m)), IsLocallyConstant b →
    (∀ g h, b (g * h) = b g +
      PadicInt.toZModPow m (cyclotomicCharacter Ω 2 g.1.toRingEquiv : ℤ_[2]) * b h) →
    ∃ e : D → ZMod (2 ^ (m + k)), IsLocallyConstant e ∧
      (∀ g h, e (g * h) = e g +
        PadicInt.toZModPow (m + k) (cyclotomicCharacter Ω 2 g.1.toRingEquiv : ℤ_[2]) * e h) ∧
      ∀ g, ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right m k)) (ZMod (2 ^ m)) (e g) = b g

def CoboundaryDivision : Prop :=
  ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (D : Subgroup Gal(Ω/F)) (m k : ℕ) (Y : D → D → ℤ_[2]) (b : D → ZMod (2 ^ (m + k))),
    IsLocallyConstant b →
    (∀ g h, PadicInt.toZModPow (m + k) (2 ^ m * Y g h) = b g +
      PadicInt.toZModPow (m + k) (cyclotomicCharacter Ω 2 g.1.toRingEquiv : ℤ_[2]) * b h -
        b (g * h)) →
    ∃ c : D → ZMod (2 ^ k), IsLocallyConstant c ∧ ∀ g h,
      PadicInt.toZModPow k (Y g h) = c g +
        PadicInt.toZModPow k (cyclotomicCharacter Ω 2 g.1.toRingEquiv : ℤ_[2]) * c h - c (g * h)

def LatticeComparison : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M M' : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p])),
    ∃ a : ℕ, ∀ x ∈ M' '' {x | ∀ i, ‖x i‖ ≤ 1}, (p : ℚ_[p]) ^ a • x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1}

def NormalizedForm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p]))
    (β : LinearMap.BilinForm ℚ_[p] (Fin n → ℚ_[p])), β ≠ 0 →
    let T := M '' {x | ∀ i, ‖x i‖ ≤ 1}
    ∃ c : ℚ_[p], c ≠ 0 ∧ (∀ x ∈ T, ∀ y ∈ T, ‖c * β x y‖ ≤ 1) ∧
      ∃ x ∈ T, ∃ y ∈ T, c * β x y = 1

def IsotropyTransfer : Prop :=
  ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (D : Subgroup Gal(Ω/F)) (n : ℕ) (σ : D → (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]))
    (β : LinearMap.BilinForm ℚ_[2] (Fin n → ℚ_[2])) (Z : Submodule ℚ_[2] (D → Fin n → ℚ_[2]))
    (M M' : (Fin n → ℚ_[2]) ≃ₗ[ℚ_[2]] (Fin n → ℚ_[2])) (c c' : ℚ_[2]),
    let T := M '' {x | ∀ i, ‖x i‖ ≤ 1}
    let T' := M' '' {x | ∀ i, ‖x i‖ ≤ 1}
    c ≠ 0 → (∀ g, ∀ x ∈ T', σ g x ∈ T') → (∀ x ∈ T', ∀ y ∈ T', ‖c' * β x y‖ ≤ 1) →
    (∀ u ∈ Z, ∀ w ∈ Z, (∀ d, u d ∈ T) → (∀ d, w d ∈ T) → ∀ k : ℕ, 0 < k →
      ∃ b : D → ZMod (2 ^ k), IsLocallyConstant b ∧ ∀ g h,
        reduction k (c * β (u g) (σ g (w h))) = b g +
          PadicInt.toZModPow k (cyclotomicCharacter Ω 2 g.1.toRingEquiv : ℤ_[2]) * b h -
            b (g * h)) →
    ∀ u ∈ Z, ∀ w ∈ Z, (∀ d, u d ∈ T') → (∀ d, w d ∈ T') → ∀ k : ℕ, 0 < k →
      ∃ b : D → ZMod (2 ^ k), IsLocallyConstant b ∧ ∀ g h,
        reduction k (c' * β (u g) (σ g (w h))) = b g +
          PadicInt.toZModPow k (cyclotomicCharacter Ω 2 g.1.toRingEquiv : ℤ_[2]) * b h -
            b (g * h)

end Statements

end B0198.RamifiedCharacters

namespace B0198.RamifiedCharacters.Statements

def StableLatticeFiniteness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) {G : Type} [Group G]
    (ρ : G →* (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p])),
    (∀ W : Submodule ℚ_[p] (Fin n → ℚ_[p]), (∀ g, ∀ x ∈ W, ρ g x ∈ W) →
      ∃ U : Submodule ℚ_[p] (Fin n → ℚ_[p]), IsCompl W U ∧ ∀ g, ∀ x ∈ U, ρ g x ∈ U) →
    ∃ s : Set (Set (Fin n → ℚ_[p])), s.Finite ∧
      (∀ T ∈ s, (∃ M : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p]),
        T = M '' {x | ∀ i, ‖x i‖ ≤ 1}) ∧ ∀ g, ∀ x ∈ T, ρ g x ∈ T) ∧
      ∀ M : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p]),
        (∀ g, ∀ x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1}, ρ g x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1}) →
        ∃ T ∈ s, ∃ e : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p]),
          (∀ g x, e (ρ g x) = ρ g (e x)) ∧ M '' {x | ∀ i, ‖x i‖ ≤ 1} = e '' T

def IrreducibleLatticeIndex : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) {G : Type} [Group G]
    (ρ : G →* (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p])),
    (∀ W : Submodule ℚ_[p] (Fin n → ℚ_[p]), (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    ∀ M : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p]),
      (∀ g, ∀ x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1}, ρ g x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1}) →
      ∃ a : ℕ, ∀ M' : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p]),
        (∀ g, ∀ x ∈ M' '' {x | ∀ i, ‖x i‖ ≤ 1}, ρ g x ∈ M' '' {x | ∀ i, ‖x i‖ ≤ 1}) →
        ∃ c : ℚ_[p], c ≠ 0 ∧
          (∀ x ∈ M' '' {x | ∀ i, ‖x i‖ ≤ 1}, c • x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1}) ∧
          ∀ x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1},
            ∃ y ∈ M' '' {x | ∀ i, ‖x i‖ ≤ 1}, (p : ℚ_[p]) ^ a • x = c • y

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField Topology
open scoped Pointwise

def RamifiedPrimitive : Prop :=
  ∀ {K G V : Type} [Field K] [AddCommGroup V] [Module K V], (2 : K) ≠ 0 →
    ∀ (σ : G → V →ₗ[K] V) (c : G → V) (τ : G), (∀ y, σ τ y = -y) →
      ((∃ x, ∀ g, c g = σ g x - x) ↔
        ∀ g, c g = σ g (-((2 : K)⁻¹ • c τ)) - -((2 : K)⁻¹ • c τ))

def OpenLattice : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p])),
    let T := M '' {x | ∀ i, ‖x i‖ ≤ 1}
    (∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) ∧ (∀ r : ℚ_[p], ‖r‖ ≤ 1 → ∀ x ∈ T, r • x ∈ T) ∧
      ∀ k : ℕ, IsOpen ((fun x => (p : ℚ_[p]) ^ k • x) '' T)

def UnramifiedCoboundary : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ φ : Gal(L/F), (∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
      (σ : Gal(L/F) → V →ₗ[K] V), (∀ y, σ 1 y = y) → (∀ g h y, σ (g * h) y = σ g (σ h y)) →
      (∀ y, Continuous fun g => σ g y) → (∀ g ∈ P.inertia Gal(L/F), ∀ y, σ g y = y) →
      (∀ y, σ φ y = y → y = 0) →
      ∀ u : D → V, Continuous u → (∀ g h, u (g * h) = u g + σ g.1 (u h)) →
        ((∃ x, ∀ g, u g = σ g.1 x - x) ↔ ∀ g, g.1 ∈ P.inertia Gal(L/F) → u g = 0)

def UnramifiedLifting : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F) (P : Ideal (𝓞 L)), P.IsPrime → P.LiesOver p.asIdeal →
    let D := MulAction.stabilizer Gal(L/F) P
    ∀ φ : Gal(L/F), (∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P) →
    ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [TopologicalSpace V] [IsTopologicalAddGroup V]
      (σ : Gal(L/F) → V →ₗ[K] V), (∀ y, σ 1 y = y) → (∀ g h y, σ (g * h) y = σ g (σ h y)) →
      (∀ y, Continuous fun g => σ g y) → (∀ g ∈ P.inertia Gal(L/F), ∀ y, σ g y = y) →
      (∀ y, σ φ y = y → y = 0) →
      ∀ T N : AddSubgroup V, N ≤ T → IsOpen (N : Set V) →
      (∀ g : D, ∀ y ∈ T, σ g.1 y ∈ T) → (∀ g : D, ∀ y ∈ N, σ g.1 y ∈ N) →
      ∀ w : D → V, (∀ g, w g ∈ T) → (∀ g h, w (g * h) - w g - σ g.1 (w h) ∈ N) →
      (∀ g, ∀ᶠ h in 𝓝 g, w h - w g ∈ N) → (∀ g, g.1 ∈ P.inertia Gal(L/F) → w g ∈ N) →
      ∃ x, (∀ g : D, σ g.1 x - x ∈ T) ∧ ∀ g : D, w g - (σ g.1 x - x) ∈ N

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField
open scoped Pointwise

def ReductionDimensionBound : Prop :=
  ∀ {G : Type} (n : ℕ) (ρ : G → (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]))
    (Z : Submodule ℚ_[2] (G → Fin n → ℚ_[2])),
    (∀ w ∈ Z, ∃ c : ℚ_[2], c ≠ 0 ∧ ∀ g i, ‖c * w g i‖ ≤ 1) →
    let R := {r : G → Fin n → ZMod (2 ^ 1) |
      ∃ w ∈ Z, (∀ g i, ‖w g i‖ ≤ 1) ∧ ∀ g i, r g i = reduction 1 (w g i)}
    R.Finite → ∀ (d : ℕ) (u : Fin d → G → Fin n → ℚ_[2]), (∀ i, u i ∈ Z) →
      (∀ c : Fin d → ℚ_[2], (∃ x, ∀ g, ∑ i, c i • u i g = ρ g x - x) → c = 0) →
      2 ^ d ≤ R.ncard

def UnramifiedCohomologyBound : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Gal(L/F) →* (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]))
    (A : Finset (PrimeIdeal F)) (P : PrimeIdeal F → Ideal (𝓞 L)),
    Continuous (fun t : Gal(L/F) × (Fin n → ℚ_[2]) => ρ t.1 t.2) →
    (∀ p, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal) →
    (∀ p, p ∉ A → ∀ g ∈ (P p).inertia Gal(L/F), ρ g = 1) →
    ∃ N : ℕ, ∀ (d : ℕ) (u : Fin d → Gal(L/F) → Fin n → ℚ_[2]),
      (∀ i, Continuous (u i) ∧ (∀ g h, u i (g * h) = u i g + ρ g (u i h)) ∧
        ∀ p, p ∉ A → ∀ g ∈ (P p).inertia Gal(L/F), u i g = 0) →
      (∀ c : Fin d → ℚ_[2], (∃ x, ∀ g, ∑ i, c i • u i g = ρ g x - x) → c = 0) → d ≤ N

open scoped Classical in
def QuadraticTwistBound : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Gal(L/F) →* (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]))
    (A : Finset (PrimeIdeal F)) (P : PrimeIdeal F → Ideal (𝓞 L)) (a : Fˣ) (z : L),
    Continuous (fun t : Gal(L/F) × (Fin n → ℚ_[2]) => ρ t.1 t.2) →
    (∀ p, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal) →
    (∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ A) →
    (∀ p, p ∉ A → ∀ g ∈ (P p).inertia Gal(L/F), ρ g = 1) → z ^ 2 = algebraMap F L a.val →
    let σ := fun g : Gal(L/F) => (if g z = z then (1 : ℚ_[2]) else -1) • ρ g
    ∃ N : ℕ, ∀ (d : ℕ) (u : Fin d → Gal(L/F) → Fin n → ℚ_[2]),
      (∀ i, Continuous (u i) ∧ (∀ g h, u i (g * h) = u i g + σ g (u i h)) ∧
        ∀ p, p ∉ A → ∃ x, ∀ g ∈ MulAction.stabilizer Gal(L/F) (P p), u i g = σ g x - x) →
      (∀ c : Fin d → ℚ_[2], (∃ x, ∀ g, ∑ i, c i • u i g = σ g x - x) → c = 0) → d ≤ N

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField B0198.Twists

def UnramifiedLocalCondition : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (a : SquareClass F) (p : PrimeIdeal F),
    Continuous (fun t : Gal(L/F) × Space n => ρ t.1 t.2) →
    UnramifiedOutside L ρ S → NoFrobeniusSigns L ρ S → p ∉ S → (2 : 𝓞 F) ∉ p.asIdeal →
    (2 : ℤ) ∣ ord p (Quotient.out a) →
    ∀ u : cocycles (B0198.Twists.twist ρ (quadraticCharacter L a)),
      restrictionH1 (decomposition L (.inl p)) (B0198.Twists.twist ρ (quadraticCharacter L a))
        (localTwist L ρ (.inl p)
          ((quadraticCharacter L a).comp (decomposition L (.inl p)).subtype))
        (fun _ => rfl) (Submodule.Quotient.mk u) = 0 ↔
      ∀ g ∈ (primeAbove L p).inertia Gal(L/F), u.1 g = 0

def RamifiedLocalCondition : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (a : SquareClass F) (p : PrimeIdeal F),
    UnramifiedOutside L ρ S → p ∉ S → (2 : 𝓞 F) ∉ p.asIdeal →
    ¬ (2 : ℤ) ∣ ord p (Quotient.out a) →
    (∃ τ ∈ (primeAbove L p).inertia Gal(L/F),
      ∀ y, B0198.Twists.twist ρ (quadraticCharacter L a) τ y = -y) ∧
    ∀ τ ∈ (primeAbove L p).inertia Gal(L/F),
      (∀ y, B0198.Twists.twist ρ (quadraticCharacter L a) τ y = -y) →
      ∀ u : cocycles (B0198.Twists.twist ρ (quadraticCharacter L a)),
        restrictionH1 (decomposition L (.inl p)) (B0198.Twists.twist ρ (quadraticCharacter L a))
          (localTwist L ρ (.inl p)
            ((quadraticCharacter L a).comp (decomposition L (.inl p)).subtype))
          (fun _ => rfl) (Submodule.Quotient.mk u) = 0 ↔
        ∀ g ∈ decomposition L (.inl p),
          u.1 g = B0198.Twists.twist ρ (quadraticCharacter L a) g (-((2 : ℚ_[2])⁻¹ • u.1 τ)) -
            -((2 : ℚ_[2])⁻¹ • u.1 τ)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField B0198.Twists

def NormalizedIsotropy : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditions L ρ) (β : LinearMap.BilinForm ℚ_[2] (Space n)),
    β ≠ 0 → B0198.Twists.Isotropic L ρ S C β → ∀ T : Set (Space n), IsStableLattice ρ T →
    ∃ c : ℚ_[2], c ≠ 0 ∧ (∀ x ∈ T, ∀ y ∈ T, ‖c * β x y‖ ≤ 1) ∧
      (∃ x ∈ T, ∃ y ∈ T, c * β x y = 1) ∧
      ∀ v : Place F, IsOld S v → ∀ (ψ : decomposition L v →* ℤˣ)
        (u w : cocycles (localTwist L ρ v ψ)), (∀ d, u.1 d ∈ T) → (∀ d, w.1 d ∈ T) →
        Submodule.Quotient.mk u ∈ C v ψ → Submodule.Quotient.mk w ∈ C v ψ →
        ∀ k : ℕ, 0 < k → ∃ b : decomposition L v → ZMod (2 ^ k), IsLocallyConstant b ∧
          ∀ g h, B0198.Twists.reduction k (c * β (u.1 g) (localTwist L ρ v ψ g (w.1 h))) =
            b g + PadicInt.toZModPow k (cyclotomic L g.val) * b h - b (g * h)

def GeneratingLattice : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (a : SquareClass F),
    Continuous (fun t : Gal(L/F) × Space n => ρ t.1 t.2) → Semisimple ρ →
    ∀ u : cocycles (B0198.Twists.twist ρ (quadraticCharacter L a)),
    (∀ e : Space n →ₗ[ℚ_[2]] Space n, (∀ g x, e (ρ g x) = ρ g (e x)) → e * e = e → e ≠ 0 →
      ¬ ∃ x, ∀ g, e (u.1 g) = B0198.Twists.twist ρ (quadraticCharacter L a) g x - x) →
    ∀ {I : Type} [Finite I] (w : I → Space n) (b : I),
    let σ := B0198.Twists.twist ρ (quadraticCharacter L a)
    let Λ := affineDifferenceSpan (fun g => (σ g).restrictScalars ℤ_[2]) u.1 w
    IsStableLattice ρ (Λ : Set (Space n)) ∧ (∀ i, w i - w b ∈ Λ) ∧
      ∀ g, u.1 g - (σ g (w b) - w b) ∈ Λ

def LatticeRepresentatives : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditions L ρ),
    Continuous (fun t : Gal(L/F) × Space n => ρ t.1 t.2) → Semisimple ρ → Stable L ρ C →
    ∃ s : Set (Set (Space n)), s.Finite ∧ (∀ T ∈ s, IsStableLattice ρ T) ∧
    ∀ (a : SquareClass F) (u : cocycles (B0198.Twists.twist ρ (quadraticCharacter L a))),
      Submodule.Quotient.mk u ∈ selmer L ρ S C a →
      (∀ e : Space n →ₗ[ℚ_[2]] Space n, (∀ g x, e (ρ g x) = ρ g (e x)) → e * e = e → e ≠ 0 →
        ¬ ∃ x, ∀ g, e (u.1 g) = B0198.Twists.twist ρ (quadraticCharacter L a) g x - x) →
      ∀ {I : Type} [Finite I] (w : I → Space n) (b : I) (H : I → Subgroup Gal(L/F)),
      (∀ i, ∀ g ∈ H i, u.1 g = B0198.Twists.twist ρ (quadraticCharacter L a) g (w i) - w i) →
      let σ := B0198.Twists.twist ρ (quadraticCharacter L a)
      ∃ T ∈ s, ∃ e : Space n ≃ₗ[ℚ_[2]] Space n, (∀ g x, e (ρ g x) = ρ g (e x)) ∧
      ∃ u' : cocycles (B0198.Twists.twist ρ (quadraticCharacter L a)),
        Submodule.Quotient.mk u' ∈ selmer L ρ S C a ∧
        (∀ f : Space n →ₗ[ℚ_[2]] Space n, (∀ g x, f (ρ g x) = ρ g (f x)) → f * f = f →
          f ≠ 0 → ¬ ∃ x, ∀ g, f (u'.1 g) = σ g x - x) ∧
        (∀ g, u'.1 g = e (u.1 g - (σ g (w b) - w b))) ∧ (∀ g, u'.1 g ∈ T) ∧
        (∀ i, e (w i - w b) ∈ T) ∧
        (∀ i, ∀ g ∈ H i, u'.1 g = σ g (e (w i - w b)) - e (w i - w b)) ∧
        T = (affineDifferenceSpan (fun g => (σ g).restrictScalars ℤ_[2]) u'.1
          (fun i => e (w i - w b)) : Set (Space n))

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField B0198.Twists

def SelmerRankLinearBound : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditions L ρ), Continuous (fun p : Gal(L/F) × Space n => ρ p.1 p.2) →
    (∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) → UnramifiedOutside L ρ S →
    ∃ N : ℕ, ∀ a, selmerRank L ρ S C a ≤
      N + n * ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)).ncard

def RankBound : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditions L ρ), Continuous (fun p : Gal(L/F) × Space n => ρ p.1 p.2) →
    (∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) → UnramifiedOutside L ρ S →
    ∃ c : ℝ, ∀ a, (selmerRank L ρ S C a : ℝ) ≤
      c * (1 + ({p | p ∉ S ∧ ¬ Even (ord p (Quotient.out a))} : Set (PrimeIdeal F)).ncard)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField B0198.Twists

def TameGeneratorVanishing : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (p : PrimeIdeal F), (2 : 𝓞 F) ∉ p.asIdeal →
  ∀ τ ∈ (primeAbove L p).inertia Gal(L/F),
    (∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ y ≠ y) →
  ∀ (M : Type) [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Gal(L/F) M], IsAddPGroup 2 M →
    (∀ x : M, Continuous fun g : Gal(L/F) => g • x) →
    (∀ g ∈ (primeAbove L p).inertia Gal(L/F), ∃ k : ℕ, ∀ x : M, g ^ (2 ^ k) • x = x) →
  ∀ z : Gal(L/F) → M, Continuous z → (∀ g h, z (g * h) = z g + g • z h) → z τ = 0 →
    (∀ g ∈ (primeAbove L p).inertia Gal(L/F), z g = 0) ∧
    ((∀ g ∈ (primeAbove L p).inertia Gal(L/F), ∀ x : M, g • x = x) →
      ∀ k g, g ∈ (primeAbove L p).inertia Gal(L/F) → z (k * g * k⁻¹) = 0)

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField Finset
open scoped BigOperators

def AverageExpectation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (U : Set (SquareClass F)) (f : SquareClass F → ℝ)
    (X : ℕ) [Fintype (B0198.Twists.sample U X)],
    B0198.Twists.average U f X = 𝔼 a : B0198.Twists.sample U X, f a

end B0198.RamifiedCharacters.Statements

namespace B0198.RamifiedCharacters.Statements

open B0198.Arithmetic NumberField B0198.Twists

def SelmerFiniteDimensional : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    (n : ℕ) (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditions L ρ), Continuous (fun p : Gal(L/F) × Space n => ρ p.1 p.2) →
    (∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) → UnramifiedOutside L ρ S →
    ∀ a, FiniteDimensional ℚ_[2] (selmer L ρ S C a)

end B0198.RamifiedCharacters.Statements
