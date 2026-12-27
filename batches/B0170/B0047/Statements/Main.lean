module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

namespace B0047

open Matrix

def cutWeight {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (W : Finset V) : ℝ :=
  ∑ u ∈ W, ∑ v ∈ Wᶜ, w u v

structure BoundaryGraph (L : Type) where
  V : Type
  [fintype : Fintype V]
  [decEq : DecidableEq V]
  w : V → V → ℝ
  symm : ∀ u v, w u v = w v u
  nonneg : ∀ u v, 0 ≤ w u v
  boundary : L ↪ V

attribute [instance] BoundaryGraph.fintype BoundaryGraph.decEq

def IsMinCutTable {L : Type} (t : Finset L → ℝ) : Prop :=
  ∃ G : BoundaryGraph L, ∀ S : Finset L,
    IsLeast {c | ∃ W : Finset G.V, (∀ a, G.boundary a ∈ W ↔ a ∈ S) ∧ cutWeight G.w W = c} (t S)

def IsHolographicEntropyInequality {L : Type} (F : (Finset L → ℝ) → ℝ) : Prop :=
  IsLinearMap ℝ F ∧ ∀ t, IsMinCutTable t → 0 ≤ F t

def SatisfiesHolographicEntropyInequalities {L : Type} (t : Finset L → ℝ) : Prop :=
  ∀ F, IsHolographicEntropyInequality F → 0 ≤ F t

noncomputable def minGeneralizedEntropy {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
    [DecidableEq L] (w : V ⊕ L → V ⊕ L → ℝ) (h : Finset V → ℝ) (S : Finset L) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun W : Finset V => cutWeight w (W.disjSum S) + h W

def glue {κ : Type} [DecidableEq κ] {q : ℕ} (K : Finset κ) (u : {i // i ∈ K} → Fin q)
    (v : {i // i ∉ K} → Fin q) : κ → Fin q :=
  fun i => if h : i ∈ K then u ⟨i, h⟩ else v ⟨i, h⟩

def reshape {κ : Type} [DecidableEq κ] {q : ℕ} (K : Finset κ) (ψ : (κ → Fin q) → ℂ) :
    Matrix ({i // i ∈ K} → Fin q) ({i // i ∉ K} → Fin q) ℂ :=
  fun u v => ψ (glue K u v)

noncomputable def entropy {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} (K : Finset κ)
    (ψ : (κ → Fin q) → ℂ) : ℝ :=
  ∑ j, Real.negMulLog ((isHermitian_mul_conjTranspose_self (reshape K ψ)).eigenvalues j)

noncomputable def ghzAmp {n q : ℕ} (y : Fin n → Fin q) : ℂ :=
  if ∀ i j, y i = y j then 1 / (Real.sqrt q : ℂ) else 0

inductive Site5
  | a | b | c | d | e | f | g
  deriving DecidableEq

instance : Fintype Site5 :=
  ⟨{.a, .b, .c, .d, .e, .f, .g}, fun x => by cases x <;> decide⟩

inductive Party5
  | A | B | C | D | E | F
  deriving DecidableEq

instance : Fintype Party5 :=
  ⟨{.A, .B, .C, .D, .E, .F}, fun x => by cases x <;> decide⟩

def Party5.site : Party5 → Site5
  | .A => .a
  | .B => .b
  | .C => .c
  | .D => .d
  | .E => .e
  | .F => .f

def place5 : Fin 19 → Fin 4 → Site5 :=
  ![![.a, .c, .e, .f], ![.a, .b, .c, .d], ![.a, .b, .c, .e], ![.a, .b, .d, .e], ![.a, .b, .c, .f],
    ![.a, .c, .d, .f], ![.b, .c, .e, .f], ![.a, .d, .e, .f], ![.c, .d, .e, .f], ![.a, .c, .d, .g],
    ![.a, .b, .e, .g], ![.b, .c, .e, .g], ![.b, .d, .e, .g], ![.c, .d, .f, .g], ![.b, .e, .f, .g],
    ![.d, .e, .f, .g], ![.d, .e, .f, .g], ![.d, .e, .f, .g], ![.d, .e, .f, .g]]

noncomputable def mdsAmp (y : Fin 4 → Fin 3) : ℂ :=
  if y 2 = y 0 + y 1 ∧ y 3 = y 0 + 2 * y 1 then 1 / 3 else 0

noncomputable def state5 (x : Fin 19 × Fin 4 → Fin 3) : ℂ :=
  ∏ j, if j = 0 then ghzAmp (fun s => x (j, s)) else mdsAmp (fun s => x (j, s))

noncomputable def bulk5 (U : Finset Site5) : ℝ :=
  entropy (Finset.univ.filter fun r : Fin 19 × Fin 4 => place5 r.1 r.2 ∈ U) state5 / Real.log 3

noncomputable def weight5 : Site5 ⊕ Party5 → Site5 ⊕ Party5 → ℝ
  | .inl u, .inr p => if u = p.site then 40 else 0
  | .inr p, .inl u => if u = p.site then 40 else 0
  | .inl u, .inl v => if (u = .g ∧ v ≠ .g) ∨ (u ≠ .g ∧ v = .g) then 1 / 10 else 0
  | .inr _, .inr _ => 0

noncomputable def boundary5 : Finset Party5 → ℝ :=
  minGeneralizedEntropy weight5 bulk5

def ineq5Left (t : Finset Party5 → ℝ) : ℝ :=
  2 * t {.A, .B, .C} + t {.A, .B, .D} + t {.A, .B, .E} + t {.A, .C, .D} + t {.A, .D, .E} +
    t {.B, .C, .E} + t {.B, .D, .E}

def ineq5Right (t : Finset Party5 → ℝ) : ℝ :=
  t {.A, .B} + t {.A, .C} + t {.A, .D} + t {.B, .C} + t {.B, .E} + t {.D, .E} +
    t {.A, .B, .C, .D} + t {.A, .B, .C, .E} + t {.A, .B, .D, .E}

inductive Site4
  | a | b | c | d | e
  deriving DecidableEq

instance : Fintype Site4 :=
  ⟨{.a, .b, .c, .d, .e}, fun x => by cases x <;> decide⟩

inductive Party4
  | A | B | C | D | E
  deriving DecidableEq

instance : Fintype Party4 :=
  ⟨{.A, .B, .C, .D, .E}, fun x => by cases x <;> decide⟩

def Party4.site : Party4 → Site4
  | .A => .a
  | .B => .b
  | .C => .c
  | .D => .d
  | .E => .e

def place4 : (Fin 5 × Fin 5) ⊕ (Fin 3 × Fin 3) → Site4
  | .inl (_, s) => ![.a, .b, .c, .d, .e] s
  | .inr (_, s) => ![.a, .b, .c] s

noncomputable def state4 (x : (Fin 5 × Fin 5) ⊕ (Fin 3 × Fin 3) → Fin 2) : ℂ :=
  (∏ j : Fin 5, ghzAmp fun s => x (.inl (j, s))) * ∏ j : Fin 3, ghzAmp fun s => x (.inr (j, s))

noncomputable def bulk4 (U : Finset Site4) : ℝ :=
  entropy (Finset.univ.filter fun r => place4 r ∈ U) state4 / Real.log 2

noncomputable def weight4 : Site4 ⊕ Party4 → Site4 ⊕ Party4 → ℝ
  | .inl u, .inr p => if u = p.site then (if p = .A then 13 / 4 else 10) else 0
  | .inr p, .inl u => if u = p.site then (if p = .A then 13 / 4 else 10) else 0
  | _, _ => 0

noncomputable def boundary4 : Finset Party4 → ℝ :=
  minGeneralizedEntropy weight4 bulk4

def placeBdy : Fin 5 ⊕ (Fin 19 × Fin 4) ⊕ (Fin 12 × Fin 3) → Party4
  | .inl s => ![.A, .B, .C, .D, .E] s
  | .inr (.inl (_, s)) => ![.B, .C, .D, .E] s
  | .inr (.inr (_, s)) => ![.A, .B, .C] s

noncomputable def stateBdy (x : Fin 5 ⊕ (Fin 19 × Fin 4) ⊕ (Fin 12 × Fin 3) → Fin 2) : ℂ :=
  ghzAmp (fun s => x (.inl s)) * (∏ j : Fin 19, ghzAmp fun s => x (.inr (.inl (j, s)))) *
    ∏ j : Fin 12, ghzAmp fun s => x (.inr (.inr (j, s)))

def mutualInfo {L : Type} [DecidableEq L] (t : Finset L → ℝ) (X Y : Finset L) : ℝ :=
  t X + t Y - t (X ∪ Y)

def tripartiteInfo {L : Type} [DecidableEq L] (t : Finset L → ℝ) (X Y Z : Finset L) : ℝ :=
  t X + t Y + t Z - t (X ∪ Y) - t (X ∪ Z) - t (Y ∪ Z) + t (X ∪ Y ∪ Z)

def ineq4 (t : Finset Party4 → ℝ) : ℝ :=
  4 * (mutualInfo t {.B} {.C} + mutualInfo t {.B} {.D} + mutualInfo t {.B} {.E} +
      mutualInfo t {.C} {.D} + mutualInfo t {.C} {.E} + mutualInfo t {.D} {.E}) +
    (mutualInfo t {.A} {.B} + mutualInfo t {.A} {.C} + mutualInfo t {.A} {.D} +
      mutualInfo t {.A} {.E}) -
    7 * (tripartiteInfo t {.B} {.C} {.D} + tripartiteInfo t {.B} {.C} {.E} +
      tripartiteInfo t {.B} {.D} {.E} + tripartiteInfo t {.C} {.D} {.E})

namespace Statements

/-- R0104 Five-party holographic entropy inequalities can fail on the boundary although every
  grouping of the bulk sites satisfies all of them: let seven sites a, …, g carry the qutrit state
  GHZ_acef ⊗ ⨂_J ψ_J, with ψ = (1/3)Σ_{x,y∈𝔽₃} |x, y, x + y, x + 2y⟩ placed on the sites of J in
  order and J running once over abcd, abce, abde, abcf, acdf, bcef, adef, cdef, acdg, abeg, bceg,
  bdeg, cdfg, befg and four times over defg; let h(U) be the base-3 von Neumann entropy of its
  marginal on the sites in U, and for S ⊆ {A, …, F} let H(S) be the minimum over sets W of sites of
  h(W) plus the weight of the edge cut of W ∪ S in the graph joining x to X with weight 40 for x =
  a, …, f and g to each of a, …, f with weight 1/10; then for every map φ from the sites to {A, …,
  F} the table S ↦ h(φ⁻¹(S)) satisfies every five-party holographic entropy inequality, 2t(ABC) +
  t(ABD) + t(ABE) + t(ACD) + t(ADE) + t(BCE) + t(BDE) ≥ t(AB) + t(AC) + t(AD) + t(BC) + t(BE) +
  t(DE) + t(ABCD) + t(ABCE) + t(ABDE) is a five-party holographic entropy inequality, and its left
  side at H is 196.4 and its right side 196.8 -/
def FivePartyBoundaryViolation : Prop :=
  (∀ φ : Site5 → Party5, SatisfiesHolographicEntropyInequalities
      fun S => bulk5 (Finset.univ.filter fun v => φ v ∈ S)) ∧
    IsHolographicEntropyInequality (fun t => ineq5Left t - ineq5Right t) ∧
    ineq5Left boundary5 = 982 / 5 ∧ ineq5Right boundary5 = 984 / 5

/-- R0105 For four parties, a holographic entropy inequality satisfied by every grouping of the bulk
  sites can fail on the boundary: let L = 4Σ I(i:j) + Σ_i I(A:i) − 7Σ I₃(i:j:k), with I and I₃ the
  mutual and tripartite information of a table on the subsets of {A, …, E} and the sums over the
  pairs, elements and triples of {B, C, D, E}; let five sites a, …, e carry the qubit state
  GHZ_abcde^{⊗5} ⊗ GHZ_abc^{⊗3}, let h(U) be the base-2 von Neumann entropy of its marginal on the
  sites in U, and for S ⊆ {A, …, E} let H(S) be the minimum over sets W of sites of h(W) plus the
  weight of the edge cut of W ∪ S in the graph joining a to A with weight 13/4 and b, c, d, e to B,
  C, D, E with weight 10; then L ≥ 0 is a four-party holographic entropy inequality, L(S ↦
  h(φ⁻¹(S))) ≥ 0 for every map φ from the sites to {A, …, E}, L(H) = −1, and for every S ⊆ {A, …,
  E}, 4H(S) is the base-2 von Neumann entropy of the marginal on S of GHZ_ABCDE ⊗ GHZ_BCDE^{⊗19} ⊗
  GHZ_ABC^{⊗12} -/
def FourPartyBoundaryViolation : Prop :=
  IsHolographicEntropyInequality ineq4 ∧
    (∀ φ : Site4 → Party4, 0 ≤ ineq4 fun S => bulk4 (Finset.univ.filter fun v => φ v ∈ S)) ∧
    ineq4 boundary4 = -1 ∧
    ∀ S : Finset Party4,
      4 * boundary4 S = entropy (Finset.univ.filter fun r => placeBdy r ∈ S) stateBdy / Real.log 2

end Statements

end B0047
