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

end B0047
