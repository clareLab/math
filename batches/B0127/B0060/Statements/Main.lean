module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public section

namespace B0060.Statements

open scoped ComplexOrder

universe u

structure Signature where
  Sym : Type
  [fintypeSym : Fintype Sym]
  arity : Sym → ℕ

attribute [instance] Signature.fintypeSym

structure Struct (σ : Signature) where
  Dom : Type
  [fintypeDom : Fintype Dom]
  rel : (R : σ.Sym) → Set (Fin (σ.arity R) → Dom)

attribute [instance] Struct.fintypeDom

variable {σ : Signature}

def Struct.pow (A : Struct σ) (J : Type) [Fintype J] [DecidableEq J] : Struct σ where
  Dom := J → A.Dom
  rel R := {t | ∀ j, (fun i => t i j) ∈ A.rel R}

def IsHom (X A : Struct σ) (f : X.Dom → A.Dom) : Prop :=
  ∀ R t, t ∈ X.rel R → f ∘ t ∈ A.rel R

def IsQHom (orac : Bool) (X A : Struct σ) {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜]
    (p : X.Dom → A.Dom → 𝒜) : Prop :=
  (∀ x a, IsStarProjection (p x a)) ∧ (∀ x, ∑ a, p x a = 1) ∧
    (∀ R t, t ∈ X.rel R → ∀ s, s ∉ A.rel R → (List.ofFn fun i => p (t i) (s i)).prod = 0) ∧
    (orac = true → ∀ R t, t ∈ X.rel R → ∀ i j a b, Commute (p (t i) a) (p (t j) b))

def IsClassical {α β 𝒜 : Type*} [Mul 𝒜] (p : α → β → 𝒜) : Prop :=
  ∀ x a y b, Commute (p x a) (p y b)

def IsTracialState {𝒜 : Type*} [CStarAlgebra 𝒜] (τ : 𝒜 →ₗ[ℂ] ℂ) : Prop :=
  τ 1 = 1 ∧ (∀ a, 0 ≤ τ (star a * a)) ∧ ∀ a b, τ (a * b) = τ (b * a)

abbrev Model := (𝒜 : Type u) → [CStarAlgebra 𝒜] → Prop

def finDimModel (𝒜 : Type u) [CStarAlgebra 𝒜] : Prop :=
  Nontrivial 𝒜 ∧ FiniteDimensional ℂ 𝒜

def faithfulTraceModel (𝒜 : Type u) [CStarAlgebra 𝒜] : Prop :=
  Nontrivial 𝒜 ∧ ∃ τ : 𝒜 →ₗ[ℂ] ℂ, IsTracialState τ ∧ ∀ a, τ (star a * a) = 0 → a = 0

def traceModel (𝒜 : Type u) [CStarAlgebra 𝒜] : Prop :=
  ∃ τ : 𝒜 →ₗ[ℂ] ℂ, IsTracialState τ

def cstarModel (𝒜 : Type u) [CStarAlgebra 𝒜] : Prop :=
  Nontrivial 𝒜

def IsGadget (Q : Model.{u}) (orac : Bool) (A G : Struct σ) (x y : G.Dom) : Prop :=
  (∀ a b : A.Dom, ∃ (𝒜 : Type u) (_ : CStarAlgebra 𝒜), Q 𝒜 ∧
      ∃ p : G.Dom → A.Dom → 𝒜, IsQHom orac G A p ∧ p x a = 1 ∧ p y b = 1) ∧
    ∀ (𝒜 : Type u) [CStarAlgebra 𝒜], Q 𝒜 → ∀ p : G.Dom → A.Dom → 𝒜, IsQHom orac G A p →
      ∀ a b, Commute (p x a) (p y b)

def HasGadget (Q : Model.{u}) (orac : Bool) (A : Struct σ) : Prop :=
  ∃ (G : Struct σ) (x y : G.Dom), IsGadget Q orac A G x y

structure ConstraintSystem where
  V : Type
  [fintypeV : Fintype V]
  D : V → Type
  [fintypeD : ∀ x, Fintype (D x)]
  [nonemptyD : ∀ x, Nonempty (D x)]
  Con : Type
  [fintypeCon : Fintype Con]
  arity : Con → ℕ
  scope : (γ : Con) → Fin (arity γ) → V
  allowed : (γ : Con) → Finset ((i : Fin (arity γ)) → D (scope γ i))

attribute [instance] ConstraintSystem.fintypeV ConstraintSystem.fintypeD
  ConstraintSystem.nonemptyD ConstraintSystem.fintypeCon

def IsSolution (I : ConstraintSystem) {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜]
    (p : (x : I.V) → I.D x → 𝒜) : Prop :=
  (∀ x a, IsStarProjection (p x a)) ∧ (∀ x, ∑ a, p x a = 1) ∧
    (∀ γ i j a b, Commute (p (I.scope γ i) a) (p (I.scope γ j) b)) ∧
    ∀ γ t, t ∉ I.allowed γ → (List.ofFn fun i => p (I.scope γ i) (t i)).prod = 0

def SolvableIn (Q : Model.{u}) (I : ConstraintSystem) : Prop :=
  ∃ (𝒜 : Type u) (_ : CStarAlgebra 𝒜), Q 𝒜 ∧ ∃ p : (x : I.V) → I.D x → 𝒜, IsSolution I p

namespace BI

variable (I : ConstraintSystem)

inductive Var
  | var (x : I.V)
  | row (γ : I.Con)
  | u
  | v

def Var.Val : Var I → Type
  | .var x => I.D x
  | .row γ => ↥(I.allowed γ)
  | .u => Bool
  | .v => Bool

inductive Table
  | E (z : Var I)
  | G (γ : I.Con) (i : Fin (I.arity γ))
  | NOT
  | AND
  | M

inductive Const
  | zero
  | one
  | col
  | val (z : Var I) (a : z.Val)
  | table (T : Table I)

inductive Base
  | var (z : Var I)
  | s
  | const (κ : Const I)

def Table.arity : Table I → ℕ
  | .E _ => 2
  | .G _ _ => 2
  | .NOT => 2
  | .AND => 3
  | .M => 3

def bit (b : Bool) : Base I := .const (if b then .one else .zero)

def Table.tuples : (T : Table I) → Set (Fin T.arity → Base I)
  | .E z => {![.s, .var z]} ∪ Set.range fun a : z.Val => ![.const .col, .const (.val z a)]
  | .G γ i => {![.var (.row γ), .var (.var (I.scope γ i))]} ∪
      Set.range fun t : ↥(I.allowed γ) =>
        ![.const (.val (.row γ) t), .const (.val (.var (I.scope γ i)) (t.1 i))]
  | .NOT => {![bit I false, bit I true], ![bit I true, bit I false]}
  | .AND => Set.range fun ab : Bool × Bool => ![bit I ab.1, bit I ab.2, bit I (ab.1 && ab.2)]
  | .M => (Set.range fun w : Base I => ![bit I true, w, w]) ∪
      Set.range fun w : Base I => ![bit I false, w, bit I false]

inductive Elt
  | base (o : Base I)
  | row (T : Table I) (t : Fin T.arity → Base I) (h : t ∈ T.tuples I)

def coord (j : Fin 4) : Elt I → Base I
  | .base o => if j = 3 then .const .zero else o
  | .row T t _ =>
      if h : j.val < T.arity then t ⟨j.val, h⟩
      else if j = 3 then .const (.table T) else .const .zero

instance (z : Var I) : Fintype z.Val := by
  cases z <;> dsimp only [Var.Val] <;> infer_instance

instance : Finite (Var I) :=
  Finite.of_injective (β := I.V ⊕ I.Con ⊕ Bool)
    (fun | .var x => .inl x | .row γ => .inr (.inl γ) | .u => .inr (.inr false)
         | .v => .inr (.inr true))
    (by rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp_all)

instance : Finite (Table I) :=
  Finite.of_injective (β := Var I ⊕ (Σ γ : I.Con, Fin (I.arity γ)) ⊕ Fin 3)
    (fun | .E z => .inl z | .G γ i => .inr (.inl ⟨γ, i⟩) | .NOT => .inr (.inr 0)
         | .AND => .inr (.inr 1) | .M => .inr (.inr 2))
    (by rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all)

instance : Finite (Const I) :=
  Finite.of_injective (β := Fin 3 ⊕ (Σ z : Var I, z.Val) ⊕ Table I)
    (fun | .zero => .inl 0 | .one => .inl 1 | .col => .inl 2 | .val z a => .inr (.inl ⟨z, a⟩)
         | .table T => .inr (.inr T))
    (by rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all)

instance : Finite (Base I) :=
  Finite.of_injective (β := Var I ⊕ Unit ⊕ Const I)
    (fun | .var z => .inl z | .s => .inr (.inl ()) | .const κ => .inr (.inr κ))
    (by rintro (_ | _ | _) (_ | _ | _) h <;> simp_all)

instance : Finite (Elt I) :=
  Finite.of_injective (β := Base I ⊕ Σ T : Table I, (Fin T.arity → Base I))
    (fun | .base o => .inl o | .row T t _ => .inr ⟨T, t⟩)
    (by rintro (_ | _) (_ | _) h <;> simp_all)

noncomputable instance : Fintype (Elt I) := Fintype.ofFinite _

abbrev σ₀ : Signature := ⟨Fin 5, fun _ => 2⟩

def binRel {α : Type} (S : Set (α × α)) : Set (Fin 2 → α) := {t | (t 0, t 1) ∈ S}

def chainRel (e : Const I ≃ Fin (Nat.card (Const I))) : Set (Elt I × Elt I) :=
  {q | ∃ (k : ℕ) (hk : k + 1 < Nat.card (Const I)),
    q = (.base (.const (e.symm ⟨k, Nat.lt_of_succ_lt hk⟩)), .base (.const (e.symm ⟨k + 1, hk⟩)))}

def graphRel (j : Fin 4) : Set (Elt I × Elt I) := {q | q.2 = .base (coord I j q.1)}

noncomputable def B (e : Const I ≃ Fin (Nat.card (Const I))) : Struct σ₀ where
  Dom := Elt I
  rel R := binRel (if R.val = 0 then chainRel I e
    else graphRel I ⟨R.val - 1, by have := R.isLt; omega⟩)

end BI

def GadgetCharFor (Q : Model.{u}) (I : ConstraintSystem)
    (e : BI.Const I ≃ Fin (Nat.card (BI.Const I))) : Prop :=
  (SolvableIn Q I ↔ ∃ (𝒜 : Type u) (_ : CStarAlgebra 𝒜), Q 𝒜 ∧
      ∃ p : (BI.B I e).Dom → (BI.B I e).Dom → 𝒜,
        IsQHom true (BI.B I e) (BI.B I e) p ∧ ¬ IsClassical p) ∧
    (SolvableIn Q I ↔ ¬ HasGadget Q true (BI.B I e)) ∧
    (SolvableIn Q I ↔ ¬ HasGadget Q false (BI.B I e)) ∧
    (¬ SolvableIn Q I → ∀ (J : Type) [Fintype J] [DecidableEq J] (𝒜 : Type u) [CStarAlgebra 𝒜],
      Q 𝒜 → ∀ p : ((BI.B I e).pow J).Dom → (BI.B I e).Dom → 𝒜,
        IsQHom false ((BI.B I e).pow J) (BI.B I e) p → IsClassical p)

/-- R0126 Commutativity gadgets of a structure B_I exist exactly when the finite constraint system I
  has no operator solution, for finite-dimensional, faithfully tracial and all C*-algebras and in
  both frameworks: for every finite constraint system I with nonempty domains, with constraints γ of
  scopes (x_{γ,1}, …, x_{γ,l}) and allowed sets R_γ, every enumeration κ_1, …, κ_m of the constants
  below and Q the nonzero finite-dimensional unital C*-algebras, the unital C*-algebras with a
  faithful tracial state or all nonzero unital C*-algebras, I has an operator solution (projections
  p_{x,a} summing to 1 over a, commuting within each constraint, with
  p_{x_{γ,1},a_1}⋯p_{x_{γ,l},a_l} = 0 for (a_1, …, a_l) outside R_γ) in an algebra of Q if and only
  if some oracular quantum homomorphism from B_I to B_I in an algebra of Q is not classical, if and
  only if B_I has no oracular Q-commutativity gadget, if and only if B_I has no Q-commutativity
  gadget; and if I has no operator solution in an algebra of Q, every quantum homomorphism from a
  power B_I^J, J finite, to B_I in an algebra of Q is classical; here Z consists of the variables of
  I, a variable z_γ with domain R_γ for each γ and two variables u and v with domain {0, 1}, the
  base elements are the elements of Z, an element s and the constants 0, 1, c, ⟨z, a⟩ for z in Z and
  a in its domain, and c_T for each of the tables T, which are E_z = {(s, z)} ∪ {(c, ⟨z, a⟩) : a in
  the domain of z} for z in Z, G_{γ,i} = {(z_γ, x_{γ,i})} ∪ {(⟨z_γ, t⟩, ⟨x_{γ,i}, t_i⟩) : t in R_γ}
  for each γ and i, NOT = {(0, 1), (1, 0)}, AND = {(a, b, ab) : a, b in {0, 1}} and M = {(1, w, w),
  (0, w, 0) : w base}, and B_I has as elements the base elements and the pairs (T, t) with t in T,
  and five binary relations: the pairs (κ_k, κ_{k+1}), and for j = 1, 2, 3, 4 the graph of the map
  sending each base element w to w if j ≤ 3 and to 0 if j = 4, and each (T, t) to t_j if t has at
  least j entries, to c_T if j = 4, and to 0 otherwise -/
def GadgetCharStatement : Prop :=
  ∀ (I : ConstraintSystem) (e : BI.Const I ≃ Fin (Nat.card (BI.Const I))),
    GadgetCharFor finDimModel.{u} I e ∧ GadgetCharFor faithfulTraceModel.{u} I e ∧
      GadgetCharFor cstarModel.{u} I e

inductive I3Var
  | p
  | q
  | r
  | i (m : Fin 3)
  | y (m : Fin 3) (l : Fin 7)
  deriving Fintype

inductive I3Con
  | one
  | par (m : Fin 3) (l : Fin 6)
  deriving Fintype

def I3.k : Fin 3 → I3Var := ![.q, .r, .p]

def I3.scope : I3Con → Fin 3 → I3Var
  | .one => ![.p, .q, .r]
  | .par m l =>
    (![![.y m 0, .y m 1, .i m], ![.y m 1, .y m 2, .p], ![.y m 2, .y m 4, .y m 3],
      ![.y m 4, .y m 5, .i m], ![.y m 0, .y m 3, .y m 6], ![.y m 6, .y m 5, I3.k m]] :
      Fin 6 → Fin 3 → I3Var) l

def I3.allowed : I3Con → Finset (Fin 3 → Bool)
  | .one => {![true, false, false], ![false, true, false], ![false, false, true]}
  | .par m l => Finset.univ.filter fun t => (t 0 ^^ t 1 ^^ t 2) = (decide (m = 2) && decide (l = 5))

def I₃ : ConstraintSystem where
  V := I3Var
  D := fun _ => Bool
  Con := I3Con
  arity := fun _ => 3
  scope := I3.scope
  allowed := I3.allowed

abbrev ℓ2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- R0127 Commutativity gadgets exist for the C*-algebras with a tracial state exactly when they
  exist for all C*-algebras, and for the faithfully tracial C*-algebras they exist for more
  structures, in both frameworks: with the notions of R0126, in either framework, a finite structure
  over a finite signature has a commutativity gadget for the unital C*-algebras with a tracial state
  if and only if it has one for all nonzero unital C*-algebras, and then it has one for the unital
  C*-algebras with a faithful tracial state; the constraint system I_3 with the variables p, q, r,
  i_m and y_{m,1}, …, y_{m,7} for m = 1, 2, 3, all with domain {0, 1}, and the constraints that
  exactly one of (p, q, r) is 1 and, for each m, that (y_{m,1}, y_{m,2}, i_m), (y_{m,2}, y_{m,3},
  p), (y_{m,3}, y_{m,5}, y_{m,4}), (y_{m,5}, y_{m,6}, i_m), (y_{m,1}, y_{m,4}, y_{m,7}) and
  (y_{m,7}, y_{m,6}, k_m) have even sum, where (k_1, k_2, k_3) = (q, r, p), except that (y_{3,7},
  y_{3,6}, p) has odd sum, has an operator solution in the 6 × 6 matrices over the bounded operators
  on ℓ²(ℕ) and none in a unital C*-algebra with a tracial state; and for every enumeration of its
  constants, B_{I_3} has an oracular and a non-oracular commutativity gadget for the unital
  C*-algebras with a faithful tracial state, and neither kind for all nonzero unital C*-algebras or
  for the unital C*-algebras with a tracial state -/
def TracialGadgetsStatement : Prop :=
  (∀ (σ : Signature) (A : Struct σ) (orac : Bool),
      (HasGadget traceModel.{u} orac A ↔ HasGadget cstarModel.{u} orac A) ∧
        (HasGadget cstarModel.{u} orac A → HasGadget faithfulTraceModel.{u} orac A)) ∧
    (∃ p : (x : I₃.V) → I₃.D x → CStarMatrix (Fin 6) (Fin 6) (ℓ2 →L[ℂ] ℓ2), IsSolution I₃ p) ∧
    (∀ (𝒜 : Type u) [CStarAlgebra 𝒜], traceModel 𝒜 →
      ∀ p : (x : I₃.V) → I₃.D x → 𝒜, ¬ IsSolution I₃ p) ∧
    ∀ (e : BI.Const I₃ ≃ Fin (Nat.card (BI.Const I₃))) (orac : Bool),
      HasGadget faithfulTraceModel.{u} orac (BI.B I₃ e) ∧
        ¬ HasGadget cstarModel.{u} orac (BI.B I₃ e) ∧
        ¬ HasGadget traceModel.{u} orac (BI.B I₃ e)

inductive DRel (orac : Bool) (X A : Struct σ) :
    FreeAlgebra ℤ (X.Dom × A.Dom) → FreeAlgebra ℤ (X.Dom × A.Dom) → Prop
  | idem (x : X.Dom) (a : A.Dom) :
      DRel orac X A (FreeAlgebra.ι ℤ (x, a) * FreeAlgebra.ι ℤ (x, a)) (FreeAlgebra.ι ℤ (x, a))
  | sum (x : X.Dom) : DRel orac X A (∑ a, FreeAlgebra.ι ℤ (x, a)) 1
  | orth (x : X.Dom) (a b : A.Dom) : a ≠ b →
      DRel orac X A (FreeAlgebra.ι ℤ (x, a) * FreeAlgebra.ι ℤ (x, b)) 0
  | forbid (R : σ.Sym) (t : Fin (σ.arity R) → X.Dom) (s : Fin (σ.arity R) → A.Dom) :
      t ∈ X.rel R → s ∉ A.rel R →
        DRel orac X A (List.ofFn fun i => FreeAlgebra.ι ℤ (t i, s i)).prod 0
  | forbidRev (R : σ.Sym) (t : Fin (σ.arity R) → X.Dom) (s : Fin (σ.arity R) → A.Dom) :
      t ∈ X.rel R → s ∉ A.rel R →
        DRel orac X A (List.ofFn fun i => FreeAlgebra.ι ℤ (t i, s i)).reverse.prod 0
  | comm (R : σ.Sym) (t : Fin (σ.arity R) → X.Dom) (i j : Fin (σ.arity R)) (a b : A.Dom) :
      orac = true → t ∈ X.rel R →
        DRel orac X A (FreeAlgebra.ι ℤ (t i, a) * FreeAlgebra.ι ℤ (t j, b))
          (FreeAlgebra.ι ℤ (t j, b) * FreeAlgebra.ι ℤ (t i, a))

abbrev DAlg (orac : Bool) (X A : Struct σ) := RingQuot (DRel orac X A)

def DAlg.gen (orac : Bool) (X A : Struct σ) (x : X.Dom) (a : A.Dom) : DAlg orac X A :=
  RingQuot.mkAlgHom ℤ (DRel orac X A) (FreeAlgebra.ι ℤ (x, a))

def commIdeal (orac : Bool) (X A : Struct σ) : TwoSidedIdeal (DAlg orac X A) :=
  TwoSidedIdeal.span {c | ∃ x a y b, c = DAlg.gen orac X A x a * DAlg.gen orac X A y b -
    DAlg.gen orac X A y b * DAlg.gen orac X A x a}

def idealSq {R : Type*} [Ring R] (L : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.span {c | ∃ l ∈ L, ∃ l' ∈ L, c = l * l'}

def Joined (orac : Bool) (X A : Struct σ) (α β : X.Dom → A.Dom) (x y : X.Dom) : Prop :=
  ∃ R, ∃ t ∈ X.rel R, ∃ i j, t i = x ∧ t j = y ∧
    (orac = true ∨ (i ≠ j ∧ (fun k => if k = i then α (t k) else β (t k)) ∉ A.rel R))

def Splits (orac : Bool) (X A : Struct σ) (α β : X.Dom → A.Dom) : Prop :=
  ∃ U : Set X.Dom, (∃ x ∈ U, α x ≠ β x) ∧ (∃ y ∉ U, α y ≠ β y) ∧
    ∀ x ∈ U, ∀ y ∉ U, α x ≠ β x → α y ≠ β y →
      ¬ Joined orac X A α β x y ∧ ¬ Joined orac X A α β y x

noncomputable def maxComm {α β : Type} [Fintype α] [Fintype β] {𝒜 : Type*} [NormedRing 𝒜]
    (p : α → β → 𝒜) : ℝ :=
  ((Finset.univ : Finset ((α × β) × (α × β))).sup fun q =>
    ‖p q.1.1 q.1.2 * p q.2.1 q.2.2 - p q.2.1 q.2.2 * p q.1.1 q.1.2‖₊ : NNReal)

/-- R0128 The largest commutator norm of a quantum homomorphism between finite structures is zero or
  bounded below exactly when no two homomorphisms split, which happens exactly when the commutator
  ideal equals its square: for finite structures X and A over a finite signature and either
  framework, the non-oracular one only when every relation has arity at most 2, with quantum
  homomorphisms taken in that framework, call homomorphisms α and β from X to A split if the
  elements at which they differ can be partitioned into two nonempty sets with no adjacent pair
  between them, where x and y are adjacent in the oracular framework if they are entries of a common
  tuple of a relation of X, and in the non-oracular framework if they are the two entries of a pair
  in a relation R of X such that α at the position of x and β at the other position, or α at the
  position of y and β at the other position, give a pair outside R in A; let D be the ring presented
  by generators p_{x,a}, for x in X and a in A, and the relations p_{x,a}² = p_{x,a}, Σ_a p_{x,a} =
  1, p_{x,a}p_{x,b} = 0 for a ≠ b, p_{x_1,a_1}⋯p_{x_r,a_r} = 0 and p_{x_r,a_r}⋯p_{x_1,a_1} = 0
  whenever (x_1, …, x_r) is in a relation of X and (a_1, …, a_r) is not in that relation of A, and,
  in the oracular framework, p_{x_i,a}p_{x_j,b} = p_{x_j,b}p_{x_i,a} whenever (x_1, …, x_r) is in a
  relation of X, for all i, j, a and b; let L be the two-sided ideal of D generated by the
  commutators of two generators and L² the two-sided ideal generated by the products of two elements
  of L; for a quantum homomorphism p let b(p) be the largest norm of a commutator of two of its
  projections, 0 if there are none; then no two homomorphisms split if and only if L = L², if and
  only if there is C ≥ 1 with b(p) ≤ C·b(p)² for every quantum homomorphism p from X to A in a
  unital C*-algebra; and if two homomorphisms split, then for every t in [0, 1/2] some quantum
  homomorphism p from X to A in the 2 × 2 complex matrices has b(p) = t -/
def CommGapStatement : Prop :=
  ∀ (σ : Signature) (X A : Struct σ) (orac : Bool), (orac = false → ∀ R, σ.arity R ≤ 2) →
    ((∀ α β, IsHom X A α → IsHom X A β → ¬ Splits orac X A α β) ↔
        commIdeal orac X A = idealSq (commIdeal orac X A)) ∧
    ((∀ α β, IsHom X A α → IsHom X A β → ¬ Splits orac X A α β) ↔
        ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] (p : X.Dom → A.Dom → 𝒜),
          IsQHom orac X A p → maxComm p ≤ C * maxComm p ^ 2) ∧
    ((∃ α β, IsHom X A α ∧ IsHom X A β ∧ Splits orac X A α β) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → ∃ p : X.Dom → A.Dom → CStarMatrix (Fin 2) (Fin 2) ℂ,
        IsQHom orac X A p ∧ maxComm p = t)

end B0060.Statements
