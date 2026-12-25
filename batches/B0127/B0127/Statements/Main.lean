module

public import B0060.Statements.Main
public import Mathlib.Computability.RE
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose] public section

namespace B0127.Statements

open B0060.Statements Filter Topology

open scoped ComplexOrder

universe u

def IsNullAlong {ι : Type u} (U : Ultrafilter ι) (d : ι → ℕ)
    (x : (i : ι) → CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) : Prop :=
  Tendsto (fun i => (Matrix.trace (show Matrix (Fin (d i)) (Fin (d i)) ℂ from
    star (x i) * x i)).re / (d i : ℝ)) (U : Filter ι) (𝓝 0)

def qaModel (𝒜 : Type u) [CStarAlgebra 𝒜] : Prop :=
  Nontrivial 𝒜 ∧ ∃ (ι : Type u) (U : Ultrafilter ι) (d : ι → ℕ)
    (f : 𝒜 → (i : ι) → CStarMatrix (Fin (d i)) (Fin (d i)) ℂ),
    (∀ i, 0 < d i) ∧ (∀ a, ∃ C : ℝ, ∀ i, ‖f a i‖ ≤ C) ∧ IsNullAlong U d (f 1 - 1) ∧
      (∀ a b, IsNullAlong U d (f (a + b) - (f a + f b))) ∧
      (∀ (c : ℂ) a, IsNullAlong U d (f (c • a) - c • f a)) ∧
      (∀ a b, IsNullAlong U d (f (a * b) - f a * f b)) ∧
      (∀ a, IsNullAlong U d (f (star a) - star (f a))) ∧
      ∀ a, IsNullAlong U d (f a) → a = 0

/-- R0306 Commutativity gadgets of a structure B_I exist exactly when the finite constraint system I
  has no operator solution, for the C*-algebras that embed in a tracial ultraproduct of matrix
  algebras and in both frameworks: with B_I, operator solutions and the frameworks as in R0126, let
  qa be the class of nonzero unital C*-algebras with an injective unital *-homomorphism into a
  tracial ultraproduct of matrix algebras, the algebra of bounded families (X_i) of d_i × d_i
  complex matrices, d_i ≥ 1, modulo those with tr(X_i*X_i)/d_i → 0 along an ultrafilter on the index
  set; then every nonzero finite-dimensional C*-algebra is in qa, every algebra in qa has a faithful
  tracial state, and for every finite constraint system I with nonempty domains and every
  enumeration of the constants of B_I, I has an operator solution in an algebra of qa if and only if
  some oracular quantum homomorphism from B_I to B_I in an algebra of qa is not classical, if and
  only if B_I has no oracular qa-commutativity gadget, if and only if B_I has no qa-commutativity
  gadget; and if I has no operator solution in an algebra of qa, every quantum homomorphism from a
  power B_I^J, J finite, to B_I in an algebra of qa is classical -/
def QaGadgetChar : Prop :=
  (∀ (𝒜 : Type u) [CStarAlgebra 𝒜], finDimModel 𝒜 → qaModel 𝒜) ∧
    (∀ (𝒜 : Type u) [CStarAlgebra 𝒜], qaModel 𝒜 → faithfulTraceModel 𝒜) ∧
    ∀ (I : ConstraintSystem) (e : BI.Const I ≃ Fin (Nat.card (BI.Const I))),
      GadgetCharFor qaModel.{u} I e

/-- R0307 Commutativity gadgets separate the finite-dimensional C*-algebras from those that embed in
  a tracial ultraproduct of matrix algebras, and these from the faithfully tracial C*-algebras, in
  both frameworks: with qa as in R0306 and B_I and operator solutions as in R0126, some finite
  constraint system I has an operator solution in an algebra of qa and none in a nonzero
  finite-dimensional C*-algebra, and for every enumeration of the constants of B_I, B_I has an
  oracular and a non-oracular commutativity gadget for the nonzero finite-dimensional C*-algebras
  and neither kind for qa; and some finite constraint system I′ has an operator solution in a unital
  C*-algebra with a faithful tracial state and none in an algebra of qa, and for every enumeration
  of the constants of B_I′, B_I′ has an oracular and a non-oracular commutativity gadget for qa and
  neither kind for the unital C*-algebras with a faithful tracial state, for those with a tracial
  state or for all nonzero unital C*-algebras -/
def ModelSeparation : Prop :=
  (∃ I : ConstraintSystem, SolvableIn qaModel.{u} I ∧ ¬ SolvableIn finDimModel.{u} I ∧
    ∀ (e : BI.Const I ≃ Fin (Nat.card (BI.Const I))) (orac : Bool),
      HasGadget finDimModel.{u} orac (BI.B I e) ∧ ¬ HasGadget qaModel.{u} orac (BI.B I e)) ∧
  ∃ I : ConstraintSystem, SolvableIn faithfulTraceModel.{u} I ∧ ¬ SolvableIn qaModel.{u} I ∧
    ∀ (e : BI.Const I ≃ Fin (Nat.card (BI.Const I))) (orac : Bool),
      HasGadget qaModel.{u} orac (BI.B I e) ∧
        ¬ HasGadget faithfulTraceModel.{u} orac (BI.B I e) ∧
        ¬ HasGadget traceModel.{u} orac (BI.B I e) ∧
        ¬ HasGadget cstarModel.{u} orac (BI.B I e)

structure StructCode where
  size : ℕ
  rels : List (ℕ × List (List ℕ))

def StructCode.equivProd : StructCode ≃ ℕ × List (ℕ × List (List ℕ)) where
  toFun c := (c.size, c.rels)
  invFun t := ⟨t.1, t.2⟩

instance : Primcodable StructCode := Primcodable.ofEquiv _ StructCode.equivProd

def StructCode.sig (c : StructCode) : Signature where
  Sym := Fin c.rels.length
  arity R := (c.rels.get R).1

def StructCode.toStruct (c : StructCode) : Struct c.sig where
  Dom := Fin c.size
  rel R := {t | List.ofFn (fun i => (t i : ℕ)) ∈ (c.rels.get R).2}

def StructCode.IsBinaryFive (c : StructCode) : Prop :=
  c.rels.length = 5 ∧ ∀ r ∈ c.rels, r.1 = 2

def StructCode.ArityAtMostTwo (c : StructCode) : Prop :=
  ∀ r ∈ c.rels, r.1 ≤ 2

def HasGadgetCode (Q : Model.{u}) (orac : Bool) (c : StructCode) : Prop :=
  HasGadget Q orac c.toStruct

def IsCoRE {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  REPred fun a => ¬ P a

def IsPiTwo {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ f : α × ℕ × ℕ → Bool, Computable f ∧ ∀ a, P a ↔ ∀ n, ∃ m, f (a, n, m) = true

def IsPiThree {α : Type} [Primcodable α] (P : α → Prop) : Prop :=
  ∃ f : α × ℕ × ℕ × ℕ → Bool, Computable f ∧
    ∀ a, P a ↔ ∀ n, ∃ m, ∀ k, f (a, n, m, k) = true

def IsREHardOn (C P : StructCode → Prop) : Prop :=
  ∀ S : ℕ → Prop, REPred S → ∃ f : ℕ → StructCode, Computable f ∧ ∀ n, C (f n) ∧ (S n ↔ P (f n))

def IsCoREHardOn (C P : StructCode → Prop) : Prop :=
  ∀ S : ℕ → Prop, IsCoRE S → ∃ f : ℕ → StructCode, Computable f ∧ ∀ n, C (f n) ∧ (S n ↔ P (f n))

/-- R0308 Existence of commutativity gadgets is coRE-complete for the finite-dimensional
  C*-algebras, neither RE nor coRE for those that embed in a tracial ultraproduct of matrix
  algebras, and RE-complete for the tracial and for all C*-algebras in the oracular framework and
  for arity at most 2: with qa as in R0306, code a finite structure over a finite signature by its
  number n of elements, which are 0, …, n − 1, and the list of its relations, each given by its
  arity and the list of its tuples, in the standard computable coding of natural numbers, pairs and
  lists; call a set P of codes RE-hard (coRE-hard) on a set C of codes if for every recursively
  enumerable (co-recursively enumerable) set S of natural numbers some computable map f from the
  natural numbers to C has n ∈ S exactly when f(n) ∈ P, and let F be the set of codes with exactly
  five relations, all of arity 2; then in both frameworks the set of codes of structures with a
  commutativity gadget for the nonzero finite-dimensional C*-algebras is co-recursively enumerable,
  not recursively enumerable, coRE-hard on F and RE-hard on no set of codes; the set for qa is in
  Π⁰₃, coRE-hard and RE-hard on F, not recursively enumerable and not co-recursively enumerable; the
  sets for the unital C*-algebras with a faithful tracial state, for those with a tracial state and
  for all nonzero unital C*-algebras are in Π⁰₂, RE-hard on F and not co-recursively enumerable; and
  for the unital C*-algebras with a tracial state and for all nonzero unital C*-algebras, the set of
  codes of structures with an oracular commutativity gadget and the set of codes of structures whose
  relations have arity at most 2 and that have a commutativity gadget are recursively enumerable,
  not co-recursively enumerable, RE-hard on F and coRE-hard on no set of codes -/
def GadgetComplexity : Prop :=
  (∀ orac : Bool,
    (IsCoRE (HasGadgetCode finDimModel.{u} orac) ∧ ¬ REPred (HasGadgetCode finDimModel.{u} orac) ∧
      IsCoREHardOn StructCode.IsBinaryFive (HasGadgetCode finDimModel.{u} orac) ∧
      ∀ C, ¬ IsREHardOn C (HasGadgetCode finDimModel.{u} orac)) ∧
    (IsPiThree (HasGadgetCode qaModel.{u} orac) ∧
      IsCoREHardOn StructCode.IsBinaryFive (HasGadgetCode qaModel.{u} orac) ∧
      IsREHardOn StructCode.IsBinaryFive (HasGadgetCode qaModel.{u} orac) ∧
      ¬ REPred (HasGadgetCode qaModel.{u} orac) ∧ ¬ IsCoRE (HasGadgetCode qaModel.{u} orac)) ∧
    ∀ Q : Model.{u}, Q = faithfulTraceModel.{u} ∨ Q = traceModel.{u} ∨ Q = cstarModel.{u} →
      IsPiTwo (HasGadgetCode Q orac) ∧ IsREHardOn StructCode.IsBinaryFive (HasGadgetCode Q orac) ∧
        ¬ IsCoRE (HasGadgetCode Q orac)) ∧
  ∀ Q : Model.{u}, Q = traceModel.{u} ∨ Q = cstarModel.{u} →
    ∀ P : StructCode → Prop,
      P = HasGadgetCode Q true ∨ P = (fun c => c.ArityAtMostTwo ∧ HasGadgetCode Q false c) →
      REPred P ∧ ¬ IsCoRE P ∧ IsREHardOn StructCode.IsBinaryFive P ∧ ∀ C, ¬ IsCoREHardOn C P

end B0127.Statements
