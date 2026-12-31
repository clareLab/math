module

public import B0190.Statements.Criteria
public import B0190.Pictures.Identity
public import B0190.Pictures.Readings
public import B0191.Statements.Groups
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Order.PiLex

@[expose] public section

namespace B0196.Statements

open B0190.Statements Matrix

universe u v w

def restrictedWreath (A : Type u) [Group A] : Subgroup (A ≀ᵣ Multiplicative ℤ) where
  carrier := {g | (Function.mulSupport g.left).Finite}
  one_mem' := by simp [RegularWreathProduct.one_left]
  mul_mem' := by
    intro a b ha hb
    have hb' : ((fun x => a.right⁻¹ * x) ⁻¹' Function.mulSupport b.left).Finite :=
      Set.Finite.preimage (fun x _ y _ h => mul_left_cancel h) hb
    refine (Set.Finite.union ha hb').subset ?_
    intro x hx
    exact Function.mulSupport_mul a.left (fun y => b.left (a.right⁻¹ * y)) hx
  inv_mem' := by
    intro a ha
    have h' : ((fun x => a.right * x) ⁻¹' Function.mulSupport a.left).Finite :=
      Set.Finite.preimage (fun x _ y _ h => mul_left_cancel h) ha
    refine h'.subset ?_
    intro x hx
    simpa [Function.mem_mulSupport, RegularWreathProduct.inv_left] using hx

inductive WreathName (N : Type u) : Type u
  | inner (r : N)
  | left
  | right

def emptyPresentation (α : Type u) : Presentation α where
  Name := PEmpty
  lhs := PEmpty.elim
  rhs := PEmpty.elim

def wreathPresentation {α : Type u} (Q : Presentation α) (x z : α) (v : List α) :
    Presentation α where
  Name := WreathName Q.Name
  lhs
    | .inner r => Q.lhs r
    | .left => [x]
    | .right => [z]
  rhs
    | .inner r => Q.rhs r
    | .left => x :: v
    | .right => v ++ [z]

inductive Letter : Type
  | x
  | y
  | z
  deriving DecidableEq

def wreathLetterPresentation : Presentation Letter :=
  wreathPresentation (emptyPresentation Letter) .x .z [.y]

def letterGroups (A : Type v) : Letter → Type v
  | .x => PUnit
  | .y => A
  | .z => PUnit

instance letterGroups.instGroup (A : Type v) [Group A] (s : Letter) :
    Group (letterGroups A s) :=
  match s with
  | .x => inferInstanceAs (Group PUnit)
  | .y => inferInstanceAs (Group A)
  | .z => inferInstanceAs (Group PUnit)

inductive IteratedLetter : Type
  | y
  | x (n : ℕ)
  | z (n : ℕ)
  deriving DecidableEq

def iteratedWord : ℕ → List IteratedLetter
  | 0 => [.y]
  | n + 1 => [.x (n + 1), .z (n + 1)]

def iteratedPresentation : ℕ → Presentation IteratedLetter
  | 0 => emptyPresentation IteratedLetter
  | n + 1 => wreathPresentation (iteratedPresentation n) (.x (n + 1)) (.z (n + 1)) (iteratedWord n)

abbrev iteratedDiagramGroup (n : ℕ) : Type :=
  pictureProduct (iteratedPresentation n) (fun _ => PUnit.{1}) .planar (iteratedWord n)

def iteratedWreath : ℕ → (H : Type) × Group H
  | 0 => ⟨PUnit, inferInstance⟩
  | n + 1 =>
    letI := (iteratedWreath n).2
    ⟨restrictedWreath (iteratedWreath n).1, inferInstance⟩

instance iteratedWreath.instGroup (n : ℕ) : Group (iteratedWreath n).1 := (iteratedWreath n).2

def thompsonF : Subgroup (Equiv.Perm (ℕ → Bool)) :=
  Subgroup.closure {σ | B0191.Statements.IsPrefixReplacement σ ∧
    ∀ x y : ℕ → Bool, toLex x < toLex y → toLex (σ x) < toLex (σ y)}

/-- R0536 Planar picture products as wreath products: for every group A the planar picture product
  of R0507 for ⟨x, y, z | x = xy, z = yz⟩ at xz with the letter groups 1, A, 1 is isomorphic to the
  restricted regular wreath product A ≀ ℤ. It is residually finite iff A is residually finite and
  abelian, locally embeddable into finite groups iff A is, and not linear over any field if A is
  not abelian. The planar diagram group of this presentation at xz is infinite cyclic -/
def PlanarWreathProducts : Prop :=
  (∀ (A : Type v) [Group A],
    Nonempty (pictureProduct wreathLetterPresentation (letterGroups A) .planar [.x, .z] ≃*
      restrictedWreath A) ∧
    (Group.ResiduallyFinite
        (pictureProduct wreathLetterPresentation (letterGroups A) .planar [.x, .z]) ↔
      Group.ResiduallyFinite A ∧ ∀ a b : A, a * b = b * a) ∧
    (IsLocallyEmbeddableInFiniteGroups
        (pictureProduct wreathLetterPresentation (letterGroups A) .planar [.x, .z]) ↔
      IsLocallyEmbeddableInFiniteGroups A) ∧
    ((∃ a b : A, a * b ≠ b * a) → ∀ (k : Type w) [Field k] (d : ℕ)
      (ρ : pictureProduct wreathLetterPresentation (letterGroups A) .planar [.x, .z] →*
        GL (Fin d) k), ¬ Function.Injective ρ)) ∧
  Nonempty (pictureProduct wreathLetterPresentation (fun _ => PUnit.{v + 1}) .planar [.x, .z] ≃*
    Multiplicative ℤ)

/-- R0537 Iterated wreath products as planar diagram groups: for n ≥ 1 let T_n be the presentation
  on y and all x_i, z_i (i = 0, 1, …) with the 2n relations x₁ = x₁y, z₁ = yz₁ and
  x_i = x_i x_{i−1} z_{i−1}, z_i = x_{i−1} z_{i−1} z_i for 2 ≤ i ≤ n. Its planar diagram group at
  x_n z_n is isomorphic to H_n, where H₀ = 1 and H_{i+1} = H_i ≀ ℤ is the restricted regular wreath
  product. It is generated by at most n elements, has derived length n, is locally embeddable into
  finite groups and contains no copy of Thompson's group F. It is residually finite iff n ≤ 2 and
  not linear over any field for n ≥ 3 -/
def IteratedWreathDiagramGroups : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Nonempty (iteratedDiagramGroup n ≃* (iteratedWreath n).1) ∧
    (∃ S : Finset (iteratedDiagramGroup n), S.card ≤ n ∧
      Subgroup.closure (↑S : Set (iteratedDiagramGroup n)) = ⊤) ∧
    Subgroup.derivedSeries (iteratedDiagramGroup n) n = ⊥ ∧
    Subgroup.derivedSeries (iteratedDiagramGroup n) (n - 1) ≠ ⊥ ∧
    IsLocallyEmbeddableInFiniteGroups (iteratedDiagramGroup n) ∧
    (∀ f : thompsonF →* iteratedDiagramGroup n, ¬ Function.Injective f) ∧
    (Group.ResiduallyFinite (iteratedDiagramGroup n) ↔ n ≤ 2) ∧
    (3 ≤ n → ∀ (k : Type w) [Field k] (d : ℕ) (ρ : iteratedDiagramGroup n →* GL (Fin d) k),
      ¬ Function.Injective ρ)


noncomputable section Squier

open CategoryTheory

def SquierVertex {α : Type u} (_P : Presentation α) (_G : α → Type v) : Type u := List α

def labelList {α : Type u} {G : α → Type v} (w : List α) (g : ∀ i : Fin w.length, G (w.get i)) :
    List ((s : α) × G s) :=
  List.ofFn fun i => ⟨w.get i, g i⟩

inductive SquierArrow {α : Type u} (P : Presentation α) (G : α → Type v) :
    List α → List α → Type (max u v)
  | edge {u w : List α} (a b : List α) (r : P.Name) (hu : u = a ++ P.lhs r ++ b)
      (hw : w = a ++ P.rhs r ++ b) : SquierArrow P G u w
  | loop (w : List α) (g : ∀ i : Fin w.length, G (w.get i)) : SquierArrow P G w w

instance SquierVertex.instQuiver {α : Type u} (P : Presentation α) (G : α → Type v) :
    Quiver (SquierVertex P G) :=
  ⟨SquierArrow P G⟩

def squierMap {α : Type u} {P : Presentation α} {G : α → Type v} {u w : List α}
    (e : SquierArrow P G u w) :
    (Quiver.FreeGroupoid.of (SquierVertex P G)).obj u ⟶
      (Quiver.FreeGroupoid.of (SquierVertex P G)).obj w :=
  (Quiver.FreeGroupoid.of (SquierVertex P G)).map e

inductive squierRel {α : Type u} (P : Presentation α) (G : α → Type v) [∀ s, Group (G s)] :
    HomRel (Quiver.FreeGroupoid (SquierVertex P G))
  | square {u m m' w : List α} (a b c : List α) (r r' : P.Name)
      (h₁ : u = a ++ P.lhs r ++ (b ++ P.lhs r' ++ c))
      (h₂ : m = a ++ P.rhs r ++ (b ++ P.lhs r' ++ c))
      (h₃ : m = a ++ P.rhs r ++ b ++ P.lhs r' ++ c)
      (h₄ : w = a ++ P.rhs r ++ b ++ P.rhs r' ++ c)
      (h₅ : u = a ++ P.lhs r ++ b ++ P.lhs r' ++ c)
      (h₆ : m' = a ++ P.lhs r ++ b ++ P.rhs r' ++ c)
      (h₇ : m' = a ++ P.lhs r ++ (b ++ P.rhs r' ++ c))
      (h₈ : w = a ++ P.rhs r ++ (b ++ P.rhs r' ++ c)) :
      squierRel P G
        (squierMap (SquierArrow.edge (G := G) a (b ++ P.lhs r' ++ c) r h₁ h₂) ≫
          squierMap (SquierArrow.edge (G := G) (a ++ P.rhs r ++ b) c r' h₃ h₄))
        (squierMap (SquierArrow.edge (G := G) (a ++ P.lhs r ++ b) c r' h₅ h₆) ≫
          squierMap (SquierArrow.edge (G := G) a (b ++ P.rhs r' ++ c) r h₇ h₈))
  | loopMul (w : List α) (g h : ∀ i : Fin w.length, G (w.get i)) :
      squierRel P G (squierMap (SquierArrow.loop (P := P) w g) ≫
        squierMap (SquierArrow.loop (P := P) w h)) (squierMap (SquierArrow.loop (P := P) w (g * h)))
  | cylinder {u w : List α} (a b : List α) (r : P.Name) (hu : u = a ++ P.lhs r ++ b)
      (hw : w = a ++ P.rhs r ++ b) (g : ∀ i : Fin u.length, G (u.get i))
      (g' : ∀ i : Fin w.length, G (w.get i)) (k : ∀ i : Fin a.length, G (a.get i))
      (l : ∀ i : Fin b.length, G (b.get i))
      (hg : labelList u g = labelList a k ++ (P.lhs r).map (fun s => ⟨s, 1⟩) ++ labelList b l)
      (hg' : labelList w g' = labelList a k ++ (P.rhs r).map (fun s => ⟨s, 1⟩) ++ labelList b l) :
      squierRel P G (squierMap (SquierArrow.edge (G := G) a b r hu hw) ≫
        squierMap (SquierArrow.loop (P := P) w g'))
        (squierMap (SquierArrow.loop (P := P) u g) ≫
          squierMap (SquierArrow.edge (G := G) a b r hu hw))

abbrev SquierGroupoid {α : Type u} (P : Presentation α) (G : α → Type v) [∀ s, Group (G s)] :=
  CategoryTheory.Quotient (squierRel P G)

def squierObject {α : Type u} (P : Presentation α) (G : α → Type v) [∀ s, Group (G s)]
    (w : List α) : SquierGroupoid P G :=
  ⟨(Quiver.FreeGroupoid.of (SquierVertex P G)).obj w⟩

def arrowDiagram {α : Type u} {P : Presentation α} {G : α → Type v} [∀ s, Group (G s)] :
    {u w : List α} → SquierArrow P G u w → Diagram P G u w
  | _, _, .edge a b r rfl rfl => Diagram.elementary a b P G (r, true)
  | _, _, .loop w g => Diagram.straight G P w g

def reverseDiagram {α : Type u} {P : Presentation α} {G : α → Type v} [∀ s, Group (G s)] :
    {u w : List α} → SquierArrow P G u w → Diagram P G w u
  | _, _, .edge a b r rfl rfl => Diagram.elementary a b P G (r, false)
  | _, _, .loop w g => Diagram.straight G P w g⁻¹

def pathDiagram {α : Type u} {P : Presentation α} {G : α → Type v} [∀ s, Group (G s)] :
    {u w : Quiver.Symmetrify (SquierVertex P G)} → Quiver.Path u w → Diagram P G u w
  | _, _, .nil => Diagram.identity P G _
  | _, _, .cons p (.inl e) => (pathDiagram p).comp (arrowDiagram e)
  | _, _, .cons p (.inr e) => (pathDiagram p).comp (reverseDiagram e)

def squierClass {α : Type u} {P : Presentation α} {G : α → Type v} [∀ s, Group (G s)]
    {u w : Quiver.Symmetrify (SquierVertex P G)} (γ : Quiver.Path u w) :
    squierObject P G u ⟶ squierObject P G w :=
  Quot.mk _ (Quot.mk _ γ)

def IsSquierComparison {α : Type u} (P : Presentation α) (G : α → Type v) [∀ s, Group (G s)]
    (w : List α)
    (c : (squierObject P G w ⟶ squierObject P G w) →* pictureProduct P G .planar w) : Prop :=
  ∀ γ : @Quiver.Path (Quiver.Symmetrify (SquierVertex P G)) _ w w,
    (c (squierClass γ) : DiagramGroup P G w) = PresentedGroup.of (pathDiagram γ)

/-- R0538 Squier groupoids and planar picture products: take a presentation and letter groups as in
  R0507. On all words, including the empty word, form the groupoid generated by a rewrite e from aub
  to avb per indexed relation u = v and pair of words a, b and a loop L_w(g) at each w per tuple g
  of letter group elements along w, subject to disjoint rewrite squares, L_w(g)L_w(h) = L_w(gh) and
  L_{aub}(p,1,q)e = eL_{avb}(p,1,q) for all label tuples p, q on a, b. At each w exactly one
  homomorphism from its vertex group to its planar picture product sends each closed path class to
  the class of its composite of elementary diagrams and straight labellings, and it is surjective.
  It is bijective for the presentation of R0536 at xz with letter groups 1, A, 1 for every group A
  and for T_n of R0537 at x_n z_n with trivial letter groups for n ≥ 1. The vertex groups are
  isomorphic to A ≀ ℤ and H_n, respectively -/
def SquierGroupoidComparison : Prop :=
  (∀ (α : Type u) (P : Presentation α) (G : α → Type v) [∀ s, Group (G s)] (w : List α),
    (∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) →
    ∃ c : (squierObject P G w ⟶ squierObject P G w) →* pictureProduct P G .planar w,
      IsSquierComparison P G w c ∧ Function.Surjective c ∧
        ∀ c', IsSquierComparison P G w c' → c' = c) ∧
  (∀ (A : Type v) [Group A]
      (c : (squierObject wreathLetterPresentation (letterGroups A) [.x, .z] ⟶
        squierObject wreathLetterPresentation (letterGroups A) [.x, .z]) →*
          pictureProduct wreathLetterPresentation (letterGroups A) .planar [.x, .z]),
    IsSquierComparison wreathLetterPresentation (letterGroups A) [.x, .z] c →
      Function.Bijective c) ∧
  (∀ (A : Type v) [Group A],
    Nonempty ((squierObject wreathLetterPresentation (letterGroups A) [.x, .z] ⟶
      squierObject wreathLetterPresentation (letterGroups A) [.x, .z]) ≃* restrictedWreath A)) ∧
  (∀ n : ℕ, 1 ≤ n →
    ∀ c : (squierObject (iteratedPresentation n) (fun _ => PUnit.{1}) (iteratedWord n) ⟶
        squierObject (iteratedPresentation n) (fun _ => PUnit.{1}) (iteratedWord n)) →*
          iteratedDiagramGroup n,
      IsSquierComparison (iteratedPresentation n) (fun _ => PUnit.{1}) (iteratedWord n) c →
        Function.Bijective c) ∧
  (∀ n : ℕ, 1 ≤ n →
    Nonempty ((squierObject (iteratedPresentation n) (fun _ => PUnit.{1}) (iteratedWord n) ⟶
      squierObject (iteratedPresentation n) (fun _ => PUnit.{1}) (iteratedWord n)) ≃*
        (iteratedWreath n).1))

end Squier

end B0196.Statements
