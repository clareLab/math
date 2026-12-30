module

public import B0192.Complex.Paths

@[expose] public section

namespace B0192.PolygonalComplex

universe u

variable {X : PolygonalComplex.{u}} {x y z : X.V} {S : Set X.D}

inductive Homotopic (X : PolygonalComplex.{u}) (S : Set X.D) :
    {a b : X.V} → X.Path a b → X.Path a b → Prop
  | refl {a b} (p : X.Path a b) : Homotopic X S p p
  | symm {a b} {p q : X.Path a b} : Homotopic X S p q → Homotopic X S q p
  | trans {a b} {p q r : X.Path a b} :
      Homotopic X S p q → Homotopic X S q r → Homotopic X S p r
  | append {a b c} {p q : X.Path a b} {r t : X.Path b c} :
      Homotopic X S p q → Homotopic X S r t → Homotopic X S (p.append r) (q.append t)
  | reverse {a b} {p q : X.Path a b} :
      Homotopic X S p q → Homotopic X S p.reverse q.reverse
  | assoc {a b c d} (p : X.Path a b) (q : X.Path b c) (r : X.Path c d) :
      Homotopic X S ((p.append q).append r) (p.append (q.append r))
  | left {a b} (p : X.Path a b) : Homotopic X S ((EdgePath.nil a).append p) p
  | right {a b} (p : X.Path a b) : Homotopic X S (p.append (.nil b)) p
  | cancel {a b} (p : X.Path a b) : Homotopic X S (p.reverse.append p) (.nil b)
  | cancel' {a b} (p : X.Path a b) : Homotopic X S (p.append p.reverse) (.nil a)
  | disk (d : X.D) : d ∈ S → Homotopic X S (X.boundary d) (.nil (X.start d))

theorem Homotopic.projection_eq {p q : X.Path x y} (h : X.Homotopic S p q) :
    X.projection S p.word = X.projection S q.word := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | append _ _ ih ik => rw [EdgePath.word, EdgePath.word, map_mul, map_mul, ih, ik]
  | reverse _ ih => rw [EdgePath.word, EdgePath.word, map_inv, map_inv, ih]
  | disk d hd => rw [projection_boundary hd, EdgePath.word, map_one]
  | _ => simp [EdgePath.word, mul_assoc]

def pathSetoid (X : PolygonalComplex.{u}) (S : Set X.D) (x y : X.V) :
    Setoid (X.Path x y) where
  r := X.Homotopic S
  iseqv := ⟨Homotopic.refl, Homotopic.symm, Homotopic.trans⟩

abbrev PathClass (X : PolygonalComplex.{u}) (S : Set X.D) (x y : X.V) :=
  Quotient (X.pathSetoid S x y)

namespace PathClass

def mk (S : Set X.D) (p : X.Path x y) : X.PathClass S x y := Quotient.mk _ p

def comp : X.PathClass S x y → X.PathClass S y z → X.PathClass S x z :=
  Quotient.map₂ EdgePath.append fun _ _ h _ _ k => Homotopic.append h k

def inv : X.PathClass S x y → X.PathClass S y x :=
  Quotient.map EdgePath.reverse fun _ _ h => Homotopic.reverse h

theorem assoc (p : X.PathClass S x y) (q : X.PathClass S y z)
    {w : X.V} (r : X.PathClass S z w) :
    comp (comp p q) r = comp p (comp q r) := by
  induction p, q, r using Quotient.inductionOn₃ with
  | _ a b c => exact Quotient.sound (Homotopic.assoc a b c)

theorem left (p : X.PathClass S x y) : comp (mk S (.nil x)) p = p := by
  induction p using Quotient.inductionOn with
  | _ a => exact Quotient.sound (Homotopic.left a)

theorem right (p : X.PathClass S x y) : comp p (mk S (.nil y)) = p := by
  induction p using Quotient.inductionOn with
  | _ a => exact Quotient.sound (Homotopic.right a)

theorem cancel (p : X.PathClass S x y) : comp (inv p) p = mk S (.nil y) := by
  induction p using Quotient.inductionOn with
  | _ a => exact Quotient.sound (Homotopic.cancel a)

theorem cancel' (p : X.PathClass S x y) : comp p (inv p) = mk S (.nil x) := by
  induction p using Quotient.inductionOn with
  | _ a => exact Quotient.sound (Homotopic.cancel' a)

instance : Group (X.PathClass S x x) where
  mul := comp
  one := mk S (.nil x)
  inv := inv
  mul_assoc a b c := assoc a b c
  one_mul := left
  mul_one := right
  inv_mul_cancel := cancel

theorem mul_paths (a : X.PathClass S x y) (p : X.PathClass S y z)
    {w : X.V} (q : X.PathClass S z w) (b : X.PathClass S x z) (c : X.PathClass S x w) :
    comp (comp a p) (inv b) * comp (comp b q) (inv c) =
      comp (comp a (comp p q)) (inv c) := by
  change comp (comp (comp a p) (inv b)) (comp (comp b q) (inv c)) = _
  rw [assoc, ← assoc (inv b), ← assoc (inv b), cancel, left, assoc, assoc, assoc]

theorem nil_path (a : X.PathClass S x y) :
    comp (comp a (mk S (.nil y))) (inv a) = 1 := by
  rw [right, cancel']
  rfl

theorem inv_path (a : X.PathClass S x y) (p : X.PathClass S y z) (b : X.PathClass S x z) :
    (comp (comp a p) (inv b))⁻¹ = comp (comp b (inv p)) (inv a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_paths, cancel', nil_path]

end PathClass

end B0192.PolygonalComplex
