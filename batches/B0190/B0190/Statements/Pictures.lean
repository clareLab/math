module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Data.List.Rotate

@[expose] public section

namespace B0190.Statements

noncomputable section

universe u v

structure Presentation (α : Type u) : Type (u + 1) where
  Name : Type u
  lhs : Name → List α
  rhs : Name → List α

inductive Geometry : Type
  | braided
  | annular
  | planar

namespace Presentation

variable {α : Type u} (P : Presentation α)

def input (r : P.Name × Bool) : List α :=
  if r.2 then P.lhs r.1 else P.rhs r.1

def output (r : P.Name × Bool) : List α :=
  if r.2 then P.rhs r.1 else P.lhs r.1

def sourceWord (a : List α) {n : ℕ} (rule : Fin n → P.Name × Bool) : Option (Fin n) → List α
  | none => a
  | some c => P.output (rule c)

def targetWord (b : List α) {n : ℕ} (rule : Fin n → P.Name × Bool) : Option (Fin n) → List α
  | none => b
  | some c => P.input (rule c)

end Presentation

abbrev Site {α : Type u} {n : ℕ} (f : Option (Fin n) → List α) : Type :=
  {p : Option (Fin n) × ℕ // p.2 < (f p.1).length}

def Site.letter {α : Type u} {n : ℕ} {f : Option (Fin n) → List α} (p : Site f) : α :=
  (f p.1.1)[p.1.2]'p.2

structure Diagram {α : Type u} (P : Presentation α) (G : α → Type v) (a b : List α) :
    Type (max u v) where
  cells : ℕ
  rule : Fin cells → P.Name × Bool
  edge : Site (P.sourceWord a rule) ≃ Site (P.targetWord b rule)
  label : Site (P.sourceWord a rule) → (x : α) × G x
  letter_edge : ∀ s, (edge s).letter = s.letter
  letter_label : ∀ s, (label s).1 = s.letter
  acyclic : ∃ h : Fin cells → ℕ, ∀ (s : Site (P.sourceWord a rule)) (c c' : Fin cells),
    s.1.1 = some c → (edge s).1.1 = some c' → h c < h c'

namespace Diagram

variable {α : Type u} {P : Presentation α} {G : α → Type v} [∀ x, Group (G x)]

def Isomorphic {a b : List α} (Δ Δ' : Diagram P G a b) : Prop :=
  ∃ e : Fin Δ.cells ≃ Fin Δ'.cells, (∀ c, Δ'.rule (e c) = Δ.rule c) ∧
    ∀ (s : Site (P.sourceWord a Δ.rule)) (s' : Site (P.sourceWord a Δ'.rule)),
      s'.1 = (s.1.1.map e, s.1.2) →
        (Δ'.edge s').1 = ((Δ.edge s).1.1.map e, (Δ.edge s).1.2) ∧ Δ'.label s' = Δ.label s

def IsComposite {a b c : List α} (Δ₁ : Diagram P G a b) (Δ₂ : Diagram P G b c)
    (Δ : Diagram P G a c) : Prop :=
  ∃ e : Fin Δ₁.cells ⊕ Fin Δ₂.cells ≃ Fin Δ.cells,
    (∀ i, Δ.rule (e (.inl i)) = Δ₁.rule i) ∧ (∀ i, Δ.rule (e (.inr i)) = Δ₂.rule i) ∧
    (∀ (s₁ : Site (P.sourceWord a Δ₁.rule)) (s : Site (P.sourceWord a Δ.rule)),
      s.1 = (s₁.1.1.map (e ∘ .inl), s₁.1.2) →
        ((Δ₁.edge s₁).1.1.isSome →
          (Δ.edge s).1 = ((Δ₁.edge s₁).1.1.map (e ∘ .inl), (Δ₁.edge s₁).1.2) ∧
            Δ.label s = Δ₁.label s₁) ∧
        ((Δ₁.edge s₁).1.1 = none → ∀ t : Site (P.sourceWord b Δ₂.rule),
          t.1 = (none, (Δ₁.edge s₁).1.2) →
            (Δ.edge s).1 = ((Δ₂.edge t).1.1.map (e ∘ .inr), (Δ₂.edge t).1.2) ∧
            ∃ (x : α) (g h : G x), Δ₁.label s₁ = ⟨x, g⟩ ∧ Δ₂.label t = ⟨x, h⟩ ∧
              Δ.label s = ⟨x, g * h⟩)) ∧
    ∀ (s₂ : Site (P.sourceWord b Δ₂.rule)) (s : Site (P.sourceWord a Δ.rule)) (i : Fin Δ₂.cells),
      s₂.1.1 = some i → s.1 = (some (e (.inr i)), s₂.1.2) →
        (Δ.edge s).1 = ((Δ₂.edge s₂).1.1.map (e ∘ .inr), (Δ₂.edge s₂).1.2) ∧
          Δ.label s = Δ₂.label s₂

def IsDipoleDeletion {a b : List α} (Δ Δ' : Diagram P G a b) : Prop :=
  ∃ (c₁ c₂ : Fin Δ.cells) (e : Fin Δ'.cells → Fin Δ.cells),
    Δ.rule c₂ = ((Δ.rule c₁).1, !(Δ.rule c₁).2) ∧
    (∀ s : Site (P.sourceWord a Δ.rule), s.1.1 = some c₁ →
      (Δ.edge s).1 = (some c₂, s.1.2) ∧ (Δ.label s).2 = 1) ∧
    Function.Injective e ∧ (∀ c, (c ≠ c₁ ∧ c ≠ c₂) ↔ c ∈ Set.range e) ∧
    (∀ c, Δ.rule (e c) = Δ'.rule c) ∧
    ∀ (s' : Site (P.sourceWord a Δ'.rule)) (s : Site (P.sourceWord a Δ.rule)),
      s.1 = (s'.1.1.map e, s'.1.2) →
        ((Δ.edge s).1.1 ≠ some c₁ →
          (Δ.edge s).1 = ((Δ'.edge s').1.1.map e, (Δ'.edge s').1.2) ∧ Δ'.label s' = Δ.label s) ∧
        ((Δ.edge s).1.1 = some c₁ → ∀ t : Site (P.sourceWord a Δ.rule),
          t.1 = (some c₂, (Δ.edge s).1.2) →
            (Δ.edge t).1 = ((Δ'.edge s').1.1.map e, (Δ'.edge s').1.2) ∧
            ∃ (x : α) (g h : G x), Δ.label s = ⟨x, g⟩ ∧ Δ.label t = ⟨x, h⟩ ∧
              Δ'.label s' = ⟨x, g * h⟩)

def IsPermutation {a b : List α} (Δ : Diagram P G a b) (σ : ℕ → ℕ) : Prop :=
  Δ.cells = 0 ∧ ∀ s, (Δ.edge s).1 = (none, σ s.1.2)

def IsElementary {a b : List α} (Δ : Diagram P G a b) : Prop :=
  ∃ (x y : List α) (r : P.Name × Bool), a = x ++ P.input r ++ y ∧ b = x ++ P.output r ++ y ∧
    Δ.cells = 1 ∧ (∀ c, Δ.rule c = r) ∧ (∀ s, (Δ.label s).2 = 1) ∧
    ∀ s : Site (P.sourceWord a Δ.rule),
      (s.1.1 = none → s.1.2 < x.length → (Δ.edge s).1 = (none, s.1.2)) ∧
      (s.1.1 = none → x.length ≤ s.1.2 → s.1.2 < x.length + (P.input r).length →
        (Δ.edge s).1.1.isSome ∧ (Δ.edge s).1.2 = s.1.2 - x.length) ∧
      (s.1.1 = none → x.length + (P.input r).length ≤ s.1.2 →
        (Δ.edge s).1 = (none, s.1.2 - (P.input r).length + (P.output r).length)) ∧
      (s.1.1.isSome → (Δ.edge s).1 = (none, x.length + s.1.2))

end Diagram

def Geometry.Allows : Geometry → ℕ → (ℕ → ℕ) → Prop
  | .braided, _, _ => True
  | .annular, m, σ => ∃ k, ∀ i < m, σ i = (i + k) % m
  | .planar, m, σ => ∀ i < m, σ i = i

def Geometry.Rearranges {α : Type u} : Geometry → List α → List α → Prop
  | .braided, c, c' => c.Perm c'
  | .annular, c, c' => ∃ k, c' = c.rotate k
  | .planar, c, c' => c' = c

inductive ReachableWord {α : Type u} (P : Presentation α) (b : Geometry) :
    List α → List α → Prop
  | refl (a : List α) : ReachableWord P b a a
  | step {a : List α} (x y : List α) (r : P.Name × Bool) :
      ReachableWord P b a (x ++ P.input r ++ y) → ReachableWord P b a (x ++ P.output r ++ y)
  | rearrange {a c c' : List α} : ReachableWord P b a c → b.Rearranges c c' →
      ReachableWord P b a c'

inductive Diagram.Readable {α : Type u} {P : Presentation α} {G : α → Type v}
    [∀ x, Group (G x)] (b : Geometry) : {a c : List α} → Diagram P G a c → Prop
  | permutation {a c : List α} (Δ : Diagram P G a c) (σ : ℕ → ℕ) :
      Δ.IsPermutation σ → b.Allows a.length σ → Diagram.Readable b Δ
  | elementary {a c : List α} (Δ : Diagram P G a c) : Δ.IsElementary → Diagram.Readable b Δ
  | composite {a c d : List α} (Δ₁ : Diagram P G a c) (Δ₂ : Diagram P G c d)
      (Δ : Diagram P G a d) : Diagram.Readable b Δ₁ → Diagram.Readable b Δ₂ →
      Diagram.IsComposite Δ₁ Δ₂ Δ → Diagram.Readable b Δ

def diagramRelations {α : Type u} (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (w : List α) : Set (FreeGroup (Diagram P G w w)) :=
  {r | ∃ Δ Δ' : Diagram P G w w, (Δ.Isomorphic Δ' ∨ Δ.IsDipoleDeletion Δ') ∧
      r = FreeGroup.of Δ * (FreeGroup.of Δ')⁻¹} ∪
  {r | ∃ Δ₁ Δ₂ Δ : Diagram P G w w, Diagram.IsComposite Δ₁ Δ₂ Δ ∧
      r = FreeGroup.of Δ₁ * FreeGroup.of Δ₂ * (FreeGroup.of Δ)⁻¹}

abbrev DiagramGroup {α : Type u} (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (w : List α) : Type (max u v) :=
  PresentedGroup (diagramRelations P G w)

def pictureProduct {α : Type u} (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (b : Geometry) (w : List α) : Subgroup (DiagramGroup P G w) :=
  Subgroup.closure {g | ∃ Δ : Diagram P G w w, Δ.Readable b ∧ g = PresentedGroup.of Δ}

end

end B0190.Statements
