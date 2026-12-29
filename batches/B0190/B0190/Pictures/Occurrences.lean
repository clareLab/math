module

public import B0190.Pictures.Patterns
public import B0190.Pictures.Action

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {α V : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} (L : Diagram P G a a)

abbrev Occurrence (r : P.Name) := {i : Fin L.cells // (L.rule i).1 = r}

def sidePattern (r : P.Name) (b : Bool) (i : L.Occurrence r) : Set (ℕ × L.EdgeColour) :=
  if (L.rule i).2 = b then L.terminalPattern (some i) else L.initialPattern (some i)

theorem sidePattern_injective
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    (r : P.Name) (b : Bool) : Function.Injective (L.sidePattern r b) := by
  intro i j he
  have hr : (L.rule j).1 = (L.rule i).1 := j.property.trans i.property.symm
  have hs := (pattern_separation hn h).2
  unfold sidePattern at he
  split at he <;> split at he
  · exact Subtype.ext (L.terminalPattern_injective hn he)
  · apply False.elim
    apply hs j i _ he.symm.subset
    exact Prod.ext hr.symm (by cases b <;> simp_all)
  · apply False.elim
    apply hs i j _ he.subset
    exact Prod.ext hr (by cases b <;> simp_all)
  · exact Subtype.ext (L.initialPattern_injective hn he)

def row {n : ℕ} (x : Values n V) (o : Option (Fin n)) (m : ℕ) : Fin m → V := fun i => x o i

def colours {n : ℕ} (c : V → L.EdgeColour) (x : Fin n → V) : Set (ℕ × L.EdgeColour) :=
  Set.range fun i => (i.val, c (x i))

structure Coloured (c : V → L.EdgeColour) (u v : Values L.cells V) : Prop where
  source : ∀ o, L.colours c (row u o (P.sourceWord a L.rule o).length) = L.initialPattern o
  target : ∀ o, L.colours c (row v o (P.targetWord a L.rule o).length) = L.terminalPattern o

def sideRow (u v : Values L.cells V) (r : P.Name) (b : Bool) (i : L.Occurrence r) :
    Fin (P.input (r, b)).length → V :=
  row (if (L.rule i).2 = b then v else u) (some i) _

variable {L} {c : V → L.EdgeColour} {u v : Values L.cells V}

theorem Coloured.side (hc : L.Coloured c u v) (r : P.Name) (b : Bool) (i : L.Occurrence r) :
    L.colours c (L.sideRow u v r b i) = L.sidePattern r b i := by
  unfold sidePattern sideRow
  by_cases hb : (L.rule i).2 = b
  · rw [ite_eq_left hb, ite_eq_left hb]
    have he : L.rule i = (r, b) := Prod.ext i.property hb
    rw [← he]
    exact hc.target (some i)
  · rw [ite_eq_right hb, ite_eq_right hb]
    have he : P.output (L.rule i) = P.input (r, b) := by
      unfold Presentation.input Presentation.output
      rw [i.property]
      cases b <;> cases hs : (L.rule i).2 <;> simp_all
    rw [← he]
    exact hc.source (some i)

theorem Coloured.injective (hc : L.Coloured c u v)
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    (r : P.Name) (b : Bool) : Function.Injective (L.sideRow u v r b) := by
  intro i j he
  apply L.sidePattern_injective hn h r b
  rw [← hc.side, ← hc.side, he]

theorem Coloured.boundary (hc : L.Coloured c u v)
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L) :
    row u none a.length ≠ row v none a.length := by
  intro he
  apply (pattern_separation hn h).1
  rw [← hc.source, ← hc.target]
  change L.colours c (row u none a.length) ⊆ L.colours c (row v none a.length)
  rw [he]

end

end B0190.Statements.Diagram
