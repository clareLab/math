module

public import B0196.Pictures.Heterogeneous
public import B0196.Statements.Main

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

variable {α : Type*} {Q : Presentation α} {x z : α} {v : List α} {G : α → Type*}
  {a b c a' b' : List α}

def innerRule (r : Q.Name × Bool) : (wreathPresentation Q x z v).Name × Bool :=
  (.inner r.1, r.2)

def inclusion (Δ : Diagram Q G a b) : Diagram (wreathPresentation Q x z v) G a b where
  cells := Δ.cells
  rule c := innerRule (Δ.rule c)
  edge := Δ.edge
  label := Δ.label
  letter_edge := Δ.letter_edge
  letter_label := Δ.letter_label
  acyclic := Δ.acyclic

theorem inclusion_cells (Δ : Diagram Q G a b) :
    (inclusion (x := x) (z := z) (v := v) Δ).cells = Δ.cells := rfl

theorem inclusion_rule (Δ : Diagram Q G a b) (i : Fin Δ.cells) :
    (inclusion (x := x) (z := z) (v := v) Δ).rule i = innerRule (Δ.rule i) :=
  rfl

variable [∀ s, Group (G s)]

theorem incidence_inclusion (Δ : Diagram Q G a b) (u w : Fin Δ.cells → Colours G)
    (X Y : Colours G) :
    (inclusion (x := x) (z := z) (v := v) Δ).Incidence u w X Y ↔ Δ.Incidence u w X Y :=
  Iff.rfl

theorem HEquivalent.inclusion {Δ : Diagram Q G a b} {Γ : Diagram Q G a' b'}
    (h : HEquivalent Δ Γ) :
    HEquivalent (inclusion (x := x) (z := z) (v := v) Δ)
      (inclusion (x := x) (z := z) (v := v) Γ) := by
  obtain ⟨ha, hb, e, he, hw⟩ := h
  exact ⟨ha, hb, e, fun i => congrArg innerRule (he i), hw⟩

theorem Equivalent.inclusion {Δ Γ : Diagram Q G a b} (h : Δ.Equivalent Γ) :
    (inclusion (x := x) (z := z) (v := v) Δ).Equivalent
      (inclusion (x := x) (z := z) (v := v) Γ) :=
  (HEquivalent.inclusion (Equivalent.hEquivalent h)).equivalent

theorem Contracts.inclusion {Δ Γ : Diagram Q G a b} (h : Δ.Contracts Γ) :
    (inclusion (x := x) (z := z) (v := v) Δ).Contracts
      (inclusion (x := x) (z := z) (v := v) Γ) := by
  obtain ⟨i, j, e, h1, h2, h3, h4, h5⟩ := h
  exact ⟨i, j, e, congrArg innerRule h1, h2, h3, fun c => congrArg innerRule (h4 c), h5⟩

theorem Reduces.inclusion {Δ Γ : Diagram Q G a b} (h : Δ.Reduces Γ) :
    (inclusion (x := x) (z := z) (v := v) Δ).Reduces
      (inclusion (x := x) (z := z) (v := v) Γ) := by
  induction h with
  | iso h => exact .iso (Equivalent.inclusion h)
  | delete h => exact .delete (Contracts.inclusion h)
  | trans _ _ h k => exact h.trans k

theorem inclusion_comp (Δ : Diagram Q G a b) (Γ : Diagram Q G b c) :
    (inclusion (x := x) (z := z) (v := v) (Δ.comp Γ)).Equivalent
      ((inclusion (x := x) (z := z) (v := v) Δ).comp (inclusion Γ)) := by
  refine ⟨Equiv.refl _, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      exact (comp_rule_castAdd (inclusion (x := x) (z := z) (v := v) Δ) (inclusion Γ) i).trans
        (congrArg innerRule (comp_rule_castAdd Δ Γ i)).symm
    | right i =>
      exact (comp_rule_natAdd (inclusion (x := x) (z := z) (v := v) Δ) (inclusion Γ) i).trans
        (congrArg innerRule (comp_rule_natAdd Δ Γ i)).symm
  · intro u w X Y
    rw [incidence_comp]
    exact (incidence_comp Δ Γ u w X Y).symm

theorem inclusion_identity (a : List α) :
    (inclusion (x := x) (z := z) (v := v) (identity Q G a)).Equivalent
      (identity (wreathPresentation Q x z v) G a) := by
  refine ⟨Equiv.refl _, fun i => Fin.elim0 i, fun u w X Y => ?_⟩
  rw [incidence_identity]
  exact (incidence_identity (P := Q) (G := G) (a := a) _ _ X Y).symm

theorem Readable.inclusion {g : Geometry} {Δ : Diagram Q G a b} (h : Δ.Readable g) :
    (inclusion (x := x) (z := z) (v := v) Δ).Readable g := by
  induction h with
  | permutation Δ σ hp hg => exact .permutation _ σ hp hg
  | elementary Δ he =>
    obtain ⟨p, s, r, h1, h2, h3, h4, h5, h6⟩ := he
    exact .elementary _ ⟨p, s, (.inner r.1, r.2), h1, h2, h3,
      fun c => congrArg innerRule (h4 c), h5, h6⟩
  | composite Δ₁ Δ₂ Δ _ _ hc ih₁ ih₂ =>
    obtain ⟨e, h1, h2, h3, h4⟩ := hc
    exact .composite _ _ _ ih₁ ih₂ ⟨e, fun i => congrArg innerRule (h1 i),
      fun i => congrArg innerRule (h2 i), h3, h4⟩

theorem inclusion_elementary (p s : List α) (r : Q.Name × Bool) :
    (inclusion (x := x) (z := z) (v := v) (elementary p s Q G r)).Equivalent
      (elementary p s (wreathPresentation Q x z v) G (innerRule r)) := by
  refine ⟨Equiv.refl _, fun i => rfl, fun u w X Y => ?_⟩
  refine (incidence_elementary_iff _ _ _ _ _ _ _).trans ?_
  exact (incidence_elementary_iff (P := Q) (G := G) p s r _ _ X Y).symm

end

end B0196
