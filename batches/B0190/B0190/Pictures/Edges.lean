module

public import B0190.Pictures.Flow

public import Mathlib.Data.Finset.Max
@[expose] public section

namespace B0190

noncomputable section

open Statements

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a b : List α}

def siteEquiv {n : ℕ} (f : Option (Fin n) → List α) :
    Site f ≃ (i : Option (Fin n)) × Fin (f i).length where
  toFun p := ⟨p.val.1, p.val.2, p.property⟩
  invFun x := ⟨(x.1, x.2.val), x.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance siteFintype {n : ℕ} (f : Option (Fin n) → List α) : Fintype (Site f) :=
  Fintype.ofEquiv _ (siteEquiv f).symm

theorem rule_sides_nonempty (h : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (r : P.Name × Bool) :
    P.input r ≠ [] ∧ P.output r ≠ [] := by
  obtain ⟨r, _ | _⟩ := r
  · exact (h r).symm
  · exact h r

theorem exists_edge_flow (h : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (Δ : Diagram P G a b) :
    ∃ z : Site (P.sourceWord a Δ.rule) → ℕ, (∀ e, 0 < z e) ∧ ∀ v : Fin Δ.cells,
      incidentSum (fun e => e.val.1) z v = incidentSum (fun e => (Δ.edge e).val.1) z v := by
  obtain ⟨d, hd⟩ := Δ.acyclic
  refine exists_positive_flow _ _ d ?_ ?_ hd
  · intro v
    have ho := (rule_sides_nonempty h (Δ.rule v)).2
    exact ⟨⟨(some v, 0), List.length_pos_iff.mpr ho⟩, rfl⟩
  · intro v
    have hi := (rule_sides_nonempty h (Δ.rule v)).1
    let t : Site (P.targetWord b Δ.rule) := ⟨(some v, 0), List.length_pos_iff.mpr hi⟩
    exact ⟨Δ.edge.symm t, by rw [Equiv.apply_symm_apply]⟩

theorem exists_top_edge (h : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (Δ : Diagram P G a b)
    (hc : 0 < Δ.cells) :
    ∃ e : Site (P.sourceWord a Δ.rule), e.val.1 = none ∧ (Δ.edge e).val.1 ≠ none := by
  obtain ⟨d, hd⟩ := Δ.acyclic
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ d
    ⟨⟨0, hc⟩, Finset.mem_univ _⟩
  have hi := (rule_sides_nonempty h (Δ.rule v)).1
  let t : Site (P.targetWord b Δ.rule) := ⟨(some v, 0), List.length_pos_iff.mpr hi⟩
  have he : (Δ.edge (Δ.edge.symm t)).val.1 = some v := by rw [Equiv.apply_symm_apply]
  refine ⟨Δ.edge.symm t, ?_, by rw [he]; simp⟩
  cases hs : (Δ.edge.symm t).val.1 with
  | none => rfl
  | some u => exact (not_lt.mpr (hv u (Finset.mem_univ _)) (hd _ _ _ hs he)).elim

theorem exists_bottom_edge (h : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (Δ : Diagram P G a b)
    (hc : 0 < Δ.cells) :
    ∃ e : Site (P.sourceWord a Δ.rule), e.val.1 ≠ none ∧ (Δ.edge e).val.1 = none := by
  obtain ⟨d, hd⟩ := Δ.acyclic
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ d
    ⟨⟨0, hc⟩, Finset.mem_univ _⟩
  have ho := (rule_sides_nonempty h (Δ.rule v)).2
  let e : Site (P.sourceWord a Δ.rule) := ⟨(some v, 0), List.length_pos_iff.mpr ho⟩
  refine ⟨e, by simp [e], ?_⟩
  cases hs : (Δ.edge e).val.1 with
  | none => rfl
  | some u => exact (not_lt.mpr (hv u (Finset.mem_univ _)) (hd e v u rfl hs)).elim

end

end B0190
