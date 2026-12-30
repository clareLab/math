module

public import B0190.Pictures.Occurrences
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

theorem exists_equiv_of_injective {ι X Y : Type*} [Finite X] (e : X ≃ Y)
    (f : ι → X) (g : ι → Y) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ t : X ≃ Y, ∀ i, t (f i) = g i := by
  classical
  let k := e.symm ∘ g
  let a := Equiv.ofInjective f hf
  let b := Equiv.ofInjective k (e.symm.injective.comp hg)
  let d := a.symm.trans b
  refine ⟨d.extendSubtype.trans e, fun i => ?_⟩
  have hi : f i ∈ Set.range f := ⟨i, rfl⟩
  rw [Equiv.trans_apply, Equiv.extendSubtype_apply_of_mem d _ hi]
  change e (b (a.symm (a i))).val = _
  rw [Equiv.symm_apply_apply]
  exact e.apply_symm_apply _

variable {α V : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} {g : Geometry} {L : Diagram P G a a} {c : V → L.EdgeColour}
  {u v : Values L.cells V}

theorem Coloured.tables [Finite V] (hc : L.Coloured c u v)
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    (hl : ∀ r, (P.lhs r).length = (P.rhs r).length) (r : P.Name) :
    ∃ t : (Fin (P.lhs r).length → V) ≃ (Fin (P.rhs r).length → V),
      ∀ i : L.Occurrence r, t (L.sideRow u v r true i) = L.sideRow u v r false i := by
  exact exists_equiv_of_injective (Equiv.arrowCongr (finCongr (hl r)) (Equiv.refl V))
    _ _ (hc.injective hn h r true) (hc.injective hn h r false)

theorem agrees_of_tables [Inhabited V] (M : Interpretation P G V)
    (ht : ∀ r (i : L.Occurrence r),
      M.table r (L.sideRow u v r true i) = L.sideRow u v r false i) (j : Fin L.cells) :
    Agrees (P.output (L.rule j)).length (u (some j))
      (M.ruleMap (L.rule j) (v (some j))) := by
  suffices hh : M.step (L.rule j) (row v (some j) _) = row u (some j) _ by
    intro n hn
    rw [← Fin.val_mk hn, M.ruleMap_apply]
    exact (congrFun hh ⟨n, hn⟩).symm
  cases he : L.rule j with
  | mk r d =>
    have h := ht r ⟨j, congrArg Prod.fst he⟩
    cases d
    · simp only [sideRow, he, Bool.false_eq_true, ↓reduceIte] at h
      exact (M.table r).symm_apply_eq.mpr h.symm
    · simp only [sideRow, he, Bool.true_eq_false, ↓reduceIte] at h
      exact h

theorem Coloured.exists_action [Inhabited V] [Finite V] (hc : L.Coloured c u v)
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) (h : IsReducedLoop g L)
    (hl : ∀ r, (P.lhs r).length = (P.rhs r).length)
    (ρ : ∀ x, G x →* Equiv.Perm V)
    (hw : ∀ s, v (L.edge s).val.1 (L.edge s).val.2 =
      (ρ (L.label s).1 (L.label s).2).symm (u s.val.1 s.val.2)) :
    ∃ M : Interpretation P G V, M.action = ρ ∧
      M.diagramAction a (PresentedGroup.of L) ≠ 1 := by
  choose t ht using hc.tables hn h hl
  let M : Interpretation P G V := ⟨t, ρ⟩
  refine ⟨M, rfl, ?_⟩
  have he : M.Evaluates L (row u none a.length) (row v none a.length) :=
    ⟨u, v, fun _ => rfl, fun _ => rfl, hw, agrees_of_tables M ht⟩
  rw [M.diagramAction_of]
  intro hh
  have hi : M.evaluate L = Equiv.refl _ := congrArg Equiv.symm hh
  have hv := M.evaluate_eq he
  rw [hi] at hv
  exact hc.boundary hn h hv

end

end B0190.Statements.Diagram
