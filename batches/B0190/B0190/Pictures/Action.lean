module

public import B0190.Pictures.Dipole
public import B0190.Pictures.Composition

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram.Interpretation

variable {α V : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c : List α} (M : Interpretation P G V) [Inhabited V]

variable {m n l : ℕ}

def joinValues (e : Fin m ⊕ Fin n ≃ Fin l) (x : ℕ → V)
    (u : Values m V) (v : Values n V) : Values l V
  | none => x
  | some i => Sum.elim (fun j => u (some j)) (fun j => v (some j)) (e.symm i)

omit [Inhabited V] in
theorem joinValues_left (e : Fin m ⊕ Fin n ≃ Fin l) (u : Values m V) (v : Values n V)
    (o : Option (Fin m)) :
    joinValues e (u none) u v (o.map (e ∘ .inl)) = u o := by
  cases o <;> simp [joinValues]

omit [Inhabited V] in
theorem joinValues_right (e : Fin m ⊕ Fin n ≃ Fin l) (u : Values m V) (v : Values n V)
    (o : Option (Fin n)) :
    joinValues e (v none) u v (o.map (e ∘ .inr)) = v o := by
  cases o <;> simp [joinValues]

theorem evaluate_composite {Δ : Diagram P G a b} {Γ : Diagram P G b c}
    {Θ : Diagram P G a c} (h : Δ.IsComposite Γ Θ) :
    M.evaluate Θ = (M.evaluate Δ).trans (M.evaluate Γ) := by
  obtain ⟨e, he, he', ha, hb⟩ := h
  let d : Gluing Δ Γ := ⟨Θ.cells, e, Θ.rule, he, he'⟩
  apply Equiv.ext
  intro x
  apply M.evaluate_eq
  obtain ⟨u, v, hu, hv, hl, hc⟩ := M.evaluates Δ x
  obtain ⟨u', v', hu', hv', hl', hc'⟩ := M.evaluates Γ (M.evaluate Δ x)
  refine ⟨joinValues e (u none) u u', joinValues e (v' none) v v', hu, hv', ?_, ?_⟩
  · intro s
    obtain ⟨t | p, ht⟩ := d.source.surjective s
    · have hs : s.val = (t.val.1.map (e ∘ .inl), t.val.2) :=
        congrArg Subtype.val ht.symm
      obtain ⟨h₁, h₂⟩ := ha t s hs
      rw [hs, joinValues_left, Function.comp_apply]
      rcases (Δ.edge t).cases_boundary_cell with ⟨i, hi⟩ | ⟨i, hi⟩
      · let r := Site.boundary (P.sourceWord b Γ.rule) i
        obtain ⟨hw, z, p, q, hp, hq, hz⟩ := h₂ (by rw [hi]; rfl) r (by rw [hi]; rfl)
        rw [hw, joinValues_right, hz, M.edgeMap_mul, ← hp, ← hq]
        have hh := hl t
        rw [hi] at hh
        have hseam : u' r.val.1 r.val.2 = M.edgeMap (Δ.label t) (u t.val.1 t.val.2) :=
          (hu' i).trans ((hv i).symm.trans hh)
        rw [← hseam]
        exact hl' r
      · obtain ⟨hw, hz⟩ := h₁ (by rw [hi]; rfl)
        rw [hw, hz, hi]
        change joinValues e (v' none) v v' (some (e (.inl i.1))) i.2 = _
        simp only [joinValues, Equiv.symm_apply_apply, Sum.elim_inl]
        have hh := hl t
        rw [hi] at hh
        exact hh
    · have hs : s.val = (some (e (.inr p.1)), p.2.val) :=
        congrArg Subtype.val ht.symm
      obtain ⟨hw, hz⟩ := hb (Site.cell p) s p.1 rfl hs
      rw [hw, Function.comp_apply, hz, hs, joinValues_right]
      simp only [joinValues, Equiv.symm_apply_apply, Sum.elim_inr]
      exact hl' (Site.cell p)
  · intro i
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · simp only [Presentation.sourceWord, he, Function.comp_apply, joinValues,
        Equiv.symm_apply_apply, Sum.elim_inl]
      exact hc j
    · simp only [Presentation.sourceWord, he', Function.comp_apply, joinValues,
        Equiv.symm_apply_apply, Sum.elim_inr]
      exact hc' j

def generatorAction (Δ : Diagram P G a a) : Equiv.Perm (Fin a.length → V) :=
  (M.evaluate Δ).symm

theorem lift_eq_one (r : FreeGroup (Diagram P G a a)) (hr : r ∈ diagramRelations P G a) :
    FreeGroup.lift M.generatorAction r = 1 := by
  rcases hr with ⟨Δ, Γ, h, rfl⟩ | ⟨Δ, Γ, Θ, h, rfl⟩
  · have he : M.evaluate Δ = M.evaluate Γ :=
      h.elim M.evaluate_isomorphic (fun hd => (M.evaluate_deletion hd).symm)
    simp [generatorAction, he]
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, generatorAction,
      M.evaluate_composite h]
    exact mul_inv_cancel _

def diagramAction (a : List α) : DiagramGroup P G a →* Equiv.Perm (Fin a.length → V) :=
  PresentedGroup.toGroup (f := M.generatorAction) M.lift_eq_one

theorem diagramAction_of (Δ : Diagram P G a a) :
    M.diagramAction a (PresentedGroup.of Δ) = (M.evaluate Δ).symm :=
  PresentedGroup.toGroup.of _

end Diagram.Interpretation

end

end B0190.Statements
