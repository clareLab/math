module

public import B0190.Pictures.Relabelling
public import B0190.Pictures.EdgeActions

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical

variable {α : Type*} {P : Presentation α} {G : α → Type*}
  [∀ x, Group (G x)] {a : List α} {L : Diagram P G a a} {g : Geometry}

theorem exists_finite_labels (h : IsReducedLoop g L)
    (hs : ∀ c x, ReachableWord P g a c → x ∈ c → IsLocallyEmbeddableInFiniteGroups (G x))
    (T : Finset ((x : α) × G x)) :
    ∃ (H : α → Type) (_ : ∀ x, Group (H x)) (_ : ∀ x, Finite (H x))
      (f : ∀ x, G x → H x), PreservesProducts T f ∧
        ∀ s, f (L.label s).1 (L.label s).2 = 1 ↔ (L.label s).2 = 1 := by
  let S := T ∪ L.labels
  let F (x : α) := insert (1 : G x) (S.preimage (Sigma.mk x)
    (fun _ _ _ _ he => eq_of_heq (Sigma.mk.inj he).2))
  have mem (x : α) (y : G x) (hy : ⟨x, y⟩ ∈ S) : y ∈ F x :=
    Finset.mem_insert_of_mem (Finset.mem_preimage.mpr hy)
  have aux (x) : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : G x → Q),
      IsPartialHom (F x) f ∧ (IsLocallyEmbeddableInFiniteGroups (G x) → Set.InjOn f (F x)) := by
    by_cases hx : IsLocallyEmbeddableInFiniteGroups (G x)
    · obtain ⟨Q, hQ, hfin, f, h1, hm, hi⟩ := hx (F x)
      exact ⟨Q, hQ, hfin, f, ⟨h1, hm⟩, fun _ => hi⟩
    · exact ⟨Unit, inferInstance, inferInstance, fun _ => 1,
        ⟨rfl, by simp⟩, fun hi => (hx hi).elim⟩
  choose H hH hfin f hf hi using aux
  refine ⟨H, hH, hfin, f, ⟨fun x => (hf x).1, fun x y z hy hz =>
    (hf x).2 y (mem x y (Finset.mem_union_left _ hy)) z (mem x z (Finset.mem_union_left _ hz))⟩,
    fun s => ?_⟩
  have hh : IsLocallyEmbeddableInFiniteGroups (G (L.label s).1) := by
    rw [L.letter_label]
    obtain ⟨c, hc, hx⟩ := h.1 s
    exact hs c _ hc hx
  have hm := mem _ _ (Finset.mem_union_right T (L.mem_labels s))
  rw [← (hf (L.label s).1).1]
  exact ⟨hi _ hh hm (Finset.mem_insert_self _ _), congrArg _⟩

theorem exists_finite_action_relabel (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (h : IsReducedLoop g L) (hl : ∀ r, (P.lhs r).length = (P.rhs r).length)
    {H : α → Type} [∀ x, Group (H x)] [∀ x, Finite (H x)]
    (f : ∀ x, G x → H x)
    (hf : ∀ s, f (L.label s).1 (L.label s).2 = 1 ↔ (L.label s).2 = 1) :
    ∃ (V : Type) (_ : Finite V) (_ : Inhabited V) (M : Interpretation P H V),
      M.diagramAction a (PresentedGroup.of (L.relabel f)) ≠ 1 := by
  let D := L.relabel f
  let V := Σ s : L.Edge, H (L.label s).1
  have hw : Nonempty L.Edge := by
    by_contra he
    exact (pattern_separation hn h).1 fun z _ => (he ⟨z.2.1⟩).elim
  let : Inhabited V := ⟨⟨Classical.choice hw, 1⟩⟩
  let ρ : ∀ i, H i →* Equiv.Perm V :=
    edgeAction (L := D) fun s => MonoidHom.id (H (D.label s).1)
  let c : V → L.EdgeColour := fun z => (z.1, decide (z.2 ≠ 1))
  let x : L.Edge → V := fun s => ⟨s, 1⟩
  let y : L.Edge → V := fun s => ⟨s, (f (L.label s).1 (L.label s).2)⁻¹⟩
  let u := extendSites x
  let v := extendSites (y ∘ L.edge.symm)
  have hc : L.Coloured c u v := by
    refine ⟨source_colours c x (by simp [x, c]), target_colours c y ?_⟩
    intro s
    simp [y, c, hf]
  choose t ht using hc.tables hn h hl
  let M : Interpretation P H V := ⟨t, ρ⟩
  have he : M.Evaluates D (row u none a.length) (row v none a.length) := by
    refine ⟨u, v, fun _ => rfl, fun _ => rfl, ?_, agrees_of_tables (V := V) (L := D) M ht⟩
    intro s
    change L.Edge at s
    change extendSites (y ∘ L.edge.symm) (L.edge s).val.1 (L.edge s).val.2 =
      (ρ (D.label s).1 (D.label s).2).symm (extendSites x s.val.1 s.val.2)
    rw [extendSites_apply, extendSites_apply, Function.comp_apply, Equiv.symm_apply_apply]
    exact (edgeAction_symm (L := D) (fun i => MonoidHom.id (H (D.label i).1)) s).symm
  refine ⟨V, inferInstance, inferInstance, M, ?_⟩
  rw [M.diagramAction_of]
  intro hh
  have hi : M.evaluate D = Equiv.refl _ := congrArg Equiv.symm hh
  have hv := M.evaluate_eq he
  rw [hi] at hv
  exact hc.boundary hn h hv

end

end B0190.Statements.Diagram
