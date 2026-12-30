module

public import B0190.Pictures.DeletionPaths

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open CutStep

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} {M N D : ℕ} [Fintype V] [Fintype I] {d : I → Fin (M + 1) → ℕ}
  {Δ : Diagram P G a a} {A : ∀ i, Δ.CellTable V d N i}
  (C : CutPermutations A D) {l : List (Fin Δ.cells)} {S : Finset (Fin Δ.cells)}

namespace CutPermutations

theorem edge_coordinate (hl : Δ.CellOrder S l) (w : Δ.Edge) {j : Fin Δ.cells}
    (hw : (Δ.edge w).val.1 = some j) (hj : j ∉ S) (hs : Δ.IsCut S) :
    ∃ (T : Finset (Fin Δ.cells)) (k : Δ.Frontier T)
      (e : Configurations d (Assignments Δ V T) D ≃ Fin D),
      ∀ (u : Δ.EdgeValues V) (x : Fin D) (q : Auxiliary d),
      (C.state S x).1.1 = Δ.restrictValues u S →
      EvaluationPath A u l (C.state S x).1.2 q → (e.symm x).1.1 k = u w := by
  induction hl with
  | nil => exact (hj (Finset.mem_univ _)).elim
  | @cons S i l hi _ ih =>
    by_cases h : j = i
    · subst j
      have hh : ∀ k, (Δ.edge w).val.1 = some k → k ∉ S := by
        intro k hk
        exact Option.some.inj (hw.symm.trans hk) ▸ hj
      let k : Δ.Frontier S := ⟨w, fun t ht => hi.2 w t ht hw, hh⟩
      exact ⟨S, k, C.index S, fun _ _ _ he _ => congrFun he k⟩
    obtain ⟨T, k, e, he⟩ := ih (by simp [h, hj]) (hs.insert hi)
    refine ⟨T, k, e.trans (C.perm S i), ?_⟩
    intro u x q hx hp
    have hc : Δ.CutStep S i (insert i S) := ⟨hs, hi, rfl⟩
    obtain ⟨F, hf, hF⟩ := C.action hc
    have hh : C.state (insert i S) ((C.perm S i)⁻¹ x) = F (C.state S x) := by
      apply (C.index _).injective
      simp only [state, Equiv.apply_symm_apply, ← hF]
    cases hp with
    | cons ht htl =>
      obtain ⟨h₁, h₂, _⟩ := ht.step hc hf _ hx
      apply he u ((C.perm S i)⁻¹ x) q
      · rw [hh, h₁]
      · rw [hh, h₂]
        exact htl

include C in
theorem boundary_coordinate
    (b : Configurations d (Fin a.length → V) D ≃ Fin D)
    (hl : Δ.CellOrder ∅ l) (w : Δ.Edge) {j : Fin Δ.cells}
    (hw : (Δ.edge w).val.1 = some j) :
    ∃ (T : Finset (Fin Δ.cells)) (k : Δ.Frontier T)
      (e : Configurations d (Assignments Δ V T) D ≃ Fin D),
      ∀ (u : Δ.EdgeValues V) (x : Fin D) (q : Auxiliary d),
      (∀ j, (b.symm x).1.1 j = u (Δ.startEquiv j).val) →
      EvaluationPath A u l (b.symm x).1.2 q → (e.symm x).1.1 k = u w := by
  obtain ⟨T, k, e, he⟩ := C.edge_coordinate hl w hw (by simp) Δ.isCut_empty
  refine ⟨T, k, e.trans (C.start b), ?_⟩
  intro u x q hx hp
  have hh : C.state ∅ ((C.start b)⁻¹ x) =
      (mapConfigurations d D (Δ.initialTuple V)).symm (b.symm x) :=
    Equiv.symm_apply_apply _ _
  apply he u ((C.start b)⁻¹ x) q
  · rw [hh]
    exact (Δ.initialTuple V).symm_apply_eq.mpr (funext hx)
  · rw [hh]
    exact hp

end CutPermutations

end

end B0190.Statements.Diagram
