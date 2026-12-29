module

public import B0190.Pictures.DeletionValues

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open FiniteReadings

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} {M N D : ℕ}

theorem EvaluationPath.split {Δ : Diagram P G a a} {d : I → Fin (M + 1) → ℕ}
    {A : ∀ i, Δ.CellTable V d N i} {u : Δ.EdgeValues V} {s t : Auxiliary d} {l k}
    (h : EvaluationPath A u (l ++ k) s t) :
    ∃ r, EvaluationPath A u l s r ∧ EvaluationPath A u k r t := by
  induction l generalizing s with
  | nil => exact ⟨_, .nil _, h⟩
  | cons i l ih =>
    cases h with
    | cons h ht =>
      obtain ⟨r, hr, he⟩ := ih ht
      exact ⟨_, .cons h hr, he⟩

namespace DeletionSites

variable [∀ x, Group (G x)] [Fintype V] {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []} {Δ Γ : E} {i j : Fin Δ.val.cells}
  (e : DeletionSites Δ.val Γ.val i j) {s t : Auxiliary (factorDimension E V N M)}
  {u : Δ.val.EdgeValues (V × Fin N)} {l k : List (Fin Γ.val.cells)}

theorem path (hc : Cancels p u i j) (he : e.Compatible p u)
    (h : EvaluationPath (tables (A := A) (hn := hn) (p := p) Δ) u (l.map e.cell) s t) :
    EvaluationPath (tables (A := A) (hn := hn) (p := p) Γ) (u ∘ e.source) l s t := by
  induction l generalizing s with
  | nil =>
    cases h
    exact .nil _
  | cons v l ih =>
    cases h with
    | cons hi ht =>
      refine .cons ?_ (ih ht)
      erw [applies_iff_transition] at hi ⊢
      refine hi.transport (e.rule v) ?_ (e.input p u hc he v) (e.output u v)
      funext a
      exact Prod.ext (Subtype.ext (congrArg Prod.fst (e.rule v))) rfl

theorem cancel_paths (hp : ∀ x, p ⟨x, 1⟩ = 1) (he : e.Compatible p u)
    (h : EvaluationPath (tables (A := A) (hn := hn) (p := p) Δ) u
      (l.map e.cell ++ i :: j :: k.map e.cell) s t) :
    Cancels p u i j ∧
    EvaluationPath (tables (A := A) (hn := hn) (p := p) Γ) (u ∘ e.source) (l ++ k) s t := by
  obtain ⟨r, hl, hr⟩ := h.split
  cases hr with
  | @cons _ _ _ a _ hi hr =>
    cases hr with
    | @cons _ _ _ b _ hj hk =>
      erw [applies_iff_transition] at hi hj
      have hf : factorIndex E Δ (N := N) i = factorIndex E Δ j := by
        funext x
        exact Prod.ext (Subtype.ext (congrArg Prod.fst e.inverse).symm) rfl
      obtain ⟨hb, hc⟩ := hi.cancel hj e.inverse hf (e.inner_value p u hp)
      subst b
      exact ⟨hc, (e.path hc he hl).append (e.path hc he hk)⟩

theorem solution {R : FiniteReadings E A p hn D} {x y : Fin D}
    (hp : ∀ x, p ⟨x, 1⟩ = 1)
    (hx : ∀ q, (R.boundary.symm x).1.1 q = u (Δ.val.startEquiv q).val)
    (hy : ∀ q, (R.boundary.symm y).1.1 q =
      applyLabel p (Δ.val.label (Δ.val.endEquiv q).val) (u (Δ.val.endEquiv q).val))
    (h : EvaluationPath (tables (A := A) (hn := hn) (p := p) Δ) u
      (l.map e.cell ++ i :: j :: k.map e.cell) (R.boundary.symm x).1.2 (R.boundary.symm y).1.2)
    (hc : (R.boundary.symm y).2.val = (R.boundary.symm x).2.val)
    (he : e.Compatible p u) : R.Solution Γ (l ++ k) x y := by
  obtain ⟨hu, ht⟩ := e.cancel_paths hp he h
  refine ⟨u ∘ e.source, hx, fun q => (hy q).trans ?_, ht, hc⟩
  apply e.target_value p u hu he (Γ.val.endEquiv q).val (Δ.val.endEquiv q).val
  simp [endEquiv]

end DeletionSites

end

end B0190.Statements.Diagram
