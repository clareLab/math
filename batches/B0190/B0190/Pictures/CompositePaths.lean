module

public import B0190.Pictures.CompositeInputs
public import B0190.Pictures.IsomorphismEstimate

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical
open FiniteReadings

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} {M N D : ℕ}

theorem EvaluationPath.append {Δ : Diagram P G a a} {d : I → Fin (M + 1) → ℕ}
    {A : ∀ i, Δ.CellTable V d N i} {u : Δ.EdgeValues V} {s t r : Auxiliary d} {l k}
    (h : EvaluationPath A u l s t) (h' : EvaluationPath A u k t r) :
    EvaluationPath A u (l ++ k) s r := by
  induction h with
  | nil => exact h'
  | cons hi _ ih => exact .cons hi (ih h')

namespace CompositeSites

variable [∀ x, Group (G x)] [Fintype V] {E : Finset (Diagram P G a a)}
  {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  {Δ Γ Θ : E} (e : CompositeSites Δ.val Γ.val Θ.val)
  {l : List (Fin Δ.val.cells)} {k : List (Fin Γ.val.cells)}
  {s t : Auxiliary (factorDimension E V N M)}
  {u : Δ.val.EdgeValues (V × Fin N)} {v : Γ.val.EdgeValues (V × Fin N)}

theorem first_path (v : Γ.val.EdgeValues (V × Fin N))
    (h : EvaluationPath (tables (A := A) (hn := hn) (p := p) Δ) u l s t) :
    EvaluationPath (tables (A := A) (hn := hn) (p := p) Θ) (e.join u v) (l.map e.first) s t := by
  induction h with
  | nil => exact .nil _
  | @cons i l s t r hi _ ih =>
    refine .cons ?_ ih
    erw [applies_iff_transition] at hi ⊢
    refine hi.transport (e.left i).symm ?_ (e.first_input p u v i) (e.join_first u v i)
    funext j
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (e.left i).symm)) rfl

theorem second_path {m : Fin a.length → V × Fin N}
    (hs : e.RespectsSeam p m)
    (hu : ∀ j, m j = applyLabel p (Δ.val.label (Δ.val.endEquiv j).val) (u (Δ.val.endEquiv j).val))
    (hv : ∀ j, m j = v (Γ.val.startEquiv j).val)
    (h : EvaluationPath (tables (A := A) (hn := hn) (p := p) Γ) v k s t) :
    EvaluationPath (tables (A := A) (hn := hn) (p := p) Θ) (e.join u v) (k.map e.second) s t := by
  induction h with
  | nil => exact .nil _
  | @cons i l s t r hi _ ih =>
    refine .cons ?_ ih
    erw [applies_iff_transition] at hi ⊢
    refine hi.transport (e.right i).symm ?_ (e.second_input p hs hu hv i) (e.join_second u v i)
    funext j
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (e.right i).symm)) rfl

theorem solution {R : FiniteReadings E A p hn D} {x y z : Fin D}
    (hs : e.RespectsSeam p (R.boundary.symm y).1.1)
    (hu : R.Solution Δ l x y) (hv : R.Solution Γ k y z) :
    R.Solution Θ (l.map e.first ++ k.map e.second) x z := by
  obtain ⟨u, h₁, h₂, hp, hc⟩ := hu
  obtain ⟨v, h₃, h₄, hq, hd⟩ := hv
  refine ⟨e.join u v, fun j => (h₁ j).trans (e.join_top u v j).symm,
    fun j => (h₄ j).trans (e.bottom p hs h₂ h₃ j), ?_, hd.trans hc⟩
  exact (e.first_path v hp).append (e.second_path hs h₂ h₃ hq)

end CompositeSites

end

end B0190.Statements.Diagram
