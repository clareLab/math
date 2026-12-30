module

public import B0190.Pictures.BoundaryValues
public import B0190.Pictures.DiagramTests

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

open scoped Classical

variable {α I : Type*} {P : Presentation α} {G : α → Type*} {a : List α}
  {V : Type} [Fintype V] {M N D : ℕ} {d : I → Fin (M + 1) → ℕ}
  {Δ : Diagram P G a a} {A : RuleModel P V N M} {p : ((x : α) × G x) → Equiv.Perm V}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}

def labelledInput (p : ((x : α) × G x) → Equiv.Perm V) (Δ : Diagram P G a a) (i : Fin Δ.cells)
    (u : Δ.EdgeValues (V × Fin N)) (j : Fin (P.input (Δ.rule i)).length) : V × Fin N :=
  let w := Δ.edge.symm ⟨(some i, j), j.isLt⟩
  (p (Δ.label w) (u w).1, (u w).2)

def Transition (A : RuleModel P V N M) (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (r : P.Name × Bool) (f : Fin N → I)
    (hf : ∀ t, d (f t) = ruleDimension P V N M r.1)
    (x : Fin (P.input r).length → V × Fin N) (y : Fin (P.output r).length → V × Fin N)
    (s t : Auxiliary d) : Prop :=
  let R := orientedTable A r
  ∃ k l, x = tupleEquiv V N (List.length_pos_iff.mpr (rule_sides_nonempty hn r).1)
        (k, (R.left l).1) ∧
    y = tupleEquiv V N (List.length_pos_iff.mpr (rule_sides_nonempty hn r).2)
        (k, (R.right l).1) ∧
    s (f k) = LevelTable.changeDimension (hf k) (R.left l).2 ∧
    t = Function.update s (f k) (LevelTable.changeDimension (hf k) (R.right l).2)

theorem applies_iff_transition {f : Fin Δ.cells → Fin N → I}
    {hf : ∀ i t, d (f i t) = ruleDimension P V N M (Δ.rule i).1}
    {i : Fin Δ.cells} {u : Δ.EdgeValues (V × Fin N)} {s t : Auxiliary d} :
    (cellModel A hn p Δ d f hf i).Applies u s t ↔
      Transition A hn (Δ.rule i) (f i) (hf i) (labelledInput p Δ i u)
        (Δ.outputValues i u) s t := by
  let e : Equiv.Perm (Fin (P.input (Δ.rule i)).length → V × Fin N) :=
    Equiv.piCongrRight fun j => Equiv.prodCongr
      (p (Δ.label (Δ.edge.symm ⟨(some i, j), j.isLt⟩))).symm (Equiv.refl _)
  constructor
  · rintro ⟨k, l, hx, hy, hs, ht⟩
    exact ⟨k, l, e.symm_apply_eq.mpr hx, hy, hs, ht⟩
  · rintro ⟨k, l, hx, hy, hs, ht⟩
    exact ⟨k, l, e.symm_apply_eq.mp hx, hy, hs, ht⟩

theorem Transition.transport {r r' : P.Name × Bool} {f f' : Fin N → I}
    {hf : ∀ t, d (f t) = ruleDimension P V N M r.1}
    {hf' : ∀ t, d (f' t) = ruleDimension P V N M r'.1}
    {x : Fin (P.input r).length → V × Fin N} {y : Fin (P.output r).length → V × Fin N}
    {x' : Fin (P.input r').length → V × Fin N} {y' : Fin (P.output r').length → V × Fin N}
    {s t : Auxiliary d} (h : Transition A hn r f hf x y s t)
    (hr : r = r') (he : f = f') (hx : ∀ j k, Fin.val j = Fin.val k → x j = x' k)
    (hy : ∀ j k, Fin.val j = Fin.val k → y j = y' k) : Transition A hn r' f' hf' x' y' s t := by
  subst r' f'
  rw [← show x = x' from funext fun j => hx j j rfl,
    ← show y = y' from funext fun j => hy j j rfl]
  exact h

end

end B0190.Statements.Diagram
