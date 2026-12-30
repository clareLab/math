module

public import B0190.Pictures.Transitions

@[expose] public section

namespace B0190.Statements.Diagram.Transition

noncomputable section

open scoped Classical

variable {α I : Type*} {P : Presentation α} {V : Type} [Fintype V] {M N : ℕ}
  {A : RuleModel P V N M} {d : I → Fin (M + 1) → ℕ}
  {hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []}
  {r r' : P.Name × Bool} {f f' : Fin N → I}
  {hf : ∀ t, d (f t) = ruleDimension P V N M r.1}
  {hf' : ∀ t, d (f' t) = ruleDimension P V N M r'.1}
  {x : Fin (P.input r).length → V × Fin N} {y : Fin (P.output r).length → V × Fin N}
  {x' : Fin (P.input r').length → V × Fin N} {y' : Fin (P.output r').length → V × Fin N}
  {s t u : Auxiliary d}

theorem unique {z : Fin (P.output r).length → V × Fin N}
    (h : Transition A hn r f hf x y s t) (h' : Transition A hn r f hf x z s u) :
    y = z ∧ t = u := by
  obtain ⟨k, l, hx, rfl, hs, rfl⟩ := h
  obtain ⟨j, a, hx', rfl, hs', rfl⟩ := h'
  obtain ⟨rfl, he⟩ := Prod.mk.inj ((tupleEquiv V N _).injective (hx.symm.trans hx'))
  have hl := (orientedTable A r).left_injective
    (Prod.ext he ((LevelTable.changeDimension (hf k)).injective (hs.symm.trans hs')))
  subst a
  exact ⟨rfl, rfl⟩

theorem reverse (h : Transition A hn r f hf x y s t)
    (hr : r' = (r.1, !r.2)) (he : f = f')
    (hx : ∀ j k, Fin.val j = Fin.val k → y j = x' k)
    (hy : ∀ j k, Fin.val j = Fin.val k → x j = y' k) :
    Transition A hn r' f' hf' x' y' t s := by
  subst r' f'
  obtain ⟨k, l, hx₁, hy₁, hs, rfl⟩ := h
  obtain ⟨r, _ | _⟩ := r
  · have hh : y = x' := funext fun j => hx j j rfl
    have hg : x = y' := funext fun j => hy j j rfl
    refine ⟨k, l, hh.symm.trans hy₁, hg.symm.trans hx₁, Function.update_self _ _ _, ?_⟩
    rw [Function.update_idem]
    exact (Function.update_eq_self _ _).symm.trans (congrArg (Function.update s (f k)) hs)
  · have hh : y = x' := funext fun j => hx j j rfl
    have hg : x = y' := funext fun j => hy j j rfl
    refine ⟨k, l, hh.symm.trans hy₁, hg.symm.trans hx₁, Function.update_self _ _ _, ?_⟩
    rw [Function.update_idem]
    exact (Function.update_eq_self _ _).symm.trans (congrArg (Function.update s (f k)) hs)

theorem cancel (h : Transition A hn r f hf x y s t)
    (h' : Transition A hn r' f' hf' x' y' t u)
    (hr : r' = (r.1, !r.2)) (he : f = f')
    (hx : ∀ j k, Fin.val j = Fin.val k → y j = x' k) :
    u = s ∧ ∀ j k, Fin.val j = Fin.val k → x j = y' k := by
  subst r'
  obtain ⟨r, _ | _⟩ := r
  · obtain ⟨hy, hu⟩ := h'.unique (h.reverse rfl he hx (y' := x) (fun j k h => by
      rw [Fin.ext h]))
    exact ⟨hu, fun j k h => by rw [hy, Fin.ext h]⟩
  · obtain ⟨hy, hu⟩ := h'.unique (h.reverse rfl he hx (y' := x) (fun j k h => by
      rw [Fin.ext h]))
    exact ⟨hu, fun j k h => by rw [hy, Fin.ext h]⟩

end

end B0190.Statements.Diagram.Transition
