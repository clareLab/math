module

public import B0192.Tree.ComponentPotential

public section

namespace B0192

open SimpleGraph

universe u

variable {V : Type u} {Γ : SimpleGraph V} (Y : ℤ → SimpleGraph V)

theorem isBridge_componentGraph (hΓ : Γ.IsTree) (hy : ∀ i, Y i ≤ Γ)
    (hi : HasIntervalSupport Y) (j : ℤ) (x : V) :
    (componentGraph Y).IsBridge s(levelComponent Y j x, levelComponent Y (j + 1) x) := by
  classical
  let e (i : ℤ) (a : V) := s(levelComponent Y i a, levelComponent Y (i + 1) a)
  let c (a : V) : ℤ := if e j a = e j x then 1 else 0
  have hh (a b : V) (h : (Y j).Adj a b) (h' : (Y (j + 1)).Adj a b) : c a = c b := by
    have he : e j a = e j b := by
      unfold e levelComponent
      rw [ConnectedComponent.sound h.reachable, ConnectedComponent.sound h'.reachable]
    simp only [c, he]
  obtain ⟨p, hp⟩ := exists_component_potential Y hΓ hy hi j c hh
  let Δ := (componentGraph Y).deleteEdges {e j x}
  have hstep (i : ℤ) (a : V) (hn : e i a ≠ e j x) :
      p (levelComponent Y i a) = p (levelComponent Y (i + 1) a) := by
    apply Eq.symm
    rw [← sub_eq_zero, hp]
    by_cases h : i = j
    · subst i
      rw [ite_eq_left rfl]
      exact ite_eq_right hn
    exact ite_eq_right h
  have hf {a b} (h : Δ.Adj a b) : p a = p b := by
    obtain ⟨⟨i, y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hn⟩ := deleteEdges_adj.mp h
    · exact hstep i y hn
    rw [Sym2.eq_swap] at hn
    exact (hstep i y hn).symm
  have hw (a b) (w : Δ.Walk a b) : p a = p b := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hf h).trans ih
  rw [isBridge_iff]
  rintro ⟨w⟩
  have he := hp j x
  rw [hw _ _ w, sub_self, ite_eq_left rfl, show c x = 1 from ite_eq_left rfl] at he
  exact zero_ne_one he

theorem componentGraph_isTree (hΓ : Γ.IsTree) (hy : ∀ i, Y i ≤ Γ)
    (hc : ∀ x y, Γ.Adj x y → ∃ j, (Y j).Adj x y)
    (hi : HasIntervalSupport Y) : (componentGraph Y).IsTree := by
  refine ⟨componentGraph_connected Y hΓ.connected hc, ?_⟩
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro a b ⟨j, x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact isBridge_componentGraph Y hΓ hy hi j x
  rw [Sym2.eq_swap]
  exact isBridge_componentGraph Y hΓ hy hi j x

end B0192
