module

public import B0192.Tree.EdgeCocycle

public section

namespace B0192.TreeAction

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {D : Type*} [Group D]

theorem exists_cocycle_extension {x y : T.V} (h : T.graph.Adj x y)
    (ht : ∀ g : G, g • x = x → g • y = y → g = 1)
    (F : G → T.V → D) (hm : ∀ g k v, F (g * k) v = F g (k • v) * F k v)
    (hc : ∀ a b, T.graph.Adj a b → (¬ ∃ g : G, g • x = a ∧ g • y = b) →
      (¬ ∃ g : G, g • x = b ∧ g • y = a) → ∀ g, F g a = F g b) (o : T.V) :
    ∃ (f : G →* D) (p : T.V → D), p o = 1 ∧
      (∀ a b, T.graph.Adj a b → (¬ ∃ g : G, g • x = a ∧ g • y = b) →
        (¬ ∃ g : G, g • x = b ∧ g • y = a) → p a = p b) ∧
      ∀ g v, p (g • v) * F g v = f g * p v := by
  obtain ⟨E, hi, hz, he⟩ := exists_edge_cocycle (T := T) h ht F hm hc
  obtain ⟨p, hp, hd⟩ := exists_group_potential T.isTree E hi o
  let f (g : G) := p (g • o) * F g o
  have hw (g : G) (v w : T.V) (q : T.graph.Walk v w)
      (hw : p (g • w) * F g w = f g * p w) : p (g • v) * F g v = f g * p v := by
    induction q with
    | nil => exact hw
    | @cons a b c hab q ih =>
      have step : p (g • b) * F g b = p (g • a) * F g a * E a b := by
        rw [hd _ _ (T.map_adj g hab), he a b hab]
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      refine mul_right_cancel (show _ * E a b = _ * E a b from ?_)
      rw [← step, ih hw, hd a b hab, ← mul_assoc]
  have hf (g : G) (v : T.V) : p (g • v) * F g v = f g * p v := by
    obtain ⟨q⟩ := T.isTree.connected.preconnected v o
    exact hw g v o q (by rw [hp, mul_one])
  have hmul (g k : G) : f (g * k) = f g * f k := by
    change p ((g * k) • o) * F (g * k) o = f g * (p (k • o) * F k o)
    rw [mul_smul, hm, ← mul_assoc, hf, mul_assoc]
  refine ⟨MonoidHom.mk' f hmul, p, hp, ?_, hf⟩
  intro a b hab ha hb
  rw [hd _ _ hab, hz _ _ hab ha hb, mul_one]

end B0192.TreeAction
