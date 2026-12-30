module

public import B0192.Tree.HeightInterval
public import B0192.Tree.OrbitCocycle

public section

namespace B0192.TreeAction

open SimpleGraph MulAction

universe u

variable {G : Type u} [Group G] {T : TreeAction G}

theorem FreeOnEdges.exists_transporter (ht : T.FreeOnEdges) :
    ∃ t : T.V → T.V → G, (∀ x y, T.graph.Adj x y → t x y = t y x) ∧
      ∀ x y, T.graph.Adj x y → ∀ g : G, t (g • x) (g • y) * g = t x y := by
  have he (x y : T.V) : ∃ a : G, s(a • x, a • y) = s((T.edgeRep x y).1, (T.edgeRep x y).2) := by
    have hm : T.edgeRep x y ∈ orbit G (x, y) ∪ orbit G (y, x) := Set.Nonempty.some_mem _
    rcases hm with hm | hm
    · obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
      exact ⟨g, by rw [← hg]; rfl⟩
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp hm
    exact ⟨g, by rw [← hg]; exact Sym2.eq_swap⟩
  choose t h using he
  refine ⟨t, fun x y hxy => ht.injective hxy ?_, fun x y hxy g => ht.injective hxy ?_⟩
  · change s(t x y • x, t x y • y) = s(t y x • x, t y x • y)
    rw [h, T.edgeRep_comm, ← h, Sym2.eq_swap]
  change s((t (g • x) (g • y) * g) • x, (t (g • x) (g • y) * g) • y) =
    s(t x y • x, t x y • y)
  rw [mul_smul, mul_smul, h, h, T.edgeRep_smul]

theorem FreeOnEdges.exists_retraction (ht : T.FreeOnEdges) (o : T.V) :
    ∃ r : G →* stabilizer G o, ∀ b : stabilizer G o, r b.val = b := by
  obtain ⟨t, hsym, ht⟩ := ht.exists_transporter
  obtain ⟨F, hm, ho, _⟩ := exists_stabilizer_cocycle G o
  let E (x y : T.V) := (F (t x y) x)⁻¹ * F (t x y) y
  have hi (x y) (h : T.graph.Adj x y) : E y x = (E x y)⁻¹ := by
    unfold E
    rw [hsym x y h, mul_inv_rev, inv_inv]
  have he (x y) (h : T.graph.Adj x y) (g : G) :
      E (g • x) (g • y) = F g x * E x y * (F g y)⁻¹ := by
    unfold E
    rw [← ht x y h g, hm, hm, mul_inv_rev]
    simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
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
  have hf (g : G) (v : T.V) : p (g • v) * F g v = f g * p v :=
    hw g v o (T.path v o) (by rw [hp, mul_one])
  have hmul (g k : G) : f (g * k) = f g * f k := by
    change p ((g * k) • o) * F (g * k) o = f g * (p (k • o) * F k o)
    rw [mul_smul, hm, ← mul_assoc, hf, mul_assoc]
  refine ⟨MonoidHom.mk' f hmul, fun b => ?_⟩
  change p (b.val • o) * F b.val o = b
  rw [mem_stabilizer_iff.mp b.2, hp, one_mul, ho]

end B0192.TreeAction
