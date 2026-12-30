module

public import B0192.Tree.ConnectedTransversal
public import B0192.Tree.EquivariantPotential

public section

namespace B0192.TreeAction

open MulAction SimpleGraph

universe u

variable {H : Type u} [Group H] (T : TreeAction H)

theorem exists_invariant_potential
    (hg : Subgroup.closure {g : H | ∃ v : T.V, g • v = v} = ⊤)
    {x y : T.V} (hxy : T.graph.Adj x y) :
    ∃ p : T.V → ℤ, p x ≠ p y ∧ (∀ (g : H) v, p (g • v) = p v) ∧
      ∀ a b, T.graph.Adj a b → p a ≠ p b →
        (∃ g : H, g • x = a ∧ g • y = b) ∨ (∃ g : H, g • x = b ∧ g • y = a) := by
  obtain ⟨p, hp, hz, he⟩ :=
    exists_edge_potential T (MonoidHom.id H) (1 : H →* ℤˣ) hxy 1 (by simp)
  have hi (g : H) (a b : T.V) : p (g • a) - p a = p (g • b) - p b := by
    simpa using he g a b
  refine ⟨p, sub_ne_zero.mp (by rw [hp]; exact one_ne_zero), ?_, ?_⟩
  · intro g
    have hm : g ∈ Subgroup.closure {g : H | ∃ v : T.V, g • v = v} := by
      rw [hg]
      exact Subgroup.mem_top _
    induction hm using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨b, hb⟩ := h
      intro a
      exact sub_eq_zero.mp (by rw [hi g a b, hb, sub_self])
    | one => simp
    | mul a b _ _ ha hb => intro v; rw [mul_smul, ha, hb]
    | inv a _ ha => intro v; rw [← ha (a⁻¹ • v), smul_inv_smul]
  intro a b hab hn
  by_cases h : ∃ g : H, g • x = a ∧ g • y = b
  · exact Or.inl h
  exact Or.inr (Classical.byContradiction fun h' => hn (hz a b hab h h'))

theorem exists_fundamental_domain
    (hg : Subgroup.closure {g : H | ∃ v : T.V, g • v = v} = ⊤) :
    ∃ R : Set T.V, T.IsPartialTransversal R ∧
      (∀ v, ∃ g : H, ∃ r ∈ R, v = g • r) ∧
      ∀ x ∈ R, ∀ y, T.graph.Adj x y → ∃ g : H, g • x = x ∧ ∃ z ∈ R, g • z = y := by
  obtain ⟨R, hr, hc⟩ := T.exists_connected_transversal
  refine ⟨R, hr, hc, fun x hx y hxy => ?_⟩
  obtain ⟨p, hp, hi, he⟩ := T.exists_invariant_potential hg hxy
  obtain ⟨k, z, hz, rfl⟩ := hc y
  rw [hi] at hp
  let M : Set R := {w | p w.val = p x}
  obtain ⟨q⟩ := hr.2.preconnected ⟨x, hx⟩ ⟨z, hz⟩
  obtain ⟨a, b, hab, ha, hb⟩ := exists_adj_mem_not_mem M q rfl (fun h => hp h.symm)
  have hn : p a.val ≠ p b.val := fun h => hb (h.symm.trans ha)
  rcases he _ _ hab hn with ⟨g, h, h'⟩ | ⟨g, h, h'⟩
  · exact ⟨g⁻¹, inv_smul_eq_iff.mpr ((hr.1 _ hx _ a.2 g h).trans h.symm),
      b, b.2, inv_smul_eq_iff.mpr h'.symm⟩
  exact ⟨g⁻¹, inv_smul_eq_iff.mpr ((hr.1 _ hx _ b.2 g h).trans h.symm),
    a, a.2, inv_smul_eq_iff.mpr h'.symm⟩

theorem exists_generating_transversal
    (hg : Subgroup.closure {g : H | ∃ v : T.V, g • v = v} = ⊤) :
    ∃ R : Set T.V, T.IsPartialTransversal R ∧
      (∀ v, ∃ g : H, ∃ r ∈ R, v = g • r) ∧
      ∀ U : Subgroup H, (∀ r : R, stabilizer H r.val ≤ U) → U = ⊤ := by
  obtain ⟨R, hr, hc, he⟩ := T.exists_fundamental_domain hg
  refine ⟨R, hr, hc, fun U hu => ?_⟩
  obtain ⟨o⟩ := hr.2.nonempty
  let M : Set T.V := {v | ∃ g ∈ U, ∃ r ∈ R, g • r = v}
  have ho : o.val ∈ M := ⟨1, U.one_mem, o, o.2, one_smul H _⟩
  have hall (v : T.V) : v ∈ M := by
    by_contra hv
    obtain ⟨q⟩ := T.isTree.connected.preconnected o.val v
    obtain ⟨_, b, hab, ⟨g, hgu, a, ha, rfl⟩, hb⟩ := exists_adj_mem_not_mem M q ho hv
    have hadj := T.map_adj g⁻¹ hab
    rw [inv_smul_smul] at hadj
    obtain ⟨s, hs, r, hR, hsr⟩ := he a ha _ hadj
    exact hb ⟨g * s, U.mul_mem hgu (hu ⟨a, ha⟩ hs), r, hR,
      by rw [mul_smul, hsr, smul_inv_smul]⟩
  refine eq_top_iff.mpr fun g _ => ?_
  obtain ⟨k, hk, r, hR, heq⟩ := hall (g • o.val)
  have hm : (k⁻¹ * g) • o.val = r := by rw [mul_smul, ← heq, inv_smul_smul]
  have hs : k⁻¹ * g ∈ stabilizer H o.val :=
    mem_stabilizer_iff.mpr (hm.trans (hr.1 _ o.2 _ hR _ hm).symm)
  simpa using U.mul_mem hk (hu o hs)

end B0192.TreeAction
