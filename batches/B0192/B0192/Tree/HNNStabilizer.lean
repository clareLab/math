module

public import B0192.Tree.HNNCosetGraph
public import B0192.Tree.CosetStabilizer

public section

namespace B0192.IsHNN

open MulAction

universe u

variable {A G : Type u} [Group A] [Group G] {l : A →* G} {t : G}
  {R : A → A → Prop} (h : IsHNN l t R)

include h

theorem stabilizer_equiv (hl : Function.Injective l)
    (x : h.treeAction.V) : Nonempty (A ≃* stabilizer G x) := by
  change G ⧸ l.range at x
  change Nonempty (A ≃* stabilizer G x)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have he : (↑g : G ⧸ l.range) = g • (↑(1 : G) : G ⧸ l.range) := by
    change (↑g : G ⧸ l.range) = ↑(g * 1)
    rw [mul_one]
  rw [he, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]
  exact ⟨(MonoidHom.ofInjective hl).trans
    (l.range.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective)⟩

theorem stabilizer_inf_le (L : Subgroup G) (hL : ∀ a b, R a b → l a ∈ L) :
    stabilizer G (↑(1 : G) : G ⧸ l.range) ⊓ stabilizer G (↑t : G ⧸ l.range) ≤ L := by
  classical
  let c (g : G) : ℤ := if g ∈ L then 1 else 0
  obtain ⟨p, hp⟩ := h.potential c (by
    intro g a b hab
    have hh := hL a b hab
    have hi : g * l a ∈ L ↔ g ∈ L :=
      ⟨fun hm => by simpa using L.mul_mem hm (L.inv_mem hh), fun hm => L.mul_mem hm hh⟩
    simp [c, hi])
  intro g hg
  have h₁ : (↑(g * 1) : G ⧸ l.range) = ↑(1 : G) := mem_stabilizer_iff.mp hg.1
  have h₂ : (↑(g * t) : G ⧸ l.range) = ↑t := mem_stabilizer_iff.mp hg.2
  rw [mul_one] at h₁
  have he := hp g
  have he' := hp 1
  rw [one_mul] at he'
  rw [h₂, h₁, he', add_right_inj] at he
  by_contra hn
  simp [c, hn] at he

theorem locallyCyclic (L : Subgroup G) [IsCyclic L] (hL : ∀ a b, R a b → l a ∈ L) :
    ∀ x y : h.treeAction.V, h.treeAction.graph.Adj x y →
      IsLocallyCyclic ↥(stabilizer G x ⊓ stabilizer G y) := by
  let K := stabilizer G (↑(1 : G) : G ⧸ l.range) ⊓ stabilizer G (↑t : G ⧸ l.range)
  let i := Subgroup.inclusion (show K ≤ L from h.stabilizer_inf_le L hL)
  have : IsCyclic K := isCyclic_of_injective i (Subgroup.inclusion_injective _)
  have hc (g : G) :
      IsLocallyCyclic ↥(stabilizer G (↑g : G ⧸ l.range) ⊓
        stabilizer G (↑(g * t) : G ⧸ l.range)) := by
    have he : (↑g : G ⧸ l.range) = g • (↑(1 : G) : G ⧸ l.range) := by
      change (↑g : G ⧸ l.range) = ↑(g * 1)
      rw [mul_one]
    change IsLocallyCyclic ↥(stabilizer G (↑g : G ⧸ l.range) ⊓
      stabilizer G (g • (↑t : G ⧸ l.range)))
    rw [he, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj,
      ← Subgroup.map_inf _ _ (MulAut.conj g).toMonoidHom (MulAut.conj g).injective]
    let e := K.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
    have := isCyclic_of_surjective e e.surjective
    exact fun _ _ => inferInstance
  change ∀ x y, h.cosetGraph.Adj x y →
    IsLocallyCyclic ↥(stabilizer G x ⊓ stabilizer G y)
  rintro x y ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hc g
  · rw [inf_comm]; exact hc g

end B0192.IsHNN
