module

public import B0192.Tree.EdgeComplement
public import B0192.Tree.Transversal

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {x y : T.V}
  {Δ : SimpleGraph T.V}

theorem reachable_smul_of_exit (hd : Δ ≤ T.graph)
    (ht : ∀ g : G, (Δ ⊓ T.edgeComplement x y).Reachable x (g • x) → g = 1)
    {w : G} (hw : w ≠ 1) (hq : (Δ.deleteEdges {s(x, y)}).Reachable x (w • x)) :
    ∃ a : G, (Δ ⊓ T.edgeComplement x y).Reachable x (a • y) := by
  let M := {v | (Δ ⊓ T.edgeComplement x y).Reachable x v}
  obtain ⟨q⟩ := hq
  obtain ⟨b, c, hbc, hb, hc⟩ := exists_adj_mem_not_mem M q (Reachable.refl x)
    (fun h => hw (ht w h))
  obtain ⟨he, hn⟩ := deleteEdges_adj.mp hbc
  have ha : ¬ ∃ g : G, g • x = b ∧ g • y = c := by
    rintro ⟨g, rfl, rfl⟩
    rw [ht g hb, one_smul, one_smul] at hn
    exact hn rfl
  by_contra hu
  have hk : ¬ ∃ g : G, g • x = c ∧ g • y = b := by
    rintro ⟨g, rfl, rfl⟩
    exact hu ⟨g, hb⟩
  have h : (Δ ⊓ T.edgeComplement x y).Adj b c := ⟨he, hd he, ha, hk⟩
  exact hc (Reachable.trans hb h.reachable)

theorem reachable_generation (hd : Δ ≤ T.graph)
    (hi : ∀ g : G, ∀ {v z}, Δ.Adj v z → Δ.Adj (g • v) (g • z)) (U : Subgroup G)
    (ht : ∀ g : G, (Δ ⊓ T.edgeComplement x y).Reachable x (g • x) → g ∈ U)
    (a : G) (ha : a ∈ U) (he : (Δ ⊓ T.edgeComplement x y).Reachable x (a • y)) :
    ∀ g : G, Δ.Reachable x (g • x) → g ∈ U := by
  let D := Δ ⊓ T.edgeComplement x y
  let M := {v | ∃ k ∈ U, D.Reachable (k • x) v}
  have hm (g : G) {v z} (h : D.Reachable v z) : D.Reachable (g • v) (g • z) :=
    h.map (⟨fun b => g • b, fun h => ⟨hi g h.1, T.edgeComplement_smul x y g h.2⟩⟩ : D →g D)
  have hx (g : G) : g • x ∈ M ↔ g ∈ U := by
    refine ⟨?_, fun hg => ⟨g, hg, Reachable.refl _⟩⟩
    rintro ⟨k, hk, hh⟩
    have hu := hm k⁻¹ hh
    rw [inv_smul_smul, ← mul_smul] at hu
    simpa using U.mul_mem hk (ht _ hu)
  have hy (g : G) : g • y ∈ M ↔ g ∈ U := by
    have hv := hm (g * a⁻¹) he
    rw [← mul_smul, inv_mul_cancel_right] at hv
    constructor
    · rintro ⟨k, hk, hh⟩
      have hh' := (hx _).mp ⟨k, hk, hh.trans hv.symm⟩
      simpa using U.mul_mem hh' ha
    intro hg
    exact ⟨_, U.mul_mem hg (U.inv_mem ha), hv⟩
  rintro g ⟨q⟩
  apply (hx g).mp
  by_contra hn
  obtain ⟨b, c, h, hb, hc⟩ := exists_adj_mem_not_mem M q
    (by rw [← one_smul G x]; exact (hx 1).mpr U.one_mem) hn
  have hl : ¬ ∃ k : G, k • x = b ∧ k • y = c := by
    rintro ⟨k, rfl, rfl⟩
    exact hc ((hy k).mpr ((hx k).mp hb))
  have hr : ¬ ∃ k : G, k • x = c ∧ k • y = b := by
    rintro ⟨k, rfl, rfl⟩
    exact hc ((hx k).mpr ((hy k).mp hb))
  obtain ⟨k, hk, hh⟩ := hb
  have hh' : D.Adj b c := ⟨h, hd h, hl, hr⟩
  exact hc ⟨k, hk, hh.trans hh'.reachable⟩

end B0192.TreeAction
