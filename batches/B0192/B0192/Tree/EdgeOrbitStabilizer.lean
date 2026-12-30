module

public import B0192.Tree.EdgeOrbitGenerator

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {x y : T.V}
  {Δ : SimpleGraph T.V}

theorem trivial_stabilizers_of_separation (hd : Δ ≤ T.graph)
    (hi : ∀ g : G, ∀ {v z}, Δ.Adj v z → Δ.Adj (g • v) (g • z))
    (ht : ∀ v, ∀ g : G, (Δ ⊓ T.edgeComplement x y).Reachable v (g • v) → g = 1)
    (hn : ∀ g : G, ¬ (Δ ⊓ T.edgeComplement x y).Reachable x (g • y)) :
    ∀ v, ∀ g : G, Δ.Reachable v (g • v) → g = 1 := by
  let D := Δ ⊓ T.edgeComplement x y
  let M := {v | D.Reachable x v ∨ D.Reachable y v}
  have hm (g : G) {v z} (h : D.Reachable v z) : D.Reachable (g • v) (g • z) :=
    h.map (⟨fun b => g • b, fun h => ⟨hi g h.1, T.edgeComplement_smul x y g h.2⟩⟩ : D →g D)
  have hx (g : G) (hg : g • x ∈ M) : g = 1 := by
    rcases hg with h | h
    · exact ht x g h
    have hh := hm g⁻¹ h.symm
    rw [inv_smul_smul] at hh
    exact (hn g⁻¹ hh).elim
  have hy (g : G) (hg : g • y ∈ M) : g = 1 :=
    hg.elim (fun h => (hn g h).elim) (ht y g)
  have hc {v z} (hv : v ∈ M) (hq : Δ.Reachable v z) : z ∈ M := by
    obtain ⟨q⟩ := hq
    by_contra hz
    obtain ⟨b, c, h, hb, hh⟩ := exists_adj_mem_not_mem M q hv hz
    have hl : ¬ ∃ k : G, k • x = b ∧ k • y = c := by
      rintro ⟨k, rfl, rfl⟩
      rw [hx k hb, one_smul] at hh
      exact hh (Or.inr (Reachable.refl _))
    have hr : ¬ ∃ k : G, k • x = c ∧ k • y = b := by
      rintro ⟨k, rfl, rfl⟩
      rw [hy k hb, one_smul] at hh
      exact hh (Or.inl (Reachable.refl _))
    have he : D.Adj b c := ⟨h, hd h, hl, hr⟩
    exact hh (Or.imp (fun h' => h'.trans he.reachable) (fun h' => h'.trans he.reachable) hb)
  intro v g hg
  by_contra hne
  have hn' : ¬ D.Reachable v (g • v) := fun h => hne (ht v g h)
  obtain ⟨q⟩ := hg
  obtain ⟨b, c, h, hb, hh⟩ := exists_adj_mem_not_mem {z | D.Reachable v z} q
    (Reachable.refl _) hn'
  have hu (k : G) (z : T.V) (hz : z ∈ M) (he : k • z = b) : False := by
    have hf := hm k⁻¹ (show D.Reachable v b from hb)
    rw [← he, inv_smul_smul] at hf
    have hj : Δ.Reachable (k⁻¹ • v) ((k⁻¹ * g * k) • k⁻¹ • v) := by
      rw [mul_smul, smul_inv_smul, mul_smul]
      exact (show Δ.Reachable v (g • v) from ⟨q⟩).map
        (⟨fun t => k⁻¹ • t, hi k⁻¹⟩ : Δ →g Δ)
    have hm' := hc (hc hz (hf.symm.mono inf_le_left)) hj
    have hz' := hc hm' ((hm _ hf).mono inf_le_left)
    have hk : k⁻¹ * g * k = 1 := by
      rcases hz with hp | hp
      · exact hx _ (hc hz' ((hm _ hp.symm).mono inf_le_left))
      exact hy _ (hc hz' ((hm _ hp.symm).mono inf_le_left))
    exact hne (by simpa [mul_assoc] using congrArg (fun t => k * t * k⁻¹) hk)
  have hl : ¬ ∃ k : G, k • x = b ∧ k • y = c := by
    rintro ⟨k, he, _⟩
    exact hu k x (Or.inl (Reachable.refl _)) he
  have hr : ¬ ∃ k : G, k • x = c ∧ k • y = b := by
    rintro ⟨k, _, he⟩
    exact hu k y (Or.inr (Reachable.refl _)) he
  have he : D.Adj b c := ⟨h, hd h, hl, hr⟩
  exact hh (Reachable.trans hb he.reachable)

end B0192.TreeAction
