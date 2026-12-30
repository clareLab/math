module

public import B0192.LocallyIndicable.ForestCharacters

public section

namespace B0192

open SimpleGraph

universe u v

variable {G : Type u} [Group G] {V : Type v} {Γ : SimpleGraph V} (A : V → Subgroup G)

theorem exists_compatible_characters (ha : Γ.IsAcyclic)
    (hv : ∀ x, IsResiduallyFree (A x))
    (he : ∀ x y, Γ.Adj x y → ∀ a b : ↥(A x ⊓ A y), a * b = b * a)
    (R : Finset V) (hn : ∃ x ∈ R, A x ≠ ⊥) :
    ∃ c : V → G → ℚ, (∀ x ∈ R, IsAddOn (A x) (c x)) ∧
      (∀ x ∈ R, ∀ y ∈ R, Γ.Adj x y → ∀ g ∈ A x ⊓ A y, c x g = c y g) ∧
      ∃ x ∈ R, ∃ g ∈ A x, c x g ≠ 0 := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    obtain ⟨x, hx, hu⟩ := exists_vertex_of_acyclic ha R
      (hn.imp fun _ h => h.1)
    have single (d : G → ℚ) (hd : IsAddOn (A x) d)
        (hz : ∀ y ∈ R, Γ.Adj x y → ∀ g ∈ A x ⊓ A y, d g = 0)
        (hd' : ∃ g ∈ A x, d g ≠ 0) :
        ∃ c : V → G → ℚ, (∀ x ∈ R, IsAddOn (A x) (c x)) ∧
          (∀ x ∈ R, ∀ y ∈ R, Γ.Adj x y → ∀ g ∈ A x ⊓ A y, c x g = c y g) ∧
          ∃ x ∈ R, ∃ g ∈ A x, c x g ≠ 0 := by
      let c (y : V) := if y = x then d else 0
      refine ⟨c, ?_, ?_, x, hx, by simpa [c] using hd'⟩
      · intro y _
        by_cases hy : y = x
        · subst y
          simpa [c] using hd
        simpa [c, hy] using (IsAddOn.zero (J := A y))
      intro y hy z hz' h g hg
      by_cases h₁ : y = x
      · subst y
        simp [c, h.ne.symm, hz z hz' h g hg]
      by_cases h₂ : z = x
      · subst z
        simp [c, h₁, hz y hy h.symm g ⟨hg.2, hg.1⟩]
      simp [c, h₁, h₂]
    have isolated (h : A x ≠ ⊥)
        (hz : ∀ y ∈ R, Γ.Adj x y → A y = ⊥) :
        ∃ d : G → ℚ, IsAddOn (A x) d ∧
          (∀ y ∈ R, Γ.Adj x y → ∀ g ∈ A x ⊓ A y, d g = 0) ∧
          ∃ g ∈ A x, d g ≠ 0 := by
      let _ := (Subgroup.nontrivial_iff_ne_bot _).mpr h
      obtain ⟨χ, g, hg⟩ := (hv x).exists_character
      obtain ⟨d, hd, hh⟩ := exists_isAddOn_of_character χ
      refine ⟨d, hd, ?_, g, g.2, ?_⟩
      · intro y hy hxy a ha'
        have ht : a ∈ A y := ha'.2
        rw [hz y hy hxy, Subgroup.mem_bot] at ht
        rw [ht, hd.map_one]
      rw [hh]
      exact fun he' => hg (Multiplicative.toAdd.injective he')
    by_cases hr : ∃ y ∈ R.erase x, A y ≠ ⊥
    swap
    · obtain ⟨y, hy, hy'⟩ := hn
      have hyx : y = x := Classical.byContradiction fun h =>
        hr ⟨y, Finset.mem_erase.mpr ⟨h, hy⟩, hy'⟩
      subst y
      obtain ⟨d, hd, hz, hd'⟩ := isolated hy' (fun y hy h => by
        by_contra hh
        exact hr ⟨y, Finset.mem_erase.mpr ⟨h.ne.symm, hy⟩, hh⟩)
      exact single d hd hz hd'
    obtain ⟨c, hc, he', z, hz, g, hg, hg'⟩ := ih _ (Finset.erase_ssubset hx) hr
    by_cases hn' : ¬ ∀ a b : A x, a * b = b * a
    · by_cases hadj : ∃ y ∈ R, Γ.Adj x y
      · obtain ⟨y, hy, hxy⟩ := hadj
        obtain ⟨d, hd, hz', hd'⟩ := exists_isAddOn_vanishing inf_le_left (hv x) hn' (he x y hxy)
        exact single d hd (fun w hw h => (hu y hy w hw hxy h) ▸ hz') hd'
      have h : A x ≠ ⊥ := by
        intro h
        rw [h] at hn'
        exact hn' fun _ _ => Subsingleton.elim _ _
      obtain ⟨d, hd, hz', hd'⟩ := isolated h (fun y hy h => (hadj ⟨y, hy, h⟩).elim)
      exact single d hd hz' hd'
    have hcomm := not_not.mp hn'
    have hd : ∃ d : G → ℚ, IsAddOn (A x) d ∧
        ∀ y ∈ R, Γ.Adj x y → ∀ b ∈ A x ⊓ A y, d b = c y b := by
      by_cases hadj : ∃ y ∈ R, Γ.Adj x y
      · obtain ⟨y, hy, hxy⟩ := hadj
        have hcy := hc y (Finset.mem_erase.mpr ⟨hxy.ne.symm, hy⟩)
        obtain ⟨d, hd, hd'⟩ := exists_extension_of_commutative
          (show A x ⊓ A y ≤ A x from inf_le_left) hcomm (hcy.mono inf_le_right)
        refine ⟨d, hd, fun w hw h => ?_⟩
        rw [hu w hw y hy h hxy]
        exact hd'
      exact ⟨0, IsAddOn.zero, fun y hy h => (hadj ⟨y, hy, h⟩).elim⟩
    obtain ⟨d, hd, hd'⟩ := hd
    let k (y : V) := if y = x then d else c y
    refine ⟨k, ?_, ?_, z, Finset.mem_of_mem_erase hz, g, hg, ?_⟩
    · intro y hy
      by_cases h : y = x
      · subst y
        simpa [k] using hd
      simpa [k, h] using hc y (Finset.mem_erase.mpr ⟨h, hy⟩)
    · intro a ha' b hb hab s hs
      by_cases h : a = x
      · subst a
        simpa [k, hab.ne.symm] using hd' b hb hab s hs
      by_cases h' : b = x
      · subst b
        simpa [k, h] using (hd' a ha' hab.symm s ⟨hs.2, hs.1⟩).symm
      simpa [k, h, h'] using he' a (Finset.mem_erase.mpr ⟨h, ha'⟩)
        b (Finset.mem_erase.mpr ⟨h', hb⟩) hab s hs
    simpa [k, (Finset.mem_erase.mp hz).1] using hg'

end B0192
