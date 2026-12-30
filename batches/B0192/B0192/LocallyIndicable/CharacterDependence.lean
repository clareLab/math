module

public import B0192.LocallyIndicable.ConjugateCharacters

public section

namespace B0192

variable {G : Type*} [Group G]

theorem DetectsCharacters.dependent {R : Set G} {w : G} (h : DetectsCharacters (insert w R))
    (α β : G →* Multiplicative ℤ) (ha : ∀ g ∈ R, α g = 1) (hb : ∀ g ∈ R, β g = 1)
    (x : G) (hx : α x ≠ 1) (y : G) (hy : α y = 1) : β y = 1 := by
  have hn : α w ≠ 1 := by
    intro he
    exact hx (h α (Set.forall_mem_insert.mpr ⟨he, ha⟩) x)
  let a := (α w).toAdd
  let b := (β w).toAdd
  let f : G →* Multiplicative ℤ := MonoidHom.mk'
    (fun z => α z ^ b * (β z ^ a)⁻¹) (by
      intro g k
      rw [map_mul, map_mul, mul_zpow, mul_zpow, mul_inv]
      ac_rfl)
  have he (z) : (f z).toAdd = b * (α z).toAdd + -(a * (β z).toAdd) := by
    change (α z ^ b * (β z ^ a)⁻¹).toAdd = _
    rw [toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul]
  have hw : f w = 1 := by
    apply Multiplicative.toAdd.injective
    rw [he, toAdd_one]
    exact (congrArg (fun z => z + -(a * b)) (mul_comm b a)).trans (add_neg_cancel _)
  have hf : f y = 1 := by
    refine h f (Set.forall_mem_insert.mpr ⟨hw, ?_⟩) y
    intro z hz
    change α z ^ b * (β z ^ a)⁻¹ = 1
    rw [ha z hz, hb z hz, one_zpow, one_zpow, inv_one, mul_one]
  have hh := he y
  rw [hy, hf, toAdd_one, mul_zero, zero_add, eq_neg_iff_add_eq_zero, zero_add] at hh
  rcases mul_eq_zero.mp hh with h' | h'
  · exact (hn (congrArg Multiplicative.ofAdd h')).elim
  exact congrArg Multiplicative.ofAdd h'

end B0192
