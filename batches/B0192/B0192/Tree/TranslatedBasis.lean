module

public import B0192.Tree.CharacterTransversal

public section

namespace B0192

universe u

variable {P G : Type u} [Group P] [Group G]

theorem exists_conjugate_basis_of_translates (p : P →* G)
    (χ : P →* Multiplicative ℤ) (ψ : G →* Multiplicative ℤ)
    (he : ∀ x, ψ (p x) = χ x)
    (q : χ.ker →* ψ.ker) (hq : ∀ x, (q x).val = p x.val)
    {w s : P} (hn : p.ker = Subgroup.normalClosure {w})
    (hs : χ s = Multiplicative.ofAdd 1)
    (r : ℤ → χ.ker) (hr : ∀ j, (r j).val = s ^ j * w * (s ^ j)⁻¹)
    (a : ℤ × ψ.ker → χ.ker) (ha : ∀ i, q (a i) = i.2)
    (e : FreeGroup (ℤ × ψ.ker) ≃* q.ker)
    (hb : ∀ i, (e (FreeGroup.of i)).val = a i * r i.1 * (a i)⁻¹) :
    ∃ (b : G → P) (f : FreeGroup G ≃* Subgroup.normalClosure {w}),
      (∀ g, p (b g) = g) ∧ ∀ g, (f (FreeGroup.of g)).val = b g * w * (b g)⁻¹ := by
  obtain ⟨d, hd⟩ := exists_equiv_character ψ ((he s).trans hs)
  obtain ⟨u, hu⟩ := exists_equiv_restricted_kernel p χ ψ he q hq _ hn
  let b (g : G) := (a (d g)).val * s ^ (d g).1
  let f := (FreeGroup.freeGroupCongr d).trans (e.trans u)
  refine ⟨b, f, fun g => ?_, fun g => ?_⟩
  · unfold b
    rw [map_mul, map_zpow, ← hq, ha, hd]
  change (u (e (FreeGroup.map d (FreeGroup.of g)))).val = _
  rw [FreeGroup.map.of, hu, hb, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hr]
  simp only [b, mul_inv_rev, mul_assoc]

end B0192
