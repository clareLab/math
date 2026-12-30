module

public import B0193.Arithmetic.SinglePrimeRamification
public import B0193.Arithmetic.UnramifiedSurjection

public section

namespace B0193

theorem single_prime_layers : Statements.SinglePrimeLayers := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ P _ G hP hb J hJ
  obtain ⟨ht, hs⟩ := (single_prime_ramification p d K Ω π cπ sπ P hP).mp hb
  have he (y : J) : ∃ x : π.ker, ∃ t : J, t.val ∈ ordinaryRelations K Ω ∧
      y = Subgroup.inclusion hJ x * t := by
    obtain ⟨g, hg, he⟩ := show π y.val ∈ (P.inertia G).map π from ht.symm ▸ Subgroup.mem_top _
    let x : π.ker := ⟨y.val * g⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩
    have hh : g ∈ J := by
      have h := J.mul_mem (J.inv_mem (hJ x.property)) y.property
      change (y.val * g⁻¹)⁻¹ * y.val ∈ J at h
      simpa only [mul_inv_rev, inv_inv, inv_mul_cancel_right] using h
    exact ⟨x, ⟨g, hh⟩, .inl ((absolute_inertia K Ω P).2.2.2 hg),
      Subtype.ext (inv_mul_cancel_right y.val g).symm⟩
  obtain ⟨f, ⟨_, _, sf, _⟩, _⟩ := unramified_surjection p K Ω π.ker J hJ he
  constructor
  intro x y
  apply Additive.toMul.injective
  obtain ⟨u, hu⟩ := sf x.toMul
  obtain ⟨v, hv⟩ := sf y.toMul
  have e : u = v := congrArg Additive.toMul (hs.elim (.ofMul u) (.ofMul v))
  exact hu.symm.trans ((congrArg f e).trans hv)

end B0193
