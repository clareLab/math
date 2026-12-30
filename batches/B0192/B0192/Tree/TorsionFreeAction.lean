module

public import B0192.Tree.Extension
public import B0192.Tree.CyclicFactors

public section

namespace B0192

universe u

variable {G : Type u} [Group G] (H : Subgroup G)

theorem eq_one_of_finite_order_smul (h : IsTorsionFreeGroup H) {g : G}
    (hg : IsOfFinOrder g) (x : G ⧸ H) (hx : g • x = x) : g = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  have hm : y⁻¹ * (g * y) ∈ H := QuotientGroup.eq.mp hx.symm
  let z : H := ⟨_, hm⟩
  have he : z.val = MulAut.conj y⁻¹ g := by
    rw [MulAut.conj_apply, inv_inv, mul_assoc]
  have ho : orderOf z = orderOf g := by
    rw [← orderOf_injective H.subtype H.subtype_injective]
    change orderOf z.val = _
    rw [he]
    exact orderOf_injective (MulAut.conj y⁻¹).toMonoidHom (MulAut.conj _).injective _
  have hz := h z (orderOf_pos_iff.mp (by rw [ho]; exact orderOf_pos_iff.mpr hg))
  exact orderOf_eq_one_iff.mp (ho.symm.trans (orderOf_eq_one_iff.mpr hz))

theorem exists_equivariant_map_of_finite_order (h : IsTorsionFreeGroup H)
    (a : G) (ha : IsOfFinOrder a) :
    ∃ b : G ⧸ H → G, ∀ x, b (a⁻¹ • x) = b x * a := by
  let C := Subgroup.zpowers a
  let z : C := ⟨a, Subgroup.mem_zpowers _⟩
  have hf (x : G ⧸ H) (g g' : C) (he : g • x = g' • x) : g = g' := by
    have hg : IsOfFinOrder (g'⁻¹ * g).val := by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (g'⁻¹ * g).2
      rw [← hn]
      exact ha.zpow
    have hh := eq_one_of_finite_order_smul H h hg x (by
      change (g'⁻¹ * g) • x = x
      rw [mul_smul, he, inv_smul_smul])
    exact inv_mul_eq_one.mp (show g'⁻¹ * g = 1 from Subtype.ext hh) |>.symm
  refine ⟨fun x => (transporter C x).val⁻¹, fun x => ?_⟩
  have he : transporter C (z⁻¹ • x) = z⁻¹ * transporter C x := by
    apply hf (orbitRep C (z⁻¹ • x))
    rw [transporter_smul, orbitRep_smul, mul_smul, transporter_smul]
  change (transporter C (z⁻¹ • x)).val⁻¹ = _
  rw [he, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]

end B0192
