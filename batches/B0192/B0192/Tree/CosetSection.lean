module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.OrderOfElement

public section

namespace B0192

variable {G Q : Type*} [Group G] [Group Q]

theorem exists_equivariant_coset_section (q : G →* Q) (C : Subgroup G)
    (hi : ∀ c ∈ C, q c = 1 → c = 1) :
    ∃ r : (G ⧸ C) → G, (∀ x, (↑(r x) : G ⧸ C) = x) ∧
      ∀ h ∈ q.ker, ∀ x, r (h • x) = h * r x := by
  let L := C.map q
  let t (x : G ⧸ C) := (↑(q x.out) : Q ⧸ L).out
  have he (x : G ⧸ C) : ∃ g : G, (↑g : G ⧸ C) = x ∧ q g = t x := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (s := L) (q x.out)
    obtain ⟨c, hc, hq⟩ := z.2
    exact ⟨x.out * c, (QuotientGroup.mk_mul_of_mem _ hc).trans (QuotientGroup.out_eq' x),
      by rw [map_mul, hq]; exact hz.symm⟩
  choose r hr ht using he
  refine ⟨r, hr, fun h hh x => ?_⟩
  have hm : (↑(h * r x) : G ⧸ C) = h • x :=
    congrArg (fun y : G ⧸ C => h • y) (hr x)
  have hc : (r (h • x))⁻¹ * (h * r x) ∈ C :=
    QuotientGroup.eq.mp ((hr _).trans hm.symm)
  have he' : (↑(q (h * r x)) : Q ⧸ L) = ↑(q (h • x).out) := by
    rw [QuotientGroup.eq, ← map_inv, ← map_mul]
    exact ⟨_, QuotientGroup.eq.mp (hm.trans (QuotientGroup.out_eq' _).symm), rfl⟩
  have he'' : t (h • x) = q (h * r x) := by
    unfold t
    rw [← he', map_mul, MonoidHom.mem_ker.mp hh, one_mul, ht]
    exact congrArg Quotient.out (QuotientGroup.out_eq' _)
  have ha := hi _ hc (by rw [map_mul, map_inv, ht, he'', inv_mul_cancel])
  rw [inv_mul_eq_iff_eq_mul, mul_one] at ha
  exact ha.symm

theorem exists_equivariant_zpowers_section (q : G →* Q) (g : G)
    (h : orderOf (q g) = orderOf g) :
    ∃ r : (G ⧸ Subgroup.zpowers g) → G,
      (∀ x, (↑(r x) : G ⧸ Subgroup.zpowers g) = x) ∧
      ∀ a ∈ q.ker, ∀ x, r (a • x) = a * r x := by
  apply exists_equivariant_coset_section
  intro c hc he
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  rw [map_zpow, ← orderOf_dvd_iff_zpow_eq_one, h, orderOf_dvd_iff_zpow_eq_one] at he
  exact he

end B0192
