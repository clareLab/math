module

public import B0192.GraphRing.TwoPairs

public section

namespace B0192

universe u

open Monoid.Coprod

variable {A B : Type u} [Group A] [Group B]

theorem two_syllables_ne_one_of_four (hA : IsLocallyIndicable A)
    {a c : A} (ha : a ≠ 1) (hc : c ≠ 1) (b d : B)
    (hi : HasFactorInjections (fourSyllables a c b d)) :
    relatorProjection (fourSyllables a c b d) (inl a * inr b) ≠ 1 := by
  let w := fourSyllables a c b d
  let q := relatorProjection w
  intro h
  have hab : q (inl a) * q (inr b) = 1 := (map_mul q _ _).symm.trans h
  have hcd : q (inl c) * q (inr d) = 1 := by
    have hh : q (inl a * inr b * (inl c * inr d)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
    rwa [map_mul, map_mul, map_mul, hab, one_mul] at hh
  have hh := isAmalgam_coprod.mem_zpowers_of_two_pairs q a c b d
    (QuotientGroup.ker_mk' _) hab hcd
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hh
  let g := a⁻¹ * c
  have hx : g ^ m = a := by
    apply hi.1
    change q (inl ((a⁻¹ * c) ^ m)) = q (inl a)
    rw [map_zpow, map_mul, map_inv, map_zpow, map_mul, map_inv]
    exact hm
  have hy : g ^ (m + 1) = c := by rw [zpow_add, zpow_one, hx]; exact mul_inv_cancel_left _ _
  have hg : g ≠ 1 := fun e => ha (hx.symm.trans (by rw [e, one_zpow]))
  have hp : m ≠ 0 := fun e => ha (hx.symm.trans (by rw [e, zpow_zero]))
  have ht : m + 1 ≠ 0 := fun e => hc (hy.symm.trans (by rw [e, zpow_zero]))
  let U := Subgroup.zpowers g
  let x : U := ⟨a, Subgroup.mem_zpowers_iff.mpr ⟨m, hx⟩⟩
  let y : U := ⟨c, Subgroup.mem_zpowers_iff.mpr ⟨m + 1, hy⟩⟩
  have hmem : inl a * inr b ∈ Subgroup.normalClosure {w} :=
    (QuotientGroup.eq_one_iff _).mp h
  have hn := mem_normalClosure_of_inclusion U.subtype_injective (fourSyllables x y b d)
    (inl x * inr b) hi hmem
  obtain ⟨n, he⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_cyclic_factor x y b d hn)
  apply not_mem_zpowers_consecutive hA hg m hp ht
  rw [hx, hy]
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, by
    have hv := congrArg U.subtype he
    rw [map_zpow, map_mul] at hv
    exact hv⟩

end B0192
