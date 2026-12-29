module

public import B0188.ProP.SectionRefinement

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (f : G →* Multiplicative ℤ_[p])
  (t : Multiplicative ℤ_[p] →* G) (ht : Continuous t) (hf : Continuous (t.comp f))
  (he : Function.RightInverse t f) (V L K : OpenNormalSubgroup G) (hl : L ≤ V) (hk : K ≤ L)

include he ht hl in
theorem sectionRefinement_ker {n : ℕ}
    (hn : orderOf (QuotientGroup.mk' L.toSubgroup (t (Multiplicative.ofAdd 1))) = p ^ n) :
    let U := sectionRefinement f t hf V K
    let g := t (Multiplicative.ofAdd 1)
    (quotientHom (sectionRefinement_mono f t hf V L hk)).ker =
      Subgroup.zpowers (QuotientGroup.mk' U.toSubgroup g ^ (p ^ n)) := by
  intro U g
  let B := sectionRefinement f t hf V L
  let π := quotientHom (sectionRefinement_mono f t hf V L hk)
  let a := QuotientGroup.mk' U.toSubgroup g
  have ha : orderOf (π a) = p ^ n :=
    (sectionRefinement_order f t hf he V L hl _).trans hn
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup x
    have hm : y ∈ B.toSubgroup := by rw [← QuotientGroup.eq_one_iff]; exact hx
    have h₁ : t (f y) ∈ V := hl hm.2
    have h₂ : y⁻¹ * t (f y) ∈ U.toSubgroup := by
      refine ⟨V.toSubgroup.mul_mem (V.toSubgroup.inv_mem hm.1) h₁, ?_⟩
      change t (f (y⁻¹ * t (f y))) ∈ K
      rw [map_mul f, map_inv, he _, inv_mul_cancel, map_one]
      exact one_mem _
    have h₃ : QuotientGroup.mk' U.toSubgroup y ∈ Subgroup.zpowers a := by
      have e : QuotientGroup.mk' U.toSubgroup y = QuotientGroup.mk' U.toSubgroup (t (f y)) :=
        QuotientGroup.eq.mpr h₂
      rw [e]
      exact padic_section_mem_zpowers t ht U (f y)
    obtain ⟨d, hd⟩ := (mem_powers_iff_mem_zpowers.mpr h₃ : _)
    change a ^ d = QuotientGroup.mk' U.toSubgroup y at hd
    have hpow : π a ^ d = 1 := by rw [← map_pow, hd]; exact hx
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [ha] at hdvd
    obtain ⟨m, rfl⟩ := hdvd
    exact mem_powers_iff_mem_zpowers.mp ⟨m, (pow_mul a (p ^ n) m).symm.trans hd⟩
  · apply Subgroup.zpowers_le.mpr
    change π (a ^ (p ^ n)) = 1
    rw [map_pow, ← ha, pow_orderOf_eq_one]

include he ht hl hk in
theorem sectionRefinement_card {n m : ℕ}
    (hn : orderOf (QuotientGroup.mk' L.toSubgroup (t (Multiplicative.ofAdd 1))) = p ^ n)
    (hm : orderOf (QuotientGroup.mk' K.toSubgroup (t (Multiplicative.ofAdd 1))) = p ^ (n + m)) :
    Nat.card (GroupQuotient (sectionRefinement f t hf V K)) =
      p ^ m * Nat.card (GroupQuotient (sectionRefinement f t hf V L)) := by
  let U := sectionRefinement f t hf V K
  let π := quotientHom (sectionRefinement_mono f t hf V L hk)
  have hs : Function.Surjective π := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (sectionRefinement f t hf V L).toSubgroup x
    exact ⟨QuotientGroup.mk y, rfl⟩
  have hh : Nat.card π.ker = p ^ m := by
    have hker := sectionRefinement_ker f t ht hf he V L K hl hk hn
    dsimp only at hker
    let a := QuotientGroup.mk' U.toSubgroup (t (Multiplicative.ofAdd 1))
    have ha : orderOf a = p ^ n * p ^ m :=
      (sectionRefinement_order f t hf he V K (hk.trans hl) _).trans (hm.trans (pow_add _ _ _))
    have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
    unfold π
    rw [hker, Nat.card_zpowers]
    change orderOf (a ^ (p ^ n)) = _
    rw [orderOf_pow_of_dvd hp.ne' (ha.symm ▸ dvd_mul_right _ _), ha, Nat.mul_div_cancel_left _ hp]
  exact (Subgroup.card_ker_mul_card_of_surjective hs).symm.trans (by rw [hh])

end B0188
