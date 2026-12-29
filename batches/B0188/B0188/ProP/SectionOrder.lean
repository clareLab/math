module

public import B0188.ProP.SectionQuotient
public import B0188.ProP.PadicSection

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Filter Topology

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsProPGroup p G)
  (f : G →* Multiplicative ℤ_[p]) (t : Multiplicative ℤ_[p] →* G)
  (ht : Continuous t) (he : Function.RightInverse t f)

include ht in
omit [CompactSpace G] [T2Space G] in
theorem padic_section_mem_zpowers (U : OpenNormalSubgroup G) (a : Multiplicative ℤ_[p]) :
    QuotientGroup.mk' U.toSubgroup (t a) ∈ Subgroup.zpowers
      (QuotientGroup.mk' U.toSubgroup (t (Multiplicative.ofAdd 1))) := by
  have ha : a.toAdd ∈ closure (Set.range (Int.cast : ℤ → ℤ_[p])) := PadicInt.denseRange_intCast _
  have hv : {z : Multiplicative ℤ_[p] | (t a)⁻¹ * t z ∈ U} ∈ 𝓝 a :=
    (continuous_const.mul ht).continuousAt.preimage_mem_nhds
      (U.isOpen.mem_nhds (by simp))
  obtain ⟨_, hz, j, rfl⟩ := mem_closure_iff_nhds.mp ha _ hv
  change (t a)⁻¹ * t (Multiplicative.ofAdd (j : ℤ_[p])) ∈ U at hz
  have hj : (Multiplicative.ofAdd (1 : ℤ_[p])) ^ j =
      Multiplicative.ofAdd (j : ℤ_[p]) := by
    apply Multiplicative.toAdd.injective
    simp
  refine Subgroup.mem_zpowers_iff.mpr ⟨j, ?_⟩
  rw [← map_zpow, ← map_zpow, hj]
  exact (QuotientGroup.eq.mpr hz).symm

include hG he in
theorem exists_large_section_order (V : OpenNormalSubgroup G) (m : ℕ) :
    ∃ U : OpenNormalSubgroup G, U ≤ V ∧ ∃ n ≥ m,
      orderOf (QuotientGroup.mk' U.toSubgroup (t (Multiplicative.ofAdd 1))) = p ^ n := by
  let g := t (Multiplicative.ofAdd 1)
  have hg : g ^ (p ^ m) ≠ 1 := by
    intro h
    have hz := padic_image_zpow f g (he _) ((p ^ m : ℕ) : ℤ)
    rw [zpow_natCast, h, map_one, Int.cast_natCast] at hz
    have hp : (p ^ m : ℕ) ≠ 0 := (pow_pos (Fact.out : p.Prime).pos _).ne'
    exact (Nat.cast_ne_zero.mpr hp : ((p ^ m : ℕ) : ℤ_[p]) ≠ 0) hz.symm
  obtain ⟨U, hu⟩ := hG.basis _ ((V.isOpen.inter (isOpen_compl_singleton
    (x := g ^ (p ^ m)))).mem_nhds ⟨one_mem V, Ne.symm hg⟩)
  let a := QuotientGroup.mk' U.toSubgroup g
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp
    ((hG.isPGroup_quotient U).to_subgroup (Subgroup.zpowers a))
  rw [Nat.card_zpowers] at hn
  refine ⟨U, fun _ hx => (hu hx).1, n, ?_, hn⟩
  by_contra! h
  have hd : orderOf a ∣ p ^ m := by rw [hn]; exact pow_dvd_pow p h.le
  have hm : g ^ (p ^ m) ∈ U.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.coe_mk', map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  exact (hu hm).2 rfl

include he ht in
omit [CompactSpace G] [T2Space G] in
theorem sectionQuotient_range {U : OpenNormalSubgroup G} (S : SectionQuotient f t U) :
    S.proj.range = Subgroup.zpowers
      (QuotientGroup.mk' U.toSubgroup (t (Multiplicative.ofAdd 1))) := by
  refine le_antisymm (fun y hy => ?_) (Subgroup.zpowers_le.mpr ?_)
  · obtain ⟨a, ha⟩ := S.exists_section ⟨y, hy⟩
    change QuotientGroup.mk' U.toSubgroup (t a) = y at ha
    rw [← ha]
    exact padic_section_mem_zpowers t ht U a
  · exact ⟨QuotientGroup.mk' U.toSubgroup (t (Multiplicative.ofAdd 1)), by
      rw [S.proj_mk, he _]⟩

end B0188
