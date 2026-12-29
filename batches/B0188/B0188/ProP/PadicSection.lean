module

public import B0188.ProP.FreeExtension
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

open B0183

namespace B0188

open Filter Topology

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (hG : IsProPGroup p G)
  (f : G →* Multiplicative ℤ_[p]) (hf : Continuous f) (g : G)
  (hg : f g = Multiplicative.ofAdd 1)

include hg in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem padic_image_zpow (n : ℤ) : (f (g ^ n)).toAdd = (n : ℤ_[p]) := by
  rw [map_zpow, hg]
  simp

include hG hf hg in
theorem eq_one_of_mem_closure_zpowers {x : G}
    (hx : x ∈ closure (Subgroup.zpowers g : Set G)) (he : f x = 1) : x = 1 := by
  by_contra hne
  obtain ⟨U, hU⟩ := hG.basis {x}ᶜ (isOpen_compl_singleton.mem_nhds
    (show (1 : G) ∈ ({x} : Set G)ᶜ from Ne.symm hne))
  obtain ⟨n, hn⟩ := hG.index U
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have h1 : {y : G | x⁻¹ * y ∈ U} ∈ 𝓝 x :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (U.isOpen.mem_nhds (by simp))
  have hcont : Continuous fun y => (f y).toAdd := hf
  have h2 : {y : G | ‖(f y).toAdd‖ < (p : ℝ) ^ (-(n : ℤ))} ∈ 𝓝 x :=
    hcont.norm.continuousAt.eventually (gt_mem_nhds (by
      change ‖(f x).toAdd‖ < (p : ℝ) ^ (-(n : ℤ))
      rw [he, show (1 : Multiplicative ℤ_[p]).toAdd = 0 from rfl, norm_zero]
      exact zpow_pos hp _))
  obtain ⟨y, ⟨hy, hy'⟩, hyz⟩ := mem_closure_iff_nhds.mp hx _ (inter_mem h1 h2)
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyz
  change ‖(f (g ^ j)).toAdd‖ < _ at hy'
  rw [padic_image_zpow f g hg] at hy'
  have hd := (PadicInt.norm_le_pow_iff_mem_span_pow (j : ℤ_[p]) n).mp hy'.le
  rw [Ideal.mem_span_singleton, PadicInt.pow_p_dvd_int_iff] at hd
  obtain ⟨m, rfl⟩ := hd
  let _ := finite_groupQuotient U
  have hm : g ^ ((p : ℤ) ^ n * m) ∈ U.toSubgroup := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.coe_mk', map_zpow, zpow_mul, ← Int.natCast_pow,
      zpow_natCast, ← hn, Subgroup.index_eq_card, pow_card_eq_one', one_zpow]
  have hx' : x ∈ U.toSubgroup := by
    have := U.toSubgroup.mul_mem hm (U.toSubgroup.inv_mem hy)
    simpa using this
  exact hU hx' rfl

include hG hf hg in
theorem exists_padic_section :
    ∃ t : Multiplicative ℤ_[p] →* G, Continuous t ∧ Function.LeftInverse f t ∧
      t (Multiplicative.ofAdd 1) = g := by
  let H := (Subgroup.zpowers g).topologicalClosure
  have : CompactSpace H := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let F := f.comp H.subtype
  have hF : Continuous F := hf.comp continuous_subtype_val
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_one _).mpr
    intro x hx
    exact Subtype.ext (eq_one_of_mem_closure_zpowers hG f hf g hg x.property hx)
  have hc : IsClosed (Set.range F) := (isCompact_range hF).isClosed
  have hsur : Function.Surjective F := by
    intro y
    have hy : y.toAdd ∈ closure (Set.range (Int.cast : ℤ → ℤ_[p])) :=
      PadicInt.denseRange_intCast _
    apply closure_minimal (t := (Set.range F : Set (Multiplicative ℤ_[p]))) _ hc hy
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨g ^ j, subset_closure (Subgroup.mem_zpowers_iff.mpr ⟨j, rfl⟩)⟩,
      Multiplicative.toAdd.injective (padic_image_zpow f g hg j)⟩
  let e := MulEquiv.ofBijective F ⟨hi, hsur⟩
  have hsymm : Continuous e.symm :=
    (e.toEquiv.toHomeomorphOfContinuousClosed hF hF.isClosedMap).symm.continuous
  refine ⟨H.subtype.comp e.symm.toMonoidHom, continuous_subtype_val.comp hsymm,
    fun z => e.apply_symm_apply z, ?_⟩
  let a : H := ⟨g, subset_closure (Subgroup.mem_zpowers g)⟩
  have ha : e a = Multiplicative.ofAdd 1 := hg
  exact congrArg H.subtype (e.symm_apply_eq.mpr ha.symm)

end B0188
