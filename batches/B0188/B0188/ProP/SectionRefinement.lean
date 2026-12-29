module

public import B0188.ProP.SectionOrder

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] {Q : Type v} [CommGroup Q]
  (f : G →* Q) (t : Q →* G) (ht : Continuous (t.comp f)) (he : Function.RightInverse t f)
  (V L : OpenNormalSubgroup G)

def sectionRefinement : OpenNormalSubgroup G :=
  V ⊓ { toOpenSubgroup := L.toOpenSubgroup.comap (t.comp f) ht
        isNormal' := L.isNormal'.comap (t.comp f) }

theorem sectionRefinement_le : sectionRefinement f t ht V L ≤ V :=
  inf_le_left

theorem sectionRefinement_intersection :
    subgroupIntersection f.ker (sectionRefinement f t ht V L) = subgroupIntersection f.ker V := by
  refine le_antisymm (subgroupIntersection_mono _ (sectionRefinement_le f t ht V L)) ?_
  intro x hx
  refine ⟨hx, show t (f x.val) ∈ L from ?_⟩
  rw [MonoidHom.mem_ker.mp x.property, map_one]
  exact one_mem _

include he in
theorem sectionRefinement_mem (hl : L ≤ V) (x : Q) :
    t x ∈ sectionRefinement f t ht V L ↔ t x ∈ L := by
  constructor
  · intro h
    have hh : t (f (t x)) ∈ L := h.2
    rwa [he _] at hh
  · intro h
    exact ⟨hl h, show t (f (t x)) ∈ L by rw [he _]; exact h⟩

include he in
theorem sectionRefinement_order (hl : L ≤ V) (x : Q) :
    orderOf (QuotientGroup.mk' (sectionRefinement f t ht V L).toSubgroup (t x)) =
      orderOf (QuotientGroup.mk' L.toSubgroup (t x)) := by
  have hh (n : ℕ) :
      QuotientGroup.mk' (sectionRefinement f t ht V L).toSubgroup (t x) ^ n = 1 ↔
      QuotientGroup.mk' L.toSubgroup (t x) ^ n = 1 := by
    rw [← map_pow, ← map_pow (QuotientGroup.mk' L.toSubgroup), ← map_pow t]
    change (QuotientGroup.mk (t (x ^ n)) :
      GroupQuotient (sectionRefinement f t ht V L)) = 1 ↔
      (QuotientGroup.mk (t (x ^ n)) : GroupQuotient L) = 1
    rw [QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]
    exact sectionRefinement_mem f t ht he V L hl _
  exact Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr ((hh _).mpr (pow_orderOf_eq_one _)))
    (orderOf_dvd_iff_pow_eq_one.mpr ((hh _).mp (pow_orderOf_eq_one _)))

theorem sectionRefinement_center {g : G} (hg : g ∈ V) :
    QuotientGroup.mk' (sectionRefinement f t ht V L).toSubgroup g ∈
      Subgroup.center (GroupQuotient (sectionRefinement f t ht V L)) := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (sectionRefinement f t ht V L).toSubgroup x
  rw [← map_mul, ← map_mul]
  apply QuotientGroup.eq.mpr
  constructor
  · have hh : QuotientGroup.mk' V.toSubgroup g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    have hy : QuotientGroup.mk' V.toSubgroup (y * g) =
        QuotientGroup.mk' V.toSubgroup (g * y) := by rw [map_mul, map_mul, hh, mul_one, one_mul]
    exact QuotientGroup.eq.mp hy
  · change t (f ((y * g)⁻¹ * (g * y))) ∈ L
    rw [map_mul f, map_inv f, map_mul f, map_mul f, mul_comm (f y), inv_mul_cancel, map_one]
    exact one_mem _

theorem sectionRefinement_mono {U : OpenNormalSubgroup G} (h : U ≤ L) :
    sectionRefinement f t ht V U ≤ sectionRefinement f t ht V L :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem invariantSubgroup_le_sectionRefinement (hl : L ≤ V) :
    invariantSubgroup f t ht L ≤ sectionRefinement f t ht V L :=
  fun _ hx => ⟨hl hx.1, hx.2⟩

end B0188
