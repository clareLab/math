module

public import B0188.ProP.SplitQuotient

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] {Q : Type v} [Group Q]
  (f : G →* Q) (t : Q →* G) (he : Function.RightInverse t f)

structure SectionQuotient (f : G →* Q) (t : Q →* G) (U : OpenNormalSubgroup G) where
  proj : GroupQuotient U →* GroupQuotient U
  proj_mk : ∀ g : G, proj (QuotientGroup.mk' U.toSubgroup g) =
    QuotientGroup.mk' U.toSubgroup (t (f g))

def invariantSectionQuotient (he : Function.RightInverse t f) (ht : Continuous (t.comp f))
    (U : OpenNormalSubgroup G) :
    SectionQuotient f t (invariantSubgroup f t ht U) where
  proj := QuotientGroup.map _ _ (t.comp f)
    (fun _ hg => section_mem_invariantSubgroup f t ht he U hg)
  proj_mk _ := rfl

namespace SectionQuotient

variable {f t} {U : OpenNormalSubgroup G} (S : SectionQuotient f t U)

include he in
theorem proj_idem (a : GroupQuotient U) : S.proj (S.proj a) = S.proj a := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup a
  rw [S.proj_mk, S.proj_mk, he _]

include he in
theorem rightInverse :
    Function.RightInverse S.proj.range.subtype S.proj.rangeRestrict := by
  rintro ⟨_, g, rfl⟩
  exact Subtype.ext (S.proj_idem he g)

theorem exists_section (j : S.proj.range) :
    ∃ a : Q, QuotientGroup.mk' U.toSubgroup (t a) = j.val := by
  obtain ⟨y, hy⟩ := j.property
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup y
  exact ⟨f g, (S.proj_mk g).symm.trans hy⟩

include he in
theorem exists_kernel (n : S.proj.rangeRestrict.ker) :
    ∃ a : f.ker, QuotientGroup.mk' U.toSubgroup a.val = n.val := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective U.toSubgroup n.val
  have hn : S.proj n.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp n.property)
  refine ⟨splitKernel f t he g, ?_⟩
  change QuotientGroup.mk' U.toSubgroup ((t (f g))⁻¹ * g) = n.val
  rw [map_mul, map_inv, ← S.proj_mk, hg, hn, inv_one, one_mul]

end SectionQuotient

end B0188
