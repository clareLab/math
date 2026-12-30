module

public import B0192.Criteria.CyclicQuotient

public section

namespace B0192

universe u

theorem abelianByCyclicDivision : AbelianByCyclicDivision.{u} := by
  intro G Q _ _ _ ht p hc
  have he : p.rangeRestrict.ker = p.ker := by
    ext x
    exact ⟨fun h => congrArg (fun y : p.range => y.val)
      (show p.rangeRestrict x = 1 from h), fun h => Subtype.ext h⟩
  have hg := isHereditarilyHughesFreeEmbeddable_of_cyclic_image ht p.rangeRestrict
    p.rangeRestrict_surjective (by rw [he]; exact hc)
  exact ⟨hg, fun H K _ => (virtualIndicability_and_linnell_of_hughesFree K (hg H)).2⟩


end B0192
