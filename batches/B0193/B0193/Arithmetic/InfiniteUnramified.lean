module

public import B0193.Statements.Main

public section

open NumberField InfinitePlace

namespace B0193

theorem infinite_unramified : Statements.InfiniteUnramified := by
  intro K L _ _ _ _ _ _
  let : IsGalois K L := ⟨⟩
  constructor
  · intro h
    constructor
    intro w
    rw [← mk_embedding w, isUnramified_iff, comap_mk, ← not_isReal_iff_isComplex,
      isReal_mk_iff, isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
    by_cases he : ComplexEmbedding.conjugate (w.embedding.comp (algebraMap K L)) =
        w.embedding.comp (algebraMap K L)
    · left
      obtain ⟨g, hg⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq
        (k := K) w.embedding (ComplexEmbedding.conjugate w.embedding) he.symm
      have h1 := h g.symm ⟨w.embedding, fun x => DFunLike.congr_fun hg x⟩
      exact RingHom.ext fun x => (DFunLike.congr_fun hg x).symm.trans
        (congrArg w.embedding (DFunLike.congr_fun h1 x))
    exact Or.inr he
  · rintro h g ⟨w, hw⟩
    have hu := h.isUnramified (mk w)
    rw [isUnramified_iff, comap_mk, ← not_isReal_iff_isComplex, isReal_mk_iff,
      isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff] at hu
    have hr : ComplexEmbedding.conjugate (w.comp (algebraMap K L)) =
        w.comp (algebraMap K L) := by
      ext x
      exact (hw (algebraMap K L x)).symm.trans (congrArg w (g.commutes x))
    exact AlgEquiv.ext fun x => w.injective
      ((hw x).trans (DFunLike.congr_fun (hu.resolve_right (not_not.mpr hr)) x))

end B0193
