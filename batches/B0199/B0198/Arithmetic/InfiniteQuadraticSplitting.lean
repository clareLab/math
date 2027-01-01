module

public import B0198.Arithmetic.QuadraticConjugation
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

public section

namespace B0198.Arithmetic

open NumberField InfinitePlace InfinitePlace.Completion
open scoped ComplexConjugate Classical

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L] [IsGalois K L]

omit [NumberField K] in
theorem infiniteSquare_iff (hd : Module.finrank K L = 2)
    (a : Kˣ) (ha : ¬ IsSquare a.val) (hs : IsSquare (algebraMap K L a.val))
    (v : InfinitePlace K) :
    IsSquare (algebraMap K v.Completion a.val) ↔ v.IsUnramifiedIn L := by
  let φ := NumberField.ComplexEmbedding.lift L v.embedding
  obtain ⟨z, hz⟩ := hs
  have he (x : K) : φ (algebraMap K L x) = v.embedding x :=
    NumberField.ComplexEmbedding.lift_algebraMap_apply L v.embedding x
  have hv : extensionEmbedding v (algebraMap K v.Completion a.val) = φ z * φ z := by
    rw [← map_mul, ← hz, he, AbsoluteValue.Completion.algebraMap_def,
      extensionEmbedding_coe, WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply]
    simp
  have hw : (mk φ).comap (algebraMap K L) = v := by
    rw [comap_mk, show φ.comp (algebraMap K L) = v.embedding from RingHom.ext he, mk_embedding]
  have hi := isUnramifiedIn_comap (k := K) (w := mk φ)
  rw [hw, isUnramified_iff, hw, isReal_mk_iff, NumberField.ComplexEmbedding.isReal_iff] at hi
  rw [hi]
  suffices hh : IsSquare (algebraMap K v.Completion a.val) ↔
      ∃ x : v.Completion, extensionEmbedding v x = φ z by
    rw [hh]
    rcases v.isReal_or_isComplex with hr | hc
    · constructor
      · rintro ⟨x, hx⟩
        left
        let ψ := NumberField.ComplexEmbedding.conjugate φ
        have hψ : ψ.comp (algebraMap K L) = φ.comp (algebraMap K L) := by
          ext b
          change conj (φ (algebraMap K L b)) = φ (algebraMap K L b)
          rw [he, ← embedding_of_isReal_apply hr, Complex.conj_ofReal]
        obtain ⟨τ, hτ⟩ :=
          NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ ψ hψ.symm
        obtain ⟨σ, _, hu⟩ := exists_conjugation hd
        rcases hu τ.symm with ht | ht
        · rw [ht] at hτ
          exact hτ.symm
        · have e := DFunLike.congr_fun hτ z
          change φ (τ.symm z) = conj (φ z) at e
          rw [ht, conjugation_root hu ha hz, map_neg, ← hx,
            ← extensionEmbeddingOfIsReal_apply hr, Complex.conj_ofReal] at e
          have ez : φ z = 0 := by
            rw [← hx, ← extensionEmbeddingOfIsReal_apply hr]
            linear_combination -e / 2
          have hz0 : z ≠ 0 := by
            intro eq
            simp [eq, a.ne_zero] at hz
          exact False.elim ((map_ne_zero φ).mpr hz0 ez)
      · rintro (he' | hc)
        · have hreal : (φ z).im = 0 := Complex.conj_eq_iff_im.mp (DFunLike.congr_fun he' z)
          obtain ⟨x, hx⟩ := surjective_extensionEmbeddingOfIsReal hr (φ z).re
          refine ⟨x, ?_⟩
          rw [← extensionEmbeddingOfIsReal_apply hr, hx]
          exact Complex.ext rfl (by simp [hreal])
        · exact False.elim (not_isReal_iff_isComplex.mpr hc hr)
    · exact iff_of_true (surjective_extensionEmbedding_of_isComplex hc _) (Or.inr hc)
  constructor
  · rintro ⟨x, hx⟩
    rw [hx, map_mul, ← sq, ← sq] at hv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h | h
    · exact ⟨x, h⟩
    · exact ⟨-x, by rw [map_neg, h, neg_neg]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (extensionEmbedding v).injective (by rw [hv, map_mul, hx])⟩

end B0198.Arithmetic
