module

public import B0198.Cohomology.QuadraticKummer
public import Nyll.ClassFieldTheory.Theorems.HilbertSymbols.HilbertProductFormula

public section

namespace B0198.Cohomology

open NumberField IsDedekindDomain ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

theorem finite_factor_iff (B : GlobalHilbertPairingFamily K 2)
    (hB : GlobalHilbertPairingFamily.IsLocallyHilbert K B)
    (hmu : (primitiveRoots 2 K).Nonempty) (a b : Kˣ) (p : HeightOneSpectrum (𝓞 K)) :
    GlobalHilbertPairingFamily.finiteFactor K B hmu p a b = 1 ↔
      ∃ x y : p.adicCompletion K, algebraMap K (p.adicCompletion K) b.val =
        x ^ 2 - algebraMap K (p.adicCompletion K) a.val * y ^ 2 := by
  let i := algebraMap K (p.adicCompletion K)
  let A := Units.map i.toMonoidHom
  let e : rootsOfUnity 2 K ≃* rootsOfUnity 2 (p.adicCompletion K) :=
    rootsOfUnityEquivOfPrimitiveRoots i.injective hmu
  change e.symm ((B p).symbol (A a) (A b)) = 1 ↔ _
  refine Iff.trans ?_ (((hB p).2.2.2 (A a) (A b)).trans (quadratic_kummer_norm _ _))
  exact ⟨fun h => e.symm.injective (h.trans (map_one e.symm).symm),
    fun h => (congrArg e.symm h).trans (map_one e.symm)⟩

theorem infinite_factor_one (a b : Kˣ) (v : InfinitePlace K)
    (h : ∃ x y : v.Completion, algebraMap K v.Completion b.val =
      x ^ 2 - algebraMap K v.Completion a.val * y ^ 2) :
    globalInfinitePlaceHilbertSymbol K 2 v a b = 1 := by
  obtain ⟨x, y, he⟩ := h
  unfold globalInfinitePlaceHilbertSymbol
  split
  · split
    · rename_i hv
      split
      · rename_i ha
        split
        · rename_i hb
          let i := InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
          have e (z : K) :
              i (algebraMap K v.Completion z) = InfinitePlace.embedding_of_isReal hv z := by
            rw [AbsoluteValue.Completion.algebraMap_def]
            unfold i
            rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe,
              WithAbs.algebraMap_right_apply, Algebra.algebraMap_self_apply]
            rfl
          have eq := congrArg i he
          rw [map_sub, map_pow, map_mul, map_pow, e, e] at eq
          exact (hb.not_ge (eq.symm ▸ sub_nonneg.mpr
            ((mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg (i y))).trans
              (sq_nonneg (i x))))).elim
        · rfl
      · rfl
    · rfl
  · rfl

end B0198.Cohomology
