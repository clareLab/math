module

public import B0176.Series.GaloisDescent
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

@[expose] public section

noncomputable section

namespace B0176.Series

universe u v w

variable {k : Type u} [Field k] {K : Type v} [Field K]

open MvPolynomial in
def translationEquiv (k : Type u) [Field k] (ι : Type v) :
    MvPolynomial ι k ≃ₐ[k] MvPolynomial ι k :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + 1) (aeval fun i => X i - 1)
    (by ext; simp) (by ext; simp)

theorem exists_move_transcendental [Algebra k K] [IsAlgClosed K] {x : K}
    (hx : Transcendental k x) :
    ∃ σ : K →+* K, (∀ a, σ (algebraMap k K a) = algebraMap k K a) ∧ σ x ≠ x := by
  classical
  have hi : AlgebraicIndepOn k id ({x} : Set K) := algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset hi
  let i : s := ⟨x, hs (Set.mem_singleton x)⟩
  let S := Algebra.adjoin k (Set.range (Subtype.val : s → K))
  let e : MvPolynomial s k ≃ₐ[k] S := hb.1.aevalEquiv
  let t : S ≃ₐ[k] S := (e.symm.trans (translationEquiv k s)).trans e
  have : IsAlgClosure S K := ⟨inferInstance, hb.isAlgebraic⟩
  obtain ⟨σ, hσ⟩ := IsAlgClosure.equivOfEquivAux K K t.toRingEquiv
  have he : ∀ a : S, σ (algebraMap S K a) = algebraMap S K (t a) :=
    fun a => DFunLike.congr_fun hσ a
  refine ⟨σ.toRingHom, fun a => ?_, fun h => ?_⟩
  · have h1 := he (algebraMap k S a)
    rw [t.commutes] at h1
    exact h1
  · have hx' : algebraMap S K (e (MvPolynomial.X i)) = x := by
      rw [show algebraMap S K (e (MvPolynomial.X i)) =
        MvPolynomial.aeval (Subtype.val : s → K) (MvPolynomial.X i) from rfl,
        MvPolynomial.aeval_X]
    have ht : t (e (MvPolynomial.X i)) = e (MvPolynomial.X i) + 1 := by
      simp [t, translationEquiv]
    have h1 := he (e (MvPolynomial.X i))
    rw [ht, map_add, map_one, hx', show σ x = x from h] at h1
    exact one_ne_zero (add_left_cancel (show x + 1 = x + 0 by rw [← h1, add_zero]))

theorem fixedField_of_isAlgClosed [Algebra k K] [IsAlgClosed k] [IsAlgClosed K] :
    FixedField (algebraMap k K) := by
  intro x hx
  have ha : IsAlgebraic k x := by
    by_contra ht
    obtain ⟨σ, hs, hn⟩ := exists_move_transcendental (k := k) (x := x) ht
    exact hn (hx σ hs)
  have he := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K)
  exact IntermediateField.mem_bot.mp (he ▸ mem_algebraicClosure_iff.mpr ha)

variable {X : Type w} {a b : ℕ}

theorem innerRank_of_isAlgClosed [Algebra k K] [IsAlgClosed k] [IsAlgClosed K]
    (A : Mat (Series k X) a b) :
    innerRank A = innerRank (A.map (map (algebraMap k K))) :=
  innerRank_of_fixedField fixedField_of_isAlgClosed A

theorem innerRank_of_algebraicClosure (φ : k →+* K) (A : Mat (Series k X) a b)
    (h : innerRank A = innerRank (A.map (map (algebraMap k (AlgebraicClosure k))))) :
    innerRank A = innerRank (A.map (map φ)) := by
  let _ := φ.toAlgebra
  let L := AlgebraicClosure K
  let E := AlgebraicClosure k
  let ψ : E →ₐ[k] L := IsAlgClosed.lift
  let _ := ψ.toRingHom.toAlgebra
  have he : (A.map (map (algebraMap k E))).map (map (algebraMap E L)) =
      (A.map (map φ)).map (map (algebraMap K L)) := by
    ext i j w
    exact ψ.commutes _
  refine le_antisymm ?_ (innerRank_map_le (mapRingHom φ) A)
  calc innerRank A = _ := h
    _ = _ := innerRank_of_isAlgClosed (K := L) _
    _ = _ := congrArg innerRank he
    _ ≤ _ := innerRank_map_le (mapRingHom (algebraMap K L)) _

theorem innerRank_of_perfect [PerfectField k] (φ : k →+* K) (A : Mat (Series k X) a b) :
    innerRank A = innerRank (A.map (map φ)) := by
  have : IsGalois k (AlgebraicClosure k) := {}
  exact innerRank_of_algebraicClosure φ A (innerRank_galois A)

theorem innerRank_degreewise_of_perfect [PerfectField k] (φ : k →+* K)
    (A : Mat (degreewiseFinite k X) a b) :
    innerRank A = innerRank (A.map (mapDegreewiseFinite φ)) := by
  rw [← innerRank_includeMatrix A, ← innerRank_includeMatrix (A.map _)]
  exact innerRank_of_perfect φ (includeMatrix A)

end B0176.Series
