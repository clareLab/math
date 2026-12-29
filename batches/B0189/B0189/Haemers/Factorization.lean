module

public import B0189.Haemers.Bounds

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open Module

theorem exists_mul_eq_rank {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M : Matrix ι κ K) :
    ∃ (X : Matrix ι (Fin M.rank) K) (Y : Matrix (Fin M.rank) κ K), X * Y = M := by
  let f := M.mulVecLin
  let U := LinearMap.range f
  let e : U ≃ₗ[K] (Fin M.rank → K) := (Module.finBasis K U).equivFun
  let x := U.subtype.comp e.symm.toLinearMap
  let y := e.toLinearMap.comp f.rangeRestrict
  refine ⟨LinearMap.toMatrix' x, LinearMap.toMatrix' y, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro z
  change ((e.symm (e (f.rangeRestrict z))) : ι → K) = f z
  rw [e.symm_apply_apply]
  rfl

theorem exists_factorization_of_fit {K : Type} [Field K] {G : Graph} {t : ℕ}
    {M : Matrix (Fin G.n × Fin t) (Fin G.n × Fin t) K} (hM : IsFittingMatrix G t M) :
    ∃ (X : Fin G.n → Matrix (Fin t) (Fin M.rank) K)
      (Y : Fin G.n → Matrix (Fin M.rank) (Fin t) K),
      (∀ v, X v * Y v = 1) ∧ ∀ v w, ¬ G.rel v w → X v * Y w = 0 := by
  obtain ⟨X, Y, rfl'⟩ := exists_mul_eq_rank M
  refine ⟨fun v => of fun i k => X (v, i) k, fun w => of fun k j => Y k (w, j),
    fun v => ?_, fun v w h => ?_⟩
  · ext i j
    change (X * Y) (v, i) (v, j) = _
    rw [rfl', hM.1, Matrix.one_apply]
  · ext i j
    change (X * Y) (v, i) (w, j) = _
    rw [rfl', hM.2 v w h, Matrix.zero_apply]

theorem fractionalHaemersBound_le_of_factorization {K : Type} [Field K] {G : Graph} {t d : ℕ}
    (ht : 0 < t) (X : Fin G.n → Matrix (Fin t) (Fin d) K)
    (Y : Fin G.n → Matrix (Fin d) (Fin t) K)
    (h : ∀ v, X v * Y v = 1) (ho : ∀ v w, ¬ G.rel v w → X v * Y w = 0) :
    fractionalHaemersBound K G ≤ (d : ℝ) / t := by
  refine fractionalHaemersBound_le_of_product
    (of fun a k => X a.1 a.2 k) (of fun k a => Y a.1 k a.2) ht
    ⟨fun v i j => ?_, fun v w hvw i j => ?_⟩
  · change (X v * Y v) i j = _
    rw [h, Matrix.one_apply]
  · change (X v * Y w) i j = _
    rw [ho v w hvw, Matrix.zero_apply]

end B0189

end
