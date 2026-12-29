module

public import B0189.Haemers.Factorization

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open Module

variable {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem exists_mul_mul_eq_one_of_rank (M : Matrix ι κ K) :
    ∃ (L : Matrix (Fin M.rank) ι K) (R : Matrix κ (Fin M.rank) K), L * M * R = 1 := by
  let f := M.mulVecLin
  let U := LinearMap.range f
  let e : U ≃ₗ[K] (Fin M.rank → K) := (Module.finBasis K U).equivFun
  obtain ⟨l, hl⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let L := e.toLinearMap.comp l
  let R := r.comp e.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' R, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
    Matrix.toLin'_one]
  apply LinearMap.ext
  intro z
  have he : f (r (e.symm z)) = U.subtype (e.symm z) :=
    congrArg U.subtype (LinearMap.congr_fun hr (e.symm z))
  change e (l (f (r (e.symm z)))) = z
  rw [he, show l (U.subtype (e.symm z)) = e.symm z from LinearMap.congr_fun hl _,
    e.apply_symm_apply]

theorem exists_mul_mul_eq_one_of_le_rank (M : Matrix ι κ K) {s : ℕ} (hs : s ≤ M.rank) :
    ∃ (L : Matrix (Fin s) ι K) (R : Matrix κ (Fin s) K), L * M * R = 1 := by
  obtain ⟨L, R, he⟩ := exists_mul_mul_eq_one_of_rank M
  let e := Fin.castLEEmb hs
  refine ⟨L.submatrix e id, R.submatrix id e, ?_⟩
  have h : L.submatrix e id * M = (L * M).submatrix e id := by
    ext i j
    rfl
  rw [h]
  change (L * M * R).submatrix e e = 1
  rw [he, submatrix_one_embedding]

theorem rank_pos_of_fit {G : Graph} {t : ℕ} (hG : 0 < G.n) (ht : 0 < t)
    {M : Matrix (Fin G.n × Fin t) (Fin G.n × Fin t) K} (h : IsFittingMatrix G t M) :
    0 < M.rank := by
  obtain ⟨X, Y, he, _⟩ := exists_factorization_of_fit h
  let v : Fin G.n := ⟨0, hG⟩
  have h1 := (rank_mul_le_left (X v) (Y v)).trans (X v).rank_le_card_width
  rw [he, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at h1
  exact ht.trans_le h1

theorem fractionalHaemersBound_empty (K : Type) [Field K] {G : Graph} (hG : G.n = 0) :
    fractionalHaemersBound K G = 0 := by
  refine le_antisymm ?_ (fractionalHaemersBound_nonneg _ _)
  have he : IsFittingMatrix (K := K) G 1 0 := by
    have : IsEmpty (Fin G.n) := by rw [hG]; exact Fin.isEmpty'
    exact ⟨fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  simpa [Matrix.rank_zero] using fractionalHaemersBound_le one_pos he

end B0189

end
