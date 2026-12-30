module

public import B0192.Sylvester.MatrixRepresentation

@[expose] public section

namespace B0192

universe u

open Matrix LinearRepresentation

variable {R : Type u} [Ring R] {S : Type*} [Ring S] {U : DivRep R}

theorem DivRep.IsUniversal.columnRank_eq_innerRank (hu : U.IsUniversal)
    (hR : IsSylvesterDomain R) {ι : Type*} [Fintype ι] (A : Matrix ι ι R) :
    columnRank (A.map U.map) = innerRank A := by
  let e := (Fintype.equivFin ι).symm
  have h := hu.rightRank_eq_innerRank hR (A.submatrix e e)
  rwa [rightRank_eq_columnRank, ← Matrix.submatrix_map, columnRank_submatrix,
    innerRank_submatrix_equiv] at h

theorem LinearRepresentation.innerRank_bordered_of_value_zero
    (hu : U.IsUniversal) (hR : IsSylvesterDomain R) {ρ : LinearRepresentation R}
    (hρ : ρ.IsAdmissible U.map) (hz : ρ.value U.map = 0) :
    innerRank ρ.bordered.matrix = Fintype.card ρ.ι := by
  have hn : ¬ IsUnit (ρ.bordered.matrix.map U.map) := by
    exact fun h => (isAdmissible_bordered_iff hρ).1 h hz
  have hle := innerRank_le_width ρ.bordered.matrix
  have hlo : Fintype.card ρ.ι ≤ innerRank ρ.bordered.matrix := by
    rw [← columnRank_of_isUnit (show IsUnit (ρ.matrix.map U.map) from hρ),
      hu.columnRank_eq_innerRank hR]
    exact innerRank_le_of_eq_submatrix _ Sum.inl Sum.inl rfl
  rw [isUnit_iff_columnRank_eq, hu.columnRank_eq_innerRank hR] at hn
  change innerRank ρ.bordered.matrix ≠ Fintype.card (ρ.ι ⊕ Unit) at hn
  change innerRank ρ.bordered.matrix ≤ Fintype.card (ρ.ι ⊕ Unit) at hle
  rw [Fintype.card_sum, Fintype.card_unit] at hn hle
  omega

theorem LinearRepresentation.dotProduct_eq_zero [IsStablyFiniteRing S]
    {ρ : LinearRepresentation R} (h : innerRank ρ.bordered.matrix = Fintype.card ρ.ι)
    (g : R →+* S) (hg : IsUnit (ρ.matrix.map g)) {v : ρ.ι → S}
    (hv : ρ.matrix.map g *ᵥ v = g ∘ ρ.right) : (g ∘ ρ.left) ⬝ᵥ v = 0 := by
  obtain ⟨n, P, Q, hn, hPQ⟩ := exists_eq_mul_innerRank ρ.bordered.matrix
  let A := (P.submatrix Sum.inl id).map g
  let B := (Q.submatrix id Sum.inl).map g
  let p := fun k => g (P (.inr ()) k)
  let q := fun k => g (Q k (.inr ()))
  have he (a b) : g (ρ.bordered.matrix a b) = ∑ k, g (P a k) * g (Q k b) := by
    rw [hPQ, Matrix.mul_apply, map_sum]
    simp only [map_mul]
  have hAB : ρ.matrix.map g = A * B := by
    ext a b
    exact he (.inl a) (.inl b)
  have hl : g ∘ ρ.left = p ᵥ* B := by
    funext a
    exact he (.inr ()) (.inl a)
  have hr : g ∘ ρ.right = A *ᵥ q := by
    funext a
    exact he (.inl a) (.inr ())
  have hpq : p ⬝ᵥ q = 0 := by
    exact (he (.inr ()) (.inr ())).symm.trans (map_zero g)
  let C := B * Ring.inverse (ρ.matrix.map g)
  have hAC : A * C = 1 := by
    unfold C
    rw [← Matrix.mul_assoc, ← hAB, Ring.mul_inverse_cancel _ hg]
  have hCA : C * A = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq ρ.ι (Fin n) S (by rw [Fintype.card_fin, hn, h])).1 hAC
  have hBv : B *ᵥ v = q := by
    rw [hr, hAB, ← mulVec_mulVec] at hv
    have hh := congrArg (fun w => C *ᵥ w) hv
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hCA, Matrix.one_mul, one_mulVec] using hh
  rw [hl, ← dotProduct_mulVec, hBv, hpq]

end B0192
