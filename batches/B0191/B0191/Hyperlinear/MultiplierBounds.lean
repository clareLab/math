module

public import B0191.Hyperlinear.MixedIntertwining

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {ι : Type} [Fintype ι] {d : ℕ} {X Y V W : ι → ComplexMatrix d}

theorem familyPairing_conjugation (X Y : ι → ComplexMatrix d) (u : UnitaryMatrix d) :
    familyPairing (conjugateFamily u Y) (conjugateFamily u X) =
      u.val * familyPairing Y X * star u.val := by
  rw [familyPairing, familyPairing, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change u.val * Y i * star u.val * star (u.val * X i * star u.val) = _
  simp only [star_mul, star_star, mul_assoc, ← mul_assoc (star u.val) u.val, u.property.1,
    one_mul]

theorem familyPairing_bound (hy : IsContractiveFamily Y) (hx : IsContractiveFamily X)
    (A : ComplexMatrix d) :
    ‖matrixVector (A * familyPairing Y X)‖ ≤ ‖matrixVector A‖ := by
  rw [← familyPairing_mul]
  exact (hx.pairing_le _).trans (hy.1 A)

theorem familyPairing_left_bound (hy : IsContractiveFamily Y) (hx : IsContractiveFamily X)
    (A : ComplexMatrix d) :
    ‖matrixVector (familyPairing Y X * A)‖ ≤ ‖matrixVector A‖ := by
  rw [← matrixVector_star_norm, star_mul, familyPairing_star]
  exact (familyPairing_bound hx hy _).trans_eq (matrixVector_star_norm _)

theorem family_left_bound (hx : IsContractiveFamily X)
    (hs : ∑ i, star (X i) * X i = ∑ i, X i * star (X i))
    (A : ComplexMatrix d) :
    ‖matrixVector (familyPairing X X * A)‖ ≤ ‖familyVector (fun i => X i * A)‖ := by
  have he : star (familyPairing X X * A) =
      familyPairing (fun i => star (X i * A)) (fun i => star (X i)) := by
    simp only [star_mul, star_sum, familyPairing, star_star, mul_assoc,
      ← Finset.mul_sum, hs]
  rw [← matrixVector_star_norm, he]
  exact (hx.adjoint.pairing_le _).trans_eq (familyVector_star _)

theorem family_cancellation (hx : IsContractiveFamily X) (hy : IsContractiveFamily Y)
    (hv : IsContractiveFamily V) (hw : IsContractiveFamily W)
    (hs : ∑ i, star (X i) * X i = ∑ i, X i * star (X i)) :
    ‖matrixVector (familyPairing W Y - familyPairing V X)‖ ≤
      ‖familyVector (fun i => X i * familyPairing W Y) -
        familyVector (fun i => X i * familyPairing V X)‖ +
      2 * ‖matrixVector (familyComplement X)‖ := by
  let A := familyPairing W Y - familyPairing V X
  have ht := norm_add_le (matrixVector (familyPairing X X * A))
    (matrixVector (familyComplement X * A))
  rw [← matrixVector_add, ← add_mul, show familyPairing X X + familyComplement X = 1 by
    unfold familyComplement; abel, one_mul] at ht
  refine ht.trans (add_le_add ((family_left_bound hx hs A).trans_eq ?_) ?_)
  · rw [← map_sub]
    simp only [A, mul_sub, Pi.sub_def]
  · unfold A
    rw [mul_sub, matrixVector_sub, two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (familyPairing_bound hw hy _) (familyPairing_bound hv hx _))

theorem mixed_multiplier_bound (X W : ι → ComplexMatrix d) (hy : IsContractiveFamily Y)
    (hv : IsContractiveFamily V) :
    ‖familyVector (fun i => X i * familyPairing W Y) - familyVector V‖ ≤
      ‖familyVector (familyProduct X W) - familyVector (familyProduct V Y)‖ +
      ‖matrixVector (familyComplement Y)‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (familyVector (fun i => V i * familyPairing Y Y)) _).trans
      (add_le_add (mixed_product_pairing X hy V W) ?_)
  rw [norm_sub_rev, ← map_sub]
  have he : V - (fun i => V i * familyPairing Y Y) = fun i => V i * familyComplement Y := by
    funext i
    rw [Pi.sub_apply, familyComplement, mul_sub, mul_one]
  rw [he]
  exact hv.2 _

end

end B0191
