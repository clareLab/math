module

public import B0191.Hyperlinear.CovarianceAdjoint

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {ι : Type} [Fintype ι] {X : ι → ComplexMatrix d}

theorem familyVector_star (X : ι → ComplexMatrix d) :
    ‖familyVector (fun i => star (X i))‖ = ‖familyVector X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq, familyVector_sq]
  simp only [matrixVector_star_norm]

theorem IsContractiveFamily.adjoint (h : IsContractiveFamily X) :
    IsContractiveFamily (fun i => star (X i)) := by
  constructor
  · intro A
    have hh := h.2 (star A)
    rw [← familyVector_star, matrixVector_star_norm] at hh
    simpa only [star_mul, star_star] using hh
  · intro A
    have hh := h.1 (star A)
    rw [← familyVector_star, matrixVector_star_norm] at hh
    simpa only [star_mul, star_star] using hh

theorem familyDisplacement_adjoint (X : ι → ComplexMatrix d) (u : UnitaryMatrix d) :
    familyDisplacement (fun i => star (X i)) u = familyDisplacement X u := by
  have hh (i : ι) : conjugateFamily u (fun j => star (X j)) i =
      star (conjugateFamily u X i) := by
    change u.val * star (X i) * star u.val = star (u.val * X i * star u.val)
    rw [star_mul, star_mul, star_star, mul_assoc]
  have he : conjugateFamily u (fun j => star (X j)) - (fun i => star (X i)) =
      (fun i => star ((conjugateFamily u X - X) i)) := by
    funext i
    rw [Pi.sub_apply, hh, Pi.sub_apply, star_sub]
  rw [familyDisplacement, familyDisplacement, ← map_sub, he, familyVector_star, map_sub]

theorem familyCovariance_sum (X : ι → ComplexMatrix d) (a b : Fin d) :
    (∑ i, X i * star (X i)) a b =
      ∑ j : Fin d, familyCovariance X (finProdFinEquiv (a, j)) (finProdFinEquiv (b, j)) := by
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.star_apply, familyCovariance_apply]
  exact Finset.sum_comm

variable {G : Type} {S : Finset G} {U : G → UnitaryMatrix d} {c ε : ℝ}

theorem IsMaximizingCovariance.adjoint
    (h : IsMaximizingCovariance S U ε c (familyCovariance X))
    (hc : 0 < c) (hd : 0 < d) (hε : 0 ≤ ε) :
    familyCovariance (fun i => star (X i)) = familyCovariance X := by
  obtain ⟨hx, hu⟩ := (covarianceBounds_iff S U hε X).mp h.1
  apply h.unique hc hd _ (covarianceObjective_adjoint X hc.le).ge
  rw [covarianceBounds_iff S U hε]
  refine ⟨hx.adjoint, fun g hg => ?_⟩
  rw [familyDisplacement_adjoint]
  exact hu g hg

theorem IsMaximizingCovariance.sum_eq
    (h : IsMaximizingCovariance S U ε c (familyCovariance X))
    (hc : 0 < c) (hd : 0 < d) (hε : 0 ≤ ε) :
    ∑ i, star (X i) * X i = ∑ i, X i * star (X i) := by
  ext a b
  rw [familyCovariance_sum X, ← h.adjoint hc hd hε, ← familyCovariance_sum]
  simp only [star_star]

end

end B0191
