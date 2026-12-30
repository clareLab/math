module

public import B0191.Hyperlinear.SubgroupAverages
public import B0191.Hyperlinear.SquareRootEnergy

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {ι : Type} {d : ℕ}

def familyColumns (X : ι → ComplexMatrix d) : Matrix (Fin (d * d)) ι ℂ :=
  Matrix.of fun a i => X i (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2

def columnFamily (M : Matrix (Fin (d * d)) ι ℂ) : ι → ComplexMatrix d :=
  fun i => Matrix.of fun a b => M (finProdFinEquiv (a, b)) i

theorem familyColumns_apply (X : ι → ComplexMatrix d) (a b : Fin d) (i : ι) :
    familyColumns X (finProdFinEquiv (a, b)) i = X i a b := by
  simp only [familyColumns, Matrix.of_apply, Equiv.symm_apply_apply]

theorem columnFamily_familyColumns (X : ι → ComplexMatrix d) :
    columnFamily (familyColumns X) = X := by
  funext i
  ext a b
  exact familyColumns_apply X a b i

theorem familyColumns_columnFamily (M : Matrix (Fin (d * d)) ι ℂ) :
    familyColumns (columnFamily (d := d) M) = M := by
  ext a i
  obtain ⟨⟨b, c⟩, rfl⟩ := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).surjective a
  exact familyColumns_apply _ b c i

variable [Fintype ι]

def familyCovariance (X : ι → ComplexMatrix d) : ComplexMatrix (d * d) :=
  familyColumns X * (familyColumns X)ᴴ

theorem familyCovariance_posSemidef (X : ι → ComplexMatrix d) :
    (familyCovariance X).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem familyCovariance_apply (X : ι → ComplexMatrix d) (a b c e : Fin d) :
    familyCovariance X (finProdFinEquiv (a, b)) (finProdFinEquiv (c, e)) =
      ∑ i, X i a b * star (X i c e) := by
  simp only [familyCovariance, Matrix.mul_apply, Matrix.conjTranspose_apply,
    familyColumns_apply]

theorem familyCovariance_trace (X : ι → ComplexMatrix d) :
    (familyCovariance X).trace.re / d = ‖familyVector X‖ ^ 2 := by
  rw [familyCovariance, Matrix.trace_mul_comm, ← Spectral.hilbertSchmidtSq_eq_trace,
    Spectral.hilbertSchmidtSq_eq_sum_columns, Finset.sum_div, familyVector_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Spectral.euclideanSq, ← Equiv.sum_comp
    (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)), Fintype.sum_prod_type, matrixVector_sq_eq]
  simp only [familyColumns_apply, Spectral.hilbertSchmidtSq]

theorem exists_columnFamily {D : ComplexMatrix (d * d)} (h : D.PosSemidef) :
    ∃ X : Fin (d * d) → ComplexMatrix d, familyCovariance X = D := by
  let R := cfc Real.sqrt D
  have hr : star R = R := cfc_predicate Real.sqrt D
  refine ⟨columnFamily (d := d) R, ?_⟩
  rw [familyCovariance, familyColumns_columnFamily, ← Matrix.star_eq_conjTranspose, hr]
  exact square_root_mul_self h

end

end B0191
