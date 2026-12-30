module

public import B0191.Hyperlinear.CovarianceOrder

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology Matrix

variable {ι : Type} [Fintype ι] {d : ℕ}

theorem familyPairing_mul (A : ComplexMatrix d) (X Y : ι → ComplexMatrix d) :
    familyPairing (fun i => A * X i) Y = A * familyPairing X Y := by
  simp only [familyPairing, Finset.mul_sum, mul_assoc]

theorem familyProduct_pairing {X : ι → ComplexMatrix d} (hx : IsContractiveFamily X)
    (Y : ι → ComplexMatrix d) :
    ‖familyVector (fun i => X i * familyPairing Y X) -
        familyVector (fun i => Y i * familyPairing X X)‖ ≤
      ‖familyVector (familyProduct X Y) - familyVector (familyProduct Y X)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← map_sub, ← map_sub,
    familyVector_sq, familyVector_sq, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := pow_le_pow_left₀ (norm_nonneg _)
    (hx.pairing_le ((fun j => X i * Y j) - (fun j => Y i * X j))) 2
  rw [← familyPairing_sub, familyPairing_mul, familyPairing_mul, familyVector_sq] at hh
  exact hh

theorem familyProduct_multiplier {X Y : ι → ComplexMatrix d}
    (hx : IsContractiveFamily X) (hy : IsContractiveFamily Y) :
    ‖familyVector (fun i => X i * familyPairing Y X) - familyVector Y‖ ≤
      ‖familyVector (familyProduct X Y) - familyVector (familyProduct Y X)‖ +
      ‖matrixVector (familyComplement X)‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (familyVector (fun i => Y i * familyPairing X X)) _).trans
      (add_le_add (familyProduct_pairing hx Y) ?_)
  rw [norm_sub_rev, ← map_sub]
  have he : Y - (fun i => Y i * familyPairing X X) = fun i => Y i * familyComplement X := by
    funext i
    rw [Pi.sub_apply, familyComplement, mul_sub, mul_one]
  rw [he]
  exact hy.2 _

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H)

def multiplier (n : ℕ) := familyPairing (M.image n) (M.X n)

theorem product_difference :
    Tendsto (fun n => ‖familyVector (familyProduct (M.X n) (M.image n)) -
      familyVector (familyProduct (M.image n) (M.X n))‖) (hyperfilter ℕ) (𝓝 0) := by
  have ht := M.product_left.sqrt.add M.product_right.sqrt
  rw [Real.sqrt_zero, add_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (familyVector
    (applyToFamily (M.R n) (familyProduct (M.X n) (M.X n)))) _).trans ?_
  rw [norm_sub_rev (familyVector (familyProduct (M.X n) (M.image n)))]

theorem multiplier_approximation :
    Tendsto (fun n => ‖familyVector (fun i => M.X n i * M.multiplier n) -
      familyVector (M.image n)‖) (hyperfilter ℕ) (𝓝 0) := by
  have ht := M.product_difference.add M.complement
  rw [add_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => familyProduct_multiplier (M.contractive n) (M.image_contractive n)) ht

theorem multiplier_trace :
    Tendsto (fun n => normalizedTrace (M.multiplier n)) (hyperfilter ℕ) (𝓝 (1 / 2)) := by
  refine M.resolvent_trace_limit.congr fun n => ?_
  let X := M.X n
  let Y := M.image n
  have he : familyColumns Y = M.R n * familyColumns X := by
    unfold Y image applyToFamily
    rw [familyColumns_columnFamily]
  have ht : (familyPairing Y X).trace = (familyColumns Y * (familyColumns X)ᴴ).trace := by
    rw [familyPairing, Matrix.trace_sum, Matrix.trace_mul_comm (familyColumns Y), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_mul_comm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (finProdFinEquiv : Fin (U.size n) × Fin (U.size n) ≃ _),
      Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.conjTranspose_apply,
      familyColumns_apply]
  change (familyCovariance X * M.R n).trace.re / _ = (familyPairing Y X).trace.re / _
  rw [ht, he, Matrix.mul_assoc, Matrix.trace_mul_comm (familyCovariance X)]
  rfl

end MaximizingFamily

end

end B0191
