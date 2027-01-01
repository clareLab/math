module

public import B0199.Galois.Frobenius
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

noncomputable section

namespace B0199.Cyclic

variable (p : ℕ) [Fact p.Prime] {m : ℕ}

theorem tensorColumns_single (i : Fin m) (j : Fin (p - 1)) :
    tensorColumns p m (Pi.single (finProdFinEquiv (i, j)) 1) =
      fun j' => if j' = j then (Pi.single i 1 : SpaceP p m) else 0 := by
  funext j' i'
  change (Pi.single (finProdFinEquiv (i, j)) (1 : ℚ_[p]) : SpaceP p (m * (p - 1)))
    (finProdFinEquiv (i', j')) = _
  by_cases hj : j' = j
  · subst hj
    by_cases hi : i' = i
    · subst hi
      simp
    · simp [finProdFinEquiv.injective.eq_iff, hi]
  · simp [finProdFinEquiv.injective.eq_iff, hj]

theorem trace_tensorMap_mul_coefficientMap (f : Module.End ℚ_[p] (SpaceP p m))
    (B : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ_[p]) :
    LinearMap.trace ℚ_[p] _ (tensorMap p f * coefficientMap p m B) =
      LinearMap.trace ℚ_[p] _ f * Matrix.trace B := by
  have key : ∀ i j, (tensorMap p f * coefficientMap p m B) (Pi.single (finProdFinEquiv (i, j)) 1)
      (finProdFinEquiv (i, j)) = B j j * f (Pi.single i 1) i := by
    intro i j
    change tensorColumns p m (tensorMap p f (coefficientMap p m B
      (Pi.single (finProdFinEquiv (i, j)) 1))) j i = _
    rw [tensorColumns_tensorMap, tensorColumns_coefficientMap, tensorColumns_single]
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [LinearMap.trace_eq_matrix_trace ℚ_[p] (Pi.basisFun ℚ_[p] _),
    LinearMap.trace_eq_matrix_trace ℚ_[p] (Pi.basisFun ℚ_[p] _)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [key, mul_comm]

theorem trace_tensorMap_mul_zetaOp_pow (f : Module.End ℚ_[p] (SpaceP p m)) (k : ℕ) :
    LinearMap.trace ℚ_[p] _ (tensorMap p f * zetaOp p m ^ k) =
      LinearMap.trace ℚ_[p] _ f * Matrix.trace (companionP p ^ k) := by
  rw [zetaOp_pow, trace_tensorMap_mul_coefficientMap]

theorem tensorMap_mul_zetaOp_pow_mul_half (f g : Module.End ℚ_[p] (SpaceP p m)) (k : ℕ) :
    tensorMap p f * zetaOp p m ^ k * ((2 : ℚ_[p])⁻¹ • (1 + tensorMap p g)) =
      (2 : ℚ_[p])⁻¹ • (tensorMap p (f * (1 + g)) * zetaOp p m ^ k) := by
  have hcomm : Commute (zetaOp p m ^ k) (tensorMap p g) :=
    Commute.pow_left (LinearMap.ext fun y => zetaOp_tensorMap p g y) _
  change tensorMapAlgHom p f * zetaOp p m ^ k * ((2 : ℚ_[p])⁻¹ • (1 + tensorMapAlgHom p g)) =
    (2 : ℚ_[p])⁻¹ • (tensorMapAlgHom p (f * (1 + g)) * zetaOp p m ^ k)
  rw [map_mul, map_add, map_one, mul_smul_comm, mul_add, mul_add, mul_one, mul_one, add_mul,
    mul_assoc (tensorMapAlgHom p f) (zetaOp p m ^ k), show zetaOp p m ^ k * tensorMapAlgHom p g =
      tensorMapAlgHom p g * zetaOp p m ^ k from hcomm.eq, mul_assoc]

theorem mul_half_projection {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    (P T : Module.End ℚ_[p] V) (hPT : P * T = T * P) (hT : T * T = 1) :
    T * (P * ((2 : ℚ_[p])⁻¹ • (1 + T))) = P * ((2 : ℚ_[p])⁻¹ • (1 + T)) := by
  rw [← mul_assoc, ← hPT, mul_assoc, mul_smul_comm, mul_add, mul_one, hT, add_comm]

theorem trace_eq_finrank_range {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] (f : Module.End ℚ_[p] V) (hf : ∀ x, f (f x) = f x) :
    LinearMap.trace ℚ_[p] V f = (Module.finrank ℚ_[p] (LinearMap.range f) : ℚ_[p]) :=
  LinearMap.IsProj.trace ⟨fun x => LinearMap.mem_range_self f x, fun _ ⟨y, hy⟩ => hy ▸ hf y⟩

end B0199.Cyclic
