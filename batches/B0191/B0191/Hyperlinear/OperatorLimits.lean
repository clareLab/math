module

public import B0191.Hyperlinear.CovarianceConcentration

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H)

abbrev operatorSize (U : UnitaryModel G) (n : ℕ) := U.size n * U.size n

def IsNull (A : ∀ n, ComplexMatrix (operatorSize U n)) : Prop :=
  Tendsto (fun n => Spectral.hilbertSchmidtSq (A n) / (M.c n * U.size n))
    (hyperfilter ℕ) (𝓝 0)

def Commutes (u : UnitarySequence (operatorSize U)) : Prop :=
  M.IsNull (fun n => M.R n * (u n).val - (u n).val * M.R n)

variable {M} {A B : ∀ n, ComplexMatrix (operatorSize U n)}
  {u v : UnitarySequence (operatorSize U)}

theorem IsNull.add (ha : M.IsNull A) (hb : M.IsNull B) :
    M.IsNull (fun n => A n + B n) := by
  unfold IsNull at *
  have ht := (ha.const_mul 2).add (hb.const_mul 2)
  rw [mul_zero, add_zero] at ht
  have hn n : 0 ≤ M.c n * U.size n := mul_nonneg (M.positive n).le (Nat.cast_nonneg _)
  refine squeeze_zero (fun n => div_nonneg (Spectral.hilbertSchmidtSq_nonneg _) (hn n))
    (fun n => ?_) ht
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (Spectral.hilbertSchmidtSq_add_le _ _) (hn n)

theorem IsNull.neg (ha : M.IsNull A) : M.IsNull (fun n => -A n) := by
  unfold IsNull at *
  refine ha.congr fun n => ?_
  simp only [Spectral.hilbertSchmidtSq_eq_trace, Matrix.conjTranspose_neg, neg_mul_neg]

theorem IsNull.left (ha : M.IsNull A) (v : UnitarySequence (operatorSize U)) :
    M.IsNull (fun n => (v n).val * A n) := by
  unfold IsNull at *
  exact ha.congr (fun n => by rw [Spectral.hilbertSchmidtSq_unitary_mul (v n).property])

theorem IsNull.right (ha : M.IsNull A) (v : UnitarySequence (operatorSize U)) :
    M.IsNull (fun n => A n * (v n).val) := by
  unfold IsNull at *
  exact ha.congr (fun n => by rw [Spectral.hilbertSchmidtSq_mul_unitary (v n).property])

theorem IsNull.congr (ha : M.IsNull A) (he : ∀ n, A n = B n) : M.IsNull B :=
  funext he ▸ ha

theorem Commutes.mul (hu : M.Commutes u) (hv : M.Commutes v) : M.Commutes (u * v) := by
  unfold Commutes at *
  refine ((hu.right v).add (hv.left u)).congr fun n => ?_
  change _ = M.R n * ((u n).val * (v n).val) - (u n).val * (v n).val * M.R n
  rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc, sub_add_sub_cancel]

theorem Commutes.inv (hu : M.Commutes u) : M.Commutes u⁻¹ := by
  unfold Commutes at *
  refine (((hu.left u⁻¹).right u⁻¹).neg).congr fun n => ?_
  let a := (u n).val
  let b := ((u n)⁻¹).val
  have hh : a * b = 1 := (u n).property.2
  have he : b * a = 1 := (u n).property.1
  change -(b * (M.R n * a - a * M.R n) * b) = M.R n * b - b * M.R n
  rw [mul_sub, ← mul_assoc b a, he, one_mul, sub_mul, mul_assoc, mul_assoc, hh,
    mul_one, neg_sub]

theorem Commutes.complement (hu : M.Commutes u) :
    M.IsNull (fun n => (u n).val * (1 - M.R n) - (1 - M.R n) * (u n).val) := by
  unfold Commutes at hu
  refine hu.congr fun n => ?_
  rw [mul_sub, sub_mul, mul_one, one_mul]
  abel

end MaximizingFamily

end

end B0191
