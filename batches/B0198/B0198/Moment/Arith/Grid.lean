module

public import B0198.Moment.Arith.Conditions
public import B0198.Moment.Arith.Supports
public import B0198.Moment.Arith.GridLists
public import B0198.Moment.Arith.GridCells
public import B0198.Arithmetic.LocalClasses
public import B0198.Arithmetic.LocalMass
public import B0198.Arithmetic.Mertens
public import B0198.Arithmetic.IdealLattice

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Filter Topology
open scoped nonZeroDivisors Classical

variable {F : Type*} [Field F] [NumberField F]

theorem localWeight_le_one (S : Finset (PrimeIdeal F)) (ξ : LocalClasses S) :
    localWeight S ξ ≤ 1 := by
  unfold localWeight
  apply inv_le_one_of_one_le₀
  calc (1 : ℝ) = ∏ _p : S, (1 : ℝ) := by simp
    _ ≤ ∏ p : S, primeNorm p.val ^ discriminantExponent p.val (ξ.1 p) :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p _ =>
        one_le_pow₀ (le_trans (by norm_num) (primeNorm_two_le p.val))

theorem one_le_inv_localWeight (S : Finset (PrimeIdeal F)) (ξ : LocalClasses S) :
    1 ≤ (localWeight S ξ)⁻¹ :=
  (one_le_inv₀ (localWeight_pos S ξ)).mpr (localWeight_le_one S ξ)

theorem sum_powerset_inv_le {Z C : ℝ}
    (h : |reciprocalSum (fun _ : PrimeIdeal F => True) Z - Real.log (Real.log Z)| ≤ C) :
    ∑ t ∈ (primesUpTo F Z).powerset, ∏ q ∈ t, (primeNorm q)⁻¹ ≤
      Real.exp (Real.log (Real.log Z) + C) := by
  rw [← Finset.prod_one_add]
  calc ∏ q ∈ primesUpTo F Z, (1 + (primeNorm q)⁻¹)
      ≤ ∏ q ∈ primesUpTo F Z, Real.exp (primeNorm q)⁻¹ :=
        Finset.prod_le_prod₀ (fun q _ => by have := primeNorm_pos q; positivity) fun q _ => by
          linarith [Real.add_one_le_exp (primeNorm q)⁻¹]
    _ = Real.exp (reciprocalSum (fun _ : PrimeIdeal F => True) Z) := by
        rw [← Real.exp_sum]
        simp [reciprocalSum]
    _ ≤ Real.exp (Real.log (Real.log Z) + C) := by
        apply Real.exp_le_exp.mpr
        linarith [(abs_le.mp h).2]

end B0198.Moment.Arith
