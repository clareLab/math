module

public import B0198.Arithmetic.ResidueSquares
public import B0198.Arithmetic.SUnitSquares

@[expose] public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped WithZero Classical

variable {K : Type*} [Field K] [NumberField K] (p : PrimeIdeal K)

noncomputable def dyadicOrder (p : PrimeIdeal K) : ℕ :=
  (ord p (Units.mk0 2 (by simp))).toNat

noncomputable def squareModulus (p : PrimeIdeal K) : Ideal (𝓞 K) :=
  p.asIdeal ^ (2 * dyadicOrder p + 1)

noncomputable def completedInteger (p : PrimeIdeal K) : 𝓞 K →+* p.adicCompletion K :=
  (algebraMap K (p.adicCompletion K)).comp (algebraMap (𝓞 K) K)

theorem completedInteger_valuation (x : 𝓞 K) :
    Valued.v (completedInteger p x) = p.intValuation x :=
  (valuedAdicCompletion_eq_valuation' p _).trans (valuation_of_algebraMap _ _)

theorem residue_unit_iff (x : 𝓞 K) :
    IsUnit (Ideal.Quotient.mk (squareModulus p) x) ↔ Valued.v (completedInteger p x) = 1 := by
  let := p.isMaximal
  rw [completedInteger_valuation, p.intValuation_eq_one_iff]
  exact Ideal.Quotient.isUnit_mk_pow_iff_notMem _ (Nat.succ_ne_zero _)

theorem valuation_four :
    Valued.v ((2 : p.adicCompletion K) ^ 2) = exp (-((2 * dyadicOrder p : ℕ) : ℤ)) := by
  have he := localUnit_valuation p (Units.mk0 2 (by simp))
  change Valued.v (algebraMap K (p.adicCompletion K) 2) = _ at he
  rw [map_ofNat] at he
  rw [sq, map_mul, he, ← exp_add, exp_inj]
  unfold dyadicOrder
  push_cast
  have := localOrd_two p
  omega

theorem close_square_class {x y : (p.adicCompletion K)ˣ} (hy : Valued.v y.val = 1)
    (h : Valued.v (x.val - y.val) < Valued.v ((2 : p.adicCompletion K) ^ 2)) :
    squareProjection (p.adicCompletion K) x = squareProjection (p.adicCompletion K) y := by
  let := properSpace_adicCompletion p
  let q := squareProjection (p.adicCompletion K)
  suffices hh : x / y ∈ q.ker from div_eq_one.mp ((map_div q x y).symm.trans hh)
  rw [mem_squareProjection_ker, Units.val_div_eq_div_val]
  apply isSquare_of_norm_sub_one
  rw [Valued.toNormedField.norm_lt_iff, div_sub_one y.ne_zero, map_div₀, hy, div_one]
  exact h

theorem integral_square_approximation (x : (p.adicCompletion K)ˣ) (hx : Valued.v x.val = 1) :
    ∃ r : 𝓞 K, Valued.v (completedInteger p r - x.val) <
      Valued.v ((2 : p.adicCompletion K) ^ 2) := by
  let i := algebraMap K (p.adicCompletion K)
  let v : Valuation (p.adicCompletion K) ℤᵐ⁰ := Valued.v
  have he (y : K) : v (i y) = p.valuation K y := valuedAdicCompletion_eq_valuation' p y
  have := charZero_of_injective_algebraMap i.injective
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (p.denseRange_algebraMap K) x.val
    ‖(2 : p.adicCompletion K) ^ 2‖ (norm_pos_iff.mpr (by norm_num))
  rw [dist_comm, dist_eq_norm, Valued.toNormedField.norm_lt_iff] at hy
  have hu : v ((2 : p.adicCompletion K) ^ 2) ≤ 1 := by
    rw [valuation_four]
    simp
  have hy' : p.valuation K y ≤ 1 := by
    rw [← he, ← sub_add_cancel (i y) x.val]
    exact (v.map_add _ _).trans (max_le (hy.le.trans hu) hx.le)
  let γ := Units.mk0 (v ((2 : p.adicCompletion K) ^ 2)) (by simp)
  obtain ⟨r, hr⟩ := p.exists_valuation_sub_lt_of_integer hy' γ
  change p.valuation K (algebraMap (𝓞 K) K r - y) < v (2 ^ 2) at hr
  rw [← he, map_sub] at hr
  refine ⟨r, ?_⟩
  rw [← sub_add_sub_cancel _ (i y)]
  exact (v.map_add _ _).trans_lt (max_lt hr hy)

end B0198.Arithmetic
