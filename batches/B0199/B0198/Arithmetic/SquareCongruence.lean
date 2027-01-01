module

public import B0198.Arithmetic.ResidueField
public import B0198.Arithmetic.QuadraticOrder

public section

namespace B0198.Arithmetic

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
open scoped WithZero

theorem exists_add_square {k : Type*} [NormedField k] [IsUltrametricDist k]
    [ProperSpace k] (c : k) (hc : ‖c‖ < 1) : ∃ z : k, z + z ^ 2 = c := by
  let f (z : k) := c - z ^ 2
  have hf (z : k) (hz : ‖z‖ ≤ ‖c‖) : ‖f z‖ ≤ ‖c‖ := by
    rw [show f z = c + -(z ^ 2) by simp [f, sub_eq_add_neg]]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg, norm_pow, sq]
    exact (mul_le_of_le_one_right (norm_nonneg z) (hz.trans hc.le)).trans hz
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall (0 : k) ‖c‖).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (norm_nonneg c)⟩
    (show ContinuousOn (fun z => ‖f z - z‖) _ by unfold f; fun_prop)
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hy := hf z hz
  by_cases he : f z = z
  · exact ⟨z, (sub_eq_iff_eq_add.mp he).symm⟩
  have hl := hm (show f z ∈ Metric.closedBall (0 : k) ‖c‖ by
    rwa [Metric.mem_closedBall, dist_zero_right])
  change ‖f z - z‖ ≤ ‖f (f z) - f z‖ at hl
  have heq : f (f z) - f z = -(f z - z) * (f z + z) := by unfold f; ring
  rw [heq, norm_mul, norm_neg] at hl
  exact False.elim ((mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt ((max_le hy hz).trans_lt hc))).not_ge hl)

theorem isSquare_of_norm_sub_one {k : Type*} [NormedField k] [IsUltrametricDist k]
    [ProperSpace k] (x : k) (hx : ‖x - 1‖ < ‖(2 : k) ^ 2‖) : IsSquare x := by
  have ht := (norm_nonneg _).trans_lt hx
  obtain ⟨z, hz⟩ := exists_add_square ((x - 1) / 2 ^ 2)
    (by rw [norm_div]; exact (div_lt_one ht).mpr hx)
  have he := (eq_div_iff (norm_pos_iff.mp ht)).mp hz
  refine ⟨1 + 2 * z, ?_⟩
  linear_combination -he

theorem localSquareCriterion : Statements.LocalSquareCriterion := by
  intro K _ _ p x hx
  let := properSpace_adicCompletion p
  apply isSquare_of_norm_sub_one
  rw [Valued.toNormedField.norm_lt_iff]
  let i := algebraMap K (p.adicCompletion K)
  change Valued.v (i (algebraMap (𝓞 K) K x) - 1) < Valued.v ((2 : p.adicCompletion K) ^ 2)
  rw [← map_one i, ← map_sub, ← map_one (algebraMap (𝓞 K) K), ← map_sub,
    ← map_ofNat i 2, ← map_pow]
  have hv (y : K) : Valued.v (i y) = p.valuation K y :=
    valuedAdicCompletion_eq_valuation' p y
  rw [hv, hv, valuation_of_algebraMap, map_pow]
  have he := ord_valuation p (Units.mk0 2 (by simp))
  rw [Units.val_mk0] at he
  rw [he, sq, ← exp_add]
  refine ((p.intValuation_le_pow_iff_mem _ _).mpr hx).trans_lt ?_
  rw [exp_lt_exp]
  omega

end B0198.Arithmetic
