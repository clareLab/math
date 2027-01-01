module

public import B0198.RamifiedCharacters.Arithmetic.SubgroupHilbertNinety
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

theorem unit_orbit {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (H : Subgroup Gal(L/K)) (u : Lˣ) : IsLocallyConstant (fun g : H => g.val • u) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hc : Continuous (fun t : H => g.val⁻¹ * t.val) :=
    continuous_const.mul continuous_subtype_val
  have mem : g.val⁻¹ * g.val ∈ MulAction.stabilizer Gal(L/K) u.val := by
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    ((stabilizer_isOpen_of_isIntegral u.val).mem_nhds mem)] with t ht
  have e : (g.val⁻¹ * t.val) • u = u := Units.ext (MulAction.mem_stabilizer_iff.mp ht)
  rw [mul_smul] at e
  exact inv_smul_eq_iff.mp e

theorem kummer_injectivity : Statements.KummerInjectivity := by
  intro K L _ _ _ _ H n hn b hb h
  have cross (g t : H) : b (g * t) ^ n = b g ^ n * (g.val • b t ^ n) := by
    have e := h g t
    rw [div_pow, mul_pow, div_eq_one, ← smul_pow'] at e
    exact e.symm
  obtain ⟨u, hu⟩ := subgroup_hilbert_ninety H (fun g => b g ^ n) (hb.comp (· ^ n)) cross
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq u.val hn
  have ne : x ≠ 0 := fun e => u.ne_zero (hx.symm.trans (by rw [e, zero_pow hn.ne']))
  let v := Units.mk0 x ne
  have hv : v ^ n = u := Units.ext ((Units.val_pow_eq_pow_val _ _).trans hx)
  refine ⟨fun g => b g * (g.val • v) / v, (hb.mul (unit_orbit H v)).div
    (IsLocallyConstant.const v), ?_, ?_⟩
  · intro g
    rw [div_pow, mul_pow, ← smul_pow', hv, hu, div_mul_cancel, div_self']
  intro g t
  simp only [AlgEquiv.smul_units_def, map_div, map_mul]
  change b g * (g.val • v) / v * ((g.val • b t) * ((g * t).val • v) / (g.val • v)) /
    (b (g * t) * ((g * t).val • v) / v) = _
  rw [mul_div_assoc (b g), mul_div_assoc (g.val • b t), mul_mul_mul_comm,
    div_mul_div_cancel', mul_div_assoc (b (g * t)), mul_div_mul_right_eq_div]
  rfl

end B0198.RamifiedCharacters
