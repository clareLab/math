module

public import B0198.Cohomology.HilbertNinety

public section

namespace B0198.Cohomology

open scoped Topology
open Filter

theorem locallyConstant_orbit {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] (u : Lˣ) :
    IsLocallyConstant (fun g : Gal(L/K) => g • u) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have hc : Continuous (fun h => g⁻¹ * h) := continuous_const.mul continuous_id
  have hm : g⁻¹ * g ∈ MulAction.stabilizer Gal(L/K) (u : L) := by
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    ((stabilizer_isOpen_of_isIntegral (u : L)).mem_nhds hm)] with h hh
  have e : (g⁻¹ * h) • u = u := Units.ext (MulAction.mem_stabilizer_iff.mp hh)
  rw [mul_smul] at e
  exact inv_smul_eq_iff.mp e

theorem kummerInjection : Statements.KummerInjection := by
  intro K L _ _ _ _ n hn c hc hb
  obtain ⟨b, hb, rfl⟩ := hb
  have hf (g h : Gal(L/K)) : b (g * h) ^ n = b g ^ n * (g • b h ^ n) := by
    have e := hc g h
    rw [coboundary, div_pow, mul_pow, div_eq_one, ← smul_pow'] at e
    exact e.symm
  obtain ⟨u, hu⟩ := hilbertNinety K L (fun g => b g ^ n) (hb.comp (· ^ n)) hf
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (u : L) hn
  have hne : x ≠ 0 := fun h => u.ne_zero (hx.symm.trans (by rw [h, zero_pow hn.ne']))
  let v := Units.mk0 x hne
  have hv : v ^ n = u := Units.ext ((Units.val_pow_eq_pow_val _ _).trans hx)
  refine ⟨fun g => b g * (g • v) / v, ?_, ?_, ?_⟩
  · exact (hb.mul (locallyConstant_orbit v)).div (IsLocallyConstant.const v)
  · intro g
    rw [div_pow, mul_pow, ← smul_pow', hv, hu, div_mul_cancel, div_self']
  · funext g h
    simp only [coboundary, AlgEquiv.smul_units_def, map_div, map_mul]
    change b g * (g • v) / v * ((g • b h) * ((g * h) • v) / (g • v)) /
      (b (g * h) * ((g * h) • v) / v) = _
    rw [mul_div_assoc (b g), mul_div_assoc (g • b h), mul_mul_mul_comm,
      div_mul_div_cancel',
      mul_div_assoc (b (g * h)), mul_div_mul_right_eq_div]
    rfl

end B0198.Cohomology
