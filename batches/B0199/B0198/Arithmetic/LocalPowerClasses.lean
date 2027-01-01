module

public import B0198.Arithmetic.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.Arithmetic

open Filter Set
open scoped Topology

variable {k : Type*} [NontriviallyNormedField k]

theorem powers_mem_nhds_one [CompleteSpace k] (n : ℕ) (hn : (n : k) ≠ 0) :
    ∀ᶠ x : k in 𝓝 1, ∃ y : k, y ^ n = x := by
  have h := (hasStrictDerivAt_pow n (1 : k)).eventually_right_inverse (by simpa using hn)
  have he : ∀ᶠ x : k in 𝓝 ((1 : k) ^ n), ∃ y : k, y ^ n = x :=
    h.mono fun _ hx => ⟨_, hx⟩
  simpa only [one_pow] using he

theorem locallyConstant_powerClass [CompleteSpace k] (n : ℕ) (hn : (n : k) ≠ 0)
    {X : Type*} [TopologicalSpace X] (g : X → kˣ) (hg : Continuous fun x => (g x).val) :
    IsLocallyConstant (fun x => (QuotientGroup.mk (g x) :
      kˣ ⧸ (powMonoidHom n : kˣ →* kˣ).range)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h : Tendsto (fun y => (g x).val⁻¹ * (g y).val) (𝓝 x) (𝓝 1) := by
    simpa using ((hg.tendsto x).const_mul (g x).val⁻¹)
  filter_upwards [h.eventually (powers_mem_nhds_one n hn)] with y hy
  obtain ⟨z, hz⟩ := hy
  have hz0 : z ≠ 0 := by
    intro he
    have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
    rw [he, zero_pow hn0] at hz
    exact mul_ne_zero (inv_ne_zero (g x).ne_zero) (g y).ne_zero hz.symm
  symm
  refine QuotientGroup.eq.mpr ⟨Units.mk0 z hz0, Units.ext ?_⟩
  rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, hz]
  simp

theorem localPowerClasses : Statements.LocalPowerClasses := by
  intro k _ _ n hn
  have : ProperSpace k := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace k
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm k
  have hc0 : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hc)
  let u := Units.mk0 c hc0
  let R := ‖c ^ n‖
  have hR : 1 < R := by
    unfold R
    rw [norm_pow]
    exact one_lt_pow₀ hc (fun h => hn (by rw [h, Nat.cast_zero]))
  let A := {x : k | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hA : IsCompact A := by
    refine (isCompact_closedBall (0 : k) R).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let g (x : A) := Units.mk0 x.val (norm_pos_iff.mp (zero_lt_one.trans_le x.property.1))
  have hf := (locallyConstant_powerClass n hn g continuous_subtype_val).range_finite
  apply Set.finite_univ_iff.mp
  refine hf.subset ?_
  rintro a _
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨m, hm, hm'⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.ne_zero) hR
  let y := x / (u ^ n) ^ m
  have hy : y.val ∈ A := by
    have he : ‖y.val‖ = ‖x.val‖ / R ^ m := by
      simp [y, u, R, norm_div, norm_zpow]
    change 1 ≤ ‖y.val‖ ∧ ‖y.val‖ ≤ R
    have hr := zero_lt_one.trans hR
    rw [he, le_div_iff₀ (zpow_pos hr m), div_le_iff₀ (zpow_pos hr m), one_mul]
    rw [zpow_add_one₀ hr.ne', mul_comm] at hm'
    exact ⟨hm, hm'.le⟩
  refine ⟨⟨y.val, hy⟩, QuotientGroup.eq.mpr ⟨u ^ m, ?_⟩⟩
  have eg : g ⟨y.val, hy⟩ = y := Units.ext rfl
  rw [eg, powMonoidHom_apply]
  unfold y
  rw [inv_div, div_mul_cancel, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    mul_comm]

end B0198.Arithmetic
