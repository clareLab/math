module

public import B0198.Cohomology.StageResidues
import Mathlib.Topology.Algebra.ClopenNhdofOne

public section

namespace B0198.Cohomology

open JannsenWingberg.TamePresentation

theorem tame_stage_coordinates {q : ℕ} (hq : 1 < q) (ho : Odd q) :
    HasTameCoordinates (sigma q) (tau q) := by
  have pos := Nat.zero_lt_one.trans hq
  constructor
  · intro x
    rw [mem_closure_iff]
    intro U hu hx
    have hc : Continuous (fun t : Carrier q => x * t) := continuous_const.mul continuous_id
    obtain ⟨V, hv⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hu.preimage hc) (by simpa using hx)
    obtain ⟨m, hm⟩ := exists_stageKernel_le_openNormalSubgroup pos 1 V
    let r := stageProjection q 1 m
    obtain ⟨⟨a, b⟩, e⟩ := stage_powers_surjective hq zero_lt_one m (r x)
    let y := tau q ^ a.val * sigma q ^ b.val
    have eq : r y = r x := by
      unfold y
      rw [map_mul, map_pow, map_pow]
      exact e
    have h : x⁻¹ * y ∈ stageKernel q 1 m := by
      apply (QuotientGroup.eq_one_iff _).mp
      change r (x⁻¹ * y) = 1
      rw [map_mul, map_inv, eq, inv_mul_cancel]
    have hy : x * (x⁻¹ * y) ∈ U := hv (hm h)
    exact ⟨y, by simpa using hy, (a.val, b.val), rfl⟩
  intro U hu
  obtain ⟨V, hv⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hu U.one_mem
  obtain ⟨m, hm⟩ := exists_stageKernel_le_openNormalSubgroup pos 1 V
  have hi : tau q ^ inertiaPeriod q 1 m ∈ stageKernel q 1 m := by
    apply (QuotientGroup.eq_one_iff _).mp
    change stageProjection q 1 m (_ ^ _) = 1
    rw [map_pow, stage_tau_pow]
  have hf : sigma q ^ frobeniusPeriod 1 m ∈ stageKernel q 1 m := by
    apply (QuotientGroup.eq_one_iff _).mp
    change stageProjection q 1 m (_ ^ _) = 1
    rw [map_pow, stage_sigma_pow]
  obtain ⟨i, j, ci, cj, e⟩ := stage_residues hq m
  refine ⟨_, _, inertiaPeriod_pos hq zero_lt_one m, frobeniusPeriod_pos zero_lt_one m,
    hv (hm hi), hv (hm hf), _, _, ci.comp (fun a => a % (2 * inertiaPeriod q 1 m)),
    cj.comp (fun b => b % (2 * frobeniusPeriod 1 m)), fun a b => ?_⟩
  have h : 2 * frobeniusPeriod 1 m ∣ frobeniusPeriod 2 m := by simp [frobeniusPeriod]
  simp only [Function.comp_apply, (e a b).1, (e a b).2,
    Nat.mod_mod_of_dvd _ (double_inertia_period ho m), Nat.mod_mod_of_dvd _ h, and_self]

end B0198.Cohomology
