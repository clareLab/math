module

public import B0198.Moment.Local.AdmissiblePairing
import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment Topology Filter

variable {D : Datum} {T : Set (Space D.n)}

theorem mem_lat_iff (hT : IsStableLattice D.ρ T) {y : Space D.n} : y ∈ Lat D T ↔ y ∈ T := by
  refine ⟨fun hy => ?_, fun hy => AddSubgroup.subset_closure hy⟩
  obtain ⟨⟨M, rfl⟩, -⟩ := hT
  unfold Lat at hy
  induction hy using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, fun i => by simp, map_zero M⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, fun i =>
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i) (hb i)), map_add M a b⟩
  | neg x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨-a, fun i => by simpa using ha i, map_neg M a⟩

theorem scaled_mem_nhds (hT : IsStableLattice D.ρ T) (k : ℕ) :
    (scaled D T k : Set (Space D.n)) ∈ 𝓝 (0 : Space D.n) := by
  obtain ⟨⟨M, hM⟩, -⟩ := hT
  let C := M.toContinuousLinearEquiv
  set r : ℝ := ‖(2 : ℚ_[2]) ^ k‖ with hr
  have rpos : 0 < r := norm_pos_iff.mpr (pow_ne_zero _ two_ne_zero)
  have hball : IsOpen {z : Space D.n | ∀ i, ‖z i‖ < r} := by
    have e : {z : Space D.n | ∀ i, ‖z i‖ < r} = ⋂ i, {z : Space D.n | ‖z i‖ < r} := by
      ext z
      simp
    rw [e]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).norm) continuous_const
  have h0 : (0 : Space D.n) ∈ C '' {z : Space D.n | ∀ i, ‖z i‖ < r} :=
    ⟨0, fun i => by simpa using rpos, map_zero C⟩
  refine mem_of_superset ((C.isOpenMap _ hball).mem_nhds h0) ?_
  rintro _ ⟨z, hz, rfl⟩
  have z' : ∀ i, ‖((2 : ℚ_[2]) ^ k)⁻¹ * z i‖ ≤ 1 := by
    intro i
    rw [norm_mul, norm_inv, ← hr]
    exact (inv_mul_le_one₀ rpos).mpr (hz i).le
  refine AddSubgroup.mem_map.mpr ⟨M (((2 : ℚ_[2]) ^ k)⁻¹ • z),
    AddSubgroup.subset_closure (by rw [hM]; exact ⟨_, z', rfl⟩), ?_⟩
  change (2 ^ k : ℕ) • M (((2 : ℚ_[2]) ^ k)⁻¹ • z) = C z
  rw [← Nat.cast_smul_eq_nsmul ℚ_[2], ← map_smul, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
    mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  rfl

theorem residue_locallyConstant (hT : IsStableLattice D.ρ T) (k : ℕ) {X : Type}
    [TopologicalSpace X] (f : X → Space D.n) (hf : Continuous f) (hm : ∀ x, f x ∈ Lat D T) :
    IsLocallyConstant fun x => toResidue D T k ⟨f x, hm x⟩ := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x₀
  have t : Tendsto (fun x => f x - f x₀) (𝓝 x₀) (𝓝 0) := by
    have := ((hf.sub (continuous_const (y := f x₀))).tendsto x₀)
    rw [Pi.sub_apply, sub_self] at this
    exact this
  filter_upwards [t (scaled_mem_nhds hT k)] with x hx
  rw [toResidue_eq_iff]
  have e := neg_mem (show f x - f x₀ ∈ scaled D T k from hx)
  rwa [neg_sub] at e

end B0198.Moment.Local
