module

public import B0011.Filling
public import B0011.Subspaces

@[expose] public section

namespace B0011

open OAI.Computability.VPVNP
open OAI.Computability.VPVNP.WireTensor
open OAI.Computability.VPVNP.WireGeometry
open OAI.Computability.VPVNP.SpectralGeometry

theorem exists_subspace_embedding (k : Type*) [Field k] (h : ¬ HasSpectralPointExpanders k)
    (n : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : HasCATZeroSegments X)
      (P : Submodule (ZMod 2) (Fin n → ZMod 2) → X) (s : ℝ),
      0 < s ∧ (∀ U V, dist (P U) (P V) ^ 2 = s ^ 2 * (subspaceDistance U V : ℝ)) ∧
        RealizableConfigurations k X := by
  obtain ⟨w⟩ := subspaces_realizable k h n
  obtain ⟨X, hm, _, e, he, hr, hX⟩ := w.spectrum.exists_catZero_completion
  refine ⟨X, hm, hX, fun U => e (w.label U), w.scale⁻¹, inv_pos.2 w.scale_pos, ?_, hr⟩
  intro U V
  have hw : w.spectrum.wireDistance (w.label U) (w.label V) =
      w.scale⁻¹ * √(subspaceDistance U V : ℝ) := by
    rw [w.distances U V, ← mul_assoc, inv_mul_cancel₀ w.scale_pos.ne', one_mul]
  rw [he, hw, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem realFiltrations_realizable : Statements.RealFiltrationsRealizable := by
  intro k _ h n m p
  obtain ⟨X, _, hX, P, s, hs, hP, hr⟩ := exists_subspace_embedding k h n
  obtain ⟨t, ht, hunit⟩ := exists_homothety_mem_Icc p
  choose b hb using fun i =>
    (exists_common_adapted_basis ((p i).homothety t ht) ((p i).homothety t ht)).imp
      fun _ h => h.1
  have key : (fun i j => buildingDist (p i) (p j)) = fun i j => (s * t)⁻¹ *
      dist (fillPoint hX P ((p i).homothety t ht) (b i))
        (fillPoint hX P ((p j).homothety t ht) (b j)) := by
    ext i j
    obtain ⟨c, hic, hjc⟩ :=
      exists_common_adapted_basis ((p i).homothety t ht) ((p j).homothety t ht)
    rw [fillPoint_indep hX P hP (hunit i) (hb i) hic, fillPoint_indep hX P hP (hunit j) (hb j) hjc,
      dist_fillPoint hX P hP hs.le (hunit i) (hunit j) c,
      ← buildingDist_eq_apartmentDist hX P hP hs (hunit i) (hunit j) hic hjc,
      buildingDist_homothety, ← mul_assoc s t, ← mul_assoc,
      inv_mul_cancel₀ (mul_pos hs ht).ne', one_mul]
  rw [key]
  exact (hr m fun i => fillPoint hX P ((p i).homothety t ht) (b i)).smul
    (inv_pos.2 (mul_pos hs ht))

end B0011
