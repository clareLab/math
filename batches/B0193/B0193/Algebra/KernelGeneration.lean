module

public import B0193.Algebra.ClosedGeneration
public import B0193.Algebra.CoinvariantRank
public import B0193.Algebra.LatticeAction
public import B0193.Algebra.LatticeScalars
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

open scoped MvPowerSeries.WithPiTopology commutatorElement

theorem kernel_generation : Statements.KernelGeneration := by
  intro p d hp G X W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ hs e he w hw ρ hc hρ
  obtain ⟨μ, ⟨hm, ha, hi⟩, hu⟩ := lattice_action p d X ρ hc
  let := μ
  let : ContinuousSMul (Series p d) X := hm
  let : IsScalarTower (PadicInt p) (Series p d) X := IsScalarTower.of_algebraMap_smul ha
  have : CompactSpace (Series p d) :=
    inferInstanceAs (CompactSpace ((Fin d →₀ ℕ) → PadicInt p))
  refine ⟨μ, ⟨hm, ha, hi, ?_⟩, fun ν hν => hu ν ⟨hν.1, hν.2.1, hν.2.2.1⟩⟩
  let J := Ring.jacobson (Series p d) • (⊤ : Submodule (Series p d) X)
  let D := conjugationDifferences p e
  have hf : Module.Finite (PadicInt p) (X ⧸ D) :=
    (coinvariant_rank p G (Fin d → PadicInt p) X W π hπ hs e he w hw).1.mpr inferInstance
  refine closed_generation p (Series p d) X D ?_ hf
  let S : Set X := {z | ∃ (g : G) (y : π.ker), (e (.ofAdd z)).val = ⁅g, y.val⁆}
  have hl : Submodule.span (PadicInt p) S ≤ J.restrictScalars (PadicInt p) := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨g, y, hz⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    have hz' : z = ρ (π g) x.toAdd - x.toAdd := by
      apply Multiplicative.ofAdd.injective
      apply e.injective
      apply Subtype.ext
      rw [hz, ofAdd_sub, map_div]
      change _ = (e (.ofAdd (ρ (π g) x.toAdd))).val / (e x).val
      rw [hρ, ofAdd_toAdd, div_eq_mul_inv, commutatorElement_def]
    obtain ⟨r, hr, h⟩ := lattice_scalars p d X ρ hc (fun i a => (hi i a).symm) (π g).toAdd
    have hmem : r - 1 ∈ Ring.jacobson (Series p d) := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      change ¬ IsUnit (r - 1)
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simp [hr]
    change z ∈ J
    have h' := h x.toAdd
    rw [ofAdd_toAdd] at h'
    rw [hz', h', ← one_smul (Series p d) x.toAdd, ← mul_smul, mul_one, ← sub_smul]
    exact Submodule.smul_mem_smul hmem Submodule.mem_top
  exact closure_mono (show (Submodule.span (PadicInt p) S : Set X) ⊆ J from hl)

end B0193
