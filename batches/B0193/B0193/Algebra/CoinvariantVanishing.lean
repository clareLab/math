module

public import B0193.Algebra.KernelGeneration
public import B0193.Algebra.KernelConjugation
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Algebra.Ring.Compact

public section

namespace B0193

open scoped MvPowerSeries.WithPiTopology commutatorElement
open Submodule

theorem coinvariant_vanishing : Statements.CoinvariantVanishing := by
  intro p d hp G X _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ hs e he
  constructor
  · intro hin g hg
    rw [show g = 1 from hin ((MonoidHom.mem_ker.mp hg).trans π.map_one.symm)]
    exact Subgroup.one_mem _
  intro hker
  let : T2Space (Multiplicative (Fin d → PadicInt p)) :=
    inferInstanceAs (T2Space (Fin d → PadicInt p))
  obtain ⟨ρ, ⟨cρ, hρ⟩, _⟩ := kernel_conjugation p G _ X π hπ hs e he
  have hc : Continuous (fun z : (Fin d → PadicInt p) × X => ρ (.ofAdd z.1) z.2) :=
    cρ.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨μ, ⟨hm, ha, hi⟩, _⟩ := lattice_action p d X ρ hc
  let := μ
  let : ContinuousSMul (Series p d) X := hm
  let : IsScalarTower (PadicInt p) (Series p d) X := IsScalarTower.of_algebraMap_smul ha
  have : CompactSpace (Series p d) :=
    inferInstanceAs (CompactSpace ((Fin d →₀ ℕ) → PadicInt p))
  let J := Ring.jacobson (Series p d) • (⊤ : Submodule (Series p d) X)
  let D := conjugationDifferences p e
  have hd (x : X) : x ∈ D := by
    obtain ⟨_, k, hk, _, _, h⟩ := closed_coinvariants p G X π.ker e he
    have hz := (h (e (.ofAdd x))).mpr (hker (e (.ofAdd x)).property)
    rw [hk] at hz
    exact (Submodule.Quotient.mk_eq_zero D).mp (show D.mkQ x = 0 from hz)
  have hj : (D : Set X) ⊆ closure (J : Set X) := by
    let S : Set X := {z | ∃ (g : G) (y : π.ker), (e (.ofAdd z)).val = ⁅g, y.val⁆}
    suffices h : span (PadicInt p) S ≤ J.restrictScalars (PadicInt p) from
      closure_mono (show (span (PadicInt p) S : Set X) ⊆ J from h)
    refine span_le.mpr ?_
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
    exact smul_mem_smul hmem mem_top
  have hz (x : X) : x = 0 := by
    let H : ClosedAddSubgroup X := ⟨⊥, isClosed_singleton⟩
    change x ∈ H.toAddSubgroup
    rw [ProfiniteGrp.closedAddSubgroup_eq_sInf_open H]
    apply AddSubgroup.mem_sInf.mpr
    intro U hU
    obtain ⟨W, hw, hle⟩ := open_submodule (R := Series p d) U hU.1
    have hW : IsClosed ((W ⊔ J : Submodule (Series p d) X) : Set X) :=
      (W ⊔ J).toAddSubgroup.isClosed_of_isOpen
        (AddSubgroup.isOpen_mono (H₁ := W.toAddSubgroup)
          (H₂ := (W ⊔ J).toAddSubgroup) (show W ≤ W ⊔ J from le_sup_left) hw)
    have ht : W = ⊤ := eq_top_of_open W hw (eq_top_iff.mpr fun y _ =>
      closure_minimal (show J ≤ W ⊔ J from le_sup_right) hW (hj (hd y)))
    exact hle (ht.ge mem_top)
  intro g k hg
  let a : π.ker := ⟨g * k⁻¹, by simp [MonoidHom.mem_ker, hg]⟩
  have ha' : a = 1 := by
    apply e.symm.injective
    rw [map_one]
    exact hz (e.symm a).toAdd
  exact mul_inv_eq_one.mp (congrArg Subtype.val ha')

end B0193
