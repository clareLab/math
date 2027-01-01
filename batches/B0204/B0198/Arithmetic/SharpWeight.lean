module

public import B0198.Arithmetic.RayEstimate
public import B0198.Arithmetic.RayCoefficient

@[expose] public section

namespace B0198.Arithmetic

open MeasureTheory Bornology NumberField mixedEmbedding Units.dirichletUnitTheorem
open NumberField.Units Finset fundamentalCone
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def sharpWeight (x : ℝ) : ℂ := if 0 < x ∧ x ≤ 1 then 1 else 0

noncomputable def logCell (K : Type*) [Field K] [NumberField K] :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ)

noncomputable def sharpLogWeight (K : Type*) [Field K] [NumberField K] :=
  (logCell K).indicator fun _ => (1 : ℝ)

theorem signed_sharpWeight (s : RealSigns K) :
    signedWeight (sharpLogWeight K) sharpWeight s =
      (signedSector s).indicator (fun _ => (1 : ℂ)) := by
  funext x
  have hn : x ∈ signedSector s ↔ signSet x = s ∧ logMap x ∈ logCell K ∧
      0 < mixedEmbedding.norm x ∧ mixedEmbedding.norm x ≤ 1 := by
    rw [mem_signedSector, mem_normLeOne]
    have he : x ∈ fundamentalCone K ↔ logMap x ∈ logCell K ∧ 0 < mixedEmbedding.norm x :=
      ⟨fun h => ⟨h.1, fundamentalCone.norm_pos_of_mem h⟩, fun h => ⟨h.1, h.2.ne'⟩⟩
    rw [he]
    tauto
  simp only [signedWeight, sharpLogWeight, sharpWeight, Set.indicator, hn]
  split_ifs <;> simp <;> tauto

theorem latticeSum_indicator {s : Set (mixedSpace K)} (hs : IsBounded s)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L]
    (x : mixedSpace K) :
    latticeSum L (s.indicator fun _ => (1 : ℂ)) x = Nat.card (latticePoints L x s) := by
  let t := latticePoints_finite L x hs
  rw [latticeSum, finsum_eq_sum_of_support_subset (s := t.toFinset)]
  · rw [sum_congr rfl (g := fun _ => (1 : ℂ))
      (fun z hz => Set.indicator_of_mem (show x + z.val ∈ s from t.mem_toFinset.mp hz) _),
      sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset,
      Set.Finite.coe_toFinset, Nat.card_coe_set_eq]
  · exact fun z hz => t.mem_toFinset.mpr (Set.support_indicator_subset hz)

theorem sharp_signed_estimate (K : Type*) [Field K] [NumberField K] :
    ∃ (B : logSpace K → ℝ) (z : ℂ) (C : ℝ), 0 < ‖z‖ ∧ 0 < C ∧
      SignedEstimate B sharpWeight z 1 C := by
  choose D hd he using (fun s : RealSigns K => signedSector_boundary_bound s)
  let C := (∑ s, D s) + 1
  let Z := volume.real (plusPart (normLeOne K))
  have hz : 0 < Z := volume_real_plusPart_pos K
  have hp : 0 < C := add_pos_of_nonneg_of_pos (sum_nonneg fun s _ => (hd s).le) one_pos
  refine ⟨sharpLogWeight K, (Z : ℂ), C, by simpa using hz.ne', hp, ?_⟩
  have hm : MeasurableSet (logCell K) := ZSpan.fundamentalDomain_measurableSet _
  have hb : IsBounded (logCell K) := ZSpan.fundamentalDomain_isBounded _
  refine ⟨hb.subset Set.support_indicator_subset,
    (integrable_indicator_iff hm).mpr (integrableOn_const hb.measure_lt_top.ne), ?_, ?_⟩
  · have h : (∫ x, sharpLogWeight K x) = volume.real (logCell K) := integral_indicator_one hm
    rw [h, logCell, ← ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (ZLattice.isAddFundamentalDomain _ volume)]
    exact ZLattice.covolume_pos _ _
  intro s
  rw [signed_sharpWeight]
  refine ⟨(signedSector_bounded s).subset Set.support_indicator_subset, ?_⟩
  intro L _ _ ρ hρ hr hc a
  have hh := sharpLatticeSum L volume (signedSector_bounded s) (signedSector_measurable s) hc a
  have hv : volume.real (signedSector s) = Z := congrArg ENNReal.toReal (signedSector_volume s)
  rw [hv, mul_comm] at hh
  have hs : D s ≤ C := (single_le_sum (f := D) (fun i _ => (hd i).le) (mem_univ s)).trans
    (le_add_of_nonneg_right zero_le_one)
  rw [latticeSum_indicator (signedSector_bounded s), Complex.real_smul, pow_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact (hh.trans (he s ρ hρ hr)).trans (mul_le_mul_of_nonneg_right hs hρ.le)

end B0198.Arithmetic
