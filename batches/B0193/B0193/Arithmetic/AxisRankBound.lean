module

public import B0193.Arithmetic.SmallAxisNorm
public import B0193.Algebra.CompactNakayama
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

open Submodule

private theorem reduction_basis (p t : ℕ) [hp : Fact p.Prime] (A : Type)
    [AddCommGroup A] [Module (ZMod p) A] [Finite A] (hc : Nat.card A = p ^ t) :
    ∃ b : Fin t → A, ∀ x : A, ∃ a : Fin t → ℕ, ∑ i, a i • b i = x := by
  have : Module.Finite (ZMod p) A := Module.Finite.of_finite
  have hd : Module.finrank (ZMod p) A = t :=
    Nat.pow_right_injective hp.out.one_lt ((card_zmod_space p A).symm.trans hc)
  let b := Module.finBasisOfFinrankEq (ZMod p) A hd
  refine ⟨b, fun x => ⟨fun i => (b.repr x i).val, ?_⟩⟩
  simpa only [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] using
    b.sum_repr x

private theorem rank_of_reduction (p t : ℕ) [hp : Fact p.Prime] (M : Type)
    [AddCommGroup M] [Module (PadicInt p) M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M] [ContinuousSMul (PadicInt p) M]
    [Finite (M ⧸ multiples p ℤ M)] (hc : Nat.card (M ⧸ multiples p ℤ M) = p ^ t) :
    Module.Finite (PadicInt p) M ∧ Module.finrank (PadicInt p) M ≤ t := by
  classical
  let R := PadicInt p
  let U := multiples p ℤ M
  let A := M ⧸ U
  have kill (x : M) : p • x ∈ U := by
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    exact smul_mem_smul (Ideal.mem_span_singleton_self _) mem_top
  let : Module (ZMod p) A := QuotientAddGroup.zmodModule (H := U.toAddSubgroup) kill
  let : Finite A := inferInstanceAs (Finite (M ⧸ multiples p ℤ M))
  obtain ⟨b, hb⟩ := reduction_basis p t A hc
  choose v hv using fun i => U.mkQ_surjective (b i)
  let W := span R (Set.range v)
  have gen : W ⊔ Ring.jacobson R • (⊤ : Submodule R M) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have h : ∃ y ∈ W, U.mkQ y = U.mkQ x := by
      obtain ⟨a, ha⟩ := hb (U.mkQ x)
      refine ⟨∑ i, a i • v i, W.sum_mem fun i _ =>
        W.toAddSubgroup.nsmul_mem (subset_span (Set.mem_range_self i)) _, ?_⟩
      simpa only [map_sum, map_nsmul, hv] using ha
    obtain ⟨y, hy, he⟩ := h
    have hu : x - y ∈ U := (Submodule.Quotient.mk_eq_zero U).mp
      (show U.mkQ (x - y) = 0 by rw [map_sub, he, sub_self])
    refine mem_sup.mpr ⟨y, hy, x - y, ?_, by abel⟩
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p]
    change x - y ∈ multiples p ℤ M at hu
    rw [multiples, ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hu
    obtain ⟨z, _, hz⟩ := hu
    rw [← hz, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul R]
    exact smul_mem_smul (Ideal.mem_span_singleton_self _) mem_top
  have ht : W = ⊤ := by
    let s := Finset.univ.image v
    have hs : (s : Set M) = Set.range v := by simp [s]
    have h := compact_generation R M s (by rw [hs]; exact gen)
    rwa [hs] at h
  have hf : Module.Finite R M := by
    exact ⟨ht ▸ (show W.FG from fg_span (Set.finite_range v))⟩
  have hr := finrank_range_le_card (R := R) v
  change Module.finrank R W ≤ _ at hr
  rw [ht, finrank_top, Fintype.card_fin] at hr
  exact ⟨hf, hr⟩

private theorem finite_index_rank (p : ℕ) [Fact p.Prime] {Y : Type} [AddCommGroup Y]
    [Module (PadicInt p) Y] (J : Submodule (PadicInt p) Y) [Finite (Y ⧸ J)]
    [Module.Finite (PadicInt p) J] :
    Module.Finite (PadicInt p) Y ∧ Module.finrank (PadicInt p) Y =
      Module.finrank (PadicInt p) J := by
  let R := PadicInt p
  let : Module.Finite R (Y ⧸ J) := .of_finite
  have hf := Module.Finite.of_submodule_quotient J
  have ht : Module.IsTorsion R (Y ⧸ J) := by
    intro x
    have hn : (Nat.card (Y ⧸ J) : R) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    refine ⟨⟨_, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    change (Nat.card (Y ⧸ J) : R) • x = 0
    rw [Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero']
  have he := J.finrank_quotient_add_finrank
  rw [ht.finrank_eq_zero, zero_add] at he
  exact ⟨hf, he.symm⟩

open scoped MvPowerSeries.WithPiTopology in
theorem axis_rank_bound : Statements.AxisRankBound := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq hw n hi Y E L _ _
  obtain ⟨h, fe, fl, f, ⟨hf, _, he⟩, _⟩ := small_axis_norm p K Ω D q cq sq hw n hi
  let : NumberField E := NumberField.of_module_finite K E
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  refine ⟨h, fe, fl, f, ⟨hf, ?_⟩, fun a ha => (primary_class_norm p E L).1.unique ha.1 hf⟩
  intro ht
  obtain ⟨_, _, kill, ⟨e⟩⟩ := he ht
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  have ch : IsClosed (q.ker : Set (Ω ≃ₐ[K] Ω)) :=
    (isClosed_singleton (x := (1 : C × D))).preimage cq
  obtain ⟨cy, ty, dy, _⟩ := unramified_module p K Ω q.ker ch
  let : CompactSpace Y := cy
  let : T2Space Y := ty
  let : TotallyDisconnectedSpace Y := dy
  let J := layerKernel p q.ker (axisSubgroup q n)
  obtain ⟨μ, cμ, fg, _, _, W, hW⟩ := axis_submodules p K Ω D q cq sq hw
  let : Module (Series p 1) Y := μ
  let : ContinuousSMul (Series p 1) Y := cμ
  let : Module.Finite (Series p 1) Y := fg
  let : CompactSpace (Series p 1) :=
    inferInstanceAs (CompactSpace ((Fin 1 →₀ ℕ) → PadicInt p))
  have eq : J = (W n).toAddSubgroup := (hW n).1.symm
  have hc : IsClosed (J : Set Y) := by
    rw [eq]
    exact (isCompact_of_fg (IsNoetherian.noetherian (W n))).isClosed
  have fin : Finite (Y ⧸ J) := by rw [eq]; exact (hW n).2.1
  have stable (a : PadicInt p) (x : Y) (hx : x ∈ J) : a • x ∈ J := by
    refine PadicInt.denseRange_natCast.induction_on a
      (hc.preimage (continuous_id.smul continuous_const)) ?_
    intro k
    rw [Nat.cast_smul_eq_nsmul]
    exact J.nsmul_mem hx k
  let U : Submodule (PadicInt p) Y := { J with smul_mem' := stable }
  let : CompactSpace U := isCompact_iff_compactSpace.mp hc.isCompact
  let : Finite (U ⧸ multiples p ℤ U) := Finite.of_injective _ e.injective
  let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
  have card : Nat.card (U ⧸ multiples p ℤ U) = p ^ t := by
    refine (Nat.card_congr e.toEquiv).trans ?_
    exact ((rank_le_card p (Additive f.ker)).2.mpr fun x =>
      congrArg Additive.ofMul (kill x.toMul)).symm
  obtain ⟨fgU, hu⟩ := rank_of_reduction p t U card
  let : Finite (Y ⧸ U) := fin
  obtain ⟨fy, hy⟩ := finite_index_rank p U
  exact ⟨fy, hy.le.trans hu⟩

end B0193
