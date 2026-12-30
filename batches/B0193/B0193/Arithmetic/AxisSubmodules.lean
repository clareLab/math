module

public import B0193.Arithmetic.AxisModule
public import B0193.Arithmetic.AxisNormRecurrence
import B0193.Arithmetic.InertiaRepresentatives
import all B0193.Arithmetic.PrimaryNormKernel
import Mathlib.GroupTheory.QuotientGroup.Basic

public section

open MvPowerSeries.WithPiTopology
open NumberField

namespace B0193

private theorem series_invariant {p : ℕ} [Fact p.Prime] {Y : Type} [AddCommGroup Y]
    [TopologicalSpace Y] [Module (Series p 1) Y] [ContinuousSMul (Series p 1) Y]
    (J : AddSubgroup Y) (hc : IsClosed (J : Set Y))
    (h : ∀ x ∈ J, ((1 : Series p 1) + MvPowerSeries.X 0) • x ∈ J) :
    ∀ a : Series p 1, ∀ x ∈ J, a • x ∈ J := by
  have hx (x : Y) (h' : x ∈ J) (i : Fin 1) :
      (MvPowerSeries.X i : Series p 1) • x ∈ J := by
    have hu := h x h'
    rw [add_smul, one_smul] at hu
    rw [Subsingleton.elim i (0 : Fin 1)]
    simpa only [add_sub_cancel_left] using J.sub_mem hu h'
  intro a x h'
  refine DenseRange.induction_on denseRange_toMvPowerSeries a
    (hc.preimage (continuous_id.smul continuous_const)) ?_
  intro f
  change (f : Series p 1) • x ∈ J
  induction f using MvPolynomial.induction_on generalizing x with
  | C b =>
    rw [MvPolynomial.coe_C]
    refine DenseRange.induction_on PadicInt.denseRange_natCast b
      (hc.preimage (continuous_C.smul continuous_const)) ?_
    intro n
    rw [map_natCast, Nat.cast_smul_eq_nsmul]
    exact J.nsmul_mem h' n
  | add f g hf hg =>
    rw [MvPolynomial.coe_add, add_smul]
    exact J.add_mem (hf x h') (hg x h')
  | mul_X f i hf =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, mul_smul]
    exact hf _ (hx x h' i)

private theorem restriction_index {p : ℕ} [Fact p.Prime] {K Ω D : Type}
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    [CommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D) (cq : Continuous q)
    (hw : ∃ w ∈ finiteInertia K Ω, q w ≠ 1)
    (h : ∀ i, FiniteDimensional K (axisField q i)) (n : ℕ) :
    let Y := unramifiedModule K Ω p q.ker
    let J := layerKernel p q.ker (axisSubgroup q n)
    Finite (Y ⧸ J) ∧ (axisRamification q n → Nat.card (Y ⧸ J) = axisClassOrder q h n) := by
  let E := axisField q n
  let : FiniteDimensional K E := h n
  let : NumberField E := NumberField.of_module_finite K E
  let : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  have he : E.fixingSubgroup = axisSubgroup q n := (axis_fixed_field p K Ω D q cq n).1
  have u : q.ker ≤ E.fixingSubgroup := by
    rw [he]
    intro x hx
    exact ⟨1, (map_one _).trans (MonoidHom.mem_ker.mp hx).symm⟩
  obtain ⟨e, _⟩ := unique_primary_artin p E Ω
  obtain ⟨F, kF, _, sF⟩ := primary_projection E u e
  rw [he] at kF
  dsimp only
  rw [← kF]
  refine ⟨Finite.of_injective _ (QuotientAddGroup.quotientKerEquivRange F).injective, ?_⟩
  intro hi
  obtain ⟨w, ⟨P, hm, hw'⟩, hn⟩ := hw
  have ne := inertia_image_ne_bot q (I := P.inertia (Ω ≃ₐ[K] Ω))
    (Ideal.mem_inertia.mpr hw') hn
  suffices Function.Surjective F from
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective F this).toEquiv
  apply sF
  intro z
  have hz : z.val ∈ axisSubgroup q n := he ▸ z.property
  obtain ⟨t, ht, et⟩ := hi P hm ne (show q z.val ∈ (axisHom p D n).range from hz)
  have ht' : t ∈ E.fixingSubgroup := by
    rw [he]
    change q t ∈ (axisHom p D n).range
    rw [et]
    exact hz
  have hx : z.val * t⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, et, mul_inv_cancel]
  exact ⟨⟨_, hx⟩, ⟨t, ht'⟩, .inl ⟨P, hm, Ideal.mem_inertia.mp ht⟩,
    Subtype.ext (inv_mul_cancel_right z.val t).symm⟩

theorem axis_submodules : Statements.AxisSubmodules := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq hw Y j
  obtain ⟨μ, cμ, fg, act⟩ := axis_module p K Ω D q cq sq
  let R := Series p 1
  let : Module R Y := μ
  let : ContinuousSMul R Y := cμ
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  have cqk : IsClosed (q.ker : Set (Ω ≃ₐ[K] Ω)) :=
    (isClosed_singleton (x := (1 : C × D))).preimage cq
  let : CompactSpace q.ker := isCompact_iff_compactSpace.mp cqk.isCompact
  let : T2Space Y := (unramified_module p K Ω q.ker cqk).2.1
  have sj : Function.Surjective j := by
    intro z
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z.toMul
    exact ⟨x, congrArg Additive.ofMul hx⟩
  obtain ⟨g, hg⟩ := sq (.ofAdd 1, 1)
  have ex (n : ℕ) : ∃ J : Submodule R Y,
      J.toAddSubgroup = layerKernel p q.ker (axisSubgroup q n) := by
    let L := axisSubgroup q n
    let G := Ω ≃ₐ[K] Ω
    let : L.Normal := inferInstanceAs ((axisHom p D n).range.comap q).Normal
    let U : OpenSubgroup G := ⟨L, (axis_open p D n).preimage cq⟩
    let N := (unramifiedKernel K Ω p L).map L.subtype
    obtain ⟨hn, cn, _⟩ := unramified_restriction p K Ω L U.isClosed
    let J := layerKernel p q.ker L
    have hc : IsClosed (J : Set Y) := by
      have h := cn.preimage (continuous_subtype_val (p := fun x => x ∈ q.ker))
      exact (h.isCompact.image (show Continuous j from
        continuous_ofMul.comp QuotientGroup.continuous_mk)).isClosed
    have stable (y : Y) (hy : y ∈ J) : ((1 : R) + MvPowerSeries.X 0) • y ∈ J := by
      obtain ⟨x, hx, rfl⟩ := hy
      change ((1 : R) + MvPowerSeries.X 0) • j x ∈ J
      rw [act g hg]
      exact ⟨MulAut.conjNormal g x, hn.conj_mem x.val hx g, rfl⟩
    exact ⟨{ J with smul_mem' := series_invariant J hc stable }, rfl⟩
  choose J hJ using ex
  have h (n : ℕ) := (axis_fixed_field p K Ω D q cq n).2.1
  have power (x : q.ker) (i : ℕ) :
      ((1 : R) + MvPowerSeries.X 0) ^ i • j x = j (MulAut.conjNormal (g ^ i) x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_smul, ih, act g hg, pow_succ', map_mul]
      rfl
  refine ⟨μ, cμ, fg, act, h, J, fun n => ⟨hJ n, ?_, ?_⟩⟩
  · change Finite (Y ⧸ (J n).toAddSubgroup)
    rw [hJ]
    exact (restriction_index q cq hw h n).1
  intro hi
  refine ⟨?_, ?_⟩
  · have mem (i : ℕ) (x : Y) : x ∈ J i ↔ x ∈ layerKernel p q.ker (axisSubgroup q i) :=
      SetLike.ext_iff.mp (hJ i) x
    apply SetLike.ext
    intro y
    rw [mem, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    have hr := axis_norm_recurrence p K Ω D q cq sq hw n hi g hg 1 y
    simp only [pow_one] at hr
    rw [hr]
    have norm (x : q.ker) : normElement p n • j x =
        ∑ i ∈ Finset.range p, j (MulAut.conjNormal (g ^ (p ^ n * i)) x) := by
      simp only [normElement, Finset.sum_smul, power]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨j x, (mem n _).mpr hx, norm x⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := sj z
      exact ⟨x, (mem n _).mp hz, (norm x).symm⟩
  · change Nat.card (Y ⧸ (J n).toAddSubgroup) = _
    rw [hJ]
    exact (restriction_index q cq hw h n).2 hi

end B0193
