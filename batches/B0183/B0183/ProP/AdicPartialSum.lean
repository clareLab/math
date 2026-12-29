module

public import B0183.ProP.BasisEvaluation
public import Mathlib.RingTheory.Filtration

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w

theorem mem_of_forall_mem_sup_pow {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {I J : Ideal R} (hI : I ≠ ⊤) {r : R} (hr : ∀ k : ℕ, r ∈ I ^ k ⊔ J) : r ∈ J := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J) I hI
  have hmem : Ideal.Quotient.mk J r ∈ (⨅ k : ℕ, I ^ k • ⊤ : Submodule R (R ⧸ J)) := by
    refine (Submodule.mem_iInf _).mpr fun k => ?_
    obtain ⟨a, ha, j, hj, hr'⟩ := Submodule.mem_sup.mp (hr k)
    have he : Ideal.Quotient.mk J r = a • (1 : R ⧸ J) := by
      rw [← hr', map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, add_zero, Algebra.smul_def,
        mul_one]
      rfl
    rw [he]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  rw [hK, Submodule.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

omit [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] in
theorem prod_quotientFamily_mem (U : OpenNormalSubgroup G) {h : ℕ} {w : List X}
    (hw : h * Nat.card (GroupQuotient U) ≤ w.length) :
    (w.map (quotientFamily (IsLocalRing.maximalIdeal R) hp hG b U).elem).prod ∈
      Series.adicLevel (Ideal.span {(p : R) ^ h}) 1 := by
  refine mem_adicLevel_iff.mpr fun c => ?_
  rw [pow_one]
  let φ := Ideal.Quotient.mk (Ideal.span {(p : R) ^ h})
  have hk : ((p : R ⧸ Ideal.span {(p : R) ^ h})) ^ h = 0 := by
    rw [← map_natCast φ, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hz := prod_single_sub_one_eq_zero_of_pow p hk (GroupQuotient U) (hG.isPGroup_quotient U)
    (w.map fun x => (QuotientGroup.mk (b.generators x) : GroupQuotient U))
    (by rw [List.length_map]; exact hw)
  have hm : mapRingHom (GroupQuotient U) φ
      (w.map (quotientFamily (IsLocalRing.maximalIdeal R) hp hG b U).elem).prod = 0 := by
    rw [map_list_prod, List.map_map, ← hz, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp [quotientFamily, groupFamily, map_sub, map_one]
  have := congrArg (fun z => z.coeff c) hm
  simp only [coeff_mapRingHom] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using this)

omit [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] in
theorem coeff_partialSum_sub_mem (U : OpenNormalSubgroup G) (f : Series R X) {h N N' : ℕ}
    (hN : h * Nat.card (GroupQuotient U) ≤ N) (hN' : N ≤ N') (c : GroupQuotient U) :
    ((quotientFamily (IsLocalRing.maximalIdeal R) hp hG b U).partialSum N' f -
      (quotientFamily (IsLocalRing.maximalIdeal R) hp hG b U).partialSum N f).coeff c ∈
      Ideal.span {(p : R) ^ h} := by
  set y := quotientFamily (IsLocalRing.maximalIdeal R) hp hG b U
  have hmem : y.partialSum N' f - y.partialSum N f ∈
      Series.adicLevel (Ideal.span {(p : R) ^ h}) 1 := by
    unfold Series.NilpotentFamily.partialSum
    rw [← Finset.sum_range_add_sum_Ico _ hN', add_sub_cancel_left]
    refine Submodule.sum_mem _ fun n hn => ?_
    unfold Series.NilpotentFamily.term
    refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ ?_
    refine prod_quotientFamily_mem hp hG b U ?_
    rw [(Series.mem_words.mp hw).1]
    exact hN.trans (Finset.mem_Ico.mp hn).1
  have := mem_adicLevel_iff.mp hmem c
  rwa [pow_one] at this

theorem coeff_quotientSeriesEval_sub_partialSum_mem (U : OpenNormalSubgroup G)
    (f : Series R X) {h N : ℕ} (hN : h * Nat.card (GroupQuotient U) ≤ N) (c : GroupQuotient U) :
    (quotientSeriesEval (IsLocalRing.maximalIdeal R) hp hG b U f -
      (quotientFamily (IsLocalRing.maximalIdeal R) hp hG b U).partialSum N f).coeff c ∈
      Ideal.span {(p : R) ^ h} := by
  set y := quotientFamily (IsLocalRing.maximalIdeal R) hp hG b U
  refine mem_of_forall_mem_sup_pow (IsLocalRing.maximalIdeal.isMaximal R).ne_top fun k => ?_
  set N' := max N (y.bound k)
  have h1 := mem_adicLevel_iff.mp (y.eval_sub_partialSum_mem (le_max_right N (y.bound k)) f) c
  have h2 := coeff_partialSum_sub_mem hp hG b U f hN (le_max_left N (y.bound k)) c
  have he : (y.eval f - y.partialSum N f).coeff c =
      (y.eval f - y.partialSum N' f).coeff c + (y.partialSum N' f - y.partialSum N f).coeff c := by
    conv_lhs => rw [← sub_add_sub_cancel (y.eval f) (y.partialSum N' f) (y.partialSum N f)]
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [show quotientSeriesEval (IsLocalRing.maximalIdeal R) hp hG b U f = y.eval f from rfl, he]
  exact Submodule.add_mem_sup h1 h2

end B0183
