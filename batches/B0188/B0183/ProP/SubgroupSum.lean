module

public import B0183.ProP.QuotientRank
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

noncomputable section

namespace B0183

open Matrix Filter Topology

universe u v w

theorem rank_of_equal_fibers {k : Type v} [Field k] {α : Type u} [Fintype α]
    {β : Type w} [Fintype β] [DecidableEq β] (f : α → β) (hf : Function.Surjective f)
    (A : Matrix α α k) (hA : ∀ i j, A i j = if f i = f j then 1 else 0) :
    A.rank = Fintype.card β := by
  let B : Matrix α β k := Matrix.of fun i j => if f i = j then 1 else 0
  let C : Matrix β α k := Matrix.of fun i j => if i = f j then 1 else 0
  have he : A = B * C := by
    refine Matrix.ext fun i j => ?_
    simp [B, C, Matrix.mul_apply, hA]
  refine le_antisymm ?_ ?_
  · rw [he]
    exact (Matrix.rank_mul_le_left B C).trans B.rank_le_card_width
  · choose s hs using hf
    have h : A.submatrix s s = 1 := by
      refine Matrix.ext fun i j => ?_
      simp [hA, hs, Matrix.one_apply]
    have := A.rank_submatrix_le s s
    rwa [h, Matrix.rank_one] at this

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Type w} [Group H] [Fintype H]
  (R : Type v) [CommRing R]

open scoped Classical in
theorem quotientMatrix_subgroupSum (f : H →* G) (U : OpenNormalSubgroup G)
    (hf : Function.Injective ((QuotientGroup.mk' U.toSubgroup).comp f))
    (i j : Fin 1 × GroupQuotient U) :
    quotientMatrix (subgroupSum R f) U i j =
      if i.2 * j.2⁻¹ ∈ ((QuotientGroup.mk' U.toSubgroup).comp f).range then 1 else 0 := by
  classical
  let g := (QuotientGroup.mk' U.toSubgroup).comp f
  change (fractionEvaluation R U (∑ h, toLocalization G R (groupElement R (f h)))).coeff
    (i.2 * j.2⁻¹) = _
  rw [map_sum]
  simp only [fractionEvaluation_groupElement, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single x]
    · exact ite_eq_left hx
    · intro y _ hne
      exact ite_eq_right (fun hy => hne (hf (hy.trans hx.symm)))
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun x _ => ?_
    exact ite_eq_right fun hx => h ⟨x, hx⟩

variable [IsDomain R] [IsTopologicalGroup G] [CompactSpace G]

theorem quotientRank_subgroupSum (f : H →* G) (U : OpenNormalSubgroup G)
    (hf : Function.Injective ((QuotientGroup.mk' U.toSubgroup).comp f)) :
    quotientRank (subgroupSum R f) U * Fintype.card H = U.toSubgroup.index := by
  classical
  let g := (QuotientGroup.mk' U.toSubgroup).comp f
  let S := g.range
  let _ := finite_groupQuotient U
  let _ := Fintype.ofFinite (GroupQuotient U)
  let _ := Fintype.ofFinite (GroupQuotient U ⧸ S)
  let π := fun i : Fin 1 × GroupQuotient U => QuotientGroup.mk (s := S) i.2⁻¹
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨(0, y⁻¹), by simp [π]⟩
  have hA : ∀ i j, quotientMatrix (subgroupSum R f) U i j = if π i = π j then 1 else 0 := by
    intro i j
    rw [quotientMatrix_subgroupSum R f U hf]
    have he : π i = π j ↔ i.2 * j.2⁻¹ ∈ S := by
      unfold π
      rw [QuotientGroup.eq, inv_inv]
    simp only [he, S, g]
  have hr : quotientRank (subgroupSum R f) U = S.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    exact rank_of_equal_fibers π hπ _ hA
  have hc : Fintype.card H = Nat.card S := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MonoidHom.ofInjective hf).toEquiv
  rw [hr, hc, Subgroup.index_mul_card, Subgroup.index_eq_card]

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem eventually_injective_quotient (f : H →* G) (hf : Function.Injective f)
    (c : SeparatingChain G) :
    ∀ᶠ n in atTop, Function.Injective ((QuotientGroup.mk' (c.subgroup n).toSubgroup).comp f) := by
  have h : ∀ᶠ n in atTop, ∀ x : H, f x ∈ c.subgroup n → x = 1 := by
    rw [eventually_all]
    intro x
    by_cases hx : x = 1
    · exact Eventually.of_forall fun _ _ => hx
    have hn : ¬ ∀ n, f x ∈ c.subgroup n :=
      fun h => hx (hf ((c.separates _ h).trans (map_one f).symm))
    obtain ⟨n, hn⟩ := not_forall.mp hn
    exact (eventually_ge_atTop n).mono fun _ hm hmem => absurd (c.decreasing hm hmem) hn
  refine h.mono fun n hn => ?_
  intro x y he
  apply inv_mul_eq_one.mp
  apply hn
  rw [map_mul, map_inv]
  exact QuotientGroup.eq.mp he

theorem eventually_normalizedRank_subgroupSum (f : H →* G) (hf : Function.Injective f)
    (c : SeparatingChain G) :
    ∀ᶠ n in atTop, normalizedRank (subgroupSum R f) (c.subgroup n) =
      1 / (Fintype.card H : ℝ) := by
  refine (eventually_injective_quotient f hf c).mono fun n hn => ?_
  let U := c.subgroup n
  have hr := quotientRank_subgroupSum R f U hn
  have hi : 0 < U.toSubgroup.index := by
    rw [Subgroup.index_eq_card]
    let _ := finite_groupQuotient U
    exact Nat.card_pos
  unfold normalizedRank
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hi.ne')
    (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := H)).ne')).mpr
  rw [one_mul]
  exact_mod_cast hr

theorem tendsto_normalizedRank_subgroupSum (f : H →* G) (hf : Function.Injective f)
    (c : SeparatingChain G) :
    Tendsto (fun n => normalizedRank (subgroupSum R f) (c.subgroup n)) atTop
      (𝓝 (1 / (Fintype.card H : ℝ))) :=
  tendsto_const_nhds.congr' ((eventually_normalizedRank_subgroupSum R f hf c).mono
    fun _ h => h.symm)

end B0183
