module

public import B0188.ProP.AugmentationGeneration
public import B0188.ProP.ColumnLifting
public import B0188.ProP.PadicColumns
public import B0183.ProP.ResidualApproximation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Filter

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {k : Type u} [Field k] [CharP k p]
  (hG : IsProPGroup p G) (f : G →* Multiplicative ℤ_[p]) (hf : Continuous f)
  (hs : Function.Surjective f) (b : FreeProPBasis p f.ker X)

include hG hf hs b in
theorem innerRank_eq_iSup_of_free_kernel {a c : ℕ} (M : Mat (completedGroupAlgebra G k) a c) :
    (innerRank M : ℝ) = ⨆ U, integralRank M U := by
  classical
  let V : OpenNormalSubgroup G := ⟨⟨⊤, isOpen_univ⟩, inferInstanceAs (⊤ : Subgroup G).Normal⟩
  let _ : Nonempty (OpenNormalSubgroup G) := ⟨V⟩
  let r := ⨆ U, integralRank M U
  have hb (U) : integralRank M U ≤ innerRank M :=
    (normalizedRank_le_innerRank _ _).trans
      (Nat.cast_le.mpr (innerRank_map_le (toLocalization G k).toRingHom M))
  have hu (U) : integralRank M U ≤ r :=
    le_ciSup (f := integralRank M) ⟨innerRank M, Set.forall_mem_range.mpr hb⟩ U
  have hr : 0 ≤ r := le_trans (by unfold integralRank normalizedRank; positivity) (hu V)
  have ha (η : ℝ) (hη : 0 < η) : ∃ U, r - η ≤ integralRank M U := by
    by_contra! h
    exact (sub_lt_self r hη).not_ge (ciSup_le fun U => (h U).le)
  obtain ⟨g, hg⟩ := hs (Multiplicative.ofAdd 1)
  obtain ⟨t, ht, he, _⟩ := exists_padic_section hG f hf g hg
  have hc : IsClosed (f.ker : Set G) := isClosed_eq hf continuous_const
  have : CompactSpace f.ker := isCompact_iff_compactSpace.mp hc.isCompact
  have hp : (p : k) ∈ (⊥ : Ideal k) := Ideal.mem_bot.mpr (CharP.cast_eq_zero k p)
  obtain ⟨D⟩ := nonempty_foxDerivatives f t (ht.comp hf) he hp hG b
  let P := rankColumns M r
  obtain ⟨l, u, hl, hgen⟩ := exists_generators_modulo P (closedAugmentationSpan P) r
    (fun h y hy => D.exists_column_relation (ht.comp hf) ht M hr h hu ha y hy)
  let A : Mat (completedGroupAlgebra G k) a l := Matrix.of fun i j => u j i
  have hm (j : Fin c) (U : OpenNormalSubgroup G) :
      projectedColumn U k a (fun i => M i j) ∈ columnImage A U :=
    projected_mem_of_generators A P U hG hgen _ (column_mem_rankColumns M hu j)
  choose x hx using fun j => exists_column_lift A (fun i => M i j) (hm j)
  have heq : M = A * Matrix.of (fun i j => x j i) :=
    Matrix.ext fun i j => (hx j i).symm
  exact le_antisymm ((Nat.cast_le.mpr (innerRank_le_of_eq_mul A _ heq)).trans hl) (ciSup_le hb)

include hG hf hs b in
theorem integralApproximation_of_free_kernel : HasIntegralApproximation G k := by
  intro a c M
  rw [innerRank_eq_iSup_of_free_kernel hG f hf hs b M]
  exact (positiveCharacteristicApproximation p k G hG (M.map (toLocalization G k))).2

include hG in
theorem integralApproximation_of_freeByPadic (h : FreeByPadicIntegers p G) :
    HasIntegralApproximation G k := by
  obtain ⟨φ, hc, hsur, X, _, ⟨b⟩⟩ := h
  exact integralApproximation_of_free_kernel hG φ hc hsur b

end B0188
