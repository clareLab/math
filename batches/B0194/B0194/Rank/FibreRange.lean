module

public import B0194.Rank.CenterSupport

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace
open scoped Classical

universe u v w z

variable {ι : Type u} {κ : Type v} {μ : Type w} {G : Type z}
  [Group G] {H : Subgroup G} (e : μ → ι) (t : μ → G)
  {b : μ × H → ι × G} (hb : Function.Injective b)
  (he : ∀ i h, b (i, h) = (e i, t i * (h : G)))

include he in
theorem restrict_translate_subgroup (x : L2 (ι × G)) (h : H) :
    l2Restrict b hb (rightTranslate (h : G) x) = rightTranslate h (l2Restrict b hb x) := by
  refine lp.ext (funext fun ⟨i, g⟩ => ?_)
  rw [l2Restrict_apply, he, rightTranslate_apply, rightTranslate_apply, l2Restrict_apply, he]
  simp only [Subgroup.coe_mul, mul_assoc]

variable [Fintype κ] [Fintype μ]

include he in
theorem exists_matrix_fibre_range (T : L2 (κ × G) →L[ℂ] L2 (ι × G))
    (ht : CommutesWithRightTranslations T)
    (hf : ∀ j, (Function.support (T (lp.single 2 (j, 1) 1) : ι × G → ℂ)).Finite)
    (hs : ∀ x ∈ T.range.topologicalClosure,
      l2Select (Set.range b) x ∈ T.range.topologicalClosure) :
    ∃ (J : Type (max u v w z)) (_ : Fintype J) (A : Matrix μ J (MonoidAlgebra ℂ H)),
      (convolveCLM A).range.topologicalClosure = fibreSpace b hb T.range.topologicalClosure := by
  let R := l2Restrict b hb
  let v (j : κ) := T (lp.single 2 (j, 1) 1)
  let S := (Set.finite_iUnion fun j => hf j).toFinset
  let J := κ × μ × S
  let g (p : J) := (t p.2.1)⁻¹ * p.2.2.val.2
  let w (p : J) := R (rightTranslate (g p) (v p.1))
  have hw (p : J) : (Function.support (w p : μ × H → ℂ)).Finite := by
    have hu : Function.Injective (fun y : μ × H => ((b y).1, (b y).2 * g p)) := by
      intro y z h
      exact hb (Prod.ext (Prod.ext_iff.mp h).1 (mul_right_cancel (Prod.ext_iff.mp h).2))
    exact (hf p.1).preimage hu.injOn
  choose c hc using fun p => exists_column (w p) (hw p)
  let A : Matrix μ J (MonoidAlgebra ℂ H) := fun i p => c p i
  have ha (p : J) : convolveCLM A (lp.single 2 (p, 1) 1) = w p := by
    refine lp.ext (funext fun ⟨i, h⟩ => ?_)
    exact (convolveCLM_single_one _ _ _ _).trans (hc p i h)
  let X := T.range.topologicalClosure
  have hi : IsRightInvariant X := IsRightInvariant.closure (range_invariant ht)
  let Y : InvariantSubspace μ H :=
    ⟨fibreSpace b hb X, isClosed_fibreSpace _ _ _ (Submodule.isClosed_topologicalClosure _),
      isRightInvariant_fibreSpace b hb X hi hs H.subtype (by
        rintro ⟨i, u⟩ h
        simp only [he, Subgroup.coe_mul, mul_assoc]
        rfl)⟩
  refine ⟨J, inferInstance, A, le_antisymm ?_ ?_⟩
  · refine Submodule.topologicalClosure_minimal _
      (range_le_of_columns (inst := inferInstance) A Y ?_) Y.2.1
    intro p
    rw [ha]
    exact (mem_fibreSpace_iff b hb X hs _).mpr ⟨_, hi _ (v p.1)
      (Submodule.le_topologicalClosure _ ⟨_, rfl⟩), rfl⟩
  have hall (j : κ) (s : G) : R (rightTranslate s (v j)) ∈ (closedRange A).1 := by
    by_cases hz : R (rightTranslate s (v j)) = 0
    · rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨i, h, hh⟩ : ∃ i, ∃ h : H, (v j : ι × G → ℂ) (e i, t i * (h : G) * s) ≠ 0 := by
      by_contra! h
      apply hz
      refine lp.ext (funext fun ⟨i, u⟩ => ?_)
      unfold R
      rw [l2Restrict_apply, he, rightTranslate_apply]
      exact h i u
    let a : S := ⟨(e i, t i * (h : G) * s), by
      exact (Set.finite_iUnion fun j => hf j).mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨j, hh⟩)⟩
    let p : J := (j, i, a)
    have hg : g p = (h : G) * s := by
      change (t i)⁻¹ * (t i * (h : G) * s) = _
      rw [mul_assoc, inv_mul_cancel_left]
    have hm : w p ∈ (closedRange A).1 := Submodule.le_topologicalClosure _ ⟨_, ha p⟩
    have hr := (closedRange A).2.2 h⁻¹ _ hm
    change rightTranslate h⁻¹ (l2Restrict b hb (rightTranslate (g p) (v j))) ∈ _ at hr
    rw [← restrict_translate_subgroup e t hb he, rightTranslate_rightTranslate, hg,
      Subgroup.coe_inv, inv_mul_cancel_left] at hr
    exact hr
  have hl : X ≤ (closedRange A).1.comap R.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ ((closedRange A).2.1.preimage R.continuous)
    rintro _ ⟨z, rfl⟩
    change R (T z) ∈ (closedRange A).1
    refine (R.hasSum (T.hasSum (lp.hasSum_single (p := 2) (by simp) z))).mem
      (closedRange A).2.1 ?_
    rintro ⟨j, u⟩
    have h (r : ℂ) : lp.single 2 (j, u) r =
        r • rightTranslate u⁻¹ (lp.single 2 (j, 1) (1 : ℂ)) := by
      rw [rightTranslate_single, inv_inv, one_mul]
      refine lp.ext (funext fun p => ?_)
      by_cases hp : p = (j, u) <;> simp [lp.single_apply, hp]
    change R (T (lp.single 2 (j, u) _)) ∈ _
    rw [h, map_smul, ht, map_smul]
    exact (closedRange A).1.smul_mem _ (hall _ _)
  intro x hx
  obtain ⟨z, hz, rfl⟩ := (mem_fibreSpace_iff b hb X hs _).mp hx
  exact hl hz

end B0194
