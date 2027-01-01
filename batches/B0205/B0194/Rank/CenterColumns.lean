module

public import B0194.Rank.IntegralCenter

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix
open scoped InnerProductSpace Classical

variable {ι κ μ G : Type*} [Group G] [Fintype ι] [Fintype κ] [Fintype μ]

def centerTraceGroup (k : Subfield ℂ) (G : Type*) [Group G] : AddSubgroup (L2 G) :=
  AddSubgroup.closure {v | ∃ (F : Subgroup G) (p : MonoidAlgebra k G), Finite F ∧
    (∀ g ∈ p.coeff.support, g ∈ F) ∧ p * p = p ∧
    (∀ g : G, ((p.coeff g⁻¹ : k) : ℂ) = star ((p.coeff g : k) : ℂ)) ∧
    v = centerTrace (vectorOf (toComplex k p))}

theorem centerTrace_one_mem (k : Subfield ℂ) :
    centerTrace (lp.single 2 (1 : G) (1 : ℂ)) ∈ centerTraceGroup k G := by
  apply AddSubgroup.subset_closure
  refine ⟨⊥, MonoidAlgebra.single 1 1, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro g hg
    by_contra hn
    have h : g ≠ 1 := hn
    simp [MonoidAlgebra.coeff_single, h] at hg
  · rw [MonoidAlgebra.single_mul_single, one_mul, one_mul]
  · intro g
    by_cases hg : g = 1
    · subst g
      simp [MonoidAlgebra.coeff_single]
    · simp [MonoidAlgebra.coeff_single, hg]
  · simp [vectorOf, toComplex, MonoidAlgebra.map_single, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index]

def centerRank (A : Matrix ι κ (MonoidAlgebra ℂ G)) : L2 G :=
  centerDimension (convolveCLM A).range.topologicalClosure.starProjection

theorem centerValuedAtiyah_iff (k : Subfield ℂ) :
    CenterValuedAtiyah k G ↔ ∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m n),
      centerRank (A.map (toComplex k)) ∈ centerTraceGroup k G := by
  have he {m n} (A : Mat (MonoidAlgebra ℂ G) m n) :
      centerRank A = centerDimension (opRange A).topologicalClosure.starProjection := by
    unfold centerRank
    rw [opRange_eq_range]
  simp_rw [he]
  have hm (m : ℕ) : (m : ℂ) • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) ∈
      centerTraceGroup k G := by
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem _ (centerTrace_one_mem k) _
  constructor
  · intro h m n A
    have hh := (centerTraceGroup k G).sub_mem (hm m) (h m n A)
    rw [sub_sub_cancel] at hh
    convert hh using 1
    unfold centerDimension
    congr!
  · intro h m n A
    apply (centerTraceGroup k G).sub_mem (hm m)
    convert h m n A using 1
    unfold centerDimension
    congr!

theorem centerDimension_add (T U : L2 (ι × G) →L[ℂ] L2 (ι × G)) :
    centerDimension (T + U) = centerDimension T + centerDimension U := by
  unfold centerDimension centerTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_add]
  rfl

theorem centerDimension_sup {X Y : Submodule ℂ (L2 (ι × G))} (h : X ≤ Yᗮ) :
    centerDimension (X ⊔ Y).topologicalClosure.starProjection =
      centerDimension X.topologicalClosure.starProjection +
        centerDimension Y.topologicalClosure.starProjection := by
  rw [← centerDimension_add]
  exact congrArg centerDimension (ContinuousLinearMap.ext (starProjection_closure_sup h))

theorem centerRank_fromCols (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) :
    centerRank (fromCols A B) =
      centerDimension (projectedKernel A B).1ᗮ.starProjection + centerRank B := by
  let Y := closedRange B
  have : CompleteSpace Y.1 := Y.2.1.completeSpace_coe
  let T := Y.1ᗮ.starProjection ∘L convolveCLM A
  have ht : CommutesWithRightTranslations T :=
    (starProjection_commutes Y.1ᗮ Y.2.2.orthogonal).comp (convolveCLM_commutes A)
  have hk : T.ker = (projectedKernel A B).1 := by
    ext x
    rw [mem_projectedKernel_iff]
    change Y.1ᗮ.starProjection (convolveCLM A x) = 0 ↔ convolveCLM A x ∈ Y.1
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  have hs : (convolveCLM A).range ⊔ Y.1 = T.range ⊔ Y.1 := by
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rintro _ ⟨x, rfl⟩
      have h := Submodule.add_mem_sup (S := T.range) ⟨x, rfl⟩
        (Y.1.starProjection_apply_mem (convolveCLM A x))
      change Y.1ᗮ.starProjection (convolveCLM A x) + _ ∈ _ at h
      rwa [add_comm, Y.1.starProjection_add_starProjection_orthogonal] at h
    · refine sup_le ?_ le_sup_right
      rintro _ ⟨x, rfl⟩
      change Y.1ᗮ.starProjection (convolveCLM A x) ∈ _
      rw [Submodule.starProjection_orthogonal_val]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
        (Submodule.mem_sup_right (Y.1.starProjection_apply_mem _))
  have hl : T.range ≤ Y.1ᗮ := by
    rintro _ ⟨x, rfl⟩
    exact Y.1ᗮ.starProjection_apply_mem _
  have he : (convolveCLM (fromCols A B)).range.topologicalClosure =
      (T.range ⊔ Y.1).topologicalClosure := by
    rw [range_fromCols_eq_sup, ← hs]
    exact (topologicalClosure_sup_topologicalClosure _ _).symm
  unfold centerRank
  have hp := ContinuousLinearMap.ext (starProjection_eq_of_eq he)
  have hq := ContinuousLinearMap.ext
    (starProjection_eq_of_eq Y.2.1.submodule_topologicalClosure_eq)
  have ho : T.kerᗮ = (projectedKernel A B).1ᗮ := congrArg Submodule.orthogonal hk
  have hr := ContinuousLinearMap.ext (starProjection_eq_of_eq ho)
  rw [hp, centerDimension_sup hl, centerDimension_range T ht, hr, hq]
  rfl

theorem centerRank_reindex (A : Matrix ι κ (MonoidAlgebra ℂ G)) (e : μ ≃ κ) :
    centerRank (A.submatrix (Equiv.refl _) e) = centerRank A := by
  let B := A.submatrix (Equiv.refl _) e
  have he : closedRange B = closedRange A := by
    apply eq_of_le_of_dim_le
    · refine Submodule.topologicalClosure_minimal _
        (range_le_of_columns (inst := inferInstance) B _ ?_) (closedRange A).2.1
      intro j
      apply Submodule.le_topologicalClosure
      refine ⟨lp.single 2 (e j, 1) 1, lp.ext (funext fun ⟨i, g⟩ => ?_)⟩
      change (convolveCLM A _ : ι × G → ℂ) _ = _
      rw [convolveCLM_single_one, convolveCLM_single_one]
      rfl
    · rw [dim_closedRange, dim_closedRange]
      exact (vnRank_submatrix_equiv A _ e).ge
  exact congrArg centerDimension (ContinuousLinearMap.ext
    (starProjection_eq_of_eq (congrArg Subtype.val he)))

theorem centerValuedAtiyah_of_projected_line (k : Subfield ℂ)
    (h : ∀ (m n : ℕ) (A : Mat (MonoidAlgebra k G) m 1) (B : Mat (MonoidAlgebra k G) m n),
      centerDimension (projectedKernel (A.map (toComplex k))
        (B.map (toComplex k))).1ᗮ.starProjection ∈ centerTraceGroup k G) :
    CenterValuedAtiyah k G := by
  rw [centerValuedAtiyah_iff]
  intro m n
  induction n with
  | zero =>
    intro A
    have he : A.map (toComplex k) = 0 := Matrix.ext fun _ j => Fin.elim0 j
    have hz : (convolveCLM (0 : Mat (MonoidAlgebra ℂ G) m 0)).range.topologicalClosure = ⊥ := by
      apply eq_bot_iff.mpr
      refine Submodule.topologicalClosure_minimal _ ?_ (by simp)
      rintro _ ⟨x, rfl⟩
      exact (Submodule.mem_bot ℂ).2 (convolveCLM_zero x)
    rw [he, centerRank]
    have he' := ContinuousLinearMap.ext (starProjection_eq_of_eq hz)
    rw [he', Submodule.starProjection_bot]
    have hc (i : Fin m) : component i (0 : L2 (Fin m × G)) = 0 := rfl
    simp [centerDimension, centerTrace, hc]
  | succ n ih =>
    intro M
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
      (Equiv.sumComm (Fin 1) (Fin n)).trans finSumFinEquiv
    let A : Mat (MonoidAlgebra k G) m 1 := fun i j => M i (e (Sum.inl j))
    let B : Mat (MonoidAlgebra k G) m n := fun i j => M i (e (Sum.inr j))
    have he : (M.map (toComplex k)).submatrix (Equiv.refl _) e =
        fromCols (A.map (toComplex k)) (B.map (toComplex k)) := by
      refine Matrix.ext fun i j => ?_
      cases j <;> rfl
    rw [← centerRank_reindex _ e, he, centerRank_fromCols]
    exact (centerTraceGroup k G).add_mem (h _ _ A B) (ih B)

end B0194
