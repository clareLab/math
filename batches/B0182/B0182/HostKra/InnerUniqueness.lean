module

public import B0182.HostKra.InnerIndependence
public import B0182.HostKra.InnerDependence

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

variable {n : ℕ} {ν η : Measure (innerIndices n → X)}
  (h : ∀ w : Fin n → Bool, w ≠ (fun _ => true) → ∃ z : cornerSupport Γ μ n,
    ν.map (fun c => c ∘ innerCorner w) = cornerMeasure μ E hE hcover herg z ∧
    η.map (fun c => c ∘ innerCorner w) = cornerMeasure μ E hE hcover herg z)

include h


theorem coordinateSigma_tricubeBall_le (d : ℕ) :
    @coordinateSigma (innerIndices n) X (fourierSigma Γ μ d) (tricubeBall n (d + 1)) ≤
      relativeCompletion (ν + η) (coordinateSigma (tricubeBall n d)) := by
  let F := @coordinateSigma (innerIndices n) X (fourierSigma Γ μ d)
  let A := coordinateSigma (Ω := X) (tricubeBall n d)
  let : MeasurableSpace (innerIndices n → X) := MeasurableSpace.pi
  have base (u : innerIndices n) (hu : u ∈ tricubeBall n d) :
      F {u} ≤ relativeCompletion (ν + η) A :=
    (coordinateSigma_le_of_le (fourierSigma_le Γ μ d) _).trans
      ((coordinateSigma_mono (Set.singleton_subset_iff.2 hu)).trans (le_relativeCompletion _))
  have step (u : innerIndices n) (hu : u ∈ tricubeBall n (d + 1)) :
      F {u} ≤ relativeCompletion (ν + η) A := by
    induction u using WellFounded.induction
        (measure (fun v : innerIndices n => vertexWeight (secondBlock v.val))).wf with
    | h u ih =>
      rcases hu.2.eq_or_lt with he | hlt
      · let a := firstBlock u.val
        let b := secondBlock u.val
        have ha : a ≠ ⊥ := fun e => u.property (rightFace_mem_range_iff.2 fun i => congrFun e i)
        have hw : vertexWeight (a ⊔ b) = d + 1 :=
          (vertexWeight_eq_weight_sup hu.1).symm.trans he
        have H := coordinateSigma_innerCorner_le μ E hE hcover herg h
          (secondBlock_ne_top u hu.1) (le_sup_left : a ≤ a ⊔ b) ha hw
        let v : cubeCornerIndices n := ⟨a, ha⟩
        have hv : innerCorner b v = u := Subtype.ext (tricubeSection_blocks hu.1)
        change F {innerCorner b v} ≤ relativeCompletion (ν + η)
          (F (innerCorner b '' {r | r.val ≤ a ⊔ b ∧ r.val ≠ a})) at H
        rw [hv] at H
        refine H.trans (relativeCompletion_le ?_)
        refine iSup₂_le ?_
        rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
        have hle := tricubeSection_weight_lt u hu.1 hr hr'
        rw [← @coordinateSigma_singleton _ X (fourierSigma Γ μ d)]
        have ht : IsTricubeVertex (innerCorner b r).val := isTricubeVertex_section _ _
        rcases hle.2 with hpos | hsmall
        · exact base _ ⟨ht, Nat.le_of_lt_succ (hpos.trans_eq he)⟩
        · exact ih _ hsmall ⟨ht, hle.1.trans_eq he⟩
      · exact base _ ⟨hu.1, Nat.le_of_lt_succ hlt⟩
  refine iSup₂_le fun u hu => ?_
  rw [← @coordinateSigma_singleton _ X (fourierSigma Γ μ d)]
  exact step u hu

theorem agreeOn_tricubeBall [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hν : ∀ d, IsRelativelyIndependent ν (μ : Measure X) (fourierSigma Γ μ d)
      (tricubeBall n (d + 1)))
    (hη : ∀ d, IsRelativelyIndependent η (μ : Measure X) (fourierSigma Γ μ d)
      (tricubeBall n (d + 1))) (j : ℕ) :
    AgreeOn ν η (coordinateSigma (tricubeBall n j)) := by
  induction j with
  | zero =>
    have he : tricubeBall n 0 = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.2 fun u hu =>
        (vertexWeight_pos_of_inner u).not_ge hu.2
    rw [he, show coordinateSigma (Ω := X) (∅ : Set (innerIndices n)) = ⊥ by simp [coordinateSigma]]
    intro s hs
    rcases (MeasurableSpace.measurableSet_bot_iff.mp hs) with rfl | rfl <;> simp
  | succ d ih =>
    exact agreeOn_of_isRelativelyIndependent (fourierSigma_le Γ μ d) (hν d) (hη d)
      (ih.of_relativeCompletion (coordinateSigma_tricubeBall_le μ E hE hcover herg h d))

theorem map_innerCorner_eq [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hν : ∀ d, IsRelativelyIndependent ν (μ : Measure X) (fourierSigma Γ μ d)
      (tricubeBall n (d + 1)))
    (hη : ∀ d, IsRelativelyIndependent η (μ : Measure X) (fourierSigma Γ μ d)
      (tricubeBall n (d + 1))) (w : Fin n → Bool) :
    ν.map (fun c => c ∘ innerCorner w) = η.map (fun c => c ∘ innerCorner w) := by
  refine AgreeOn.of_comap (measurable_comp_right _) ?_
  rw [comap_restriction_eq_range]
  refine (agreeOn_tricubeBall μ E hE hcover herg h hν hη n).mono (coordinateSigma_mono ?_)
  rintro _ ⟨r, rfl⟩
  have ht : IsTricubeVertex (innerCorner w r).val := isTricubeVertex_section _ _
  refine ⟨ht, ?_⟩
  rw [vertexWeight_eq_weight_sup ht, vertexWeight]
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)

end B0182
