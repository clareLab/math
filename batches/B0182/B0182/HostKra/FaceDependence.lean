module

public import B0182.HostKra.Transversal
public import B0182.HostKra.SubcubeDependence

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

theorem cornerSigma_leftFace_le_union (k : ℕ)
    (ih : ∀ d < k, ∀ y : cornerSupport Γ μ (d + 1),
      cornerSigma (fourierSigma Γ μ d) {fun _ : Fin (d + 1) => true} ≤
        relativeCompletion (cornerMeasure μ E hE hcover herg y :
          Measure (cubeCornerIndices (d + 1) → X))
          (cornerSigma (fourierSigma Γ μ d) {fun _ => true}ᶜ))
    (z : cornerSupport Γ μ (k + 1 + (k + 1))) (u : cubeCornerIndices (k + 1)) :
    let ρ := (cornerMeasure μ E hE hcover herg z :
      Measure (cubeCornerIndices (k + 1 + (k + 1)) → X))
    let F := @cornerSigma X (k + 1 + (k + 1)) (fourierSigma Γ μ k)
    F {leftFace u.val} ≤ relativeCompletion ρ
      (F ((Set.range leftFace ∪ Set.range rightFace) \ {leftFace u.val})) := by
  intro ρ F
  obtain ⟨i, hi⟩ : ∃ i, u.val i = true := by
    by_contra! h
    exact u.property (funext fun i => Bool.eq_false_iff.2 (h i))
  have hw : leftFace u.val (Fin.castAdd (k + 1) i) = true := by simp [leftFace, hi]
  let w : cubeCornerIndices (k + 1 + (k + 1)) :=
    ⟨leftFace u.val, fun h => Bool.false_ne_true
      ((congrFun (show leftFace u.val = fun _ => false from h) (Fin.castAdd _ i)).symm.trans hw)⟩
  let T : Set (Fin (k + 1 + (k + 1)) → Bool) := Set.range leftFace ∪ Set.range rightFace
  let S := T ∪ lowerFaceVertices i
  have ht : IsLowerSet T := isLowerSet_range_leftFace.union isLowerSet_range_rightFace
  have hs : IsLowerSet S := ht.union (isLowerSet_lowerFaceVertices i)
  have he : ∀ v ∈ S, v ∉ T → v ∈ lowerFaceVertices i :=
    fun v hv h => Or.resolve_left hv h
  have hn : ∀ v ∈ S, v ∉ T → ¬ w.val ≤ v := by
    intro v hv hvt h
    have hl := h (Fin.castAdd (k + 1) i)
    rw [show w.val (Fin.castAdd (k + 1) i) = true from hw, (he v hv hvt).1] at hl
    exact Bool.false_ne_true (le_bot_iff.1 hl).symm
  refine le_relativeCompletion_cornerSigma_of_isLowerSet μ E hE hcover herg z
    (fun v d hdk hd => cornerSigma_le_of_top μ E hE hcover herg v hd z (ih d hdk))
    hs ht Set.subset_union_left (fun v hv h => Nat.le_of_lt_succ (he v hv h).2)
    w (Or.inl ⟨u.val, rfl⟩) hn ?_
  let P := fun v => F {v} ≤ relativeCompletion ρ (F (S \ {w.val}))
  have H (v) (hv : v ∈ S) (hne : v ≠ w.val) : P v :=
    (cornerSigma_mono le_rfl (Set.singleton_subset_iff.2 (show v ∈ S \ {w.val} from
      ⟨hv, hne⟩))).trans (le_relativeCompletion ρ)
  refine leftFace_of_transversalCube (P := P) hi ?_ ?_ ?_ ?_
  · intro v hv
    exact H _ (Or.inl (Or.inl ⟨v, rfl⟩)) fun e => hv (leftFace_injective e)
  · intro v hv
    refine H _ (Or.inl (Or.inr hv)) ?_
    intro e
    have h := rightFace_mem_range_iff.1 hv i
    rw [e] at h
    exact Bool.false_ne_true (h.symm.trans hw)
  · intro v hv
    exact H _ (Or.inr hv) fun e =>
      Bool.false_ne_true (hv.1.symm.trans ((congrFun e _).trans hw))
  · intro s j hj v
    exact cornerSigma_le_of_isCubeMorphism μ E hE hcover herg z (S \ {w.val})
      (isCubeMorphism_transversalCube s j) (transversalCube_injective hj)
      (origin_notMem_range_transversalCube hj) v

end B0182
