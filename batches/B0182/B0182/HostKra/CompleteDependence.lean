module

public import B0182.HostKra.CornerFaces
public import B0182.HostKra.FaceDependence
public import B0182.Coupling.ProjectionDescent

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

attribute [local simp] append_addNat

section Faces

variable {n : ℕ}

theorem leftFace_origin (n : ℕ) :
    leftFace (fun _ : Fin n => false) = fun _ => false := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [leftFace]

theorem isCubeMorphism_leftFace : IsCubeMorphism (leftFace (n := n)) := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact Or.inr ⟨i, false, fun v => by simp [leftFace]⟩
  · exact Or.inl ⟨false, fun v => by simp [leftFace]⟩

theorem inter_range_leftFace_rightFace (n : ℕ) :
    Set.range (leftFace (n := n)) ∩ Set.range rightFace = {fun _ => false} := by
  ext x
  rw [Set.mem_inter_iff, leftFace_mem_range_iff, rightFace_mem_range_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, h'⟩
    exact funext fun j => Fin.addCases h' h j
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem comap_cornerSigma_leftFace {X : Type*} (M : MeasurableSpace X)
    (S : Set (Fin n → Bool)) :
    (cornerSigma M S).comap (fun c : cubeCornerIndices (n + n) → X =>
      c ∘ cornerEmbedding leftFace_injective (leftFace_origin n)) =
      cornerSigma M (leftFace '' S) := by
  unfold cornerSigma
  rw [@comap_coordinateSigma _ _ X M]
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.val, hv, rfl⟩
  · rintro ⟨v, hv, he⟩
    have h0 : v ∈ cubeCornerIndices n := fun h =>
      x.property (he.symm.trans ((congrArg leftFace h).trans (leftFace_origin n)))
    exact ⟨⟨v, h0⟩, hv, Subtype.ext he⟩

end Faces

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

theorem cornerSigma_leftFace_le (k : ℕ)
    (ih : ∀ d < k, ∀ y : cornerSupport Γ μ (d + 1),
      cornerSigma (fourierSigma Γ μ d) {fun _ : Fin (d + 1) => true} ≤
        relativeCompletion (cornerMeasure μ E hE hcover herg y :
          Measure (cubeCornerIndices (d + 1) → X))
          (cornerSigma (fourierSigma Γ μ d) {fun _ => true}ᶜ))
    (z : cornerSupport Γ μ (k + 1 + (k + 1))) (u : cubeCornerIndices (k + 1)) :
    let ρ := (cornerMeasure μ E hE hcover herg z :
      Measure (cubeCornerIndices (k + 1 + (k + 1)) → X))
    let F := @cornerSigma X (k + 1 + (k + 1)) (fourierSigma Γ μ k)
    F {leftFace u.val} ≤ relativeCompletion ρ (F (Set.range leftFace \ {leftFace u.val})) := by
  intro ρ F
  have hc := indep_cornerSigma_of_lowerSets μ E hE hcover herg isLowerSet_range_leftFace
    isLowerSet_range_rightFace (inter_range_leftFace_rightFace (k + 1)) z
  have hB : F (Set.range leftFace \ {leftFace u.val}) ≤ cornerSigma mX (Set.range leftFace) :=
    cornerSigma_mono (fourierSigma_le Γ μ k) Set.sdiff_subset
  have hd := le_relativeCompletion_of_indep (coordinateSigma_le _) hB (coordinateSigma_le _) hc
  refine le_trans (le_inf ?_ ?_) hd
  · exact cornerSigma_mono (fourierSigma_le Γ μ k)
      (Set.singleton_subset_iff.2 (Set.mem_range_self _))
  · refine (cornerSigma_leftFace_le_union μ E hE hcover herg k ih z u).trans
      (relativeCompletion_mono ρ ?_)
    rw [Set.union_sdiff_distrib]
    unfold F
    rw [cornerSigma_union]
    exact sup_le le_sup_left
      ((cornerSigma_mono (fourierSigma_le Γ μ k) Set.sdiff_subset).trans le_sup_right)

theorem cornerSigma_le_compl (k : ℕ) (z : cornerSupport Γ μ (k + 1))
    (u : cubeCornerIndices (k + 1)) :
    cornerSigma (fourierSigma Γ μ k) {u.val} ≤
      relativeCompletion (cornerMeasure μ E hE hcover herg z :
        Measure (cubeCornerIndices (k + 1) → X)) (cornerSigma (fourierSigma Γ μ k) {u.val}ᶜ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let e := cornerEmbedding leftFace_injective (leftFace_origin (k + 1))
    have ha := map_cornerDistribution_of_map_cubeMeasure Γ μ leftFace_injective
      (leftFace_origin (k + 1)) (map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover _ _ _
        isCubeMorphism_leftFace leftFace_injective)
    obtain ⟨a, ha', he⟩ := (image_cornerSupport_of_map μ e ha).symm.subset z.property
    let y : cornerSupport Γ μ (k + 1 + (k + 1)) := ⟨a, ha'⟩
    let ν := (cornerMeasure μ E hE hcover herg y :
      Measure (cubeCornerIndices (k + 1 + (k + 1)) → X))
    have hp : MeasurePreserving (fun c => c ∘ e) ν
        (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices (k + 1) → X)) := by
      have hm : Measurable fun c : cubeCornerIndices (k + 1 + (k + 1)) → X =>
        c ∘ e := measurable_comp_right _
      have : IsProbabilityMeasure (ν.map (fun c => c ∘ e)) :=
        (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
      refine ⟨hm, measure_ext_generatorRectangle fun s => ?_⟩
      rw [Measure.map_apply hm (measurableSet_generatorRectangle X s), preimage_generatorRectangle]
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
      refine (real_generatorRectangle_cornerMeasure μ E hE hcover herg y _).trans ?_
      rw [← measureReal_def, real_generatorRectangle_cornerMeasure]
      exact congrArg (fun t : cornerCoordinateSpace Γ (k + 1) => (t 0 s).val) he
    refine le_relativeCompletion_of_comap
      (coordinateSigma_le_pi_of_le (fourierSigma_le Γ μ k) _)
      (coordinateSigma_le_pi_of_le (fourierSigma_le Γ μ k) _) hp ?_
    unfold e
    rw [comap_cornerSigma_leftFace, comap_cornerSigma_leftFace, Set.image_singleton]
    have him : leftFace '' {u.val}ᶜ = Set.range leftFace \ {leftFace u.val} := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨Set.mem_range_self _, fun h => hw (leftFace_injective h)⟩
      · rintro ⟨⟨w, rfl⟩, hw⟩
        exact ⟨w, fun h => hw (congrArg leftFace h), rfl⟩
    rw [him]
    refine cornerSigma_leftFace_le μ E hE hcover herg k ?_ y u
    intro d hd w
    let t : cubeCornerIndices (d + 1) := ⟨fun _ => true, fun h => by
      have := congrFun (show (fun _ : Fin (d + 1) => true) = fun _ => false from h) 0
      contradiction⟩
    exact ih d hd w t

end B0182
