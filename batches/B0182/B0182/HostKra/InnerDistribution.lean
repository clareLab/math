module

public import B0182.HostKra.InnerTricube

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {X : Type*} [mX : MeasurableSpace X] {n : ℕ}

theorem comap_restriction_eq_range {I J : Type*} (e : I → J) :
    (MeasurableSpace.pi : MeasurableSpace (I → X)).comap (fun c : J → X => c ∘ e) =
      coordinateSigma (Set.range e) := by
  rw [← coordinateSigma_univ, comap_coordinateSigma, Set.image_univ]

theorem isCubeMorphism_rightFace : IsCubeMorphism (rightFace (n := n)) := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · exact Or.inl ⟨false, fun v => by simp [rightFace]⟩
  · exact Or.inr ⟨i, false, fun v => by
      simp only [rightFace, Fin.append_right, Bool.xor_false]⟩

theorem rightFace_injective : Function.Injective (rightFace (n := n)) := by
  intro a b h
  funext i
  simpa only [rightFace, Fin.append_right] using congrFun h (Fin.natAdd n i)

variable (Γ : Type*) [AddCommGroup Γ] [StandardBorelSpace X] [Nonempty X] [AddAction Γ X]
  (μ : ProbabilityMeasure X)

noncomputable def innerDistribution (n : ℕ) : Kernel ((Fin n → Bool) → X) (innerIndices n → X) :=
  condDistrib (fun c => c ∘ Subtype.val) (fun c => c ∘ rightFace)
    (cubeMeasure Γ μ (n + n) : Measure ((Fin (n + n) → Bool) → X))

instance (n : ℕ) : IsMarkovKernel (innerDistribution Γ μ n) := by
  unfold innerDistribution
  infer_instance

variable {Γ} [Countable Γ] [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ]
  (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

omit [Nonempty X] in
theorem map_rightFace_cubeMeasure (n : ℕ) :
    (cubeMeasure Γ μ (n + n) : Measure ((Fin (n + n) → Bool) → X)).map
      (fun c => c ∘ rightFace) = (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) :=
  map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover _ _ _ isCubeMorphism_rightFace
    rightFace_injective

theorem real_innerCorner_innerDistribution (w : Fin n → Bool)
    {A : Set (cubeCornerIndices n → X)} (hA : MeasurableSet A) :
    ∀ᵐ y ∂(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)),
      (innerDistribution Γ μ n y).real ((fun c => c ∘ innerCorner w) ⁻¹' A) =
        (cornerDistribution Γ μ n (y w)).real A := by
  let ν := (cubeMeasure Γ μ (n + n) : Measure ((Fin (n + n) → Bool) → X))
  let η := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
  let p := fun c : (Fin (n + n) → Bool) → X => c ∘ rightFace (n := n)
  let q := fun c : (Fin (n + n) → Bool) → X => c ∘ (Subtype.val : innerIndices n → _)
  let r := fun c : (Fin (n + n) → Bool) → X => c ∘ tricubeSection w
  let D := fun c : (Fin n → Bool) → X => c ∘ (Subtype.val : cubeCornerIndices n → _)
  let R := fun c : innerIndices n → X => c ∘ innerCorner w
  let o := fun _ : Fin n => false
  let g := (D ⁻¹' A).indicator fun _ => (1 : ℝ)
  have hp : Measurable p := measurable_comp_right _
  have hq : Measurable q := measurable_comp_right _
  have hr : MeasurePreserving r ν η :=
    ⟨measurable_comp_right _, map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover _ _ _
      (isCubeMorphism_tricubeSection w) (tricubeSection_injective w)⟩
  have hd : Measurable D := measurable_comp_right _
  have hR : Measurable R := measurable_comp_right _
  have hgi : Integrable g η := (integrable_const 1).indicator (hd hA)
  have hgm : Measurable g := measurable_const.indicator (hd hA)
  have hr' : Measurable[coordinateSigma (Set.range (tricubeSection w))] r := by
    rw [measurable_iff_comap_le, comap_restriction_eq_range]
  have hc := condExp_ae_eq_of_condIndepIndexSets
    (condIndepIndexSets_tricubeSection μ E hE hcover w)
    (hgm.stronglyMeasurable.comp_measurable hr') (hr.integrable_comp_of_integrable hgi)
  rw [range_tricubeSection_inter] at hc
  have h₁ := condDistrib_ae_eq_condExp (μ := ν) hp hq (hR hA)
  unfold p at h₁
  rw [comap_restriction_eq_range] at h₁
  have h₂ := condExp_comp_coordinateSigma (a := tricubeSection w) hr.map_eq {o} hgi
  rw [Set.image_singleton, show tricubeSection w o = rightFace w from tricubeSection_origin w] at h₂
  have h₃ := condDistrib_ae_eq_condExp (μ := η) (measurable_pi_apply o) hd hA
  rw [← coordinateSigma_singleton] at h₃
  have he : ν.map p = η := map_rightFace_cubeMeasure μ E hE hcover n
  change ∀ᵐ y ∂η, (innerDistribution Γ μ n y).real (R ⁻¹' A) =
    (cornerDistribution Γ μ n (y w)).real A
  rw [← he]
  refine (ae_map_iff hp.aemeasurable (measurableSet_eq_fun
    (Kernel.measurable_coe _ (hR hA)).ennreal_toReal
    ((Kernel.measurable_coe _ hA).ennreal_toReal.comp (measurable_pi_apply w)))).2 ?_
  have e : (q ⁻¹' (R ⁻¹' A)).indicator (fun _ => (1 : ℝ)) = g ∘ r :=
    indicator_preimage_one (π := r) (D ⁻¹' A)
  rw [e] at h₁
  filter_upwards [h₁.trans (hc.trans h₂), hr.quasiMeasurePreserving.ae h₃] with c h h'
  have eq : r c o = p c w := congrArg c (tricubeSection_origin w)
  rw [eq] at h'
  exact h.trans h'.symm

end B0182
