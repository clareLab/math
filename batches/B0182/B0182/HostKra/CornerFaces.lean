module

public import B0182.HostKra.CornerDependence

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

include hE hcover in
theorem real_inter_cornerDistribution {n : ℕ} {S T : Set (Fin n → Bool)}
    (hs : IsLowerSet S) (ht : IsLowerSet T) (he : S ∩ T = {fun _ => false})
    {A B : Set (cubeCornerIndices n → X)} (ha : MeasurableSet[cornerSigma mX S] A)
    (hb : MeasurableSet[cornerSigma mX T] B) :
    ∀ᵐ x ∂(μ : Measure X), (cornerDistribution Γ μ n x).real (A ∩ B) =
      (cornerDistribution Γ μ n x).real A * (cornerDistribution Γ μ n x).real B := by
  let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
  let p := fun c : (Fin n → Bool) → X => c (fun _ => false)
  let q := fun c : (Fin n → Bool) → X => c ∘ (Subtype.val : cubeCornerIndices n → _)
  let κ := cornerDistribution Γ μ n
  have hp : Measurable p := measurable_pi_apply _
  have hq : Measurable q := measurable_comp_right _
  have hqm (V : Set (Fin n → Bool)) : Measurable[coordinateSigma V, cornerSigma mX V] q := by
    rw [measurable_iff_comap_le]
    unfold cornerSigma q
    rw [comap_coordinateSigma]
    exact coordinateSigma_mono (Set.image_preimage_subset _ _)
  have hA := coordinateSigma_le _ A ha
  have hB := coordinateSigma_le _ B hb
  have hc := condIndepIndexSets_cubeMeasure_of_isLowerSet μ E hE hcover n hs ht
  have h := (condIndep_iff _ _ _ (coordinateSigma_le _) (coordinateSigma_le S)
    (coordinateSigma_le T) ν).1 hc _ _ (hqm S ha) (hqm T hb)
  rw [he, coordinateSigma_singleton, ← Set.preimage_inter] at h
  have hk (U) (hU : MeasurableSet U) : Measurable fun x => (κ x).real U :=
    (Kernel.measurable_coe κ hU).ennreal_toReal
  have hmap : ν.map p = (μ : Measure X) := map_eval_cubeMeasure Γ μ _ _
  rw [← hmap]
  refine (ae_map_iff hp.aemeasurable (measurableSet_eq_fun (hk _ (hA.inter hB))
    ((hk _ hA).mul (hk _ hB)))).2 ?_
  filter_upwards [h, condDistrib_ae_eq_condExp (μ := ν) hp hq hA,
    condDistrib_ae_eq_condExp (μ := ν) hp hq hB,
    condDistrib_ae_eq_condExp (μ := ν) hp hq (hA.inter hB)] with c hc ha hb hab
  exact hab.trans (hc.trans (congrArg₂ (· * ·) ha.symm hb.symm))

theorem indep_cornerSigma_of_lowerSets {n : ℕ} {S T : Set (Fin n → Bool)}
    (hs : IsLowerSet S) (ht : IsLowerSet T) (he : S ∩ T = {fun _ => false})
    (z : cornerSupport Γ μ n) :
    Indep (cornerSigma mX S) (cornerSigma mX T)
      (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X)) := by
  classical
  let W := fun V : Set (Fin n → Bool) => (Subtype.val : cubeCornerIndices n → _) ⁻¹' V
  have hrect (V : Set (Fin n → Bool)) (R : Set (cubeCornerIndices n → X))
      (hR : R ∈ piiUnionInter (fun v =>
        {s | MeasurableSet[MeasurableSpace.comap (fun c : cubeCornerIndices n → X => c v) mX] s})
          (W V)) : MeasurableSet[cornerSigma mX V] R ∧
        ∃ U : cubeCornerIndices n → Set X, (∀ i, MeasurableSet (U i)) ∧ R = Set.univ.pi U := by
    refine ⟨?_, ?_⟩
    · change MeasurableSet[coordinateSigma (W V)] R
      rw [coordinateSigma_eq_generateFrom mX (W V)]
      exact measurableSet_generateFrom hR
    obtain ⟨t, U, -, hU, rfl⟩ := exists_eq_biInter_of_mem_piiUnionInter mX hR
    refine ⟨fun i => if i ∈ t then U i else Set.univ, fun i => ?_, ?_⟩
    · by_cases hi : i ∈ t <;> simp [hi, hU]
    ext c
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ t <;> simp [hi, h]
    · intro h i hi
      simpa [hi] using h i
  refine IndepSets.indep (coordinateSigma_le (W S)) (coordinateSigma_le (W T))
    (isPiSystem_coordinateSigma mX _) (isPiSystem_coordinateSigma mX _)
    (coordinateSigma_eq_generateFrom _ _) (coordinateSigma_eq_generateFrom _ _) ?_
  rw [IndepSets_iff]
  intro A B ha hb
  obtain ⟨ha', U, hU, rfl⟩ := hrect S A ha
  obtain ⟨hb', V, hV, rfl⟩ := hrect T B hb
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 ?_
  rw [ENNReal.toReal_mul]
  have e : Set.univ.pi U ∩ Set.univ.pi V = Set.univ.pi fun i => U i ∩ V i := by
    ext c
    simp [forall_and]
  refine cornerMeasure_of_ae μ E hE hcover herg (fun ν =>
    ν.real (Set.univ.pi U ∩ Set.univ.pi V) = ν.real (Set.univ.pi U) * ν.real (Set.univ.pi V))
    ?_ (real_inter_cornerDistribution μ E hE hcover hs ht he ha' hb') z
  rw [e]
  exact isClosed_eq (continuous_real_rectangle_cornerMeasure μ E hE hcover herg _
    (fun i => (hU i).inter (hV i)))
    ((continuous_real_rectangle_cornerMeasure μ E hE hcover herg U hU).mul
      (continuous_real_rectangle_cornerMeasure μ E hE hcover herg V hV))

end B0182
