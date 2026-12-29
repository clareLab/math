module

public import B0182.HostKra.RelativeSquare

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory MeasurableSpace

section Coordinates

variable {X : Type*} [MeasurableSpace X]

theorem coordinateSigma_univ {S : Type*} :
    coordinateSigma (Ω := X) (Set.univ : Set S) = MeasurableSpace.pi := by
  simp only [coordinateSigma, Set.mem_univ, iSup_pos]
  rfl

theorem coordinateSigma_eq_comap_restrict {S : Type*} (T : Set S) :
    coordinateSigma (Ω := X) T = (MeasurableSpace.pi : MeasurableSpace (T → X)).comap
      fun c : S → X => c ∘ Subtype.val := by
  rw [← coordinateSigma_univ, comap_coordinateSigma, Set.image_univ, Subtype.range_coe]

def faceMap (n : ℕ) (b : Bool) : (Fin n → Bool) → Fin (n + 1) → Bool :=
  Fin.insertNth (α := fun _ => Bool) (Fin.last n) b

theorem comap_faceRestriction {n : ℕ} (b : Bool) (V : Set (Fin n → Bool)) :
    (coordinateSigma (Ω := X) V).comap (faceRestriction b) =
      coordinateSigma (faceMap n b '' V) :=
  comap_coordinateSigma _ V

theorem mem_range_faceMap {n : ℕ} (b : Bool) (ω : Fin (n + 1) → Bool) :
    ω ∈ Set.range (faceMap n b) ↔ ω (Fin.last n) = b := by
  constructor
  · rintro ⟨u, rfl⟩
    exact Fin.insertNth_apply_same _ _ _
  · intro h
    refine ⟨Fin.removeNth (Fin.last n) ω, ?_⟩
    rw [faceMap, ← h]
    exact Fin.insertNth_self_removeNth _ _

end Coordinates

section Invariance

variable {Γ Y Z : Type*} [AddGroup Γ] [AddAction Γ Y] [AddAction Γ Z] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableConstVAdd Γ Z]

theorem vaddInvariantMeasure_map {ν : Measure Y} [VAddInvariantMeasure Γ Y ν] {p : Y → Z}
    (hp : Measurable p) (hc : ∀ (γ : Γ) y, p (γ +ᵥ y) = γ +ᵥ p y) :
    VAddInvariantMeasure Γ Z (ν.map p) :=
  ⟨fun γ s hs => by
    have hs' : MeasurableSet ((fun z => γ +ᵥ z) ⁻¹' s) := measurable_const_vadd γ hs
    rw [Measure.map_apply hp hs', Measure.map_apply hp hs]
    have e : p ⁻¹' ((fun z => γ +ᵥ z) ⁻¹' s) = (fun y => γ +ᵥ y) ⁻¹' (p ⁻¹' s) := by
      ext y
      simp [hc]
    rw [e, VAddInvariantMeasure.measure_preimage_vadd γ (hp hs)]⟩

end Invariance

section CubeMeasure

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

omit [Countable Γ] [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] in
theorem map_faceRestriction_pair_cubeMeasure (n : ℕ) :
    (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)).map
        (fun c => (faceRestriction false c, faceRestriction true c)) =
      relativeProduct (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
        (invariantSigma_le Γ _) := by
  rw [coe_cubeMeasure_succ Γ μ n, Measure.map_map
    ((measurable_faceRestriction false).prodMk (measurable_faceRestriction true))
    measurable_cubeJoin]
  have e : (fun c : (Fin (n + 1) → Bool) → X => (faceRestriction false c,
      faceRestriction true c)) ∘ cubeJoin = id :=
    funext fun q => by simp [faceRestriction_cubeJoin]
  rw [e, Measure.map_id]

include hE hcover in
theorem condIndepIndexSets_cubeMeasure_last (n : ℕ) (T : Set (Fin n → Bool)) :
    CondIndepIndexSets (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))
      (Set.range (faceMap n false)) (faceMap n false '' T ∪ faceMap n true '' T) := by
  refine condIndepIndexSets_of_union fun b c hb hc => ?_
  have hsubA : faceMap n false '' T ⊆ Set.range (faceMap n false) := Set.image_subset_range _ _
  have hsubAB : faceMap n false '' T ⊆
      Set.range (faceMap n false) ∩ (faceMap n false '' T ∪ faceMap n true '' T) :=
    fun x hx => ⟨hsubA hx, Or.inl hx⟩
  have hA : coordinateSigma (Ω := X) (Set.range (faceMap n false)) =
      (MeasurableSpace.pi : MeasurableSpace ((Fin n → Bool) → X)).comap
        (faceRestriction false) := by
    rw [← Set.image_univ, ← comap_faceRestriction, coordinateSigma_univ]
  have hbsm := stronglyMeasurable_indicator_one (Ω := X) hb
  have e1 := condExp_mul_of_stronglyMeasurable_left
    (μ := (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)))
    (hbsm.mono (coordinateSigma_mono hsubA))
    (integrable_indicator_one_mul (coordinateSigma_le _ b hb) (integrable_indicator_one hc))
    (integrable_indicator_one hc)
  rw [← comap_faceRestriction] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  rw [coordinateSigma_eq_comap_restrict] at hc'
  obtain ⟨c'', hc'', rfl⟩ := hc'
  have hp : Measurable fun c : (Fin n → Bool) → X => c ∘ Subtype.val :=
    measurable_comp_right (Ω := X) (Subtype.val : T → Fin n → Bool)
  have hpc : ∀ (γ : Γ) (c : (Fin n → Bool) → X),
      (fun c : (Fin n → Bool) → X => c ∘ (Subtype.val : T → Fin n → Bool)) (γ +ᵥ c) =
        γ +ᵥ (fun c : (Fin n → Bool) → X => c ∘ (Subtype.val : T → Fin n → Bool)) c :=
    fun _ _ => rfl
  have : IsProbabilityMeasure ((cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map
      fun c => c ∘ (Subtype.val : T → Fin n → Bool)) :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  have : VAddInvariantMeasure Γ (T → X) ((cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map
      fun c => c ∘ (Subtype.val : T → Fin n → Bool)) := vaddInvariantMeasure_map hp hpc
  have hfm : Measurable (c''.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hc''
  have hf1 : ∀ y, ‖c''.indicator (fun _ => (1 : ℝ)) y‖ ≤ 1 := fun y => by
    by_cases hy : y ∈ c'' <;> simp [hy]
  have key1 := condExp_comp_invariantSigma_ae_eq
    (ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))) E hE hcover hp hpc rfl hfm hf1
  have key2 := condExp_comp_snd_ae_eq
    (ρ := (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)))
    (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) (invariantSigma_le Γ _)
    (measurable_faceRestriction false) (measurable_faceRestriction true)
    (map_faceRestriction_pair_cubeMeasure μ n) (hfm.comp hp) (fun y => hf1 _)
  have key1' := ae_of_ae_map
    (μ := (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)))
    (measurable_faceRestriction (X := X) (n := n) false).aemeasurable
    (by rw [map_faceRestriction_cubeMeasure]; exact key1)
  have eind : (faceRestriction true ⁻¹' ((fun c : (Fin n → Bool) → X =>
      c ∘ (Subtype.val : T → Fin n → Bool)) ⁻¹' c'')).indicator (fun _ => (1 : ℝ)) =
        ((c''.indicator fun _ => (1 : ℝ)) ∘ fun c : (Fin n → Bool) → X =>
          c ∘ (Subtype.val : T → Fin n → Bool)) ∘ faceRestriction true := by
    rw [indicator_preimage_one, indicator_preimage_one]
  have hgsm : StronglyMeasurable[coordinateSigma (faceMap n false '' T)]
      ((((cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map
        fun c => c ∘ (Subtype.val : T → Fin n → Bool))[c''.indicator (fun _ => (1 : ℝ)) |
          invariantSigma Γ MeasurableSpace.pi] ∘ fun c : (Fin n → Bool) → X =>
            c ∘ (Subtype.val : T → Fin n → Bool)) ∘ faceRestriction false) := by
    rw [← comap_faceRestriction, coordinateSigma_eq_comap_restrict]
    exact (stronglyMeasurable_condExp.comp_measurable
      ((comap_measurable _).mono le_rfl (invariantSigma_le Γ _))).comp_measurable
        (comap_measurable _)
  refine ⟨_, (hbsm.mul hgsm).mono (coordinateSigma_mono hsubAB), e1.trans ?_⟩
  rw [hA, eind]
  filter_upwards [key2, key1'] with x h2 h1
  simp only [Pi.mul_apply, Function.comp_apply] at h2 h1 ⊢
  rw [h2, h1]

end CubeMeasure

end B0182
