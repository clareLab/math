module

public import B0182.HostKra.CubeSeminorm
public import Mathlib.Order.Filter.CountableSeparatingOn

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

section RelativeProduct

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

theorem map_fst_relativeProduct (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) :
    (relativeProduct μ hm).map Prod.fst = μ := by
  rw [relativeProduct, Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod,
    condExpKernel_comp_trim hm]

theorem map_snd_relativeProduct (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) :
    (relativeProduct μ hm).map Prod.snd = μ := by
  rw [relativeProduct, Measure.map_comp _ _ measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod,
    condExpKernel_comp_trim hm]

theorem ae_condExpKernel_apply_eq (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (htriv : ∀ s, MeasurableSet[m] s → μ s = 0 ∨ μ sᶜ = 0) {s : Set Ω} (hs : MeasurableSet s) :
    ∀ᵐ a ∂μ.trim hm, condExpKernel μ m a s = μ s := by
  have := isProbabilityMeasure_trim μ hm
  have hg : Measurable[m] fun a => condExpKernel μ m a s := (condExpKernel μ m).measurable_coe hs
  have key : ∀ U : Set ℝ≥0∞, MeasurableSet U →
      (∀ᵐ a ∂μ.trim hm, condExpKernel μ m a s ∈ U) ∨
        ∀ᵐ a ∂μ.trim hm, condExpKernel μ m a s ∉ U := by
    intro U hU
    have hpre : MeasurableSet[m] ((fun a => condExpKernel μ m a s) ⁻¹' U) := hg hU
    rcases htriv _ hpre with h0 | h1
    · right
      have h0' : μ.trim hm ((fun a => condExpKernel μ m a s) ⁻¹' U) = 0 := by
        rw [trim_measurableSet_eq hm hpre]
        exact h0
      exact measure_eq_zero_iff_ae_notMem.1 h0'
    · left
      have h1' : μ.trim hm ((fun a => condExpKernel μ m a s) ⁻¹' U)ᶜ = 0 := by
        rw [trim_measurableSet_eq hm hpre.compl]
        exact h1
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1'] with a ha
      simpa using ha
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_forall_separating MeasurableSet key
  have hμ : μ s = c := by
    have e : (condExpKernel μ m ∘ₘ μ.trim hm) s = μ s := by rw [condExpKernel_comp_trim hm]
    rw [← e, Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_congr_ae hc]
    simp
  filter_upwards [hc] with a ha
  exact ha.trans hμ.symm

theorem relativeProduct_eq_prod (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (htriv : ∀ s, MeasurableSet[m] s → μ s = 0 ∨ μ sᶜ = 0) :
    relativeProduct μ hm = μ.prod μ := by
  have := isProbabilityMeasure_trim μ hm
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [relativeProduct, Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
  simp_rw [Kernel.prod_apply_prod]
  have hae : (fun a => condExpKernel μ m a s * condExpKernel μ m a t) =ᵐ[μ.trim hm]
      fun _ => μ s * μ t := by
    filter_upwards [ae_condExpKernel_apply_eq μ hm htriv hs,
      ae_condExpKernel_apply_eq μ hm htriv ht] with a h1 h2
    rw [h1, h2]
  rw [lintegral_congr_ae hae]
  simp

end RelativeProduct

section Face

variable {X : Type*}

def faceRestriction {n : ℕ} (b : Bool) (c : (Fin (n + 1) → Bool) → X) : (Fin n → Bool) → X :=
  fun ω => c (Fin.insertNth (α := fun _ => Bool) (Fin.last n) b ω)

theorem measurable_faceRestriction [MeasurableSpace X] {n : ℕ} (b : Bool) :
    Measurable (faceRestriction (X := X) (n := n) b) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem faceRestriction_cubeJoin {n : ℕ} (b : Bool)
    (q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X)) :
    faceRestriction b (cubeJoin q) = if b then q.2 else q.1 := by
  funext ω
  change cubeJoin q (Fin.insertNth (α := fun _ => Bool) (Fin.last n) b ω) = _
  rw [cubeJoin_insertNth]
  cases b <;> simp

end Face

section CubeMeasure

variable (Γ : Type*) {X : Type*} [AddGroup Γ] [AddAction Γ X] [MeasurableSpace X]
  [StandardBorelSpace X]

theorem map_faceRestriction_cubeMeasure (μ : ProbabilityMeasure X) (n : ℕ) (b : Bool) :
    (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)).map (faceRestriction b) =
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) := by
  rw [coe_cubeMeasure_succ, Measure.map_map (measurable_faceRestriction b) measurable_cubeJoin]
  cases b
  · have e : faceRestriction false ∘ cubeJoin =
        (Prod.fst : ((Fin n → Bool) → X) × ((Fin n → Bool) → X) → (Fin n → Bool) → X) :=
      funext fun q => by simp [faceRestriction_cubeJoin]
    rw [e, map_fst_relativeProduct]
  · have e : faceRestriction true ∘ cubeJoin =
        (Prod.snd : ((Fin n → Bool) → X) × ((Fin n → Bool) → X) → (Fin n → Bool) → X) :=
      funext fun q => by simp [faceRestriction_cubeJoin]
    rw [e, map_snd_relativeProduct]

theorem map_eval_cubeMeasure (μ : ProbabilityMeasure X) : ∀ (n : ℕ) (ω : Fin n → Bool),
    (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map (fun c => c ω) = (μ : Measure X)
  | 0, ω => by
    have hc : Measurable fun (x : X) (_ : Fin 0 → Bool) => x :=
      Measurable.of_eval fun _ => measurable_id
    change (Measure.map (fun (x : X) (_ : Fin 0 → Bool) => x) (μ : Measure X)).map _ = _
    rw [Measure.map_map (measurable_pi_apply ω) hc]
    exact Measure.map_id
  | n + 1, ω => by
    have e : (fun c : (Fin (n + 1) → Bool) → X => c ω) =
        (fun c => c (Fin.removeNth (Fin.last n) ω)) ∘ faceRestriction (ω (Fin.last n)) := by
      funext c
      simp [faceRestriction]
    rw [e, ← Measure.map_map (measurable_pi_apply _) (measurable_faceRestriction _),
      map_faceRestriction_cubeMeasure, map_eval_cubeMeasure μ n]

end CubeMeasure

section Ergodic

variable {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X] [MeasurableSpace X]
  [StandardBorelSpace X]

theorem measure_cubeMeasure_zero_eq_zero_or (μ : ProbabilityMeasure X)
    (herg : Statements.IsErgodicAction Γ (μ : Measure X)) (s : Set ((Fin 0 → Bool) → X))
    (hs : MeasurableSet[invariantSigma Γ inferInstance] s) :
    (cubeMeasure Γ μ 0 : Measure ((Fin 0 → Bool) → X)) s = 0 ∨
      (cubeMeasure Γ μ 0 : Measure ((Fin 0 → Bool) → X)) sᶜ = 0 := by
  have hc : Measurable fun (x : X) (_ : Fin 0 → Bool) => x :=
    Measurable.of_eval fun _ => measurable_id
  change Measure.map (fun (x : X) (_ : Fin 0 → Bool) => x) (μ : Measure X) s = 0 ∨
    Measure.map (fun (x : X) (_ : Fin 0 → Bool) => x) (μ : Measure X) sᶜ = 0
  rw [Measure.map_apply hc hs.1, Measure.map_apply hc hs.1.compl]
  refine herg _ (hc hs.1) fun γ => Filter.Eventually.of_forall fun x => ?_
  exact Set.ext_iff.1 (hs.2 γ) fun _ => x

theorem coe_cubeMeasure_one_of_isErgodicAction (μ : ProbabilityMeasure X)
    (herg : Statements.IsErgodicAction Γ (μ : Measure X)) :
    (cubeMeasure Γ μ 1 : Measure ((Fin 1 → Bool) → X)) = Measure.map cubeJoin
      ((cubeMeasure Γ μ 0 : Measure ((Fin 0 → Bool) → X)).prod
        (cubeMeasure Γ μ 0 : Measure ((Fin 0 → Bool) → X))) := by
  rw [coe_cubeMeasure_succ, relativeProduct_eq_prod _ _
    (measure_cubeMeasure_zero_eq_zero_or μ herg)]

end Ergodic

end B0182
