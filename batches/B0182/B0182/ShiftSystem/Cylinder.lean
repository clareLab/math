module

public import B0182.ShiftSystem.Subgroup
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

@[expose] public section

namespace B0182

open MeasureTheory

variable {q : ℕ} [NeZero q] {β : Type*} [MeasurableSpace β]

noncomputable def restrictionMap (q : ℕ) (β : Type*) (n : ℕ) :
    ((ℕ →₀ ZMod q) → β) → ((Fin n → ZMod q) → β) :=
  fun V t => V (coordinateEmbedding q n t)

omit [NeZero q] in
theorem measurable_restrictionMap (n : ℕ) : Measurable (restrictionMap q β n) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

omit [NeZero q] [MeasurableSpace β] in
theorem restrictionMap_eq_comp {N N' : ℕ} (h : N ≤ N') (V : (ℕ →₀ ZMod q) → β) :
    restrictionMap q β N V = fun t =>
      restrictionMap q β N' V (coordinateProjection q N' (coordinateEmbedding q N t)) := by
  funext t
  simp only [restrictionMap]
  rw [coordinateEmbedding_projection (supportedBelow_mono h (coordinateEmbedding_mem N t))]

@[instance_reducible]
noncomputable def cylinderAlgebra (q : ℕ) (β : Type*) [MeasurableSpace β] (n : ℕ) :
    MeasurableSpace ((ℕ →₀ ZMod q) → β) :=
  MeasurableSpace.comap (restrictionMap q β n) inferInstance

omit [NeZero q] in
theorem cylinderAlgebra_mono : Monotone (cylinderAlgebra q β) := by
  intro N N' h
  have hm : Measurable fun w : (Fin N' → ZMod q) → β => fun t : Fin N → ZMod q =>
      w (coordinateProjection q N' (coordinateEmbedding q N t)) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have e : restrictionMap q β N = (fun w : (Fin N' → ZMod q) → β => fun t : Fin N → ZMod q =>
      w (coordinateProjection q N' (coordinateEmbedding q N t))) ∘ restrictionMap q β N' := by
    funext V
    exact restrictionMap_eq_comp h V
  unfold cylinderAlgebra
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

omit [NeZero q] in
theorem cylinderAlgebra_le (n : ℕ) : cylinderAlgebra q β n ≤ MeasurableSpace.pi :=
  (measurable_restrictionMap n).comap_le

omit [NeZero q] in
theorem iSup_cylinderAlgebra : ⨆ n, cylinderAlgebra q β n = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le cylinderAlgebra_le) ?_
  refine iSup_le fun δ => ?_
  obtain ⟨N, hN⟩ := exists_mem_supportedBelow (q := q) δ
  have e : (fun V : (ℕ →₀ ZMod q) → β => V δ) =
      (fun w : (Fin N → ZMod q) → β => w (coordinateProjection q N δ)) ∘
        restrictionMap q β N := by
    funext V
    simp only [Function.comp, restrictionMap, coordinateEmbedding_projection hN]
  refine le_trans ?_ (le_iSup _ N)
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

noncomputable def cylinderFiltration (q : ℕ) [NeZero q] (β : Type*) [MeasurableSpace β] :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace ((ℕ →₀ ZMod q) → β)) :=
  ⟨cylinderAlgebra q β, cylinderAlgebra_mono, cylinderAlgebra_le⟩

omit [NeZero q] in
theorem isPiSystem_cylinders :
    IsPiSystem (⋃ n, {s : Set ((ℕ →₀ ZMod q) → β) | MeasurableSet[cylinderAlgebra q β n] s}) :=
  isPiSystem_iUnion_of_monotone _ (fun n => @MeasurableSpace.isPiSystem_measurableSet _
    (cylinderAlgebra q β n)) fun _ _ h _ hs => cylinderAlgebra_mono h _ hs

omit [NeZero q] in
theorem pi_eq_generateFrom_cylinders :
    (MeasurableSpace.pi : MeasurableSpace ((ℕ →₀ ZMod q) → β)) =
      MeasurableSpace.generateFrom
        (⋃ n, {s : Set ((ℕ →₀ ZMod q) → β) | MeasurableSet[cylinderAlgebra q β n] s}) := by
  rw [← iSup_cylinderAlgebra (q := q) (β := β)]
  exact (MeasurableSpace.generateFrom_iUnion_measurableSet _).symm

end B0182
