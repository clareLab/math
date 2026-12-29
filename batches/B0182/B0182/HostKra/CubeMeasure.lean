module

public import B0182.HostKra.Joining
public import B0182.HostKra.Cube
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory Finset

section Join

variable {X : Type*}

def cubeJoin {n : ℕ} (q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X))
    (ω : Fin (n + 1) → Bool) : X :=
  if ω (Fin.last n) then q.2 (Fin.removeNth (Fin.last n) ω)
  else q.1 (Fin.removeNth (Fin.last n) ω)

theorem cubeJoin_insertNth {n : ℕ} (q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X)) (b : Bool)
    (ω : Fin n → Bool) :
    cubeJoin q (Fin.insertNth (α := fun _ => Bool) (Fin.last n) b ω) =
      if b then q.2 ω else q.1 ω := by
  cases b <;> simp [cubeJoin]

theorem measurable_cubeJoin [MeasurableSpace X] {n : ℕ} :
    Measurable (cubeJoin (X := X) (n := n)) := by
  refine Measurable.of_eval fun ω => ?_
  by_cases h : ω (Fin.last n)
  · have e : (fun q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X) => cubeJoin q ω) =
        fun q => q.2 (Fin.removeNth (Fin.last n) ω) := funext fun q => by simp [cubeJoin, h]
    rw [e]
    exact (measurable_pi_apply _).comp measurable_snd
  · have e : (fun q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X) => cubeJoin q ω) =
        fun q => q.1 (Fin.removeNth (Fin.last n) ω) := funext fun q => by simp [cubeJoin, h]
    rw [e]
    exact (measurable_pi_apply _).comp measurable_fst

theorem norm_prod_le_one {ι : Type*} [Fintype ι] {a : ι → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖∏ i, a i‖ ≤ 1 :=
  (norm_prod _ _).trans_le (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ha i)

theorem measurable_prod_apply [MeasurableSpace X] {ι : Type*} [Fintype ι] {g : ι → X → ℂ}
    (hg : ∀ i, Measurable (g i)) : Measurable fun c : ι → X => ∏ i, g i (c i) :=
  Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)

end Join

section CubeMeasure

variable (Γ : Type*) {X : Type*} [AddGroup Γ] [AddAction Γ X] [MeasurableSpace X]
  [StandardBorelSpace X]

noncomputable def cubeMeasure (μ : ProbabilityMeasure X) :
    (n : ℕ) → ProbabilityMeasure ((Fin n → Bool) → X)
  | 0 => ⟨Measure.map (fun x _ => x) (μ : Measure X),
      (Measure.isProbabilityMeasure_map_iff
        (Measurable.of_eval fun _ => measurable_id).aemeasurable).2 inferInstance⟩
  | n + 1 => ⟨Measure.map cubeJoin
      (relativeProduct (cubeMeasure μ n : Measure ((Fin n → Bool) → X)) (invariantSigma_le Γ _)),
      (Measure.isProbabilityMeasure_map_iff measurable_cubeJoin.aemeasurable).2 inferInstance⟩

theorem coe_cubeMeasure_succ (μ : ProbabilityMeasure X) (n : ℕ) :
    (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) = Measure.map cubeJoin
      (relativeProduct (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
        (invariantSigma_le Γ _)) :=
  rfl

theorem integral_prod_cubeMeasure_succ (μ : ProbabilityMeasure X) (n : ℕ)
    (g : (Fin (n + 1) → Bool) → X → ℂ) (hg : ∀ ω, Measurable (g ω))
    (hg1 : ∀ ω x, ‖g ω x‖ ≤ 1) :
    ∫ c, ∏ ω, g ω (c ω) ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) =
      ∫ c, ((cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))[fun c => ∏ ω,
          g (Fin.insertNth (α := fun _ => Bool) (Fin.last n) false ω) (c ω) |
            invariantSigma Γ inferInstance]) c *
        ((cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))[fun c => ∏ ω,
          g (Fin.insertNth (α := fun _ => Bool) (Fin.last n) true ω) (c ω) |
            invariantSigma Γ inferInstance]) c
        ∂(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) := by
  rw [coe_cubeMeasure_succ, integral_map measurable_cubeJoin.aemeasurable
    (measurable_prod_apply hg).aestronglyMeasurable]
  have e : ∀ q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X),
      ∏ ω, g ω (cubeJoin q ω) =
        (∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last n) false ω) (q.1 ω)) *
          ∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last n) true ω) (q.2 ω) := by
    intro q
    rw [prod_insertNth (Fin.last n), Fintype.prod_bool, mul_comm]
    simp only [cubeJoin_insertNth, Bool.false_eq_true, ite_false, ite_true]
  simp_rw [e]
  exact integral_relativeProduct _ _
    (measurable_prod_apply fun ω => hg _) (measurable_prod_apply fun ω => hg _)
    (fun c => norm_prod_le_one fun ω => hg1 _ _) (fun c => norm_prod_le_one fun ω => hg1 _ _)

end CubeMeasure

end B0182
