module

public import B0182.HostKra.ParallelogramAverage
public import B0182.HostKra.CubeSymmetry
public import B0182.HostKra.CubeFormula
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology
open scoped BigOperators

section Discrete

variable {X : Type*}

def cubePermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) (ω : Fin n → Bool) : Fin n → Bool :=
  ω ∘ σ

def cubeVertex {s : ℕ} (ω : Fin s → Bool) (a b : Bool) : Fin (s + 1 + 1) → Bool :=
  Fin.insertNth (α := fun _ => Bool) (Fin.last (s + 1)) b
    (Fin.insertNth (α := fun _ => Bool) (Fin.last s) a ω)

theorem cubePermutation_swap_cubePermutation_swap {n : ℕ} (i j : Fin n) (ω : Fin n → Bool) :
    cubePermutation (Equiv.swap i j) (cubePermutation (Equiv.swap i j) ω) = ω := by
  funext k
  simp [cubePermutation]

theorem cubePermutation_cubeVertex {s : ℕ} (ω : Fin s → Bool) (a b : Bool) :
    cubePermutation (Equiv.swap (Fin.castSucc (Fin.last s)) (Fin.last (s + 1)))
      (cubeVertex ω a b) = cubeVertex ω b a := by
  funext i
  simp only [cubePermutation, Function.comp_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Equiv.swap_apply_right]
    simp only [cubeVertex, Fin.insertNth_last', Fin.snoc_last, Fin.snoc_castSucc]
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Equiv.swap_apply_left]
      simp only [cubeVertex, Fin.insertNth_last', Fin.snoc_last, Fin.snoc_castSucc]
    · rw [Equiv.swap_apply_of_ne_of_ne
        ((Fin.castSucc_injective _).ne (Fin.castSucc_lt_last j').ne)
        (Fin.castSucc_lt_last _).ne]
      simp only [cubeVertex, Fin.insertNth_last', Fin.snoc_castSucc]

theorem comp_cubePermutation_swap_castSucc {n : ℕ} (a b : Fin n)
    (c : (Fin (n + 1) → Bool) → X) :
    c ∘ cubePermutation (Equiv.swap (Fin.castSucc a) (Fin.castSucc b)) =
      cubeJoin (faceRestriction false c ∘ cubePermutation (Equiv.swap a b),
        faceRestriction true c ∘ cubePermutation (Equiv.swap a b)) := by
  funext ω
  have e : cubePermutation (Equiv.swap (Fin.castSucc a) (Fin.castSucc b)) ω =
      Fin.insertNth (α := fun _ => Bool) (Fin.last n) (ω (Fin.last n))
        (cubePermutation (Equiv.swap a b) (Fin.removeNth (Fin.last n) ω)) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.insertNth_last', Fin.snoc_last]
      simp only [cubePermutation, Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne']
    · rw [Fin.insertNth_last', Fin.snoc_castSucc]
      simp only [cubePermutation, Function.comp_apply]
      rw [(Fin.castSucc_injective n).swap_apply]
      simp only [Fin.removeNth, Fin.succAbove_last]
  rw [Function.comp_apply, e, cubeJoin_apply_eq]
  cases ω (Fin.last n) <;> rfl

end Discrete

section CubeMeasure

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X]

omit [StandardBorelSpace X] in
theorem ext_of_integral_prod_indicator {ι : Type*} [Fintype ι] {ν ν' : Measure (ι → X)}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : ∀ t : ι → Set X, (∀ i, MeasurableSet (t i)) →
      ∫ c, ∏ i, (t i).indicator (1 : X → ℂ) (c i) ∂ν =
        ∫ c, ∏ i, (t i).indicator (1 : X → ℂ) (c i) ∂ν') : ν = ν' := by
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_
    (by rw [measure_univ, measure_univ])
  rintro _ ⟨t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  have hB : MeasurableSet (Set.univ.pi t) := MeasurableSet.univ_pi ht'
  have key := h t ht'
  have e : ∀ c : ι → X, ∏ i, (t i).indicator (1 : X → ℂ) (c i) =
      (Set.univ.pi t).indicator (1 : (ι → X) → ℂ) c := fun c => by
    rw [← Finset.coe_univ, Set.indicator_pi_one_apply]
  simp_rw [e] at key
  have hone : (1 : (ι → X) → ℂ) = fun _ => (1 : ℂ) := rfl
  rw [hone, integral_indicator_const _ hB, integral_indicator_const _ hB] at key
  simp only [Complex.real_smul, mul_one, Complex.ofReal_inj, measureReal_def] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key

variable (μ : ProbabilityMeasure X) [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ)
  [∀ n, Fintype (E n)] (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem tendsto_parallelogramAverage_cubeMeasure {s : ℕ}
    (g : (Fin (s + 1 + 1) → Bool) → X → ℂ) (hg : ∀ ω, Measurable (g ω))
    (hg1 : ∀ ω x, ‖g ω x‖ ≤ 1) (n : ℕ) :
    Tendsto (fun m => parallelogramAverage (cubeMeasure Γ μ s : Measure ((Fin s → Bool) → X))
        (E n) (E m) (fun c => ∏ ω, g (cubeVertex ω false false) (c ω))
        (fun c => ∏ ω, g (cubeVertex ω true false) (c ω))
        (fun c => ∏ ω, g (cubeVertex ω false true) (c ω))
        (fun c => ∏ ω, g (cubeVertex ω true true) (c ω))) atTop
      (𝓝 (𝔼 h : ↥(E n), ∫ c, (∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last (s + 1))
        false ω) (c ω)) * ∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last (s + 1))
          true ω) ((h : Γ) +ᵥ c ω) ∂(cubeMeasure Γ μ (s + 1) :
            Measure ((Fin (s + 1) → Bool) → X)))) := by
  unfold parallelogramAverage
  refine tendsto_expect_of_tendsto fun h => ?_
  have e₀ : ∫ c, (∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last (s + 1)) false ω)
      (c ω)) * ∏ ω, g (Fin.insertNth (α := fun _ => Bool) (Fin.last (s + 1)) true ω)
        ((h : Γ) +ᵥ c ω) ∂(cubeMeasure Γ μ (s + 1) : Measure ((Fin (s + 1) → Bool) → X)) =
      ∫ c, ∏ ω, (fun (ω' : Fin (s + 1) → Bool) (x : X) =>
        g (Fin.insertNth (α := fun _ => Bool) (Fin.last (s + 1)) false ω') x *
          g (Fin.insertNth (α := fun _ => Bool) (Fin.last (s + 1)) true ω') ((h : Γ) +ᵥ x))
            ω (c ω) ∂(cubeMeasure Γ μ (s + 1) : Measure ((Fin (s + 1) → Bool) → X)) := by
    refine integral_congr_ae (ae_of_all _ fun c => ?_)
    simp only [Finset.prod_mul_distrib]
  rw [e₀]
  refine (tendsto_integral_prod_cubeMeasure_succ μ E hE hcover
    (fun (ω' : Fin (s + 1) → Bool) (x : X) =>
      g (Fin.insertNth (α := fun _ => Bool) (Fin.last (s + 1)) false ω') x *
        g (Fin.insertNth (α := fun _ => Bool) (Fin.last (s + 1)) true ω') ((h : Γ) +ᵥ x))
    (fun ω =>(hg _).mul ((hg _).comp (measurable_const_vadd _)))
    (fun ω x => by
      rw [norm_mul]
      exact mul_le_one_of_le_one (hg1 _ _) (norm_nonneg _) (hg1 _ _))).congr fun m => ?_
  refine expect_congr rfl fun k _ => integral_congr_ae (ae_of_all _ fun c => ?_)
  simp only [cubeVertex, Pi.vadd_apply, Finset.prod_mul_distrib, vadd_vadd]
  ring

include hE hcover in
theorem tendsto_parallelogramAverage_integral_cubeMeasure {s : ℕ}
    (g : (Fin (s + 1 + 1) → Bool) → X → ℂ) (hg : ∀ ω, Measurable (g ω))
    (hg1 : ∀ ω x, ‖g ω x‖ ≤ 1) :
    Tendsto (fun p : ℕ × ℕ => parallelogramAverage
        (cubeMeasure Γ μ s : Measure ((Fin s → Bool) → X))
        (E p.1) (E p.2) (fun c => ∏ ω, g (cubeVertex ω false false) (c ω))
        (fun c => ∏ ω, g (cubeVertex ω true false) (c ω))
        (fun c => ∏ ω, g (cubeVertex ω false true) (c ω))
        (fun c => ∏ ω, g (cubeVertex ω true true) (c ω))) atTop
      (𝓝 (∫ c, ∏ ω, g ω (c ω) ∂(cubeMeasure Γ μ (s + 1 + 1) :
        Measure ((Fin (s + 1 + 1) → Bool) → X)))) := by
  have hA : ∀ a b, Measurable fun c : (Fin s → Bool) → X => ∏ ω, g (cubeVertex ω a b) (c ω) :=
    fun a b => measurable_prod_apply fun ω => hg _
  have hA1 : ∀ a b (c : (Fin s → Bool) → X), ‖∏ ω, g (cubeVertex ω a b) (c ω)‖ ≤ 1 :=
    fun a b c => norm_prod_le_one fun ω => hg1 _ _
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_parallelogramAverage
    (cubeMeasure Γ μ s : Measure ((Fin s → Bool) → X)) E hE (hA false false) (hA true false)
    (hA false true) (hA true true) (hA1 false false) (hA1 true false) (hA1 false true)
    (hA1 true true))
  have h₁ := tendsto_of_tendsto_prod hL
    (tendsto_parallelogramAverage_cubeMeasure μ E hE hcover g hg hg1)
  have h₂ := tendsto_integral_prod_cubeMeasure_succ μ E hE hcover g hg hg1
  rw [tendsto_nhds_unique h₂ h₁]
  exact hL

include hE hcover in
theorem integral_prod_comp_cubePermutation_swap {s : ℕ}
    (g : (Fin (s + 1 + 1) → Bool) → X → ℂ) (hg : ∀ ω, Measurable (g ω))
    (hg1 : ∀ ω x, ‖g ω x‖ ≤ 1) :
    ∫ c, ∏ ω, g ω ((c ∘ cubePermutation
        (Equiv.swap (Fin.castSucc (Fin.last s)) (Fin.last (s + 1)))) ω)
        ∂(cubeMeasure Γ μ (s + 1 + 1) : Measure ((Fin (s + 1 + 1) → Bool) → X)) =
      ∫ c, ∏ ω, g ω (c ω)
        ∂(cubeMeasure Γ μ (s + 1 + 1) : Measure ((Fin (s + 1 + 1) → Bool) → X)) := by
  set τ := Equiv.swap (Fin.castSucc (Fin.last s)) (Fin.last (s + 1)) with hτ
  have hinv : Function.Involutive (cubePermutation τ) := fun ω =>
    cubePermutation_swap_cubePermutation_swap _ _ ω
  have reindex : ∀ c : (Fin (s + 1 + 1) → Bool) → X,
      ∏ ω, g ω ((c ∘ cubePermutation τ) ω) = ∏ ω, g (cubePermutation τ ω) (c ω) := fun c =>
    Fintype.prod_equiv (hinv.toPerm _) _ _ fun ω => by simp [hinv ω]
  simp_rw [reindex]
  have L₁ := tendsto_parallelogramAverage_integral_cubeMeasure μ E hE hcover
    (fun ω => g (cubePermutation τ ω)) (fun ω => hg _) (fun ω => hg1 _)
  have L₂ := tendsto_comp_swap (tendsto_parallelogramAverage_integral_cubeMeasure μ E hE
    hcover g hg hg1)
  refine tendsto_nhds_unique L₁ (L₂.congr fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [parallelogramAverage_comm _ (E p.2)]
  simp only [hτ, cubePermutation_cubeVertex]

include hE hcover in
theorem map_comp_cubePermutation_swap_last (s : ℕ) :
    (cubeMeasure Γ μ (s + 1 + 1) : Measure ((Fin (s + 1 + 1) → Bool) → X)).map
        (fun c => c ∘ cubePermutation
          (Equiv.swap (Fin.castSucc (Fin.last s)) (Fin.last (s + 1)))) =
      cubeMeasure Γ μ (s + 1 + 1) := by
  have hP : Measurable fun c : (Fin (s + 1 + 1) → Bool) → X => c ∘ cubePermutation
      (Equiv.swap (Fin.castSucc (Fin.last s)) (Fin.last (s + 1))) := measurable_comp_cube _
  have : IsProbabilityMeasure ((cubeMeasure Γ μ (s + 1 + 1) :
      Measure ((Fin (s + 1 + 1) → Bool) → X)).map fun c => c ∘ cubePermutation
        (Equiv.swap (Fin.castSucc (Fin.last s)) (Fin.last (s + 1)))) :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  refine ext_of_integral_prod_indicator fun t ht => ?_
  rw [integral_map hP.aemeasurable (measurable_prod_apply
    (g := fun ω => (t ω).indicator (1 : X → ℂ)) fun ω =>
      measurable_one.indicator (ht ω)).aestronglyMeasurable]
  exact integral_prod_comp_cubePermutation_swap μ E hE hcover
    (fun ω => (t ω).indicator (1 : X → ℂ)) (fun ω => measurable_one.indicator (ht ω))
    (fun ω x => norm_indicator_one_le _ _)

include hE hcover in
theorem map_comp_cubePermutation_swap_cubeMeasure : ∀ (n : ℕ) (j : Fin n),
    (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)).map
        (fun c => c ∘ cubePermutation (Equiv.swap (Fin.castSucc j) (Fin.succ j))) =
      cubeMeasure Γ μ (n + 1)
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Fin.succ_last]
      exact map_comp_cubePermutation_swap_last μ E hE hcover n
    · rw [Fin.succ_castSucc]
      have e : (fun c : (Fin (n + 1 + 1) → Bool) → X => c ∘ cubePermutation
          (Equiv.swap (Fin.castSucc (Fin.castSucc j')) (Fin.castSucc (Fin.succ j')))) =
          fun c => cubeJoin ((fun c' => c' ∘ cubePermutation
            (Equiv.swap (Fin.castSucc j') (Fin.succ j'))) (faceRestriction false c),
            (fun c' => c' ∘ cubePermutation (Equiv.swap (Fin.castSucc j') (Fin.succ j')))
              (faceRestriction true c)) :=
        funext (comp_cubePermutation_swap_castSucc _ _)
      rw [e]
      refine map_cubeJoin_prodMap Γ μ (n + 1) _ _ (measurable_comp_cube _)
        (measurable_comp_cube _) ?_
      exact map_prodMap_relativeProduct_invariantSigma Γ (measurable_comp_cube _)
        (measurable_comp_cube _)
        (fun c => funext fun ω =>
          congrArg c (cubePermutation_swap_cubePermutation_swap _ _ ω))
        (fun _ _ => rfl) (fun _ _ => rfl) (map_comp_cubePermutation_swap_cubeMeasure n j')

include hE hcover in
theorem map_comp_cubePermutation_cubeMeasure : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map (fun c => c ∘ cubePermutation σ) =
      cubeMeasure Γ μ n
  | 0, σ => by
    have e : (fun c : (Fin 0 → Bool) → X => c ∘ cubePermutation σ) = id :=
      funext fun c => funext fun ω => congrArg c (Subsingleton.elim _ _)
    rw [e, Measure.map_id]
  | n + 1, σ => by
    let S : Submonoid (Equiv.Perm (Fin (n + 1))) :=
      { carrier := {σ | (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)).map
          (fun c => c ∘ cubePermutation σ) = cubeMeasure Γ μ (n + 1)}
        mul_mem' := fun {σ τ} hσ hτ => by
          simp only [Set.mem_ofPred_eq] at hσ hτ ⊢
          have e : (fun c : (Fin (n + 1) → Bool) → X => c ∘ cubePermutation (σ * τ)) =
              (fun c => c ∘ cubePermutation σ) ∘ fun c => c ∘ cubePermutation τ := rfl
          rw [e, ← Measure.map_map (measurable_comp_cube _) (measurable_comp_cube _), hτ, hσ]
        one_mem' := by
          simp only [Set.mem_ofPred_eq]
          have e : (fun c : (Fin (n + 1) → Bool) → X => c ∘ cubePermutation 1) = id := rfl
          rw [e, Measure.map_id] }
    change σ ∈ S
    have hle : Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap (Fin.castSucc i) (Fin.succ i)) ≤ S :=
      Submonoid.closure_le.2 (Set.range_subset_iff.2 fun j =>
        map_comp_cubePermutation_swap_cubeMeasure μ E hE hcover n j)
    rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hle
    exact hle (Submonoid.mem_top σ)

end CubeMeasure

end B0182
