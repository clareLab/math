module

public import B0182.HostKra.CubeLowerSet
public import B0182.HostKra.CubeMorphism
public import Mathlib.Probability.ConditionalExpectation

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory MeasurableSpace

section Coordinates

variable {S Ω : Type*} [mΩ : MeasurableSpace Ω] [Countable S] [StandardBorelSpace Ω]
  {μ : Measure (S → Ω)} [IsProbabilityMeasure μ]

theorem indep_coordinateSigma_of_condIndepIndexSets {T₁ T₂ : Set S} {o w : S}
    (h : CondIndepIndexSets μ T₁ T₂) (hinter : T₁ ∩ T₂ = {o}) (hw : w ∈ T₂)
    (hind : Indep (coordinateSigma {w}) (coordinateSigma {o}) μ) :
    Indep (coordinateSigma T₁) (coordinateSigma {w}) μ := by
  rw [Indep_iff]
  intro t₁ t₂ ht₁ ht₂
  have hm₂ : MeasurableSet[coordinateSigma T₂] t₂ :=
    coordinateSigma_mono (Set.singleton_subset_iff.2 hw) t₂ ht₂
  have hci := (condIndep_iff _ _ _ (coordinateSigma_le _) (coordinateSigma_le _)
    (coordinateSigma_le _) μ).1 h t₁ t₂ ht₁ hm₂
  rw [hinter] at hci
  have hmeas₁ := coordinateSigma_le _ t₁ ht₁
  have hmeas₂ := coordinateSigma_le _ t₂ ht₂
  have hint : ∀ t : Set (S → Ω), MeasurableSet t →
      ∫ x, (μ⟦t | coordinateSigma {o}⟧) x ∂μ = μ.real t := fun t ht => by
    rw [integral_condExp (coordinateSigma_le {o})]
    exact integral_indicator_one ht
  have hconst : μ⟦t₂ | coordinateSigma {o}⟧ =ᵐ[μ] fun _ => μ.real t₂ := by
    have := condExp_indep_eq (coordinateSigma_le {w}) (coordinateSigma_le {o})
      (stronglyMeasurable_indicator_one ht₂) hind
    have h₂ : ∫ x, t₂.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real t₂ :=
      integral_indicator_one hmeas₂
    rwa [h₂] at this
  have hreal : μ.real (t₁ ∩ t₂) = μ.real t₁ * μ.real t₂ := by
    calc μ.real (t₁ ∩ t₂) = ∫ x, (μ⟦t₁ ∩ t₂ | coordinateSigma {o}⟧) x ∂μ :=
          (hint _ (hmeas₁.inter hmeas₂)).symm
      _ = ∫ x, (μ⟦t₁ | coordinateSigma {o}⟧) x * μ.real t₂ ∂μ :=
          integral_congr_ae (hci.trans (hconst.mono fun x hx => by rw [Pi.mul_apply, hx]))
      _ = μ.real t₁ * μ.real t₂ := by rw [integral_mul_const, hint _ hmeas₁]
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 hreal

omit [Countable S] [StandardBorelSpace Ω] in
theorem coordinateSigma_singleton (v : S) :
    coordinateSigma (Ω := Ω) {v} = MeasurableSpace.comap (fun x : S → Ω => x v) mΩ := by
  simp [coordinateSigma]

end Coordinates

section Discrete

def cubeXor {n : ℕ} (e : Fin n → Bool) (v : Fin n → Bool) : Fin n → Bool :=
  fun i => v i ^^ e i

theorem cubeXor_cubeXor {n : ℕ} (e v : Fin n → Bool) : cubeXor e (cubeXor e v) = v := by
  funext i
  unfold cubeXor
  cases v i <;> cases e i <;> rfl

theorem isCubeMorphism_cubeXor {n : ℕ} (e : Fin n → Bool) : IsCubeMorphism (cubeXor e) :=
  fun i => Or.inr ⟨i, e i, fun _ => rfl⟩

theorem cubeXor_injective {n : ℕ} (e : Fin n → Bool) : Function.Injective (cubeXor e) :=
  fun v v' h => by rw [← cubeXor_cubeXor e v, h, cubeXor_cubeXor]

theorem image_cubeXor_setOf {n : ℕ} (e c : Fin n → Bool) (K : Set (Fin n)) :
    cubeXor e '' {v | ∀ j ∈ K, v j = c j} = {v | ∀ j ∈ K, v j = (c j ^^ e j)} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j hj
    simp only [cubeXor, hy j hj]
  · intro hx
    refine ⟨cubeXor e x, fun j hj => ?_, cubeXor_cubeXor e x⟩
    simp only [cubeXor, hx j hj]
    cases c j <;> cases e j <;> rfl

theorem isLowerSet_setOf_eq_false {n : ℕ} (K : Set (Fin n)) :
    IsLowerSet {v : Fin n → Bool | ∀ j ∈ K, v j = false} := by
  intro v u huv hv j hj
  have h := huv j
  rw [hv j hj] at h
  exact le_bot_iff.1 h

def cubeSegment {n : ℕ} (v w : Fin n → Bool) (t : Fin 1 → Bool) : Fin n → Bool :=
  fun i => if v i = w i then v i else (t 0 ^^ v i)

theorem isCubeMorphism_cubeSegment {n : ℕ} (v w : Fin n → Bool) :
    IsCubeMorphism (cubeSegment v w) := by
  intro i
  by_cases h : v i = w i
  · exact Or.inl ⟨v i, fun _ => by simp [cubeSegment, h]⟩
  · exact Or.inr ⟨0, v i, fun _ => by simp [cubeSegment, h]⟩

theorem cubeSegment_injective {n : ℕ} {v w : Fin n → Bool} (hvw : v ≠ w) :
    Function.Injective (cubeSegment v w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hvw
  intro t t' h
  have h' := congrFun h i
  simp only [cubeSegment, hi, ↓reduceIte] at h'
  funext k
  rw [Subsingleton.elim k 0]
  cases ht : t 0 <;> cases ht' : t' 0 <;> cases hv : v i <;> simp_all

theorem cubeSegment_false {n : ℕ} (v w : Fin n → Bool) : cubeSegment v w (fun _ => false) = v := by
  funext i
  by_cases h : v i = w i <;> simp [cubeSegment, h]

theorem cubeSegment_true {n : ℕ} (v w : Fin n → Bool) : cubeSegment v w (fun _ => true) = w := by
  funext i
  by_cases h : v i = w i
  · simp [cubeSegment, h]
  · simp only [cubeSegment, h, ↓reduceIte]
    cases hv : v i <;> cases hw : w i <;> simp_all

end Discrete

section CubeMeasure

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem map_comp_cubeXor_cubeMeasure (n : ℕ) (e : Fin n → Bool) :
    (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map (fun c => c ∘ cubeXor e) =
      cubeMeasure Γ μ n :=
  map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover n n _ (isCubeMorphism_cubeXor e)
    (cubeXor_injective e)

include hE hcover in
theorem map_pair_cubeMeasure (herg : Statements.IsErgodicAction Γ (μ : Measure X)) (n : ℕ)
    {v w : Fin n → Bool} (hvw : v ≠ w) :
    (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map (fun c => (c v, c w)) =
      (μ : Measure X).prod (μ : Measure X) := by
  set q : ((Fin 1 → Bool) → X) → X × X := fun d => (d fun _ => false, d fun _ => true) with hq
  have hqm : Measurable q := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have e1 : (fun c : (Fin n → Bool) → X => (c v, c w)) =
      q ∘ fun c => c ∘ cubeSegment v w := by
    funext c
    simp only [hq, Function.comp_apply, cubeSegment_false, cubeSegment_true]
  rw [e1, ← Measure.map_map hqm (measurable_comp_right _),
    map_comp_cubeMeasure_of_isCubeMorphism μ E hE hcover n 1 _ (isCubeMorphism_cubeSegment v w)
      (cubeSegment_injective hvw), coe_cubeMeasure_one_of_isErgodicAction μ herg,
    Measure.map_map hqm measurable_cubeJoin]
  set ev : ((Fin 0 → Bool) → X) → X := fun a => a isEmptyElim with hev
  have hevm : Measurable ev := measurable_pi_apply _
  have e2 : q ∘ cubeJoin = Prod.map ev ev := by
    funext p
    refine Prod.ext ?_ ?_
    · show cubeJoin p (fun _ => false) = p.1 isEmptyElim
      simp only [cubeJoin, Bool.false_eq_true, ↓reduceIte]
      exact congrArg p.1 (Subsingleton.elim _ _)
    · show cubeJoin p (fun _ => true) = p.2 isEmptyElim
      simp only [cubeJoin, ↓reduceIte]
      exact congrArg p.2 (Subsingleton.elim _ _)
  have hμ : (cubeMeasure Γ μ 0 : Measure ((Fin 0 → Bool) → X)).map ev = μ :=
    map_eval_cubeMeasure Γ μ 0 isEmptyElim
  rw [e2, ← Measure.map_prod_map _ _ hevm hevm, hμ]

include hE hcover in
theorem indep_coordinateSigma_singleton_cubeMeasure
    (herg : Statements.IsErgodicAction Γ (μ : Measure X)) (n : ℕ) {v w : Fin n → Bool}
    (hvw : v ≠ w) :
    Indep (coordinateSigma (Ω := X) {v}) (coordinateSigma {w})
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) := by
  rw [coordinateSigma_singleton, coordinateSigma_singleton, ← IndepFun_iff_Indep,
    indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply v).aemeasurable
      (measurable_pi_apply w).aemeasurable, map_pair_cubeMeasure μ E hE hcover herg n hvw,
    map_eval_cubeMeasure, map_eval_cubeMeasure]

include hE hcover in
theorem indep_cubeMeasure_face (herg : Statements.IsErgodicAction Γ (μ : Measure X)) (n : ℕ)
    (J : Set (Fin n)) (a w : Fin n → Bool) (hw : ∃ j ∈ J, w j ≠ a j) :
    Indep (coordinateSigma (Ω := X) {v : Fin n → Bool | ∀ j ∈ J, v j = a j})
      (coordinateSigma {w}) (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) := by
  classical
  set e : Fin n → Bool := fun i => if i ∈ J then a i else w i with he
  have hF : cubeXor e '' {v | ∀ j ∈ J, v j = false} = {v | ∀ j ∈ J, v j = a j} := by
    rw [image_cubeXor_setOf]
    ext v
    simp only [Set.mem_ofPred_eq]
    refine forall₂_congr fun j hj => ?_
    simp [he, hj]
  have hB : cubeXor e '' {v | ∀ j ∈ Jᶜ, v j = false} = {v | ∀ j ∈ Jᶜ, v j = w j} := by
    rw [image_cubeXor_setOf]
    ext v
    simp only [Set.mem_ofPred_eq]
    refine forall₂_congr fun j hj => ?_
    simp [he, (Set.mem_compl_iff J j).1 hj]
  have hci : CondIndepIndexSets (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
      {v | ∀ j ∈ J, v j = a j} {v | ∀ j ∈ Jᶜ, v j = w j} := by
    rw [← hF, ← hB, condIndepIndexSets_image_iff (cubeXor_injective e)]
    exact condIndepIndexSets_of_measure_eq (map_comp_cubeXor_cubeMeasure μ E hE hcover n e)
      (condIndepIndexSets_cubeMeasure_of_isLowerSet μ E hE hcover n
        (isLowerSet_setOf_eq_false J) (isLowerSet_setOf_eq_false Jᶜ))
  have hinter : {v : Fin n → Bool | ∀ j ∈ J, v j = a j} ∩ {v | ∀ j ∈ Jᶜ, v j = w j} = {e} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      funext i
      by_cases hi : i ∈ J
      · simp [he, hi, h₁ i hi]
      · simp [he, hi, h₂ i hi]
    · rintro rfl
      exact ⟨fun j hj => by simp [he, hj],
        fun j hj => by simp [he, (Set.mem_compl_iff J j).1 hj]⟩
  have hwB : w ∈ {v : Fin n → Bool | ∀ j ∈ Jᶜ, v j = w j} := fun _ _ => rfl
  have hwe : w ≠ e := by
    intro h
    obtain ⟨j, hj, hne⟩ := hw
    apply hne
    rw [h]
    simp [he, hj]
  exact indep_coordinateSigma_of_condIndepIndexSets hci hinter hwB
    (indep_coordinateSigma_singleton_cubeMeasure μ E hE hcover herg n hwe)

end CubeMeasure

end B0182
