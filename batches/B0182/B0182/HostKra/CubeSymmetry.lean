module

public import B0182.HostKra.CubeMarginal
public import B0182.HostKra.CubeInvariance

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory Filter

theorem norm_indicator_one_le {Ω : Type*} (u : Set Ω) (x : Ω) :
    ‖u.indicator (1 : Ω → ℂ) x‖ ≤ 1 := by
  by_cases hx : x ∈ u <;> simp [hx]

theorem measurable_comp_cube {X ι κ : Type*} [MeasurableSpace X] (ψ : κ → ι) :
    Measurable fun c : ι → X => c ∘ ψ :=
  Measurable.of_eval fun ω => measurable_pi_apply (ψ ω)

section Transport

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem condExp_comp_ae_eq [IsFiniteMeasure μ] (hm : m ≤ mΩ) {S : Ω → Ω} (hS : Measurable S)
    (hSμ : μ.map S = μ) (hSm : ∀ A, MeasurableSet[m] A → MeasurableSet[m] (S ⁻¹' A))
    (hSm' : ∀ A, MeasurableSet[m] A → ∃ A', MeasurableSet[m] A' ∧ A = S ⁻¹' A')
    {F : Ω → ℂ} (hF : Measurable F) {C : ℝ} (hFC : ∀ x, ‖F x‖ ≤ C) :
    μ[fun x => F (S x) | m] =ᵐ[μ] fun x => (μ[F | m]) (S x) := by
  have hiF : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hFC)
  have hiFS : Integrable (fun x => F (S x)) μ :=
    Integrable.of_bound (hF.comp hS).aestronglyMeasurable C (ae_of_all _ fun x => hFC _)
  have hSmm : @Measurable Ω Ω m m S := fun A hA => hSm A hA
  have hint : Integrable (fun x => (μ[F | m]) (S x)) μ := by
    have h : Integrable (μ[F | m]) (μ.map S) := by
      rw [hSμ]
      exact integrable_condExp
    exact h.comp_measurable hS
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hiFS (fun s _ _ => hint.integrableOn)
    (fun s hs _ => ?_)
    (stronglyMeasurable_condExp.comp_measurable hSmm).aestronglyMeasurable).symm
  obtain ⟨A', hA', rfl⟩ := hSm' s hs
  have hA'm : MeasurableSet A' := hm _ hA'
  have e1 := setIntegral_map (μ := μ) hA'm (f := μ[F | m]) (g := S)
    (by rw [hSμ]; exact (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable)
    hS.aemeasurable
  have e2 := setIntegral_map (μ := μ) hA'm (f := F) (g := S)
    (by rw [hSμ]; exact hF.aestronglyMeasurable) hS.aemeasurable
  rw [hSμ] at e1 e2
  rw [← e1, ← e2, setIntegral_condExp hm hiF hA']

variable [StandardBorelSpace Ω] [IsProbabilityMeasure μ]

theorem map_prodMap_relativeProduct (hm : m ≤ mΩ) {S T : Ω → Ω} (hS : Measurable S)
    (hT : Measurable T)
    (h : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      ∫ x, (μ[fun y => s.indicator (1 : Ω → ℂ) (S y) | m]) x *
          (μ[fun y => t.indicator (1 : Ω → ℂ) (T y) | m]) x ∂μ =
        ∫ x, (μ[s.indicator (1 : Ω → ℂ) | m]) x * (μ[t.indicator (1 : Ω → ℂ) | m]) x ∂μ) :
    (relativeProduct μ hm).map (Prod.map S T) = relativeProduct μ hm := by
  have hST : Measurable (Prod.map S T) := hS.prodMap hT
  have : IsProbabilityMeasure ((relativeProduct μ hm).map (Prod.map S T)) :=
    (Measure.isProbabilityMeasure_map_iff hST.aemeasurable).2 inferInstance
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_
    (by rw [measure_univ, measure_univ])
  rintro _ ⟨s, hs, t, ht, rfl⟩
  have hst : MeasurableSet (s ×ˢ t) := hs.prod ht
  have hs1 : Measurable (s.indicator (1 : Ω → ℂ)) := measurable_const.indicator hs
  have ht1 : Measurable (t.indicator (1 : Ω → ℂ)) := measurable_const.indicator ht
  have key : ∫ q, (s ×ˢ t).indicator (1 : Ω × Ω → ℂ) q
      ∂(relativeProduct μ hm).map (Prod.map S T) =
      ∫ q, (s ×ˢ t).indicator (1 : Ω × Ω → ℂ) q ∂relativeProduct μ hm := by
    have hind : Measurable ((s ×ˢ t).indicator (1 : Ω × Ω → ℂ)) :=
      measurable_const.indicator hst
    rw [integral_map hST.aemeasurable hind.aestronglyMeasurable]
    have e : ∀ q : Ω × Ω, (s ×ˢ t).indicator (1 : Ω × Ω → ℂ) q =
        s.indicator 1 q.1 * t.indicator 1 q.2 := fun q => Set.indicator_prod_one
    simp only [e, Prod.map_fst, Prod.map_snd]
    have h1 := integral_relativeProduct μ hm (F := fun y => s.indicator (1 : Ω → ℂ) (S y))
      (G := fun y => t.indicator (1 : Ω → ℂ) (T y)) (hs1.comp hS) (ht1.comp hT)
      (fun x => norm_indicator_one_le s _) (fun x => norm_indicator_one_le t _)
    rw [h1, integral_relativeProduct μ hm hs1 ht1 (norm_indicator_one_le s)
      (norm_indicator_one_le t)]
    exact h s t hs ht
  have hone : (1 : Ω × Ω → ℂ) = fun _ => (1 : ℂ) := rfl
  rw [hone, integral_indicator_const _ hst, integral_indicator_const _ hst] at key
  simp only [Complex.real_smul, mul_one, Complex.ofReal_inj, measureReal_def] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key

theorem map_prodMap_self_relativeProduct (hm : m ≤ mΩ) {S : Ω → Ω} (hS : Measurable S)
    (hSμ : μ.map S = μ) (hSm : ∀ A, MeasurableSet[m] A → MeasurableSet[m] (S ⁻¹' A))
    (hSm' : ∀ A, MeasurableSet[m] A → ∃ A', MeasurableSet[m] A' ∧ A = S ⁻¹' A') :
    (relativeProduct μ hm).map (Prod.map S S) = relativeProduct μ hm := by
  refine map_prodMap_relativeProduct hm hS hS fun s t hs ht => ?_
  have hs1 : Measurable (s.indicator (1 : Ω → ℂ)) := measurable_const.indicator hs
  have ht1 : Measurable (t.indicator (1 : Ω → ℂ)) := measurable_const.indicator ht
  have hae := (condExp_comp_ae_eq hm hS hSμ hSm hSm' hs1 (norm_indicator_one_le s)).mul
    (condExp_comp_ae_eq hm hS hSμ hSm hSm' ht1 (norm_indicator_one_le t))
  refine (integral_congr_ae hae).trans ?_
  have hmeas : AEStronglyMeasurable
      (fun y => (μ[s.indicator (1 : Ω → ℂ) | m]) y * (μ[t.indicator (1 : Ω → ℂ) | m]) y)
      (μ.map S) := by
    rw [hSμ]
    exact ((stronglyMeasurable_condExp.mono hm).mul
      (stronglyMeasurable_condExp.mono hm)).aestronglyMeasurable
  have e := integral_map hS.aemeasurable hmeas
  rw [hSμ] at e
  exact e.symm

theorem map_swap_relativeProduct (hm : m ≤ mΩ) :
    (relativeProduct μ hm).map Prod.swap = relativeProduct μ hm := by
  have hrect : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      relativeProduct μ hm (A ×ˢ B) =
        ∫⁻ a, condExpKernel μ m a A * condExpKernel μ m a B ∂μ.trim hm := by
    intro A B hA hB
    rw [relativeProduct, Measure.bind_apply (hA.prod hB) (Kernel.aemeasurable _)]
    simp_rw [Kernel.prod_apply_prod]
  have : IsProbabilityMeasure ((relativeProduct μ hm).map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_
    (by rw [measure_univ, measure_univ])
  rintro _ ⟨s, hs, t, ht, rfl⟩
  rw [Measure.map_apply measurable_swap (hs.prod ht), Set.preimage_swap_prod, hrect t s ht hs,
    hrect s t hs ht]
  exact lintegral_congr fun a => mul_comm _ _

end Transport

section Invariant

variable (Γ : Type*) {Ω : Type*} [AddGroup Γ] [AddAction Γ Ω] [mΩ : MeasurableSpace Ω]

variable {Γ} in
theorem measurableSet_invariantSigma_preimage {S : Ω → Ω} (hS : Measurable S)
    (hc : ∀ (γ : Γ) x, S (γ +ᵥ x) = γ +ᵥ S x) {A : Set Ω}
    (hA : MeasurableSet[invariantSigma Γ mΩ] A) :
    MeasurableSet[invariantSigma Γ mΩ] (S ⁻¹' A) := by
  refine ⟨hS hA.1, fun γ => ?_⟩
  ext x
  simp only [Set.mem_preimage, hc]
  exact Set.ext_iff.1 (hA.2 γ) (S x)

variable [StandardBorelSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem map_prodMap_relativeProduct_invariantSigma {S S' : Ω → Ω} (hS : Measurable S)
    (hS' : Measurable S') (hSS' : ∀ x, S' (S x) = x) (hc : ∀ (γ : Γ) x, S (γ +ᵥ x) = γ +ᵥ S x)
    (hc' : ∀ (γ : Γ) x, S' (γ +ᵥ x) = γ +ᵥ S' x) (hSν : ν.map S = ν) :
    (relativeProduct ν (invariantSigma_le Γ mΩ)).map (Prod.map S S) =
      relativeProduct ν (invariantSigma_le Γ mΩ) :=
  map_prodMap_self_relativeProduct (invariantSigma_le Γ mΩ) hS hSν
    (fun _ hA => measurableSet_invariantSigma_preimage hS hc hA)
    fun A hA => ⟨S' ⁻¹' A, measurableSet_invariantSigma_preimage hS' hc' hA, by
      ext x
      simp [hSS']⟩

variable [MeasurableConstVAdd Γ Ω] [VAddInvariantMeasure Γ Ω ν]

theorem map_prodMap_vadd_left_relativeProduct (γ : Γ) :
    (relativeProduct ν (invariantSigma_le Γ mΩ)).map
        (Prod.map (fun y => γ +ᵥ y) fun y => y) =
      relativeProduct ν (invariantSigma_le Γ mΩ) := by
  refine map_prodMap_relativeProduct _ (measurable_const_vadd γ) measurable_id'
    fun s t hs _ => integral_congr_ae ?_
  have hs1 : Measurable (s.indicator (1 : Ω → ℂ)) := measurable_const.indicator hs
  exact (condExp_vadd_ae_eq γ hs1 (norm_indicator_one_le s)).mul EventuallyEq.rfl

theorem map_prodMap_vadd_right_relativeProduct (γ : Γ) :
    (relativeProduct ν (invariantSigma_le Γ mΩ)).map
        (Prod.map (fun y => y) fun y => γ +ᵥ y) =
      relativeProduct ν (invariantSigma_le Γ mΩ) := by
  refine map_prodMap_relativeProduct _ measurable_id' (measurable_const_vadd γ)
    fun s t _ ht => integral_congr_ae ?_
  have ht1 : Measurable (t.indicator (1 : Ω → ℂ)) := measurable_const.indicator ht
  exact EventuallyEq.rfl.mul (condExp_vadd_ae_eq γ ht1 (norm_indicator_one_le t))

end Invariant

section Discrete

variable {X : Type*}

def cubeReflection {n : ℕ} (i : Fin n) (ω : Fin n → Bool) : Fin n → Bool :=
  Function.update ω i (!ω i)

theorem cubeReflection_cubeReflection {n : ℕ} (i : Fin n) (ω : Fin n → Bool) :
    cubeReflection i (cubeReflection i ω) = ω := by
  simp [cubeReflection]

theorem cubeJoin_apply_eq {n : ℕ} (q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X))
    (ω : Fin (n + 1) → Bool) :
    cubeJoin q ω = (if ω (Fin.last n) then q.2 else q.1) (Fin.removeNth (Fin.last n) ω) := by
  unfold cubeJoin
  split_ifs <;> rfl

theorem faceRestriction_removeNth {n : ℕ} (c : (Fin (n + 1) → Bool) → X)
    (ω : Fin (n + 1) → Bool) :
    faceRestriction (ω (Fin.last n)) c (Fin.removeNth (Fin.last n) ω) = c ω := by
  simp only [faceRestriction, Fin.insertNth_removeNth, Function.update_eq_self]

theorem comp_cubeReflection_last {n : ℕ} (c : (Fin (n + 1) → Bool) → X) :
    c ∘ cubeReflection (Fin.last n) =
      cubeJoin (faceRestriction true c, faceRestriction false c) := by
  funext ω
  have e : c (cubeReflection (Fin.last n) ω) =
      faceRestriction (!ω (Fin.last n)) c (Fin.removeNth (Fin.last n) ω) := by
    simp only [cubeReflection, faceRestriction, Fin.insertNth_removeNth]
  rw [Function.comp_apply, e, cubeJoin_apply_eq]
  cases ω (Fin.last n) <;> rfl

theorem comp_cubeReflection_castSucc {n : ℕ} (j : Fin n) (c : (Fin (n + 1) → Bool) → X) :
    c ∘ cubeReflection (Fin.castSucc j) =
      cubeJoin (faceRestriction false c ∘ cubeReflection j,
        faceRestriction true c ∘ cubeReflection j) := by
  funext ω
  have e : cubeReflection (Fin.castSucc j) ω = Fin.insertNth (α := fun _ => Bool) (Fin.last n)
      (ω (Fin.last n)) (cubeReflection j (Fin.removeNth (Fin.last n) ω)) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.insertNth_last', Fin.snoc_last]
      exact Function.update_of_ne (Fin.castSucc_ne_last j).symm _ _
    · rw [Fin.insertNth_last', Fin.snoc_castSucc]
      simp only [cubeReflection]
      by_cases h : i = j
      · subst h
        rw [Function.update_self, Function.update_self]
        simp only [Fin.removeNth, Fin.succAbove_last]
      · rw [Function.update_of_ne ((Fin.castSucc_injective n).ne h), Function.update_of_ne h]
        simp only [Fin.removeNth, Fin.succAbove_last]
  rw [Function.comp_apply, e, cubeJoin_apply_eq]
  cases ω (Fin.last n) <;> rfl

variable {Γ : Type*} [AddCommGroup Γ] [AddAction Γ X]

def sideVAdd {n : ℕ} (i : Fin n) (b : Bool) (γ : Γ) (c : (Fin n → Bool) → X) :
    (Fin n → Bool) → X :=
  fun ω => if ω i = b then γ +ᵥ c ω else c ω

theorem sideVAdd_vadd {n : ℕ} (i : Fin n) (b : Bool) (γ γ' : Γ) (c : (Fin n → Bool) → X) :
    sideVAdd i b γ (γ' +ᵥ c) = γ' +ᵥ sideVAdd i b γ c := by
  funext ω
  by_cases h : ω i = b
  · simp only [sideVAdd, Pi.vadd_apply, h, ite_true]
    rw [vadd_vadd, vadd_vadd, add_comm]
  · simp only [sideVAdd, Pi.vadd_apply, h, ite_false]

theorem sideVAdd_neg_sideVAdd {n : ℕ} (i : Fin n) (b : Bool) (γ : Γ)
    (c : (Fin n → Bool) → X) : sideVAdd i b (-γ) (sideVAdd i b γ c) = c := by
  funext ω
  by_cases h : ω i = b
  · simp only [sideVAdd, h, ite_true]
    exact neg_vadd_vadd γ (c ω)
  · simp only [sideVAdd, h, ite_false]

theorem sideVAdd_last {n : ℕ} (b : Bool) (γ : Γ) (c : (Fin (n + 1) → Bool) → X) :
    sideVAdd (Fin.last n) b γ c = if b then
      cubeJoin (faceRestriction false c, γ +ᵥ faceRestriction true c) else
      cubeJoin (γ +ᵥ faceRestriction false c, faceRestriction true c) := by
  funext ω
  have L := faceRestriction_removeNth c ω
  cases b <;> cases hω : ω (Fin.last n) <;> rw [hω] at L <;>
    simp only [sideVAdd, cubeJoin_apply_eq, hω, L, Pi.vadd_apply, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false]

theorem sideVAdd_castSucc {n : ℕ} (j : Fin n) (b : Bool) (γ : Γ)
    (c : (Fin (n + 1) → Bool) → X) :
    sideVAdd (Fin.castSucc j) b γ c =
      cubeJoin (sideVAdd j b γ (faceRestriction false c),
        sideVAdd j b γ (faceRestriction true c)) := by
  funext ω
  have L := faceRestriction_removeNth c ω
  have hrem : Fin.removeNth (Fin.last n) ω j = ω (Fin.castSucc j) := by
    simp only [Fin.removeNth, Fin.succAbove_last]
  cases hω : ω (Fin.last n) <;> rw [hω] at L <;>
    simp only [sideVAdd, cubeJoin_apply_eq, hω, L, hrem, Bool.false_eq_true,
      ite_true, ite_false]

end Discrete

section CubeMeasure

variable (Γ : Type*) {X : Type*} [AddCommGroup Γ] [AddAction Γ X] [MeasurableSpace X]
  [StandardBorelSpace X]

theorem map_cubeJoin_prodMap (μ : ProbabilityMeasure X) (n : ℕ)
    (S T : ((Fin n → Bool) → X) → (Fin n → Bool) → X) (hS : Measurable S) (hT : Measurable T)
    (h : (relativeProduct (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
      (invariantSigma_le Γ _)).map (Prod.map S T) =
        relativeProduct (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
          (invariantSigma_le Γ _)) :
    (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)).map
        (fun c => cubeJoin (S (faceRestriction false c), T (faceRestriction true c))) =
      cubeMeasure Γ μ (n + 1) := by
  have hF : Measurable fun c : (Fin (n + 1) → Bool) → X =>
      cubeJoin (S (faceRestriction false c), T (faceRestriction true c)) :=
    measurable_cubeJoin.comp ((hS.comp (measurable_faceRestriction false)).prodMk
      (hT.comp (measurable_faceRestriction true)))
  rw [coe_cubeMeasure_succ, Measure.map_map hF measurable_cubeJoin]
  have e : (fun c : (Fin (n + 1) → Bool) → X =>
      cubeJoin (S (faceRestriction false c), T (faceRestriction true c))) ∘ cubeJoin =
        cubeJoin ∘ Prod.map S T := by
    funext q
    show cubeJoin (S (faceRestriction false (cubeJoin q)), T (faceRestriction true (cubeJoin q)))
      = cubeJoin (S q.1, T q.2)
    rw [faceRestriction_cubeJoin, faceRestriction_cubeJoin, ite_eq_right Bool.false_ne_true,
      ite_eq_left rfl]
  rw [e, ← Measure.map_map measurable_cubeJoin (hS.prodMap hT), h]

theorem map_cubeJoin_swap (μ : ProbabilityMeasure X) (n : ℕ) :
    (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)).map
        (fun c => cubeJoin (faceRestriction true c, faceRestriction false c)) =
      cubeMeasure Γ μ (n + 1) := by
  have hF : Measurable fun c : (Fin (n + 1) → Bool) → X =>
      cubeJoin (faceRestriction true c, faceRestriction false c) :=
    measurable_cubeJoin.comp ((measurable_faceRestriction true).prodMk
      (measurable_faceRestriction false))
  rw [coe_cubeMeasure_succ, Measure.map_map hF measurable_cubeJoin]
  have e : (fun c : (Fin (n + 1) → Bool) → X =>
      cubeJoin (faceRestriction true c, faceRestriction false c)) ∘ cubeJoin =
        cubeJoin ∘ Prod.swap := by
    funext q
    show cubeJoin (faceRestriction true (cubeJoin q), faceRestriction false (cubeJoin q)) =
      cubeJoin (q.2, q.1)
    rw [faceRestriction_cubeJoin, faceRestriction_cubeJoin, ite_eq_right Bool.false_ne_true,
      ite_eq_left rfl]
  rw [e, ← Measure.map_map measurable_cubeJoin measurable_swap, map_swap_relativeProduct]

theorem map_comp_cubeReflection_cubeMeasure (μ : ProbabilityMeasure X) :
    ∀ (n : ℕ) (i : Fin n),
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map (fun c => c ∘ cubeReflection i) =
        cubeMeasure Γ μ n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have e : (fun c : (Fin (n + 1) → Bool) → X => c ∘ cubeReflection (Fin.last n)) =
          fun c => cubeJoin (faceRestriction true c, faceRestriction false c) :=
        funext comp_cubeReflection_last
      rw [e]
      exact map_cubeJoin_swap Γ μ n
    · have e : (fun c : (Fin (n + 1) → Bool) → X => c ∘ cubeReflection (Fin.castSucc j)) =
          fun c => cubeJoin ((fun c' => c' ∘ cubeReflection j) (faceRestriction false c),
            (fun c' => c' ∘ cubeReflection j) (faceRestriction true c)) :=
        funext (comp_cubeReflection_castSucc j)
      rw [e]
      refine map_cubeJoin_prodMap Γ μ n _ _ (measurable_comp_cube _) (measurable_comp_cube _) ?_
      exact map_prodMap_relativeProduct_invariantSigma Γ (measurable_comp_cube _)
        (measurable_comp_cube (cubeReflection j))
        (fun c => funext fun ω => congrArg c (cubeReflection_cubeReflection j ω))
        (fun _ _ => rfl) (fun _ _ => rfl) (map_comp_cubeReflection_cubeMeasure μ n j)

omit [StandardBorelSpace X] in
theorem measurable_sideVAdd [MeasurableConstVAdd Γ X] {n : ℕ} (i : Fin n) (b : Bool) (γ : Γ) :
    Measurable (sideVAdd (X := X) i b γ) := by
  refine Measurable.of_eval fun ω => ?_
  by_cases h : ω i = b
  · have e : (fun c : (Fin n → Bool) → X => sideVAdd i b γ c ω) = fun c => γ +ᵥ c ω :=
      funext fun c => ite_eq_left h
    rw [e]
    exact (measurable_const_vadd γ).comp (measurable_pi_apply ω)
  · have e : (fun c : (Fin n → Bool) → X => sideVAdd i b γ c ω) = fun c => c ω :=
      funext fun c => ite_eq_right h
    rw [e]
    exact measurable_pi_apply ω

theorem map_sideVAdd_cubeMeasure [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
    [VAddInvariantMeasure Γ X μ] :
    ∀ (n : ℕ) (i : Fin n) (b : Bool) (γ : Γ),
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map (sideVAdd i b γ) =
        cubeMeasure Γ μ n
  | 0, i, _, _ => i.elim0
  | n + 1, i, b, γ => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [funext (sideVAdd_last b γ)]
      cases b
      · exact map_cubeJoin_prodMap Γ μ n (fun c => γ +ᵥ c) (fun c => c)
          (measurable_vadd_cube Γ γ) measurable_id' (map_prodMap_vadd_left_relativeProduct Γ γ)
      · exact map_cubeJoin_prodMap Γ μ n (fun c => c) (fun c => γ +ᵥ c)
          measurable_id' (measurable_vadd_cube Γ γ) (map_prodMap_vadd_right_relativeProduct Γ γ)
    · rw [funext (sideVAdd_castSucc j b γ)]
      refine map_cubeJoin_prodMap Γ μ n _ _ (measurable_sideVAdd Γ j b γ)
        (measurable_sideVAdd Γ j b γ) ?_
      exact map_prodMap_relativeProduct_invariantSigma Γ (measurable_sideVAdd Γ j b γ)
        (measurable_sideVAdd Γ j b (-γ)) (sideVAdd_neg_sideVAdd j b γ)
        (fun γ' c => sideVAdd_vadd j b γ γ' c) (fun γ' c => sideVAdd_vadd j b (-γ) γ' c)
        (map_sideVAdd_cubeMeasure μ n j b γ)

end CubeMeasure

end B0182
