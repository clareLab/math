module

public import B0182.HostKra.CubePermutation
public import B0182.HostKra.InvariantLimit

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory Filter Topology

section Factor

variable {Γ Ω Ω' : Type*} [AddCommGroup Γ] [AddAction Γ Ω] [AddAction Γ Ω']
  [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] [StandardBorelSpace Ω]
  [StandardBorelSpace Ω'] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ν' : Measure Ω'} [IsProbabilityMeasure ν']

theorem map_prodMap_relativeProduct_of_integral {S T : Ω → Ω'} (hS : Measurable S)
    (hT : Measurable T)
    (h : ∀ s t : Set Ω', MeasurableSet s → MeasurableSet t →
      ∫ q, s.indicator (1 : Ω' → ℂ) (S q.1) * t.indicator (1 : Ω' → ℂ) (T q.2)
          ∂relativeProduct ν (invariantSigma_le Γ mΩ) =
        ∫ q, s.indicator (1 : Ω' → ℂ) q.1 * t.indicator (1 : Ω' → ℂ) q.2
          ∂relativeProduct ν' (invariantSigma_le Γ mΩ')) :
    (relativeProduct ν (invariantSigma_le Γ mΩ)).map (Prod.map S T) =
      relativeProduct ν' (invariantSigma_le Γ mΩ') := by
  have hST : Measurable (Prod.map S T) := hS.prodMap hT
  have : IsProbabilityMeasure
      ((relativeProduct ν (invariantSigma_le Γ mΩ)).map (Prod.map S T)) :=
    (Measure.isProbabilityMeasure_map_iff hST.aemeasurable).2 inferInstance
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_
    (by rw [measure_univ, measure_univ])
  rintro _ ⟨s, hs, t, ht, rfl⟩
  have hst : MeasurableSet (s ×ˢ t) := hs.prod ht
  have key : ∫ q, (s ×ˢ t).indicator (1 : Ω' × Ω' → ℂ) q
      ∂(relativeProduct ν (invariantSigma_le Γ mΩ)).map (Prod.map S T) =
      ∫ q, (s ×ˢ t).indicator (1 : Ω' × Ω' → ℂ) q
        ∂relativeProduct ν' (invariantSigma_le Γ mΩ') := by
    have hind : Measurable ((s ×ˢ t).indicator (1 : Ω' × Ω' → ℂ)) :=
      measurable_const.indicator hst
    rw [integral_map hST.aemeasurable hind.aestronglyMeasurable]
    have e : ∀ q : Ω' × Ω', (s ×ˢ t).indicator (1 : Ω' × Ω' → ℂ) q =
        s.indicator 1 q.1 * t.indicator 1 q.2 := fun q => Set.indicator_prod_one
    simp only [e, Prod.map_fst, Prod.map_snd]
    exact h s t hs ht
  have hone : (1 : Ω' × Ω' → ℂ) = fun _ => (1 : ℂ) := rfl
  rw [hone, integral_indicator_const _ hst, integral_indicator_const _ hst] at key
  simp only [Complex.real_smul, mul_one, Complex.ofReal_inj, measureReal_def] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key

variable [Countable Γ] [MeasurableConstVAdd Γ Ω] [MeasurableConstVAdd Γ Ω']
  [VAddInvariantMeasure Γ Ω ν] [VAddInvariantMeasure Γ Ω' ν'] (E : ℕ → AddSubgroup Γ)
  [∀ n, Fintype (E n)] (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem tendsto_integral_mul_orbitAverage_relativeProduct {F G : Ω → ℂ} (hF : Measurable F)
    (hG : Measurable G) {C : ℝ} (hFC : ∀ x, ‖F x‖ ≤ C) (hGC : ∀ x, ‖G x‖ ≤ C) :
    Tendsto (fun n => ∫ x, F x * orbitAverage (E n) G x ∂ν) atTop
      (𝓝 (∫ q, F q.1 * G q.2 ∂relativeProduct ν (invariantSigma_le Γ mΩ))) := by
  rw [integral_relativeProduct ν _ hF hG hFC hGC,
    ← integral_mul_condExp_eq (invariantSigma_le Γ mΩ) hF hFC]
  exact tendsto_integral_mul_orbitAverage E hE hcover hF hG hFC hGC

include hE hcover in
theorem integral_relativeProduct_comp_of_map_eq {S : Ω → Ω'} (hS : Measurable S)
    (hc : ∀ (γ : Γ) x, S (γ +ᵥ x) = γ +ᵥ S x) (hSν : ν.map S = ν') {u v : Ω' → ℂ}
    (hu : Measurable u) (hv : Measurable v) {C : ℝ} (huC : ∀ x, ‖u x‖ ≤ C)
    (hvC : ∀ x, ‖v x‖ ≤ C) :
    ∫ q, u (S q.1) * v (S q.2) ∂relativeProduct ν (invariantSigma_le Γ mΩ) =
      ∫ q, u q.1 * v q.2 ∂relativeProduct ν' (invariantSigma_le Γ mΩ') := by
  have h1 := tendsto_integral_mul_orbitAverage_relativeProduct (ν := ν) E hE hcover
    (hu.comp hS) (hv.comp hS) (fun x => huC (S x)) (fun x => hvC (S x))
  have h2 := tendsto_integral_mul_orbitAverage_relativeProduct (ν := ν') E hE hcover hu hv
    huC hvC
  have e : ∀ n, ∫ x, (u ∘ S) x * orbitAverage (E n) (v ∘ S) x ∂ν =
      ∫ x, u x * orbitAverage (E n) v x ∂ν' := by
    intro n
    have hp : ∀ x, orbitAverage (E n) (v ∘ S) x = orbitAverage (E n) v (S x) := by
      intro x
      simp only [orbitAverage, Function.comp_apply, hc]
    simp_rw [hp]
    rw [← hSν, integral_map (f := fun y => u y * orbitAverage (E n) v y) hS.aemeasurable
      (hu.mul (measurable_orbitAverage (E n) hv)).aestronglyMeasurable]
    rfl
  exact tendsto_nhds_unique (h1.congr e) h2

end Factor

section Discrete

variable {X : Type*}

def IsCubeMorphism {m n : ℕ} (φ : (Fin m → Bool) → Fin n → Bool) : Prop :=
  ∀ i, (∃ b, ∀ ω, φ ω i = b) ∨ ∃ j b, ∀ ω, φ ω i = (ω j ^^ b)

def cubeDiagonal (n : ℕ) (ω : Fin (n + 1) → Bool) : Fin (n + 1 + 1) → Bool :=
  Fin.insertNth (α := fun _ => Bool) (Fin.last (n + 1)) (ω (Fin.last n)) ω

def cubeDuplication {n : ℕ} (i : Fin n) (e : Bool) (ω : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth (α := fun _ => Bool) (Fin.last n) (ω i ^^ e) ω

def cubeMorphismSucc {m n : ℕ} (ψ : (Fin m → Bool) → Fin n → Bool) (ω : Fin (m + 1) → Bool) :
    Fin (n + 1) → Bool :=
  Fin.insertNth (α := fun _ => Bool) (Fin.last n) (ω (Fin.last m))
    (ψ (Fin.removeNth (Fin.last m) ω))

theorem map_comp_comp_eq [MeasurableSpace X] {ι κ ι' : Type*} {ν : Measure (ι → X)}
    {ν' : Measure (κ → X)} {ν'' : Measure (ι' → X)} {φ : κ → ι} {ψ : ι' → κ}
    (h : ν.map (fun c => c ∘ φ) = ν') (h' : ν'.map (fun c => c ∘ ψ) = ν'') :
    ν.map (fun c => c ∘ (φ ∘ ψ)) = ν'' := by
  have e : (fun c : ι → X => c ∘ (φ ∘ ψ)) = (fun c => c ∘ ψ) ∘ fun c => c ∘ φ := rfl
  rw [e, ← Measure.map_map (measurable_comp_cube ψ) (measurable_comp_cube φ), h, h']

theorem comp_cubeDiagonal {n : ℕ} (c : (Fin (n + 1 + 1) → Bool) → X) :
    c ∘ cubeDiagonal n = cubeJoin (faceRestriction false (faceRestriction false c),
      faceRestriction true (faceRestriction true c)) := by
  funext ω
  rw [cubeJoin_apply_eq]
  have h := faceRestriction_removeNth (faceRestriction (ω (Fin.last n)) c) ω
  have h2 : (c ∘ cubeDiagonal n) ω = faceRestriction (ω (Fin.last n)) c ω := rfl
  rw [h2, ← h]
  cases ω (Fin.last n) <;> rfl

theorem cubeReflection_insertNth_last {n : ℕ} (b : Bool) (η : Fin n → Bool) :
    cubeReflection (Fin.last n) (Fin.insertNth (α := fun _ => Bool) (Fin.last n) b η) =
      Fin.insertNth (α := fun _ => Bool) (Fin.last n) (!b) η := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [cubeReflection, Fin.insertNth_last']
  · simp [cubeReflection, Fin.insertNth_last', Fin.castSucc_ne_last]

theorem cubeDuplication_false_eq {n : ℕ} (i : Fin (n + 1)) :
    cubeDuplication i false =
      cubePermutation (Equiv.swap (Fin.castSucc i) (Fin.castSucc (Fin.last n))) ∘
        cubeDiagonal n ∘ cubePermutation (Equiv.swap i (Fin.last n)) := by
  funext ω k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp only [cubeDuplication, cubeDiagonal, cubePermutation, Function.comp_apply,
      Fin.insertNth_last', Fin.snoc_last, Bool.xor_false]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm
      (Fin.castSucc_ne_last _).symm, Fin.snoc_last, Equiv.swap_apply_right]
  · simp only [cubeDuplication, cubeDiagonal, cubePermutation, Function.comp_apply,
      Fin.insertNth_last', Fin.snoc_castSucc]
    rw [(Fin.castSucc_injective _).swap_apply, Fin.snoc_castSucc, Function.comp_apply,
      Equiv.swap_apply_self]

theorem cubeDuplication_true_eq {n : ℕ} (i : Fin n) :
    cubeDuplication i true = cubeReflection (Fin.last n) ∘ cubeDuplication i false := by
  funext ω
  simp only [cubeDuplication, Function.comp_apply, cubeReflection_insertNth_last,
    Bool.xor_true, Bool.xor_false]

theorem cubeJoin_comp_cubeMorphismSucc {m n : ℕ} (ψ : (Fin m → Bool) → Fin n → Bool)
    (q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X)) :
    cubeJoin q ∘ cubeMorphismSucc ψ = cubeJoin (q.1 ∘ ψ, q.2 ∘ ψ) := by
  funext ω
  rw [Function.comp_apply, cubeJoin_apply_eq, cubeJoin_apply_eq]
  simp only [cubeMorphismSucc, Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  cases ω (Fin.last m) <;> rfl

end Discrete
section CubeMeasure

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem integral_relativeProduct_faceRestriction (n : ℕ) {u v : ((Fin n → Bool) → X) → ℂ}
    (hu : Measurable u) (hv : Measurable v) {C : ℝ} (huC : ∀ x, ‖u x‖ ≤ C)
    (hvC : ∀ x, ‖v x‖ ≤ C) :
    ∫ q, u (faceRestriction false q.1) * v (faceRestriction true q.2)
        ∂relativeProduct (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))
          (invariantSigma_le Γ _) =
      ∫ q, u q.1 * v q.2 ∂relativeProduct (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
        (invariantSigma_le Γ _) := by
  have h1 := tendsto_integral_mul_orbitAverage_relativeProduct
    (ν := (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))) E hE hcover
    (hu.comp (measurable_faceRestriction false)) (hv.comp (measurable_faceRestriction true))
    (fun x => huC _) (fun x => hvC _)
  have hbd : ∀ (h : Γ) (q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X)),
      ‖u q.1 * v (h +ᵥ q.2)‖ ≤ C * C := fun h q => by
    rw [norm_mul]
    exact mul_le_mul (huC _) (hvC _) (norm_nonneg _) ((norm_nonneg _).trans (huC q.1))
  have hm : ∀ h : Γ, Measurable fun q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X) =>
      u q.1 * v (h +ᵥ q.2) := fun h =>
    (hu.comp measurable_fst).mul ((hv.comp (measurable_const_vadd h)).comp measurable_snd)
  have e : ∀ k, ∫ x, (u ∘ faceRestriction false) x *
      orbitAverage (E k) (v ∘ faceRestriction true) x
        ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) =
      ∫ q, u q.1 * v q.2 ∂relativeProduct (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
        (invariantSigma_le Γ _) := by
    intro k
    have hp : ∀ q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X),
        (u ∘ faceRestriction false) (cubeJoin q) *
          orbitAverage (E k) (v ∘ faceRestriction true) (cubeJoin q) =
        Finset.expect Finset.univ fun h : E k => u q.1 * v ((h : Γ) +ᵥ q.2) := by
      intro q
      simp only [orbitAverage, Function.comp_apply, vadd_cubeJoin, faceRestriction_cubeJoin,
        Bool.false_eq_true, ↓reduceIte, Finset.mul_expect]
    rw [coe_cubeMeasure_succ, integral_map (f := fun x => (u ∘ faceRestriction false) x *
      orbitAverage (E k) (v ∘ faceRestriction true) x) measurable_cubeJoin.aemeasurable
      (((hu.comp (measurable_faceRestriction false)).mul (measurable_orbitAverage (E k)
        (hv.comp (measurable_faceRestriction true)))).aestronglyMeasurable)]
    simp_rw [hp]
    rw [integral_expect Finset.univ
      (fun (h : E k) (q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X)) =>
        u q.1 * v ((h : Γ) +ᵥ q.2)) fun h _ => integrable_of_bound (hm h) (hbd h)]
    have hh : ∀ h : E k, ∫ q, u q.1 * v ((h : Γ) +ᵥ q.2)
        ∂relativeProduct (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
          (invariantSigma_le Γ _) =
        ∫ q, u q.1 * v q.2 ∂relativeProduct (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
          (invariantSigma_le Γ _) := by
      intro h
      conv_rhs => rw [← map_prodMap_vadd_right_relativeProduct Γ (h : Γ)]
      rw [integral_map (f := fun q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X) =>
        u q.1 * v q.2) (measurable_id'.prodMap (measurable_const_vadd _)).aemeasurable
        ((hu.comp measurable_fst).mul (hv.comp measurable_snd)).aestronglyMeasurable]
      rfl
    simp_rw [hh]
    exact Finset.expect_const Finset.univ_nonempty _
  exact tendsto_nhds_unique (h1.congr e) tendsto_const_nhds

include hE hcover in
theorem map_prodMap_faceRestriction_relativeProduct (n : ℕ) :
    (relativeProduct (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))
        (invariantSigma_le Γ _)).map (Prod.map (faceRestriction false) (faceRestriction true)) =
      relativeProduct (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
        (invariantSigma_le Γ _) :=
  map_prodMap_relativeProduct_of_integral (measurable_faceRestriction false)
    (measurable_faceRestriction true) fun s t hs ht =>
      integral_relativeProduct_faceRestriction μ E hE hcover n
        (measurable_const.indicator hs) (measurable_const.indicator ht)
        (norm_indicator_one_le s) (norm_indicator_one_le t)

include hE hcover in
theorem map_comp_cubeDiagonal_cubeMeasure (n : ℕ) :
    (cubeMeasure Γ μ (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X)).map
        (fun c => c ∘ cubeDiagonal n) = cubeMeasure Γ μ (n + 1) := by
  have hF : Measurable fun c : (Fin (n + 1 + 1) → Bool) → X =>
      cubeJoin (faceRestriction false (faceRestriction false c),
        faceRestriction true (faceRestriction true c)) :=
    measurable_cubeJoin.comp
      (((measurable_faceRestriction false).comp (measurable_faceRestriction false)).prodMk
        ((measurable_faceRestriction true).comp (measurable_faceRestriction true)))
  have e : (fun c : (Fin (n + 1 + 1) → Bool) → X => c ∘ cubeDiagonal n) =
      fun c => cubeJoin (faceRestriction false (faceRestriction false c),
        faceRestriction true (faceRestriction true c)) := funext comp_cubeDiagonal
  rw [e, coe_cubeMeasure_succ Γ μ (n + 1), Measure.map_map hF measurable_cubeJoin]
  have e2 : (fun c : (Fin (n + 1 + 1) → Bool) → X =>
      cubeJoin (faceRestriction false (faceRestriction false c),
        faceRestriction true (faceRestriction true c))) ∘ cubeJoin =
      cubeJoin ∘ Prod.map (faceRestriction false) (faceRestriction true) := by
    funext q
    simp only [Function.comp_apply, faceRestriction_cubeJoin, Bool.false_eq_true, ↓reduceIte,
      Prod.map]
  rw [e2, ← Measure.map_map measurable_cubeJoin
    ((measurable_faceRestriction false).prodMap (measurable_faceRestriction true)),
    map_prodMap_faceRestriction_relativeProduct μ E hE hcover n]
  exact (coe_cubeMeasure_succ Γ μ n).symm

include hE hcover in
theorem map_comp_cubeDuplication_cubeMeasure {n : ℕ} (i : Fin n) (e : Bool) :
    (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)).map
        (fun c => c ∘ cubeDuplication i e) = cubeMeasure Γ μ n := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have hfalse : (cubeMeasure Γ μ (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X)).map
      (fun c => c ∘ cubeDuplication i false) = cubeMeasure Γ μ (n + 1) := by
    rw [cubeDuplication_false_eq]
    exact map_comp_comp_eq (map_comp_cubePermutation_cubeMeasure μ E hE hcover _ _)
      (map_comp_comp_eq (map_comp_cubeDiagonal_cubeMeasure μ E hE hcover n)
        (map_comp_cubePermutation_cubeMeasure μ E hE hcover _ _))
  cases e
  · exact hfalse
  · rw [cubeDuplication_true_eq]
    exact map_comp_comp_eq (map_comp_cubeReflection_cubeMeasure Γ μ _ _) hfalse

include hE hcover in
theorem map_comp_cubeMorphismSucc_cubeMeasure {m n : ℕ} {ψ : (Fin m → Bool) → Fin n → Bool}
    (hψ : (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map (fun c => c ∘ ψ) =
      cubeMeasure Γ μ m) :
    (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)).map
        (fun c => c ∘ cubeMorphismSucc ψ) = cubeMeasure Γ μ (m + 1) := by
  have hS : Measurable fun c : (Fin n → Bool) → X => c ∘ ψ := measurable_comp_cube ψ
  have hrel := map_prodMap_relativeProduct_of_integral (Γ := Γ)
    (ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)))
    (ν' := (cubeMeasure Γ μ m : Measure ((Fin m → Bool) → X))) hS hS fun s t hs ht =>
      integral_relativeProduct_comp_of_map_eq E hE hcover hS (fun γ c => rfl) hψ
        (measurable_const.indicator hs) (measurable_const.indicator ht)
        (norm_indicator_one_le s) (norm_indicator_one_le t)
  rw [coe_cubeMeasure_succ, Measure.map_map (measurable_comp_cube _) measurable_cubeJoin]
  have e : (fun c : (Fin (n + 1) → Bool) → X => c ∘ cubeMorphismSucc ψ) ∘ cubeJoin =
      cubeJoin ∘ Prod.map (fun c => c ∘ ψ) (fun c => c ∘ ψ) :=
    funext fun q => cubeJoin_comp_cubeMorphismSucc ψ q
  rw [e, ← Measure.map_map measurable_cubeJoin (hS.prodMap hS), hrel]
  exact (coe_cubeMeasure_succ Γ μ m).symm

include hE hcover in
theorem map_comp_cubeMeasure_of_isCubeMorphism : ∀ (n m : ℕ)
    (φ : (Fin m → Bool) → Fin n → Bool), IsCubeMorphism φ → Function.Injective φ →
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)).map (fun c => c ∘ φ) =
        cubeMeasure Γ μ m
  | 0, m, φ, _, hinj => by
    cases m with
    | zero =>
      have e : (fun c : (Fin 0 → Bool) → X => c ∘ φ) = id := by
        funext c ω
        exact congrArg c (Subsingleton.elim _ _)
      rw [e, Measure.map_id]
    | succ m =>
      have h := hinj (Subsingleton.elim (φ fun _ => true) (φ fun _ => false))
      simpa using congrFun h 0
  | n + 1, m, φ, hφ, hinj => by
    set ψ : (Fin m → Bool) → Fin n → Bool := fun ω => Fin.init (φ ω) with hψdef
    have hψ : IsCubeMorphism ψ := fun i => hφ (Fin.castSucc i)
    have hφω : ∀ ω, φ ω =
        Fin.insertNth (α := fun _ => Bool) (Fin.last n) (φ ω (Fin.last n)) (ψ ω) :=
      fun ω => by rw [Fin.insertNth_last', Fin.snoc_init_self]
    rcases hφ (Fin.last n) with ⟨b, hb⟩ | ⟨j, ε, hj⟩
    · have hψinj : Function.Injective ψ := fun ω ω' h =>
        hinj (by rw [hφω ω, hφω ω', hb, hb, h])
      have e : φ = Fin.insertNth (α := fun _ => Bool) (Fin.last n) b ∘ ψ :=
        funext fun ω => by rw [hφω ω, hb]; rfl
      rw [e]
      exact map_comp_comp_eq (map_faceRestriction_cubeMeasure Γ μ n b)
        (map_comp_cubeMeasure_of_isCubeMorphism n m ψ hψ hψinj)
    · set φ' : (Fin m → Bool) → Fin (n + 1) → Bool :=
        fun ω => Fin.insertNth (α := fun _ => Bool) (Fin.last n) (ω j) (ψ ω) with hφ'def
      have hφ'inj : Function.Injective φ' := by
        intro ω ω' h
        refine hinj ?_
        have h1 := congrArg (fun η => η (Fin.last n)) h
        have h2 := congrArg (Fin.removeNth (Fin.last n)) h
        simp only [hφ'def, Fin.insertNth_apply_same, Fin.removeNth_insertNth] at h1 h2
        rw [hφω ω, hφω ω', hj, hj, h1, h2]
      have key : (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)).map
          (fun c => c ∘ φ') = cubeMeasure Γ μ m := by
        by_cases hB : ∃ i e, ∀ ω, ψ ω i = (ω j ^^ e)
        · obtain ⟨i, e, hie⟩ := hB
          have hψinj : Function.Injective ψ := by
            intro ω ω' h
            refine hφ'inj ?_
            have h1 : ω j = ω' j := by
              have h3 := congrFun h i
              rw [hie, hie] at h3
              cases e <;> simpa using h3
            simp only [hφ'def, h1, h]
          have e1 : φ' = cubeDuplication i e ∘ ψ := funext fun ω => by
            simp only [hφ'def, cubeDuplication, Function.comp_apply, hie, Bool.xor_assoc,
              Bool.xor_self, Bool.xor_false]
          rw [e1]
          exact map_comp_comp_eq (map_comp_cubeDuplication_cubeMeasure μ E hE hcover i e)
            (map_comp_cubeMeasure_of_isCubeMorphism n m ψ hψ hψinj)
        · simp only [not_exists] at hB
          cases m with
          | zero => exact j.elim0
          | succ m =>
            have hne : ∀ i j' e, (∀ ω, ψ ω i = (ω j' ^^ e)) → j' ≠ j := fun i j' e h hjj =>
              hB i e (by rw [← hjj]; exact h)
            have hdep : ∀ i ω ω', Fin.removeNth j ω = Fin.removeNth j ω' → ψ ω i = ψ ω' i := by
              intro i ω ω' h
              rcases hψ i with ⟨b, hb⟩ | ⟨j', e, hj'⟩
              · rw [hb, hb]
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (hne i j' e hj')
                rw [hj', hj']
                have h3 := congrFun h k
                simp only [Fin.removeNth_apply] at h3
                rw [h3]
            set ψ' : (Fin m → Bool) → Fin n → Bool :=
              fun η => ψ (Fin.insertNth j false η) with hψ'def
            have hψψ' : ∀ ω, ψ ω = ψ' (Fin.removeNth j ω) := fun ω => funext fun i =>
              hdep i _ _ (Fin.removeNth_insertNth j false (Fin.removeNth j ω)).symm
            have hψ'm : IsCubeMorphism ψ' := by
              intro i
              rcases hψ i with ⟨b, hb⟩ | ⟨j', e, hj'⟩
              · exact Or.inl ⟨b, fun η => hb _⟩
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (hne i j' e hj')
                exact Or.inr ⟨k, e, fun η => by
                  simp only [hψ'def, hj', Fin.insertNth_apply_succAbove]⟩
            have hψ'inj : Function.Injective ψ' := by
              intro η η' h
              have h1 : φ' (Fin.insertNth j false η) = φ' (Fin.insertNth j false η') := by
                simp only [hφ'def, Fin.insertNth_apply_same]
                exact congrArg (Fin.insertNth (α := fun _ => Bool) (Fin.last n) false) h
              have h2 := congrArg (Fin.removeNth j) (hφ'inj h1)
              simpa using h2
            set σ : Equiv.Perm (Fin (m + 1)) :=
              (finSuccEquiv' (Fin.last m)).trans (finSuccEquiv' j).symm with hσ
            have hσl : σ (Fin.last m) = j := by
              simp [hσ, finSuccEquiv'_at, finSuccEquiv'_symm_none]
            have hσc : ∀ k, σ (Fin.castSucc k) = j.succAbove k := fun k => by
              simp [hσ, finSuccEquiv'_last_apply_castSucc, finSuccEquiv'_symm_some]
            have e2 : φ' = cubeMorphismSucc ψ' ∘ cubePermutation σ := by
              funext ω
              simp only [hφ'def, Function.comp_apply, cubeMorphismSucc, cubePermutation, hσl]
              rw [hψψ' ω]
              congr 2
              funext k
              simp only [Fin.removeNth_apply, Fin.succAbove_last, Function.comp_apply, hσc]
            rw [e2]
            exact map_comp_comp_eq (map_comp_cubeMorphismSucc_cubeMeasure μ E hE hcover
              (map_comp_cubeMeasure_of_isCubeMorphism n m ψ' hψ'm hψ'inj))
              (map_comp_cubePermutation_cubeMeasure μ E hE hcover (m + 1) σ)
      cases ε
      · have e : φ = φ' := funext fun ω => by rw [hφω ω, hj, Bool.xor_false]
        rw [e]
        exact key
      · have e : φ = cubeReflection (Fin.last n) ∘ φ' := funext fun ω => by
          rw [hφω ω, hj, Function.comp_apply, hφ'def, cubeReflection_insertNth_last,
            Bool.xor_true]
        rw [e]
        exact map_comp_comp_eq (map_comp_cubeReflection_cubeMeasure Γ μ (n + 1) (Fin.last n))
          key

end CubeMeasure

end B0182
