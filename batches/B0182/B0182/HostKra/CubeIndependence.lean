module

public import B0182.HostKra.CubeMorphism

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory Filter Topology

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

theorem norm_mul_le_one_of_le_one {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * 1 := mul_le_mul hx hy (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

include hE hcover in
theorem integral_mul_mul_cubeMeasure_faceRestriction (n : ℕ)
    {a b d : ((Fin n → Bool) → X) → ℂ} (ha : Measurable a) (hb : Measurable b)
    (hd : Measurable d) (ha1 : ∀ x, ‖a x‖ ≤ 1) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hd1 : ∀ x, ‖d x‖ ≤ 1) :
    ∫ c, a (faceRestriction false (faceRestriction false c)) *
        b (faceRestriction true (faceRestriction false c)) *
          d (faceRestriction false (faceRestriction true c))
        ∂(cubeMeasure Γ μ (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X)) =
      ∫ x, a x * ((cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))[b |
          invariantSigma Γ inferInstance]) x *
        ((cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))[d |
          invariantSigma Γ inferInstance]) x
        ∂(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) := by
  have hI : invariantSigma Γ inferInstance ≤
      (inferInstance : MeasurableSpace ((Fin n → Bool) → X)) := invariantSigma_le Γ _
  have hβm : Measurable fun x => ∫ y, b y ∂condExpKernel
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) (invariantSigma Γ inferInstance) x :=
    (hb.stronglyMeasurable.integral_condExpKernel.mono hI).measurable
  have hβ1 : ∀ x, ‖∫ y, b y ∂condExpKernel
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) (invariantSigma Γ inferInstance) x‖
        ≤ 1 := fun x => by
    have h := norm_integral_le_of_norm_le_const (μ := condExpKernel
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) (invariantSigma Γ inferInstance) x)
      (ae_of_all _ hb1)
    simpa using h
  have hβae : (fun x => ∫ y, b y ∂condExpKernel
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) (invariantSigma Γ inferInstance) x)
        =ᵐ[(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))]
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))[b | invariantSigma Γ inferInstance] :=
    (condExp_ae_eq_integral_condExpKernel hI (integrable_of_bound hb hb1)).symm
  have hF : Measurable fun y : (Fin (n + 1) → Bool) → X =>
      a (faceRestriction false y) * b (faceRestriction true y) :=
    (ha.comp (measurable_faceRestriction false)).mul (hb.comp (measurable_faceRestriction true))
  have hF1 : ∀ y : (Fin (n + 1) → Bool) → X,
      ‖a (faceRestriction false y) * b (faceRestriction true y)‖ ≤ 1 := fun y => by
    exact norm_mul_le_one_of_le_one (ha1 _) (hb1 _)
  have h1 := tendsto_integral_mul_orbitAverage_relativeProduct
    (ν := (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))) E hE hcover hF
    (hd.comp (measurable_faceRestriction false)) hF1 (fun y => hd1 _)
  have hL : ∫ c, a (faceRestriction false (faceRestriction false c)) *
        b (faceRestriction true (faceRestriction false c)) *
          d (faceRestriction false (faceRestriction true c))
        ∂(cubeMeasure Γ μ (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X)) =
      ∫ q, (a (faceRestriction false q.1) * b (faceRestriction true q.1)) *
        (d ∘ faceRestriction false) q.2
        ∂relativeProduct (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))
          (invariantSigma_le Γ _) := by
    conv_lhs => rw [coe_cubeMeasure_succ Γ μ (n + 1)]
    rw [integral_map (f := fun c : (Fin (n + 1 + 1) → Bool) → X =>
      a (faceRestriction false (faceRestriction false c)) *
        b (faceRestriction true (faceRestriction false c)) *
          d (faceRestriction false (faceRestriction true c))) measurable_cubeJoin.aemeasurable
      ((((ha.comp (measurable_faceRestriction false)).comp
        (measurable_faceRestriction false)).mul
          ((hb.comp (measurable_faceRestriction true)).comp
            (measurable_faceRestriction false))).mul
              ((hd.comp (measurable_faceRestriction false)).comp
                (measurable_faceRestriction true))).aestronglyMeasurable]
    simp only [faceRestriction_cubeJoin, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
  have e : ∀ k, ∫ y, (a (faceRestriction false y) * b (faceRestriction true y)) *
      orbitAverage (E k) (d ∘ faceRestriction false) y
        ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) =
      ∫ x, (a x * ∫ y, b y ∂condExpKernel (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
          (invariantSigma Γ inferInstance) x) * orbitAverage (E k) d x
        ∂(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) := by
    intro k
    have hAk := measurable_orbitAverage (E k) hd
    have hAk1 : ∀ x, ‖a x * orbitAverage (E k) d x‖ ≤ 1 := fun x => by
      exact norm_mul_le_one_of_le_one (ha1 _) (norm_orbitAverage_le (E k) hd1 x)
    rw [coe_cubeMeasure_succ Γ μ n, integral_map (f := fun y : (Fin (n + 1) → Bool) → X =>
      (a (faceRestriction false y) * b (faceRestriction true y)) *
        orbitAverage (E k) (d ∘ faceRestriction false) y) measurable_cubeJoin.aemeasurable
      (hF.mul (measurable_orbitAverage (E k)
        (hd.comp (measurable_faceRestriction false)))).aestronglyMeasurable]
    have hp : ∀ q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X),
        (a (faceRestriction false (cubeJoin q)) * b (faceRestriction true (cubeJoin q))) *
          orbitAverage (E k) (d ∘ faceRestriction false) (cubeJoin q) =
        (a q.1 * orbitAverage (E k) d q.1) * b q.2 := by
      intro q
      simp only [orbitAverage, Function.comp_apply, vadd_cubeJoin, faceRestriction_cubeJoin,
        Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [hp]
    rw [integral_relativeProduct _ _ (F := fun x => a x * orbitAverage (E k) d x) (G := b)
      (ha.mul hAk) hb hAk1 hb1, ← integral_mul_condExp_eq hI
      (F := fun x => a x * orbitAverage (E k) d x) (ha.mul hAk) hAk1]
    refine integral_congr_ae ?_
    filter_upwards [hβae] with x hx
    rw [hx]
    ring
  have h2 := tendsto_integral_mul_orbitAverage
    (μ := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))) E hE hcover
    (F := fun x => a x * ∫ y, b y ∂condExpKernel
      (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) (invariantSigma Γ inferInstance) x)
    (G := d) (ha.mul hβm) hd (C := 1) (fun x => norm_mul_le_one_of_le_one (ha1 _) (hβ1 x)) hd1
  rw [hL, tendsto_nhds_unique (h1.congr e) h2]
  refine integral_congr_ae ?_
  filter_upwards [hβae] with x hx
  rw [hx]

end B0182
