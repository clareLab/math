module

public import Mathlib.Probability.Independence.Conditional

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory MeasurableSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem integrable_indicator_one_mul {s : Set Ω} (hs : MeasurableSet s) {f : Ω → ℝ}
    (hf : Integrable f μ) :
    Integrable (fun x => s.indicator (fun _ => (1 : ℝ)) x * f x) μ := by
  refine hf.bdd_mul (c := 1) (measurable_const.indicator hs).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

theorem abs_condExp_indicator_le (m : MeasurableSpace Ω) (s : Set Ω) :
    ∀ᵐ x ∂μ, |(μ⟦s | m⟧) x| ≤ 1 :=
  ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ fun x => by
    by_cases hx : x ∈ s <;> simp [hx])

theorem integrable_condExp_indicator_mul (m : MeasurableSpace Ω) (s : Set Ω) {f : Ω → ℝ}
    (hf : Integrable f μ) : Integrable (fun x => (μ⟦s | m⟧) x * f x) μ := by
  refine hf.bdd_mul (c := 1) integrable_condExp.aestronglyMeasurable ?_
  filter_upwards [abs_condExp_indicator_le (μ := μ) m s] with x hx
  rwa [Real.norm_eq_abs]

theorem setIntegral_eq_integral_indicator_one_mul {s : Set Ω} (hs : MeasurableSet s)
    (g : Ω → ℝ) : ∫ x in s, g x ∂μ = ∫ x, s.indicator (fun _ => (1 : ℝ)) x * g x ∂μ := by
  rw [← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

theorem integral_indicator_one_mul_indicator_one {s t : Set Ω} (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    ∫ x, t.indicator (fun _ => (1 : ℝ)) x * s.indicator (fun _ => (1 : ℝ)) x ∂μ =
      μ.real (t ∩ s) := by
  calc ∫ x, t.indicator (fun _ => (1 : ℝ)) x * s.indicator (fun _ => (1 : ℝ)) x ∂μ
      = ∫ x, (t ∩ s).indicator (fun _ => (1 : ℝ)) x ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => by
          by_cases hxt : x ∈ t <;> by_cases hxs : x ∈ s <;> simp [hxt, hxs])
    _ = μ.real (t ∩ s) := by
        rw [integral_indicator_const _ (ht.inter hs), smul_eq_mul, mul_one]

variable [IsFiniteMeasure μ]

theorem integral_mul_condExp_eq_integral_condExp_mul {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {g f : Ω → ℝ} (hgf : Integrable (fun x => g x * (μ[f | m]) x) μ) (hg : Integrable g μ) :
    ∫ x, g x * (μ[f | m]) x ∂μ = ∫ x, (μ[g | m]) x * (μ[f | m]) x ∂μ := by
  have h1 := integral_condExp hm (μ := μ) (f := g * μ[f | m])
  have h2 := integral_congr_ae
    (condExp_mul_of_stronglyMeasurable_right (μ := μ) stronglyMeasurable_condExp hgf hg)
  exact h1.symm.trans h2

theorem integral_mul_eq_integral_mul_condExp {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {u f : Ω → ℝ} (hu : StronglyMeasurable[m] u) (huf : Integrable (fun x => u x * f x) μ)
    (hf : Integrable f μ) :
    ∫ x, u x * f x ∂μ = ∫ x, u x * (μ[f | m]) x ∂μ := by
  have h1 := integral_condExp hm (μ := μ) (f := u * f)
  have h2 := integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (μ := μ) hu huf hf)
  exact h1.symm.trans h2

theorem condExp_ae_eq_of_aestronglyMeasurable {m'' m₂ : MeasurableSpace Ω} (hm₂ : m₂ ≤ mΩ)
    (h : m'' ≤ m₂) {f : Ω → ℝ} (hf : AEStronglyMeasurable[m''] (μ[f | m₂]) μ) :
    μ[f | m₂] =ᵐ[μ] μ[f | m''] :=
  (condExp_of_aestronglyMeasurable' (h.trans hm₂) hf integrable_condExp).symm.trans
    (condExp_condExp_of_le h hm₂)

variable [StandardBorelSpace Ω]

theorem condIndep_congr {m' m'' m₁ m₂ : MeasurableSpace Ω} (e : m' = m'') (hm' : m' ≤ mΩ)
    (hm'' : m'' ≤ mΩ) (h : CondIndep m' m₁ m₂ hm' μ) : CondIndep m'' m₁ m₂ hm'' μ := by
  subst e
  exact h

theorem condExp_ae_eq_of_condIndep {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ)
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (h2 : m' ≤ m₂) (h : CondIndep m' m₁ m₂ hm' μ) {f : Ω → ℝ}
    (hf : StronglyMeasurable[m₁] f) (hfi : Integrable f μ) :
    μ[f | m₂] =ᵐ[μ] μ[f | m'] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₂ hfi
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    (stronglyMeasurable_condExp.mono h2).aestronglyMeasurable).symm
  have hsm : MeasurableSet[mΩ] s := hm₂ s hs
  have hui : Integrable (s.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hsm
  have hwi : Integrable (s.indicator (fun _ => (1 : ℝ)) - μ⟦s | m'⟧) μ :=
    hui.sub integrable_condExp
  have ha : ∀ t, MeasurableSet[m₁] t →
      ∫ x in t, (s.indicator (fun _ => (1 : ℝ)) - μ⟦s | m'⟧) x ∂μ = 0 := by
    intro t ht
    have htm : MeasurableSet[mΩ] t := hm₁ t ht
    have hci := (condIndep_iff m' m₁ m₂ hm' hm₁ hm₂ μ).1 h t s ht hs
    have e2 : ∫ x, t.indicator (fun _ => (1 : ℝ)) x * (μ⟦s | m'⟧) x ∂μ = μ.real (t ∩ s) := by
      calc ∫ x, t.indicator (fun _ => (1 : ℝ)) x * (μ⟦s | m'⟧) x ∂μ
          = ∫ x, (μ⟦t | m'⟧) x * (μ⟦s | m'⟧) x ∂μ :=
            integral_mul_condExp_eq_integral_condExp_mul hm'
              (integrable_indicator_one_mul htm integrable_condExp)
              ((integrable_const 1).indicator htm)
        _ = ∫ x, (μ⟦t ∩ s | m'⟧) x ∂μ := (integral_congr_ae hci).symm
        _ = ∫ x, (t ∩ s).indicator (fun _ => (1 : ℝ)) x ∂μ := integral_condExp hm'
        _ = μ.real (t ∩ s) := by
            rw [integral_indicator_const _ (htm.inter hsm), smul_eq_mul, mul_one]
    rw [setIntegral_eq_integral_indicator_one_mul htm]
    have e1 : ∫ x, t.indicator (fun _ => (1 : ℝ)) x *
          (s.indicator (fun _ => (1 : ℝ)) - μ⟦s | m'⟧) x ∂μ =
        ∫ x, t.indicator (fun _ => (1 : ℝ)) x * s.indicator (fun _ => (1 : ℝ)) x ∂μ -
          ∫ x, t.indicator (fun _ => (1 : ℝ)) x * (μ⟦s | m'⟧) x ∂μ := by
      rw [← integral_sub (integrable_indicator_one_mul htm hui)
        (integrable_indicator_one_mul htm integrable_condExp)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [e1, e2, integral_indicator_one_mul_indicator_one hsm htm, sub_self]
  have hb : (0 : Ω → ℝ) =ᵐ[μ] μ[s.indicator (fun _ => (1 : ℝ)) - μ⟦s | m'⟧ | m₁] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm₁ hwi (fun _ _ _ => integrableOn_zero)
      (fun t ht _ => by rw [ha t ht]; simp) stronglyMeasurable_zero.aestronglyMeasurable
  have hwf : Integrable (fun x => f x * (s.indicator (fun _ => (1 : ℝ)) - μ⟦s | m'⟧) x) μ := by
    refine ((integrable_indicator_one_mul hsm hfi).sub
      (integrable_condExp_indicator_mul m' s hfi)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  have hc : ∫ x, f x * (s.indicator (fun _ => (1 : ℝ)) - μ⟦s | m'⟧) x ∂μ = 0 := by
    rw [integral_mul_eq_integral_mul_condExp hm₁ hf hwf hwi]
    have e : (fun x => f x * (μ[s.indicator (fun _ => (1 : ℝ)) - μ⟦s | m'⟧ | m₁]) x)
        =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hb] with x hx
      rw [← hx]
      simp
    rw [integral_congr_ae e, integral_zero]
  have hd : ∫ x in s, (μ[f | m']) x ∂μ = ∫ x, (μ⟦s | m'⟧) x * f x ∂μ := by
    rw [setIntegral_eq_integral_indicator_one_mul hsm,
      integral_mul_condExp_eq_integral_condExp_mul hm'
        (integrable_indicator_one_mul hsm integrable_condExp) hui,
      integral_mul_eq_integral_mul_condExp hm' stronglyMeasurable_condExp
        (integrable_condExp_indicator_mul m' s hfi) hfi]
  have e : ∫ x, s.indicator (fun _ => (1 : ℝ)) x * f x ∂μ - ∫ x, (μ⟦s | m'⟧) x * f x ∂μ =
      ∫ x, f x * (s.indicator (fun _ => (1 : ℝ)) - μ⟦s | m'⟧) x ∂μ := by
    rw [← integral_sub (integrable_indicator_one_mul hsm hfi)
      (integrable_condExp_indicator_mul m' s hfi)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    ring
  rw [hd, setIntegral_eq_integral_indicator_one_mul hsm]
  rw [hc] at e
  linarith

theorem condIndep_of_condExp_ae_eq {m' m₁ m₂ : MeasurableSpace Ω} (hm' : m' ≤ mΩ)
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (h1 : m' ≤ m₁) {p : Set (Set Ω)} (hp : IsPiSystem p)
    (hpm : m₂ = generateFrom p) (hpmeas : ∀ t ∈ p, MeasurableSet[m₂] t)
    (h : ∀ t ∈ p, μ⟦t | m₁⟧ =ᵐ[μ] μ⟦t | m'⟧) : CondIndep m' m₁ m₂ hm' μ := by
  refine CondIndepSets.condIndep hm₁ hm₂ (@isPiSystem_measurableSet Ω m₁) hp
    (@generateFrom_measurableSet Ω m₁).symm hpm ?_
  rw [condIndepSets_iff m' hm' _ _ (fun s hs => hm₁ s hs) (fun t ht => hm₂ t (hpmeas t ht))]
  intro s t hs ht
  have hsm : MeasurableSet[mΩ] s := hm₁ s hs
  have htm : MeasurableSet[mΩ] t := hm₂ t (hpmeas t ht)
  have e : (s ∩ t).indicator (fun _ => (1 : ℝ)) =
      s.indicator (fun _ => (1 : ℝ)) * t.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt]
  have hti : Integrable (t.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator htm
  have hs1 : StronglyMeasurable[m₁] (s.indicator fun _ => (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hs
  rw [e]
  refine (condExp_condExp_of_le h1 hm₁).symm.trans ?_
  have hA : μ[s.indicator (fun _ => (1 : ℝ)) * t.indicator (fun _ => (1 : ℝ)) | m₁] =ᵐ[μ]
      s.indicator (fun _ => (1 : ℝ)) * μ⟦t | m'⟧ := by
    refine (condExp_mul_of_stronglyMeasurable_left hs1
      (integrable_indicator_one_mul hsm hti) hti).trans ?_
    filter_upwards [h t ht] with x hx
    simp only [Pi.mul_apply, hx]
  refine (condExp_congr_ae hA).trans ?_
  exact condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
    (integrable_indicator_one_mul hsm integrable_condExp) ((integrable_const 1).indicator hsm)

end B0182
