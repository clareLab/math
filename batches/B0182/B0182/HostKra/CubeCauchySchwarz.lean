module

public import B0182.FiniteAverage
public import B0182.HostKra.CubeSeminorm
public import B0057.Gowers.Average
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

@[expose] public section

namespace B0182

open MeasureTheory Filter Topology Finset
open scoped BigOperators ComplexConjugate

section Moment

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem sq_integral_norm_le {a : Ω → ℂ} (ha : AEStronglyMeasurable a ν)
    (ha1 : ∀ᵐ x ∂ν, ‖a x‖ ≤ 1) :
    (∫ x, ‖a x‖ ∂ν) ^ 2 ≤ ∫ x, ‖a x‖ ^ 2 ∂ν := by
  have i1 : Integrable (fun x => ‖a x‖) ν := Integrable.of_bound ha.norm 1 (by
    filter_upwards [ha1] with x hx
    rwa [norm_norm])
  have i2 : Integrable (fun x => ‖a x‖ ^ 2) ν := Integrable.of_bound (ha.norm.pow 2) 1 (by
    filter_upwards [ha1] with x hx
    rw [norm_pow, norm_norm]
    exact pow_le_one₀ (norm_nonneg _) hx)
  set c := ∫ x, ‖a x‖ ∂ν with hc
  have h0 : 0 ≤ ∫ x, (‖a x‖ - c) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have e : ∫ x, (‖a x‖ - c) ^ 2 ∂ν = ∫ x, ‖a x‖ ^ 2 ∂ν - c ^ 2 := by
    have p : (fun x => (‖a x‖ - c) ^ 2) = fun x => (‖a x‖ ^ 2 - 2 * c * ‖a x‖) + c ^ 2 :=
      funext fun x => by ring
    have i3 : Integrable (fun x => ‖a x‖ ^ 2 - 2 * c * ‖a x‖) ν := i2.sub (i1.const_mul _)
    rw [p, integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
      integral_const_mul, integral_const, ← hc]
    simp only [probReal_univ, one_smul]
    ring
  linarith

omit [MeasurableSpace Ω] in
theorem condExp_conj_ae_eq {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {A : Ω → ℂ} (hA : Integrable A μ) :
    μ[fun x => conj (A x) | m] =ᵐ[μ] fun x => conj ((μ[A | m]) x) := by
  have hc : ∀ {g : Ω → ℂ}, Integrable g μ → Integrable (fun x => conj (g x)) μ := fun hg =>
    (Complex.conjCLE.toContinuousLinearMap).integrable_comp hg
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hc hA)
    (fun s _ _ => (hc integrable_condExp).integrableOn) (fun s hs _ => ?_)
    (Complex.continuous_conj.comp_stronglyMeasurable
      stronglyMeasurable_condExp).aestronglyMeasurable).symm
  rw [integral_conj, integral_conj, setIntegral_condExp hm hA hs]

end Moment

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X]

def doubleLastFace {n : ℕ} (G : (Fin (n + 1) → Bool) → X → ℂ) (ω : Fin (n + 1) → Bool)
    (x : X) : ℂ :=
  if ω (Fin.last n) then conj (G (Function.update ω (Fin.last n) false) x) else G ω x

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem doubleLastFace_insertNth_false {n : ℕ} (G : (Fin (n + 1) → Bool) → X → ℂ)
    (ω : Fin n → Bool) :
    doubleLastFace G (Fin.insertNth (α := fun _ => Bool) (Fin.last n) false ω) =
      G (Fin.insertNth (α := fun _ => Bool) (Fin.last n) false ω) := by
  funext x
  simp [doubleLastFace]

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem doubleLastFace_insertNth_true {n : ℕ} (G : (Fin (n + 1) → Bool) → X → ℂ)
    (ω : Fin n → Bool) (x : X) :
    doubleLastFace G (Fin.insertNth (α := fun _ => Bool) (Fin.last n) true ω) x =
      conj (G (Fin.insertNth (α := fun _ => Bool) (Fin.last n) false ω) x) := by
  simp [doubleLastFace, Fin.update_snoc_last]

omit [StandardBorelSpace X] in
theorem measurable_doubleLastFace {n : ℕ} {G : (Fin (n + 1) → Bool) → X → ℂ}
    (hG : ∀ ω, Measurable (G ω)) (ω : Fin (n + 1) → Bool) :
    Measurable (doubleLastFace G ω) := by
  unfold doubleLastFace
  split_ifs
  · exact Complex.continuous_conj.measurable.comp (hG _)
  · exact hG ω

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem norm_doubleLastFace_le {n : ℕ} {G : (Fin (n + 1) → Bool) → X → ℂ}
    (hG1 : ∀ ω x, ‖G ω x‖ ≤ 1) (ω : Fin (n + 1) → Bool) (x : X) :
    ‖doubleLastFace G ω x‖ ≤ 1 := by
  unfold doubleLastFace
  split_ifs
  · rw [Complex.norm_conj]
    exact hG1 _ x
  · exact hG1 ω x

variable [MeasurableConstVAdd Γ X]

omit [MeasurableConstVAdd Γ X] in
theorem norm_sq_integral_prod_cubeMeasure_le (μ : ProbabilityMeasure X) (n : ℕ)
    (G : (Fin (n + 1) → Bool) → X → ℂ) (hG : ∀ ω, Measurable (G ω))
    (hG1 : ∀ ω x, ‖G ω x‖ ≤ 1) :
    ‖∫ c, ∏ ω, G ω (c ω) ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))‖ ^ 2 ≤
      (∫ c, ∏ ω, doubleLastFace G ω (c ω)
        ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))).re := by
  set ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) with hν
  have hm := invariantSigma_le Γ (MeasurableSpace.pi : MeasurableSpace ((Fin n → Bool) → X))
  set A : ((Fin n → Bool) → X) → ℂ := fun c =>
    ∏ ω, G (Fin.insertNth (α := fun _ => Bool) (Fin.last n) false ω) (c ω) with hAdef
  set B : ((Fin n → Bool) → X) → ℂ := fun c =>
    ∏ ω, G (Fin.insertNth (α := fun _ => Bool) (Fin.last n) true ω) (c ω) with hBdef
  have hAm : Measurable A := measurable_prod_apply fun ω => hG _
  have hBm : Measurable B := measurable_prod_apply fun ω => hG _
  have hA1 : ∀ c, ‖A c‖ ≤ 1 := fun c => norm_prod_le_one fun ω => hG1 _ _
  have hB1 : ∀ c, ‖B c‖ ≤ 1 := fun c => norm_prod_le_one fun ω => hG1 _ _
  have hAi : Integrable A ν := integrable_of_bound hAm hA1
  have h1 := integral_prod_cubeMeasure_succ Γ μ n G hG hG1
  have hD := integral_prod_cubeMeasure_succ Γ μ n (doubleLastFace G)
    (measurable_doubleLastFace hG) (norm_doubleLastFace_le hG1)
  have eA : (fun c : (Fin n → Bool) → X => ∏ ω, doubleLastFace G
      (Fin.insertNth (α := fun _ => Bool) (Fin.last n) false ω) (c ω)) = A := by
    funext c
    simp only [doubleLastFace_insertNth_false, hAdef]
  have eB : (fun c : (Fin n → Bool) → X => ∏ ω, doubleLastFace G
      (Fin.insertNth (α := fun _ => Bool) (Fin.last n) true ω) (c ω)) =
        fun c => conj (A c) := by
    funext c
    simp only [doubleLastFace_insertNth_true, hAdef, map_prod]
  rw [eA, eB] at hD
  change ∫ c, ∏ ω, doubleLastFace G ω (c ω) ∂(cubeMeasure Γ μ (n + 1) :
    Measure ((Fin (n + 1) → Bool) → X)) = ∫ c, (ν[A | invariantSigma Γ MeasurableSpace.pi]) c *
      (ν[fun c => conj (A c) | invariantSigma Γ MeasurableSpace.pi]) c ∂ν at hD
  change ∫ c, ∏ ω, G ω (c ω) ∂(cubeMeasure Γ μ (n + 1) :
    Measure ((Fin (n + 1) → Bool) → X)) = ∫ c, (ν[A | invariantSigma Γ MeasurableSpace.pi]) c *
      (ν[B | invariantSigma Γ MeasurableSpace.pi]) c ∂ν at h1
  have hconj := condExp_conj_ae_eq hm hAi
  have hD' : ∫ c, ∏ ω, doubleLastFace G ω (c ω) ∂(cubeMeasure Γ μ (n + 1) :
      Measure ((Fin (n + 1) → Bool) → X)) =
        ((∫ c, ‖(ν[A | invariantSigma Γ MeasurableSpace.pi]) c‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [hD, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hconj] with c hc
    rw [hc, Complex.mul_conj', Complex.ofReal_pow]
  have h1' : ∫ c, ∏ ω, G ω (c ω) ∂(cubeMeasure Γ μ (n + 1) :
      Measure ((Fin (n + 1) → Bool) → X)) =
        ∫ c, B c * (ν[A | invariantSigma Γ MeasurableSpace.pi]) c ∂ν := by
    rw [h1, integral_mul_condExp_eq hm hBm hB1]
    exact integral_congr_ae (ae_of_all _ fun c => mul_comm _ _)
  set a := ν[A | invariantSigma Γ MeasurableSpace.pi] with hadef
  have ha1 : ∀ᵐ c ∂ν, ‖a c‖ ≤ 1 := by
    have hn := norm_condExp_le (μ := ν) (m := invariantSigma Γ MeasurableSpace.pi) A
    have hmono := condExp_mono (m := invariantSigma Γ MeasurableSpace.pi) (μ := ν) hAi.norm
      (integrable_const (1 : ℝ)) (ae_of_all _ fun c => hA1 c)
    rw [condExp_const hm] at hmono
    filter_upwards [hn, hmono] with c h h'
    exact h.trans h'
  have ham : AEStronglyMeasurable a ν :=
    (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
  have hb : ‖∫ c, B c * a c ∂ν‖ ≤ ∫ c, ‖a c‖ ∂ν := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun c => norm_nonneg _) (Integrable.of_bound ham.norm 1 ?_) ?_)
    · filter_upwards [ha1] with c hc
      rwa [norm_norm]
    · refine ae_of_all _ fun c => ?_
      change ‖B c * a c‖ ≤ ‖a c‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hB1 c)
  rw [h1', hD', Complex.ofReal_re]
  calc ‖∫ c, B c * a c ∂ν‖ ^ 2 ≤ (∫ c, ‖a c‖ ∂ν) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ ≤ ∫ c, ‖a c‖ ^ 2 ∂ν := sq_integral_norm_le ham ha1

variable [Countable Γ]

theorem norm_integral_prod_cubeMeasure_pow_le (μ : ProbabilityMeasure X)
    [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) :
    ∀ (n : ℕ) (G : (Fin (n + 1) → Bool) → X → ℂ), (∀ ω, Measurable (G ω)) →
      (∀ ω x, ‖G ω x‖ ≤ 1) →
        ‖∫ c, ∏ ω, G ω (c ω) ∂(cubeMeasure Γ μ (n + 1) :
          Measure ((Fin (n + 1) → Bool) → X))‖ ^ 2 ^ (n + 1) ≤
            Statements.ghkPow (Γ := Γ) (μ : Measure X) (n + 1) (G fun _ => false)
  | 0, G, hG, hG1 => by
    have h := norm_sq_integral_prod_cubeMeasure_le (Γ := Γ) μ 0 G hG hG1
    rw [← re_integral_cubeMeasure_eq_ghkPow μ E hE hcover 0 (hG _) (hG1 _)]
    have e : ∀ (ω : Fin (0 + 1) → Bool) (x : X),
        doubleLastFace G ω x = (starRingEnd ℂ)^[#{i | ω i}] (G (fun _ => false) x) := by
      intro ω x
      obtain ⟨b, rfl⟩ : ∃ b, ω = fun _ => b :=
        ⟨ω 0, funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]⟩
      have hu : Function.update (fun _ : Fin (0 + 1) => b) 0 false = fun _ => false :=
        funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; simp
      cases b <;> simp [doubleLastFace, hu]
    have e2 : (2 : ℕ) ^ (0 + 1) = 2 := rfl
    rw [e2]
    simpa only [e] using h
  | n + 1, G, hG, hG1 => by
    set f := G fun _ => false with hfdef
    set k := 2 ^ (n + 1) with hk
    have hstep := norm_sq_integral_prod_cubeMeasure_le (Γ := Γ) μ (n + 1) G hG hG1
    set D := ∫ c, ∏ ω, doubleLastFace G ω (c ω)
      ∂(cubeMeasure Γ μ (n + 1 + 1) : Measure ((Fin (n + 1 + 1) → Bool) → X)) with hDdef
    have hD0 : 0 ≤ D.re := (sq_nonneg _).trans hstep
    have hlim := tendsto_integral_prod_cubeMeasure_succ μ E hE hcover (s := n + 1)
      (doubleLastFace G) (measurable_doubleLastFace hG) (norm_doubleLastFace_le hG1)
    set Gh : Γ → (Fin (n + 1) → Bool) → X → ℂ := fun h ω x =>
      G (Fin.insertNth (α := fun _ => Bool) (Fin.last (n + 1)) false ω) x *
        conj (G (Fin.insertNth (α := fun _ => Bool) (Fin.last (n + 1)) false ω) (h +ᵥ x))
      with hGh
    have hGhm : ∀ h ω, Measurable (Gh h ω) := fun h ω =>
      (hG _).mul (Complex.continuous_conj.measurable.comp ((hG _).comp (measurable_const_vadd h)))
    have hGh1 : ∀ h ω x, ‖Gh h ω x‖ ≤ 1 := fun h ω x => by
      simp only [hGh, norm_mul, Complex.norm_conj]
      exact (mul_le_mul (hG1 _ _) (hG1 _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hz : Fin.insertNth (α := fun _ => Bool) (Fin.last (n + 1)) false (fun _ => false) =
        fun _ => false := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.insertNth_last']
    have hGh0 : ∀ h, Gh h (fun _ => false) = multiplicativeDerivative f h := fun h => by
      funext x
      simp only [hGh, hz, multiplicativeDerivative, hfdef]
    have hint : ∀ (N : ℕ) (h : ↥(E N)), ∫ c, (∏ ω, doubleLastFace G
        (Fin.insertNth (α := fun _ => Bool) (Fin.last (n + 1)) false ω) (c ω)) *
          ∏ ω, doubleLastFace G (Fin.insertNth (α := fun _ => Bool) (Fin.last (n + 1)) true ω)
            ((h : Γ) +ᵥ c ω) ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) =
        ∫ c, ∏ ω, Gh h ω (c ω)
          ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) := by
      intro N h
      refine integral_congr_ae (ae_of_all _ fun c => ?_)
      simp only [doubleLastFace_insertNth_false, doubleLastFace_insertNth_true, hGh]
      rw [← Finset.prod_mul_distrib]
    have hbound : ∀ N : ℕ, |(𝔼 h : ↥(E N), ∫ c, ∏ ω, Gh h ω (c ω)
        ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))).re| ^ k ≤
          𝔼 a ∈ carrierFinset (E N), Statements.ghkPow (Γ := Γ) (μ : Measure X) (n + 1)
            (multiplicativeDerivative f a) := by
      intro N
      have : Nonempty ↥(E N) := ⟨0⟩
      rw [expect_carrierFinset]
      calc |(𝔼 h : ↥(E N), ∫ c, ∏ ω, Gh h ω (c ω)
            ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))).re| ^ k
          ≤ (𝔼 h : ↥(E N), ‖∫ c, ∏ ω, Gh h ω (c ω)
            ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))‖) ^ k :=
            pow_le_pow_left₀ (abs_nonneg _)
              ((Complex.abs_re_le_norm _).trans norm_expect_le) k
        _ ≤ 𝔼 h : ↥(E N), ‖∫ c, ∏ ω, Gh h ω (c ω)
            ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))‖ ^ k :=
            B0057.pow_expect_le_expect_pow _ (fun _ => norm_nonneg _) k
        _ ≤ 𝔼 h : ↥(E N), Statements.ghkPow (Γ := Γ) (μ : Measure X) (n + 1)
            (multiplicativeDerivative f (h : Γ)) := by
            refine Finset.expect_le_expect fun h _ => ?_
            have ih := norm_integral_prod_cubeMeasure_pow_le μ E hE hcover n (Gh h)
              (hGhm h) (hGh1 h)
            rwa [hGh0] at ih
    have hl : Tendsto (fun N => |(𝔼 h : ↥(E N), ∫ c, ∏ ω, Gh h ω (c ω)
        ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X))).re| ^ k) atTop
          (𝓝 (|D.re| ^ k)) := by
      have hc : Continuous fun z : ℂ => |z.re| ^ k :=
        (Complex.continuous_re.abs).pow k
      refine (hc.tendsto D).comp ?_
      refine hlim.congr fun N => ?_
      exact Finset.expect_congr rfl fun h _ => hint N h
    have hr := tendsto_expect_ghkPow_multiplicativeDerivative E hE hcover n
      (μ := (μ : Measure X)) (hG fun _ => false) (hG1 fun _ => false)
    have hfin := le_of_tendsto_of_tendsto' hl hr hbound
    rw [abs_of_nonneg hD0] at hfin
    calc ‖∫ c, ∏ ω, G ω (c ω) ∂(cubeMeasure Γ μ (n + 1 + 1) :
          Measure ((Fin (n + 1 + 1) → Bool) → X))‖ ^ 2 ^ (n + 1 + 1)
        = (‖∫ c, ∏ ω, G ω (c ω) ∂(cubeMeasure Γ μ (n + 1 + 1) :
          Measure ((Fin (n + 1 + 1) → Bool) → X))‖ ^ 2) ^ k := by
          rw [← pow_mul, hk, ← pow_succ']
      _ ≤ D.re ^ k := pow_le_pow_left₀ (sq_nonneg _) hstep k
      _ ≤ _ := hfin

theorem integral_prod_cubeMeasure_eq_zero (μ : ProbabilityMeasure X)
    [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) (n : ℕ) (G : (Fin (n + 1) → Bool) → X → ℂ)
    (hG : ∀ ω, Measurable (G ω)) (hG1 : ∀ ω x, ‖G ω x‖ ≤ 1)
    (h0 : Statements.ghkPow (Γ := Γ) (μ : Measure X) (n + 1) (G fun _ => false) = 0) :
    ∫ c, ∏ ω, G ω (c ω) ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) = 0 := by
  have h := norm_integral_prod_cubeMeasure_pow_le μ E hE hcover n G hG hG1
  rw [h0] at h
  exact norm_eq_zero.1 ((pow_eq_zero_iff (by positivity)).1 (le_antisymm h (by positivity)))

end B0182
