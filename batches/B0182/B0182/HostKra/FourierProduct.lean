module

public import B0182.HostKra.FourierMaximal
public import B0182.HostKra.CubeFaceIndependence

@[expose] public section

namespace B0182

open MeasureTheory Filter Finset
open scoped BigOperators ComplexConjugate

section Update

variable {V X : Type*}

theorem norm_mul_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  nlinarith [norm_nonneg a, norm_nonneg b]

theorem prod_update_apply [Fintype V] [DecidableEq V] (G : V → X → ℂ) (v : V) (a : X → ℂ)
    (c : V → X) :
    ∏ ω, Function.update G v a ω (c ω) = a (c v) * ∏ ω ∈ univ.erase v, G ω (c ω) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ v), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun ω hω => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hω)]

theorem norm_update_le_one [DecidableEq V] {G : V → X → ℂ} (hG1 : ∀ ω x, ‖G ω x‖ ≤ 1) (v : V)
    {a : X → ℂ} (ha1 : ∀ x, ‖a x‖ ≤ 1) (ω : V) (x : X) : ‖Function.update G v a ω x‖ ≤ 1 := by
  by_cases hω : ω = v
  · subst hω
    rw [Function.update_self]
    exact ha1 x
  · rw [Function.update_of_ne hω]
    exact hG1 ω x

theorem measurable_update [DecidableEq V] [MeasurableSpace X] {G : V → X → ℂ}
    (hG : ∀ ω, Measurable (G ω)) (v : V) {a : X → ℂ} (ha : Measurable a) (ω : V) :
    Measurable (Function.update G v a ω) := by
  by_cases hω : ω = v
  · subst hω
    rw [Function.update_self]
    exact ha
  · rw [Function.update_of_ne hω]
    exact hG ω

theorem integrable_prod_apply [Fintype V] [MeasurableSpace X] {ν : Measure (V → X)}
    [IsFiniteMeasure ν] {G : V → X → ℂ} (hG : ∀ ω, Measurable (G ω))
    (hG1 : ∀ ω x, ‖G ω x‖ ≤ 1) : Integrable (fun c : V → X => ∏ ω, G ω (c ω)) ν :=
  Integrable.of_bound (measurable_prod_apply hG).aestronglyMeasurable 1
    (ae_of_all _ fun c => norm_prod_le_one fun ω => hG1 ω (c ω))

end Update

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

omit [Countable Γ] [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] in
theorem exists_bounded_condExp_fourierSigma (d : ℕ) {f : X → ℂ} (hf1 : ∀ x, ‖f x‖ ≤ 1) :
    ∃ P : X → ℂ, Measurable[fourierSigma Γ μ d] P ∧ (∀ x, ‖P x‖ ≤ 1) ∧
      (μ : Measure X)[f | fourierSigma Γ μ d] =ᵐ[(μ : Measure X)] P := by
  set q := (μ : Measure X)[f | fourierSigma Γ μ d] with hq
  have hqm : Measurable[fourierSigma Γ μ d] q := stronglyMeasurable_condExp.measurable
  have hb : ∀ᵐ x ∂(μ : Measure X), ‖q x‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ hf1)
  let r : ℂ → ℂ := fun z => z / ((max 1 ‖z‖ : ℝ) : ℂ)
  have hpos : ∀ z : ℂ, (0 : ℝ) < max 1 ‖z‖ := fun z => lt_max_of_lt_left one_pos
  have hr : Continuous r := continuous_id.div
    (Complex.continuous_ofReal.comp (continuous_const.max continuous_norm))
    fun z => Complex.ofReal_ne_zero.2 (hpos z).ne'
  refine ⟨fun x => r (q x), hr.measurable.comp hqm, fun x => ?_, ?_⟩
  · change ‖q x / ((max 1 ‖q x‖ : ℝ) : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hpos (q x)).le]
    exact div_le_one_of_le₀ (le_max_right _ _) (hpos (q x)).le
  · filter_upwards [hb] with x hx
    change q x = q x / ((max 1 ‖q x‖ : ℝ) : ℂ)
    rw [max_eq_left hx, Complex.ofReal_one, div_one]

include hE hcover

theorem integral_prod_cubeMeasure_eq_zero_of_vertex (n : ℕ) (G : (Fin (n + 1) → Bool) → X → ℂ)
    (hG : ∀ ω, Measurable (G ω)) (hG1 : ∀ ω x, ‖G ω x‖ ≤ 1) (v : Fin (n + 1) → Bool)
    (h0 : Statements.ghkPow (Γ := Γ) (μ : Measure X) (n + 1) (G v) = 0) :
    ∫ c, ∏ ω, G ω (c ω) ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) = 0 := by
  set ν := (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) with hν
  let e : Equiv.Perm (Fin (n + 1) → Bool) := Function.Involutive.toPerm _ (cubeXor_cubeXor v)
  have hm : Measurable fun c : (Fin (n + 1) → Bool) → X => c ∘ cubeXor v :=
    measurable_comp_cube _
  have hH : Measurable fun c : (Fin (n + 1) → Bool) → X => ∏ ω, G (cubeXor v ω) (c ω) :=
    measurable_prod_apply fun ω => hG _
  have hv : cubeXor v (fun _ => false) = v := funext fun i => by simp [cubeXor]
  calc ∫ c, ∏ ω, G ω (c ω) ∂ν
      = ∫ c, (fun c' => ∏ ω, G (cubeXor v ω) (c' ω)) (c ∘ cubeXor v) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun c => ?_)
        exact (Equiv.prod_comp e fun ω => G ω (c ω)).symm
    _ = ∫ c', ∏ ω, G (cubeXor v ω) (c' ω) ∂(ν.map fun c => c ∘ cubeXor v) :=
        (integral_map hm.aemeasurable hH.aestronglyMeasurable).symm
    _ = 0 := by
        rw [hν, map_comp_cubeXor_cubeMeasure μ E hE hcover (n + 1) v]
        exact integral_prod_cubeMeasure_eq_zero μ E hE hcover n _ (fun ω => hG _)
          (fun ω => hG1 _) (by rw [hv]; exact h0)

theorem integral_prod_update_eq_of_condExp (n : ℕ) (G : (Fin (n + 1) → Bool) → X → ℂ)
    (hG : ∀ ω, Measurable (G ω)) (hG1 : ∀ ω x, ‖G ω x‖ ≤ 1) (v : Fin (n + 1) → Bool)
    {a b g : X → ℂ} (ha : Measurable a) (ha1 : ∀ x, ‖a x‖ ≤ 1)
    (hb : Measurable[fourierSigma Γ μ n] b) (hb1 : ∀ x, ‖b x‖ ≤ 1)
    (hab : (μ : Measure X)[a | fourierSigma Γ μ n] =ᵐ[(μ : Measure X)] b)
    (hg : Measurable[fourierSigma Γ μ n] g) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ∫ c, ∏ ω, Function.update G v (fun x => a x * g x) ω (c ω)
        ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) =
      ∫ c, ∏ ω, Function.update G v (fun x => b x * g x) ω (c ω)
        ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) := by
  set ν := (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) with hν
  have hFle : fourierSigma Γ μ n ≤ mX := fourierSigma_le Γ μ n
  have hbm : Measurable b := hb.mono hFle le_rfl
  have hgm : Measurable g := hg.mono hFle le_rfl
  have hab1 : ∀ x, ‖a x * g x‖ ≤ 1 := fun x => norm_mul_le_one (ha1 x) (hg1 x)
  have hbb1 : ∀ x, ‖b x * g x‖ ≤ 1 := fun x => norm_mul_le_one (hb1 x) (hg1 x)
  set h : X → ℂ := fun x => (a x - b x) / 2 * g x with hhdef
  have hh : Measurable h := ((ha.sub hbm).div_const 2).mul hgm
  have hh1 : ∀ x, ‖h x‖ ≤ 1 := fun x => by
    refine norm_mul_le_one ?_ (hg1 x)
    rw [norm_div, Complex.norm_two, div_le_one two_pos]
    exact (norm_sub_le _ _).trans (by linarith [ha1 x, hb1 x])
  have hai : Integrable a (μ : Measure X) :=
    Integrable.of_bound ha.aestronglyMeasurable 1 (ae_of_all _ ha1)
  have hbi : Integrable b (μ : Measure X) :=
    Integrable.of_bound hbm.aestronglyMeasurable 1 (ae_of_all _ hb1)
  have hdi : Integrable (fun x => (a x - b x) / 2) (μ : Measure X) := (hai.sub hbi).div_const 2
  have hcb : (μ : Measure X)[b | fourierSigma Γ μ n] = b :=
    condExp_of_stronglyMeasurable hFle hb.stronglyMeasurable hbi
  have hcd : (μ : Measure X)[fun x => (a x - b x) / 2 | fourierSigma Γ μ n]
      =ᵐ[(μ : Measure X)] 0 := by
    have e1 := condExp_smul (μ := (μ : Measure X)) (1 / 2 : ℂ) (a - b) (fourierSigma Γ μ n)
    have e2 := condExp_sub (m := fourierSigma Γ μ n) hai hbi
    have e3 : (fun x => (a x - b x) / 2) = (1 / 2 : ℂ) • (a - b) := by
      funext x
      simp [div_eq_inv_mul]
    rw [e3]
    filter_upwards [e1, e2, hab] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, hcb, sub_self, smul_zero, Pi.zero_apply]
  have hhi : Integrable (fun x => ContinuousLinearMap.mul ℝ ℂ ((a x - b x) / 2) (g x))
      (μ : Measure X) := by
    simp only [ContinuousLinearMap.mul_apply']
    exact Integrable.of_bound hh.aestronglyMeasurable 1 (ae_of_all _ hh1)
  have hch : (μ : Measure X)[h | fourierSigma Γ μ n] =ᵐ[(μ : Measure X)] 0 := by
    have e := condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ)
      hg.stronglyMeasurable hhi hdi
    simp only [ContinuousLinearMap.mul_apply'] at e
    filter_upwards [e, hcd] with x h1 h2
    rw [hhdef, h1, h2]
    simp
  have h0 : Statements.ghkPow (Γ := Γ) (μ : Measure X) (n + 1) h = 0 :=
    ghkPow_eq_zero_of_condExp_fourierSigma μ E hE hcover n hh hh1 hch
  have hz := integral_prod_cubeMeasure_eq_zero_of_vertex μ E hE hcover n (Function.update G v h)
    (measurable_update hG v hh) (norm_update_le_one hG1 v hh1) v (by
      rw [Function.update_self]
      exact h0)
  have i1 : Integrable (fun c => ∏ ω, Function.update G v (fun x => a x * g x) ω (c ω)) ν :=
    integrable_prod_apply (measurable_update hG v (ha.mul hgm)) (norm_update_le_one hG1 v hab1)
  have i2 : Integrable (fun c => ∏ ω, Function.update G v (fun x => b x * g x) ω (c ω)) ν :=
    integrable_prod_apply (measurable_update hG v (hbm.mul hgm)) (norm_update_le_one hG1 v hbb1)
  rw [← sub_eq_zero, ← integral_sub i1 i2]
  have e : ∀ c : (Fin (n + 1) → Bool) → X,
      ∏ ω, Function.update G v (fun x => a x * g x) ω (c ω) -
        ∏ ω, Function.update G v (fun x => b x * g x) ω (c ω) =
      2 * ∏ ω, Function.update G v h ω (c ω) := fun c => by
    rw [prod_update_apply, prod_update_apply, prod_update_apply, hhdef]
    ring
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, hz, mul_zero]

theorem integral_prod_cubeMeasure_mul_eq_condExp (n : ℕ) (f P g : (Fin (n + 1) → Bool) → X → ℂ)
    (hf : ∀ ω, Measurable (f ω)) (hf1 : ∀ ω x, ‖f ω x‖ ≤ 1)
    (hP : ∀ ω, Measurable[fourierSigma Γ μ n] (P ω)) (hP1 : ∀ ω x, ‖P ω x‖ ≤ 1)
    (hfP : ∀ ω, (μ : Measure X)[f ω | fourierSigma Γ μ n] =ᵐ[(μ : Measure X)] P ω)
    (hg : ∀ ω, Measurable[fourierSigma Γ μ n] (g ω)) (hg1 : ∀ ω x, ‖g ω x‖ ≤ 1) :
    ∫ c, ∏ ω, f ω (c ω) * g ω (c ω)
        ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) =
      ∫ c, ∏ ω, P ω (c ω) * g ω (c ω)
        ∂(cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) := by
  classical
  set ν := (cubeMeasure Γ μ (n + 1) : Measure ((Fin (n + 1) → Bool) → X)) with hν
  have hFle : fourierSigma Γ μ n ≤ mX := fourierSigma_le Γ μ n
  let Q : Finset (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → X → ℂ := fun s ω x =>
    if ω ∈ s then P ω x * g ω x else f ω x * g ω x
  have hQ : ∀ s ω, Measurable (Q s ω) := fun s ω => by
    by_cases hω : ω ∈ s
    · simp only [Q, hω, ↓reduceIte]
      exact ((hP ω).mono hFle le_rfl).mul ((hg ω).mono hFle le_rfl)
    · simp only [Q, hω, ↓reduceIte]
      exact (hf ω).mul ((hg ω).mono hFle le_rfl)
  have hQ1 : ∀ s ω x, ‖Q s ω x‖ ≤ 1 := fun s ω x => by
    by_cases hω : ω ∈ s
    · simp only [Q, hω, ↓reduceIte]
      exact norm_mul_le_one (hP1 ω x) (hg1 ω x)
    · simp only [Q, hω, ↓reduceIte]
      exact norm_mul_le_one (hf1 ω x) (hg1 ω x)
  have key : ∀ s, ∫ c, ∏ ω, Q ∅ ω (c ω) ∂ν = ∫ c, ∏ ω, Q s ω (c ω) ∂ν := by
    intro s
    refine Finset.induction_on s rfl ?_
    intro v s hv ih
    have e1 : Q (insert v s) = Function.update (Q s) v (fun x => P v x * g v x) := by
      funext ω x
      by_cases hω : ω = v
      · subst hω
        simp [Q]
      · rw [Function.update_of_ne hω]
        simp [Q, hω]
    have e2 : Function.update (Q s) v (fun x => f v x * g v x) = Q s := by
      funext ω x
      by_cases hω : ω = v
      · subst hω
        simp [Q, hv]
      · rw [Function.update_of_ne hω]
    calc ∫ c, ∏ ω, Q ∅ ω (c ω) ∂ν = ∫ c, ∏ ω, Q s ω (c ω) ∂ν := ih
      _ = ∫ c, ∏ ω, Function.update (Q s) v (fun x => f v x * g v x) ω (c ω) ∂ν := by
          rw [e2]
      _ = ∫ c, ∏ ω, Function.update (Q s) v (fun x => P v x * g v x) ω (c ω) ∂ν :=
          integral_prod_update_eq_of_condExp μ E hE hcover n (Q s) (hQ s) (hQ1 s) v (hf v)
            (hf1 v) (hP v) (hP1 v) (hfP v) (hg v) (hg1 v)
      _ = ∫ c, ∏ ω, Q (insert v s) ω (c ω) ∂ν := by rw [e1]
  have h1 : (fun c : (Fin (n + 1) → Bool) → X => ∏ ω, f ω (c ω) * g ω (c ω)) =
      fun c => ∏ ω, Q ∅ ω (c ω) := by
    funext c
    simp [Q]
  have h2 : (fun c : (Fin (n + 1) → Bool) → X => ∏ ω, P ω (c ω) * g ω (c ω)) =
      fun c => ∏ ω, Q univ ω (c ω) := by
    funext c
    simp [Q]
  rw [h1, h2]
  exact key univ

end B0182
