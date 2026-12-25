module

public import B0124.Gaussian.IntegrationByParts
public import B0124.Gaussian.Bivariate
public import B0124.Interpolation.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology Finset
open scoped RealInnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem integrable_of_continuous_of_abs_le {g : F → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) : Integrable g (stdGaussian F) :=
  (integrable_const C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem hasDerivAt_inner_rotation (a b x : F) (s : ℝ) :
    HasDerivAt (fun s ↦ ⟪cos s • a + sin s • b, x⟫) ⟪-sin s • a + cos s • b, x⟫ s := by
  simp only [inner_add_left, real_inner_smul_left]
  have h := ((hasDerivAt_cos s).mul_const ⟪a, x⟫).add ((hasDerivAt_sin s).mul_const ⟪b, x⟫)
  exact h.congr_deriv (by ring)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem inner_orthonormal_pair {n : ℕ} {a b : Fin n → F} (hab : ∀ i j, ⟪a i, b j⟫ = 0)
    (hb : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0) (i j : Fin n) (α β γ κ : ℝ) :
    ⟪α • a i + β • b i, γ • a j + κ • b j⟫ =
      α * γ * ⟪a i, a j⟫ + β * κ * (if i = j then 1 else 0) := by
  have h1 : ⟪b i, a j⟫ = 0 := by rw [real_inner_comm]; exact hab j i
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hab, h1, hb]
  ring

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem norm_eq_one_of_inner_self {v : F} (h : ⟪v, v⟫ = 1) : ‖v‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  rw [← Real.sqrt_sq (norm_nonneg v), h, Real.sqrt_one]

theorem hasDerivAt_integral_prod_rotation {n : ℕ} (a b : Fin n → F) (ha : ∀ i, ‖a i‖ = 1)
    (hab : ∀ i j, ⟪a i, b j⟫ = 0) (hb : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0)
    (z : Fin n → ℝ) (ψ ψ' : Fin n → ℝ → ℝ) (hψd : ∀ i t, HasDerivAt (ψ i) (ψ' i t) t)
    (hψ'c : ∀ i, Continuous (ψ' i)) (hψ0 : ∀ i t, 0 ≤ ψ i t) (hψ1 : ∀ i t, ψ i t ≤ 1)
    {Cψ : ℝ} (hCψ0 : 0 ≤ Cψ) (hψ'b : ∀ i t, |ψ' i t| ≤ Cψ) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, ∏ i, ψ i (z i - ⟪cos s • a i + sin s • b i, x⟫) ∂stdGaussian F)
      (∑ i, ∑ j ∈ univ.erase i,
        ⟪cos s₀ • a j + sin s₀ • b j, -sin s₀ • a i + cos s₀ • b i⟫ *
          ∫ x, (∏ l ∈ (univ.erase i).erase j, ψ l (z l - ⟪cos s₀ • a l + sin s₀ • b l, x⟫)) *
            ψ' j (z j - ⟪cos s₀ • a j + sin s₀ • b j, x⟫) *
              ψ' i (z i - ⟪cos s₀ • a i + sin s₀ • b i, x⟫) ∂stdGaussian F) s₀ := by
  classical
  have hψc : ∀ i, Continuous (ψ i) := fun i ↦
    continuous_iff_continuousAt.2 fun t ↦ (hψd i t).continuousAt
  have hprod : ∀ (S : Finset (Fin n)) (y : Fin n → ℝ),
      0 ≤ ∏ j ∈ S, ψ j (y j) ∧ ∏ j ∈ S, ψ j (y j) ≤ 1 := fun S y ↦
    ⟨prod_nonneg fun j _ ↦ hψ0 j _, prod_le_one₀ (fun j _ ↦ hψ0 j _) fun j _ ↦ hψ1 j _⟩
  set w : Fin n → ℝ → F := fun i s ↦ cos s • a i + sin s • b i with hwdef
  set w' : Fin n → ℝ → F := fun i s ↦ -sin s • a i + cos s • b i with hw'def
  have haa : ∀ i, ⟪a i, a i⟫ = 1 := fun i ↦ by rw [real_inner_self_eq_norm_sq, ha i, one_pow]
  have hw1 : ∀ i s, ‖w i s‖ = 1 := fun i s ↦ by
    refine norm_eq_one_of_inner_self ?_
    rw [inner_orthonormal_pair hab hb, haa, ite_eq_left rfl]
    nlinarith [sin_sq_add_cos_sq s]
  have hw'1 : ∀ i s, ‖w' i s‖ = 1 := fun i s ↦ by
    refine norm_eq_one_of_inner_self ?_
    rw [inner_orthonormal_pair hab hb, haa, ite_eq_left rfl]
    nlinarith [sin_sq_add_cos_sq s]
  have hww' : ∀ i s, ⟪w i s, w' i s⟫ = 0 := fun i s ↦ by
    rw [inner_orthonormal_pair hab hb, haa, ite_eq_left rfl]
    ring
  have hww'j : ∀ i j s, j ≠ i → ⟪w j s, w' i s⟫ = -(sin s * cos s) * ⟪a j, a i⟫ :=
    fun i j s hji ↦ by
      rw [inner_orthonormal_pair hab hb, ite_eq_right hji]
      ring
  have hwwj : ∀ i j s, i ≠ j → ⟪w i s, w j s⟫ = cos s ^ 2 * ⟪a i, a j⟫ := fun i j s hij ↦ by
    rw [inner_orthonormal_pair hab hb, ite_eq_right hij]
    ring
  have hwd : ∀ i x s, HasDerivAt (fun s ↦ ⟪w i s, x⟫) ⟪w' i s, x⟫ s := fun i x s ↦
    hasDerivAt_inner_rotation (a i) (b i) x s
  have hinner_le : ∀ i s x, |⟪w' i s, x⟫| ≤ ‖x‖ := fun i s x ↦ by
    have := abs_real_inner_le_norm (w' i s) x
    rwa [hw'1, one_mul] at this
  set Ψ : ℝ → F → ℝ := fun s x ↦ ∏ i, ψ i (z i - ⟪w i s, x⟫) with hΨdef
  set f : ℝ → ℝ := fun s ↦ ∫ x, Ψ s x ∂stdGaussian F with hfdef
  set Dt : ℝ → Fin n → F → ℝ := fun s i x ↦
    (∏ j ∈ univ.erase i, ψ j (z j - ⟪w j s, x⟫)) * (ψ' i (z i - ⟪w i s, x⟫) * -⟪w' i s, x⟫)
    with hDtdef
  have hcin : ∀ (v : F) (c : ℝ), Continuous fun x : F ↦ c - ⟪v, x⟫ := fun v c ↦
    continuous_const.sub (continuous_const.inner continuous_id)
  have hΨc : ∀ s, Continuous (Ψ s) := fun s ↦
    continuous_finsetProd _ fun i _ ↦ (hψc i).comp (hcin _ _)
  have hDtc : ∀ s i, Continuous (Dt s i) := fun s i ↦
    (continuous_finsetProd _ fun j _ ↦ (hψc j).comp (hcin _ _)).mul
      (((hψ'c i).comp (hcin _ _)).mul (continuous_const.inner continuous_id).neg)
  have hDtb : ∀ s i x, |Dt s i x| ≤ Cψ * ‖x‖ := fun s i x ↦ by
    simp only [Dt]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (hprod _ _).1]
    have h1 := (hprod (univ.erase i) (fun j ↦ z j - ⟪w j s, x⟫)).2
    have h2 := hψ'b i (z i - ⟪w i s, x⟫)
    have h3 := hinner_le i s x
    calc (∏ j ∈ univ.erase i, ψ j (z j - ⟪w j s, x⟫)) * (|ψ' i (z i - ⟪w i s, x⟫)| *
          |⟪w' i s, x⟫|) ≤ 1 * (Cψ * ‖x‖) := by
          refine mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) hCψ0) ?_ zero_le_one
          exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
      _ = Cψ * ‖x‖ := one_mul _
  have hDti : ∀ s i, Integrable (Dt s i) (stdGaussian F) := fun s i ↦
    (integrable_norm_stdGaussian.const_mul Cψ).mono' (hDtc s i).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hDtb s i x)
  have hfd : ∀ s, HasDerivAt f (∫ x, ∑ i, Dt s i x ∂stdGaussian F) s := by
    intro s
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussian F)
      (F := Ψ) (F' := fun s x ↦ ∑ i, Dt s i x) (x₀ := s) (bound := fun x ↦ n * (Cψ * ‖x‖))
      univ_mem (Eventually.of_forall fun s ↦ (hΨc s).aestronglyMeasurable)
      (integrable_of_continuous_of_abs_le (hΨc s) (C := 1) fun x ↦ by
        rw [abs_of_nonneg (hprod _ _).1]
        exact (hprod _ _).2)
      (continuous_finsetSum _ fun i _ ↦ hDtc s i).aestronglyMeasurable
      (ae_of_all _ fun x t _ ↦ ?_) ((integrable_norm_stdGaussian.const_mul Cψ).const_mul _)
      (ae_of_all _ fun x t _ ↦ ?_)).2
    · rw [Real.norm_eq_abs]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |Dt t i x| ≤ ∑ _i : Fin n, Cψ * ‖x‖ := sum_le_sum fun i _ ↦ hDtb t i x
        _ = n * (Cψ * ‖x‖) := by simp
    · have h := HasDerivAt.fun_finsetProd (u := univ)
        (f := fun i s ↦ ψ i (z i - ⟪w i s, x⟫))
        (f' := fun i ↦ ψ' i (z i - ⟪w i t, x⟫) * -⟪w' i t, x⟫) (x := t)
        fun i _ ↦ (hψd i _).comp t ((hwd i x t).const_sub (z i))
      refine h.congr_deriv ?_
      simp only [smul_eq_mul, Dt]
  have hA : ∀ s i, ∫ x, Dt s i x ∂stdGaussian F =
      -∫ x, (∑ j ∈ univ.erase i, (∏ l ∈ (univ.erase i).erase j, ψ l (z l - ⟪w l s, x⟫)) *
        (ψ' j (z j - ⟪w j s, x⟫) * -⟪w j s, w' i s⟫)) * ψ' i (z i - ⟪w i s, x⟫)
          ∂stdGaussian F := by
    intro s i
    set v := w' i s
    set A : F → ℝ := fun x ↦
      (∏ j ∈ univ.erase i, ψ j (z j - ⟪w j s, x⟫)) * ψ' i (z i - ⟪w i s, x⟫) with hAdef
    set A' : F → ℝ := fun x ↦ (∑ j ∈ univ.erase i,
      (∏ l ∈ (univ.erase i).erase j, ψ l (z l - ⟪w l s, x⟫)) *
        (ψ' j (z j - ⟪w j s, x⟫) * -⟪w j s, v⟫)) * ψ' i (z i - ⟪w i s, x⟫) with hA'def
    have hAc : Continuous A :=
      (continuous_finsetProd _ fun j _ ↦ (hψc j).comp (hcin _ _)).mul
        ((hψ'c i).comp (hcin _ _))
    have hA'c : Continuous A' :=
      (continuous_finsetSum _ fun j _ ↦
        (continuous_finsetProd _ fun l _ ↦ (hψc l).comp (hcin _ _)).mul
          (((hψ'c j).comp (hcin _ _)).mul continuous_const)).mul ((hψ'c i).comp (hcin _ _))
    have hAb : ∀ x, |A x| ≤ n * Cψ * Cψ + Cψ := fun x ↦ by
      simp only [A]
      rw [abs_mul, abs_of_nonneg (hprod _ _).1]
      have h1 := (hprod (univ.erase i) (fun j ↦ z j - ⟪w j s, x⟫)).2
      have h2 := hψ'b i (z i - ⟪w i s, x⟫)
      have h3 : 0 ≤ (n : ℝ) * Cψ * Cψ := by positivity
      nlinarith [abs_nonneg (ψ' i (z i - ⟪w i s, x⟫)), (hprod (univ.erase i)
        (fun j ↦ z j - ⟪w j s, x⟫)).1]
    have hA'b : ∀ x, |A' x| ≤ n * Cψ * Cψ + Cψ := fun x ↦ by
      simp only [A']
      rw [abs_mul]
      have hs : |∑ j ∈ univ.erase i, (∏ l ∈ (univ.erase i).erase j, ψ l (z l - ⟪w l s, x⟫)) *
          (ψ' j (z j - ⟪w j s, x⟫) * -⟪w j s, v⟫)| ≤ n * Cψ := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ j ∈ univ.erase i, |(∏ l ∈ (univ.erase i).erase j,
            ψ l (z l - ⟪w l s, x⟫)) * (ψ' j (z j - ⟪w j s, x⟫) * -⟪w j s, v⟫)| ≤ Cψ := by
          intro j _
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (hprod _ _).1]
          have h1 := (hprod ((univ.erase i).erase j) (fun l ↦ z l - ⟪w l s, x⟫)).2
          have h2 := hψ'b j (z j - ⟪w j s, x⟫)
          have h3 : |⟪w j s, v⟫| ≤ 1 := by
            have := abs_real_inner_le_norm (w j s) v
            rwa [hw1, hw'1, one_mul] at this
          have h4 : |ψ' j (z j - ⟪w j s, x⟫)| * |⟪w j s, v⟫| ≤ Cψ := by
            nlinarith [abs_nonneg (ψ' j (z j - ⟪w j s, x⟫)), abs_nonneg ⟪w j s, v⟫]
          nlinarith [(hprod ((univ.erase i).erase j) (fun l ↦ z l - ⟪w l s, x⟫)).1,
            mul_nonneg (abs_nonneg (ψ' j (z j - ⟪w j s, x⟫))) (abs_nonneg ⟪w j s, v⟫)]
        calc ∑ j ∈ univ.erase i, |(∏ l ∈ (univ.erase i).erase j, ψ l (z l - ⟪w l s, x⟫)) *
              (ψ' j (z j - ⟪w j s, x⟫) * -⟪w j s, v⟫)| ≤ ∑ _j ∈ univ.erase i, Cψ :=
              sum_le_sum hterm
          _ ≤ ∑ _j : Fin n, Cψ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
              fun _ _ _ ↦ hCψ0
          _ = n * Cψ := by simp
      have h2 := hψ'b i (z i - ⟪w i s, x⟫)
      have h3 : 0 ≤ (n : ℝ) * Cψ := by positivity
      nlinarith [abs_nonneg (ψ' i (z i - ⟪w i s, x⟫)), abs_nonneg (∑ j ∈ univ.erase i,
        (∏ l ∈ (univ.erase i).erase j, ψ l (z l - ⟪w l s, x⟫)) *
          (ψ' j (z j - ⟪w j s, x⟫) * -⟪w j s, v⟫))]
    have hAd : ∀ x, HasDerivAt (fun τ : ℝ ↦ A (x + τ • v)) (A' x) 0 := by
      intro x
      have hlin : ∀ (j : Fin n), HasDerivAt (fun τ : ℝ ↦ z j - ⟪w j s, x + τ • v⟫)
          (-⟪w j s, v⟫) 0 := by
        intro j
        have he : (fun τ : ℝ ↦ z j - ⟪w j s, x + τ • v⟫) =
            fun τ ↦ (z j - ⟪w j s, x⟫) - τ * ⟪w j s, v⟫ := by
          ext τ
          rw [inner_add_right, real_inner_smul_right]
          ring
        rw [he]
        have := ((hasDerivAt_id (0 : ℝ)).mul_const ⟪w j s, v⟫).const_sub (z j - ⟪w j s, x⟫)
        exact this.congr_deriv (by simp)
      have hP := HasDerivAt.fun_finsetProd (u := univ.erase i)
        (f := fun j τ ↦ ψ j (z j - ⟪w j s, x + τ • v⟫))
        (f' := fun j ↦ ψ' j (z j - ⟪w j s, x⟫) * -⟪w j s, v⟫) (x := 0)
        fun j _ ↦ (hψd j _).comp_of_eq 0 (hlin j) (by simp)
      have hfun : (fun τ : ℝ ↦ A (x + τ • v)) =
          fun τ ↦ (∏ j ∈ univ.erase i, ψ j (z j - ⟪w j s, x + τ • v⟫)) *
            ψ' i (z i - ⟪w i s, x⟫) := by
        ext τ
        simp only [A]
        rw [inner_add_right (w i s) x, real_inner_smul_right, hww', mul_zero, add_zero]
      rw [hfun]
      refine (hP.mul_const _).congr_deriv ?_
      simp only [A', smul_eq_mul, zero_smul, add_zero]
    have hst := integral_inner_mul_eq_integral v hAc hA'c hAb hA'b hAd
    have hD : ∀ x, Dt s i x = -(⟪v, x⟫ * A x) := fun x ↦ by
      simp only [Dt, A, v]
      ring
    simp only [hD, integral_neg, hst, A', v]
  set E : ℝ → Fin n → Fin n → F → ℝ := fun s i j x ↦
    (∏ l ∈ (univ.erase i).erase j, ψ l (z l - ⟪w l s, x⟫)) * ψ' j (z j - ⟪w j s, x⟫) *
      ψ' i (z i - ⟪w i s, x⟫) with hEdef
  have hEc : ∀ s i j, Continuous (E s i j) := fun s i j ↦
    ((continuous_finsetProd _ fun l _ ↦ (hψc l).comp (hcin _ _)).mul
      ((hψ'c j).comp (hcin _ _))).mul ((hψ'c i).comp (hcin _ _))
  have hEb : ∀ s i j x, |E s i j x| ≤ Cψ * Cψ := fun s i j x ↦ by
    simp only [E]
    rw [abs_mul, abs_mul, abs_of_nonneg (hprod _ _).1]
    have h1 := (hprod ((univ.erase i).erase j) (fun l ↦ z l - ⟪w l s, x⟫)).2
    have h2 := hψ'b j (z j - ⟪w j s, x⟫)
    have h3 := hψ'b i (z i - ⟪w i s, x⟫)
    calc (∏ l ∈ (univ.erase i).erase j, ψ l (z l - ⟪w l s, x⟫)) *
          |ψ' j (z j - ⟪w j s, x⟫)| * |ψ' i (z i - ⟪w i s, x⟫)| ≤ 1 * Cψ * Cψ := by
          refine mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) h3 (abs_nonneg _) ?_
          rw [one_mul]; exact hCψ0
      _ = Cψ * Cψ := by ring
  have hEi : ∀ s i j, Integrable (E s i j) (stdGaussian F) := fun s i j ↦
    integrable_of_continuous_of_abs_le (hEc s i j) (hEb s i j)
  have hDtE : ∀ s i, ∫ x, Dt s i x ∂stdGaussian F =
      ∑ j ∈ univ.erase i, ⟪w j s, w' i s⟫ * ∫ x, E s i j x ∂stdGaussian F := by
    intro s i
    rw [hA s i, ← integral_neg]
    have hpt : ∀ x, -((∑ j ∈ univ.erase i, (∏ l ∈ (univ.erase i).erase j,
        ψ l (z l - ⟪w l s, x⟫)) * (ψ' j (z j - ⟪w j s, x⟫) * -⟪w j s, w' i s⟫)) *
          ψ' i (z i - ⟪w i s, x⟫)) = ∑ j ∈ univ.erase i, ⟪w j s, w' i s⟫ * E s i j x := by
      intro x
      rw [sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [E]
      ring
    simp only [hpt]
    rw [integral_finsetSum _ fun j _ ↦ (hEi s i j).const_mul _]
    simp only [integral_const_mul]
  refine (hfd s₀).congr_deriv ?_
  rw [integral_finsetSum _ fun i _ ↦ hDti s₀ i]
  exact sum_congr rfl fun i _ ↦ hDtE s₀ i

theorem integral_prod_smoothTransition_le {n : ℕ} (v : Fin n → F) (z δ : Fin n → ℝ)
    (hδ : ∀ i, 0 < δ i) :
    ∫ x, ∏ i, smoothTransition ((z i - ⟪v i, x⟫) / δ i) ∂stdGaussian F ≤
      (stdGaussian F).real {x | ∀ i, ⟪v i, x⟫ < z i} := by
  classical
  have hmeas : MeasurableSet {x : F | ∀ i, ⟪v i, x⟫ < z i} := by
    have : {x : F | ∀ i, ⟪v i, x⟫ < z i} = ⋂ i, {x | ⟪v i, x⟫ < z i} := by
      ext x
      simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (by fun_prop) measurable_const
  have hc : Continuous fun x : F ↦ ∏ i, smoothTransition ((z i - ⟪v i, x⟫) / δ i) :=
    continuous_finsetProd _ fun i _ ↦ smoothTransition.continuous.comp
      ((continuous_const.sub (continuous_const.inner continuous_id)).div_const _)
  have hb : ∀ x : F, 0 ≤ ∏ i, smoothTransition ((z i - ⟪v i, x⟫) / δ i) ∧
      ∏ i, smoothTransition ((z i - ⟪v i, x⟫) / δ i) ≤ 1 := fun x ↦
    ⟨prod_nonneg fun i _ ↦ smoothTransition.nonneg _,
      prod_le_one₀ (fun i _ ↦ smoothTransition.nonneg _) fun i _ ↦ smoothTransition.le_one _⟩
  rw [← integral_indicator_one hmeas]
  refine integral_mono (integrable_of_continuous_of_abs_le hc (C := 1) fun x ↦ by
    rw [abs_of_nonneg (hb x).1]; exact (hb x).2) ((integrable_const 1).indicator hmeas)
    fun x ↦ ?_
  by_cases hx : x ∈ {x : F | ∀ i, ⟪v i, x⟫ < z i}
  · rw [Set.indicator_of_mem hx]
    exact (hb x).2
  · simp only [Set.indicator_apply, hx]
    simp only [Set.mem_ofPred, not_forall, not_lt] at hx
    obtain ⟨i, hi⟩ := hx
    refine le_of_eq (prod_eq_zero (mem_univ i) ?_)
    exact smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (hδ i).le)

theorem le_integral_prod_smoothTransition {n : ℕ} (v : Fin n → F) (z δ : Fin n → ℝ)
    (hδ : ∀ i, 0 < δ i) :
    (stdGaussian F).real {x | ∀ i, ⟪v i, x⟫ ≤ z i - δ i} ≤
      ∫ x, ∏ i, smoothTransition ((z i - ⟪v i, x⟫) / δ i) ∂stdGaussian F := by
  classical
  have hmeas : MeasurableSet {x : F | ∀ i, ⟪v i, x⟫ ≤ z i - δ i} := by
    have : {x : F | ∀ i, ⟪v i, x⟫ ≤ z i - δ i} = ⋂ i, {x | ⟪v i, x⟫ ≤ z i - δ i} := by
      ext x
      simp
    rw [this]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  have hc : Continuous fun x : F ↦ ∏ i, smoothTransition ((z i - ⟪v i, x⟫) / δ i) :=
    continuous_finsetProd _ fun i _ ↦ smoothTransition.continuous.comp
      ((continuous_const.sub (continuous_const.inner continuous_id)).div_const _)
  have hb : ∀ x : F, 0 ≤ ∏ i, smoothTransition ((z i - ⟪v i, x⟫) / δ i) ∧
      ∏ i, smoothTransition ((z i - ⟪v i, x⟫) / δ i) ≤ 1 := fun x ↦
    ⟨prod_nonneg fun i _ ↦ smoothTransition.nonneg _,
      prod_le_one₀ (fun i _ ↦ smoothTransition.nonneg _) fun i _ ↦ smoothTransition.le_one _⟩
  rw [← integral_indicator_one hmeas]
  refine integral_mono ((integrable_const 1).indicator hmeas)
    (integrable_of_continuous_of_abs_le hc (C := 1) fun x ↦ by
      rw [abs_of_nonneg (hb x).1]; exact (hb x).2) fun x ↦ ?_
  by_cases hx : x ∈ {x : F | ∀ i, ⟪v i, x⟫ ≤ z i - δ i}
  · rw [Set.indicator_of_mem hx]
    refine le_of_eq (prod_eq_one fun i _ ↦ ?_).symm
    refine smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (hδ i), one_mul]
    have := hx i
    linarith
  · simp only [Set.indicator_apply, hx]
    exact (hb x).1

theorem integral_deriv_smoothTransition_mul_le {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (huv : ⟪u, v⟫ = -r) {z₁ z₂ η : ℝ} (hz₁ : 2 ≤ z₁)
    (hz₂ : 2 ≤ z₂) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∫ x, deriv smoothTransition ((z₁ - ⟪u, x⟫) / (η / z₁)) / (η / z₁) *
        (deriv smoothTransition ((z₂ - ⟪v, x⟫) / (η / z₂)) / (η / z₂)) ∂stdGaussian F ≤
      16 * exp 1 * (gaussianTail z₁ * gaussianTail z₂) / r := by
  obtain ⟨CS, hCS0, hCS⟩ := exists_bound_deriv_smoothTransition
  have hδ : ∀ z : ℝ, 2 ≤ z → 0 < η / z ∧ η / z ≤ 1 / 2 := fun z hz ↦ by
    refine ⟨div_pos hη0 (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]
    linarith
  set ψ₁ : ℝ → ℝ := fun t ↦ deriv smoothTransition ((z₁ - t) / (η / z₁)) / (η / z₁)
  set ψ₂ : ℝ → ℝ := fun t ↦ deriv smoothTransition ((z₂ - t) / (η / z₂)) / (η / z₂)
  have hc : ∀ z : ℝ, Continuous fun t : ℝ ↦ deriv smoothTransition ((z - t) / (η / z)) /
      (η / z) := fun z ↦ (continuous_deriv_smoothTransition.comp
        ((continuous_const.sub continuous_id).div_const _)).div_const _
  have hnn : ∀ z t : ℝ, 2 ≤ z → 0 ≤ deriv smoothTransition ((z - t) / (η / z)) / (η / z) :=
    fun z t hz ↦ div_nonneg (deriv_smoothTransition_nonneg _) (hδ z hz).1.le
  have hbd : ∀ z t : ℝ, 2 ≤ z →
      |deriv smoothTransition ((z - t) / (η / z)) / (η / z)| ≤ CS / (η / z) := fun z t hz ↦ by
    rw [abs_div, abs_of_pos (hδ z hz).1]
    exact div_le_div_of_nonneg_right (hCS _) (hδ z hz).1.le
  have hsupp : ∀ z t : ℝ, 2 ≤ z → t ∉ Icc (z - η / z) z →
      deriv smoothTransition ((z - t) / (η / z)) / (η / z) = 0 := fun z t hz ht ↦ by
    rw [deriv_smoothTransition_eq_zero, zero_div]
    rintro ⟨h0, h1⟩
    rw [le_div_iff₀ (hδ z hz).1, zero_mul] at h0
    rw [div_le_one (hδ z hz).1] at h1
    exact ht ⟨by linarith, by linarith⟩
  have hfg := integral_mul_comp_inner_inner hu hv (hc z₁) (hc z₂)
    (C := CS / (η / z₁) + CS / (η / z₂))
    (fun t ↦ (hbd z₁ t hz₁).trans (le_add_of_nonneg_right
      (div_nonneg hCS0 (hδ z₂ hz₂).1.le)))
    (fun t ↦ (hbd z₂ t hz₂).trans (le_add_of_nonneg_left
      (div_nonneg hCS0 (hδ z₁ hz₁).1.le)))
  rw [huv] at hfg
  have hσ : 0 < √(1 - (-r) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hT₁ : 0 ≤ gaussianTail z₁ := gaussianTail_nonneg _
  have hT₂ : 0 ≤ gaussianTail z₂ := gaussianTail_nonneg _
  have he4 : (0 : ℝ) ≤ 4 * exp 1 := by positivity
  set M := 16 * exp 1 * (gaussianTail z₁ * gaussianTail z₂) / r with hM
  have hMb : ∀ t ∈ Icc (z₁ - η / z₁) z₁, ∀ y ∈ Icc (z₂ - η / z₂) z₂,
      phi t * (phi ((y - -r * t) / √(1 - (-r) ^ 2)) / √(1 - (-r) ^ 2)) ≤ M := by
    intro t ht y hy
    have ht0 : 0 < t := by linarith [ht.1, (hδ z₁ hz₁).2]
    have hy0 : 0 < y := by linarith [hy.1, (hδ z₂ hz₂).2]
    have hk := mul_phi_mul_phi_le hr0 hr1 ht0 hy0
    have e1 : (y - -r * t) = y + r * t := by ring
    have e2 : (1 - (-r) ^ 2) = 1 - r ^ 2 := by ring
    rw [e1, e2]
    have hti := phi_div_le_of_mem hz₁ hη0.le hη1 ht
    have hyj := phi_div_le_of_mem hz₂ hη0.le hη1 hy
    have hpy : 0 ≤ phi y / y := div_nonneg (phi_nonneg y) hy0.le
    have hprod2 : phi t / t * (phi y / y) * exp (-1) ≤
        4 * exp 1 * gaussianTail z₁ * (4 * exp 1 * gaussianTail z₂) * exp (-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hti hyj hpy (mul_nonneg he4 hT₁))
        (exp_pos _).le
    have he : 4 * exp 1 * gaussianTail z₁ * (4 * exp 1 * gaussianTail z₂) *
        exp (-1) = 16 * exp 1 * (gaussianTail z₁ * gaussianTail z₂) := by
      have : exp 1 * exp (-1) = 1 := by rw [← exp_add]; norm_num
      linear_combination (16 * exp 1 * (gaussianTail z₁ * gaussianTail z₂)) * this
    rw [hM, le_div_iff₀ hr0, mul_comm]
    exact hk.trans (hprod2.trans he.le)
  have hbound := integral_mul_integral_comp_le (hc z₁) (hc z₂) (fun t ↦ hnn z₁ t hz₁)
    (fun t ↦ hnn z₂ t hz₂) (fun t ht ↦ hsupp z₁ t hz₁ ht) (fun t ht ↦ hsupp z₂ t hz₂ ht)
    (c := -r) (M := M) hσ hMb
  rw [hfg]
  calc _ ≤ M * ((∫ t, deriv smoothTransition ((z₁ - t) / (η / z₁)) / (η / z₁)) *
        ∫ y, deriv smoothTransition ((z₂ - y) / (η / z₂)) / (η / z₂)) := hbound
    _ = M := by
        rw [integral_deriv_smoothTransition_comp (hδ z₁ hz₁).1,
          integral_deriv_smoothTransition_comp (hδ z₂ hz₂).1]
        ring

theorem measureReal_forall_inner_le_sub_le_measureReal_forall_inner_lt {n : ℕ} (a b : Fin n → F)
    (ha : ∀ i, ‖a i‖ = 1) (hab : ∀ i j, ⟪a i, b j⟫ = 0)
    (hb : ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else 0)
    (z : Fin n → ℝ) (hz : ∀ i, 2 ≤ z i) {η s₁ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hs0 : 0 < s₁) (hs1 : s₁ ≤ 1) :
    (stdGaussian F).real {x | ∀ i, ⟪cos s₁ • a i + sin s₁ • b i, x⟫ ≤ z i - η / z i} -
        32 * exp 1 * s₁ ^ 2 * (∑ i, gaussianTail (z i)) ^ 2 ≤
      (stdGaussian F).real {x | ∀ i, ⟪a i, x⟫ < z i} := by
  classical
  obtain ⟨CS, hCS0, hCS⟩ := exists_bound_deriv_smoothTransition
  set δ : Fin n → ℝ := fun i ↦ η / z i with hδdef
  have hz0 : ∀ i, 0 < z i := fun i ↦ by linarith [hz i]
  have hδ : ∀ i, 0 < δ i := fun i ↦ div_pos hη0 (hz0 i)
  set ψ : Fin n → ℝ → ℝ := fun i t ↦ smoothTransition (t / δ i) with hψdef
  set ψ' : Fin n → ℝ → ℝ := fun i t ↦ deriv smoothTransition (t / δ i) / δ i with hψ'def
  set Cψ : ℝ := 1 + ∑ j, CS / δ j with hCψ
  have hCψ0 : 0 ≤ Cψ := by
    have : 0 ≤ ∑ j, CS / δ j := sum_nonneg fun j _ ↦ div_nonneg hCS0 (hδ j).le
    linarith
  have hψd : ∀ i t, HasDerivAt (ψ i) (ψ' i t) t := fun i t ↦ by
    have h1 := ((differentiable_smoothTransition (t / δ i)).hasDerivAt).comp t
      ((hasDerivAt_id t).div_const (δ i))
    exact h1.congr_deriv (by simp only [ψ']; ring)
  have hψc : ∀ i, Continuous (ψ i) := fun i ↦
    smoothTransition.continuous.comp (continuous_id.div_const _)
  have hψ'c : ∀ i, Continuous (ψ' i) := fun i ↦
    (continuous_deriv_smoothTransition.comp (continuous_id.div_const _)).div_const _
  have hψ0 : ∀ i t, 0 ≤ ψ i t := fun i t ↦ smoothTransition.nonneg _
  have hψ1 : ∀ i t, ψ i t ≤ 1 := fun i t ↦ smoothTransition.le_one _
  have hψ'0 : ∀ i t, 0 ≤ ψ' i t := fun i t ↦
    div_nonneg (deriv_smoothTransition_nonneg _) (hδ i).le
  have hψ'b : ∀ i t, |ψ' i t| ≤ Cψ := fun i t ↦ by
    rw [abs_of_nonneg (hψ'0 i t)]
    have h1 : ψ' i t ≤ CS / δ i :=
      div_le_div_of_nonneg_right ((le_abs_self _).trans (hCS _)) (hδ i).le
    have h2 : CS / δ i ≤ ∑ j, CS / δ j :=
      single_le_sum (f := fun j ↦ CS / δ j) (fun j _ ↦ div_nonneg hCS0 (hδ j).le) (mem_univ i)
    linarith
  have hψc : ∀ i, Continuous (ψ i) := fun i ↦
    continuous_iff_continuousAt.2 fun t ↦ (hψd i t).continuousAt
  have hcin : ∀ (v : F) (c : ℝ), Continuous fun x : F ↦ c - ⟪v, x⟫ := fun v c ↦
    continuous_const.sub (continuous_const.inner continuous_id)
  set f : ℝ → ℝ := fun s ↦
    ∫ x, ∏ i, ψ i (z i - ⟪cos s • a i + sin s • b i, x⟫) ∂stdGaussian F with hfdef
  have hfd := fun s ↦ hasDerivAt_integral_prod_rotation a b ha hab hb z ψ ψ' hψd hψ'c hψ0 hψ1
    hCψ0 hψ'b (F := F) s
  set Λ : ℝ := ∑ i, gaussianTail (z i) with hΛ
  have haa : ∀ i, ⟪a i, a i⟫ = 1 := fun i ↦ by rw [real_inner_self_eq_norm_sq, ha i, one_pow]
  have hsc : ∀ s ∈ Ioo 0 s₁, 0 < sin s ∧ 1 / 2 ≤ cos s ∧ sin s / cos s ≤ 2 * s₁ ∧
      cos s ^ 2 < 1 := by
    intro s hs
    have hs1' : s < 1 := lt_of_lt_of_le hs.2 hs1
    have hsin : 0 < sin s := sin_pos_of_pos_of_lt_pi hs.1 (by linarith [two_le_pi])
    have hcos : 1 / 2 ≤ cos s := by
      have := one_sub_sq_div_two_le_cos (x := s)
      nlinarith [hs.1]
    refine ⟨hsin, hcos, ?_, ?_⟩
    · rw [div_le_iff₀ (by linarith)]
      have := sin_le hs.1.le
      nlinarith [hs.2]
    · nlinarith [sin_sq_add_cos_sq s]
  have hterm : ∀ s ∈ Ioo 0 s₁, ∀ i j, j ≠ i →
      ⟪cos s • a j + sin s • b j, -sin s • a i + cos s • b i⟫ *
        ∫ x, (∏ l ∈ (univ.erase i).erase j, ψ l (z l - ⟪cos s • a l + sin s • b l, x⟫)) *
          ψ' j (z j - ⟪cos s • a j + sin s • b j, x⟫) *
            ψ' i (z i - ⟪cos s • a i + sin s • b i, x⟫) ∂stdGaussian F ≤
        32 * exp 1 * s₁ * (gaussianTail (z i) * gaussianTail (z j)) := by
    intro s hs i j hji
    obtain ⟨hsin, hcos, hratio, hcos2⟩ := hsc s hs
    have hcos0 : 0 < cos s := by linarith
    have hij : i ≠ j := fun h ↦ hji h.symm
    set wi := cos s • a i + sin s • b i
    set wj := cos s • a j + sin s • b j
    have hTi : 0 ≤ gaussianTail (z i) := gaussianTail_nonneg _
    have hTj : 0 ≤ gaussianTail (z j) := gaussianTail_nonneg _
    have hB : 0 ≤ 32 * exp 1 * s₁ * (gaussianTail (z i) * gaussianTail (z j)) :=
      mul_nonneg (mul_nonneg (by positivity) hs0.le) (mul_nonneg hTi hTj)
    have hEc : Continuous fun x ↦ (∏ l ∈ (univ.erase i).erase j, ψ l (z l -
        ⟪cos s • a l + sin s • b l, x⟫)) * ψ' j (z j - ⟪wj, x⟫) * ψ' i (z i - ⟪wi, x⟫) :=
      ((continuous_finsetProd _ fun l _ ↦ (hψc l).comp (hcin _ _)).mul
        ((hψ'c j).comp (hcin _ _))).mul ((hψ'c i).comp (hcin _ _))
    have hP0 : ∀ x, 0 ≤ ∏ l ∈ (univ.erase i).erase j, ψ l (z l - ⟪cos s • a l + sin s • b l, x⟫) :=
      fun x ↦ prod_nonneg fun l _ ↦ hψ0 l _
    have hP1 : ∀ x, ∏ l ∈ (univ.erase i).erase j, ψ l (z l - ⟪cos s • a l + sin s • b l, x⟫) ≤ 1 :=
      fun x ↦ prod_le_one₀ (fun l _ ↦ hψ0 l _) fun l _ ↦ hψ1 l _
    have hE0 : ∀ x, 0 ≤ (∏ l ∈ (univ.erase i).erase j, ψ l (z l -
        ⟪cos s • a l + sin s • b l, x⟫)) * ψ' j (z j - ⟪wj, x⟫) * ψ' i (z i - ⟪wi, x⟫) :=
      fun x ↦ mul_nonneg (mul_nonneg (hP0 x) (hψ'0 _ _)) (hψ'0 _ _)
    have hEi : Integrable (fun x ↦ (∏ l ∈ (univ.erase i).erase j, ψ l (z l -
        ⟪cos s • a l + sin s • b l, x⟫)) * ψ' j (z j - ⟪wj, x⟫) * ψ' i (z i - ⟪wi, x⟫))
        (stdGaussian F) := by
      refine integrable_of_continuous_of_abs_le hEc (C := Cψ * Cψ) fun x ↦ ?_
      rw [abs_of_nonneg (hE0 x)]
      have h2 := (le_abs_self _).trans (hψ'b j (z j - ⟪wj, x⟫))
      have h3 := (le_abs_self _).trans (hψ'b i (z i - ⟪wi, x⟫))
      calc _ ≤ 1 * Cψ * Cψ :=
            mul_le_mul (mul_le_mul (hP1 x) h2 (hψ'0 _ _) zero_le_one) h3 (hψ'0 _ _)
              (by rw [one_mul]; exact hCψ0)
        _ = Cψ * Cψ := by ring
    have hEn : 0 ≤ ∫ x, (∏ l ∈ (univ.erase i).erase j, ψ l (z l -
        ⟪cos s • a l + sin s • b l, x⟫)) * ψ' j (z j - ⟪wj, x⟫) * ψ' i (z i - ⟪wi, x⟫)
        ∂stdGaussian F := integral_nonneg hE0
    have hκ : ⟪wj, -sin s • a i + cos s • b i⟫ = -(sin s * cos s) * ⟪a j, a i⟫ := by
      simp only [wj]
      rw [inner_orthonormal_pair hab hb, ite_eq_right hji]
      ring
    by_cases hneg : ⟪a j, a i⟫ < 0
    · set ρ := ⟪a i, a j⟫ with hρ
      have hρji : ⟪a j, a i⟫ = ρ := real_inner_comm _ _
      have hρ1 : -1 ≤ ρ := by
        have := abs_real_inner_le_norm (a i) (a j)
        rw [ha, ha, one_mul] at this
        linarith [neg_abs_le ρ]
      set r := -(cos s ^ 2 * ρ) with hr
      have hr0 : 0 < r := by
        have : 0 < cos s ^ 2 := by positivity
        nlinarith
      have hr1 : r < 1 := by nlinarith
      have hκ' : ⟪wj, -sin s • a i + cos s • b i⟫ = sin s / cos s * r := by
        rw [hκ, hρji, hr]
        field_simp
      have hwi : ‖wi‖ = 1 := by
        refine norm_eq_one_of_inner_self ?_
        simp only [wi]
        rw [inner_orthonormal_pair hab hb, haa, ite_eq_left rfl]
        nlinarith [sin_sq_add_cos_sq s]
      have hwj : ‖wj‖ = 1 := by
        refine norm_eq_one_of_inner_self ?_
        simp only [wj]
        rw [inner_orthonormal_pair hab hb, haa, ite_eq_left rfl]
        nlinarith [sin_sq_add_cos_sq s]
      have hwij : ⟪wi, wj⟫ = -r := by
        simp only [wi, wj]
        rw [inner_orthonormal_pair hab hb, ite_eq_right hij, hr]
        ring
      have hpb := integral_deriv_smoothTransition_mul_le hwi hwj hr0 hr1 hwij (hz i) (hz j)
        hη0 hη1
      have hle : ∫ x, (∏ l ∈ (univ.erase i).erase j, ψ l (z l -
          ⟪cos s • a l + sin s • b l, x⟫)) * ψ' j (z j - ⟪wj, x⟫) * ψ' i (z i - ⟪wi, x⟫)
          ∂stdGaussian F ≤ 16 * exp 1 * (gaussianTail (z i) * gaussianTail (z j)) / r := by
        refine le_trans (integral_mono hEi ?_ fun x ↦ ?_) hpb
        · refine integrable_of_continuous_of_abs_le (((hψ'c i).comp (hcin _ _)).mul
            ((hψ'c j).comp (hcin _ _))) (C := Cψ * Cψ) fun x ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hψ'b _ _) (hψ'b _ _) (abs_nonneg _) hCψ0
        · have h7 := mul_nonneg (hψ'0 j (z j - ⟪wj, x⟫)) (hψ'0 i (z i - ⟪wi, x⟫))
          have h8 := hP1 x
          show _ ≤ ψ' i (z i - ⟪wi, x⟫) * ψ' j (z j - ⟪wj, x⟫)
          nlinarith
      have hκ0 : 0 ≤ ⟪wj, -sin s • a i + cos s • b i⟫ := by
        rw [hκ']
        exact mul_nonneg (div_nonneg hsin.le hcos0.le) hr0.le
      calc _ ≤ ⟪wj, -sin s • a i + cos s • b i⟫ *
            (16 * exp 1 * (gaussianTail (z i) * gaussianTail (z j)) / r) :=
            mul_le_mul_of_nonneg_left hle hκ0
        _ = sin s / cos s * (16 * exp 1 * (gaussianTail (z i) * gaussianTail (z j))) := by
            rw [hκ']
            field_simp
        _ ≤ 2 * s₁ * (16 * exp 1 * (gaussianTail (z i) * gaussianTail (z j))) :=
            mul_le_mul_of_nonneg_right hratio (mul_nonneg (by positivity) (mul_nonneg hTi hTj))
        _ = 32 * exp 1 * s₁ * (gaussianTail (z i) * gaussianTail (z j)) := by ring
    · have hκn : ⟪wj, -sin s • a i + cos s • b i⟫ ≤ 0 := by
        rw [hκ]
        have : 0 ≤ sin s * cos s := mul_nonneg hsin.le hcos0.le
        nlinarith
      nlinarith
  have hderiv_le : ∀ s ∈ Ioo 0 s₁, deriv f s ≤ 32 * exp 1 * s₁ * Λ ^ 2 := by
    intro s hs
    rw [(hfd s).deriv]
    have hnn : ∀ i j, 0 ≤ 32 * exp 1 * s₁ * (gaussianTail (z i) * gaussianTail (z j)) :=
      fun i j ↦ mul_nonneg (mul_nonneg (by positivity) hs0.le)
        (mul_nonneg (gaussianTail_nonneg _) (gaussianTail_nonneg _))
    calc _ ≤ ∑ i, ∑ j, 32 * exp 1 * s₁ * (gaussianTail (z i) * gaussianTail (z j)) := by
          refine sum_le_sum fun i _ ↦ ?_
          refine (sum_le_sum fun j hj ↦ hterm s hs i j (ne_of_mem_erase hj)).trans ?_
          exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ ↦ hnn i j
      _ = 32 * exp 1 * s₁ * Λ ^ 2 := by
          rw [hΛ, sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [mul_sum]
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun s ↦ (hfd s).continuousAt
  have hmv := (convex_Icc (0 : ℝ) s₁).image_sub_le_mul_sub_of_deriv_le hcont.continuousOn
    (fun s _ ↦ (hfd s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [interior_Icc] at hs; exact hderiv_le s hs) 0 ⟨le_rfl, hs0.le⟩ s₁
    ⟨hs0.le, le_rfl⟩ hs0.le
  have hf0 : f 0 = ∫ x, ∏ i, smoothTransition ((z i - ⟪a i, x⟫) / δ i) ∂stdGaussian F := by
    simp only [f, ψ, cos_zero, sin_zero, one_smul, zero_smul, add_zero]
  have hup : f 0 ≤ (stdGaussian F).real {x | ∀ i, ⟪a i, x⟫ < z i} := by
    rw [hf0]
    exact integral_prod_smoothTransition_le a z δ hδ
  have hlo : (stdGaussian F).real
      {x | ∀ i, ⟪cos s₁ • a i + sin s₁ • b i, x⟫ ≤ z i - η / z i} ≤ f s₁ :=
    le_integral_prod_smoothTransition (fun i ↦ cos s₁ • a i + sin s₁ • b i) z δ hδ
  have e3 : 32 * exp 1 * s₁ * Λ ^ 2 * (s₁ - 0) = 32 * exp 1 * s₁ ^ 2 * Λ ^ 2 := by ring
  linarith

end B0124
