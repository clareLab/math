module

public import B0182.HostKra.Ergodicity
public import B0057.Gowers.Average

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate

theorem norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    (∀ i ∈ s, ‖a i‖ ≤ 1) → (∀ i ∈ s, ‖b i‖ ≤ 1) →
      ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  refine Finset.induction_on s (fun _ _ => by simp) ?_
  intro j s hj ih ha hb
  rw [prod_insert hj, prod_insert hj, sum_insert hj]
  have hpa : ‖∏ i ∈ s, a i‖ ≤ 1 :=
    B0057.norm_prod_le_one _ _ fun i hi => ha i (mem_insert_of_mem hi)
  have hbj : ‖b j‖ ≤ 1 := hb j (mem_insert_self j s)
  have hrec := ih (fun i hi => ha i (mem_insert_of_mem hi)) fun i hi =>
    hb i (mem_insert_of_mem hi)
  calc ‖a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i‖
      = ‖(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := by
        congr 1
        ring
    _ ≤ ‖a j - b j‖ * ‖∏ i ∈ s, a i‖ + ‖b j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul]
    _ ≤ ‖a j - b j‖ * 1 + 1 * ∑ i ∈ s, ‖a i - b i‖ := by gcongr
    _ = ‖a j - b j‖ + ∑ i ∈ s, ‖a i - b i‖ := by ring

theorem iterate_conj_sub (n : ℕ) (a b : ℂ) :
    (starRingEnd ℂ)^[n] a - (starRingEnd ℂ)^[n] b = (starRingEnd ℂ)^[n] (a - b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [← map_sub, ih]

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]

omit [MeasurableSpace X] [MeasurableConstVAdd Γ X] in
theorem norm_cubeProduct_sub_le {s : ℕ} {g g' : X → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (hg' : ∀ x, ‖g' x‖ ≤ 1) (h : Fin s → Γ) (x : X) :
    ‖cubeProduct g h x - cubeProduct g' h x‖ ≤ ∑ ω : Fin s → Bool,
      ‖g ((∑ i, if ω i then h i else 0) +ᵥ x) - g' ((∑ i, if ω i then h i else 0) +ᵥ x)‖ := by
  unfold cubeProduct
  refine (norm_prod_sub_prod_le_sum _ _ _ (fun ω _ => ?_) fun ω _ => ?_).trans_eq ?_
  · rw [iterate_conj_norm]
    exact hg _
  · rw [iterate_conj_norm]
    exact hg' _
  · refine sum_congr rfl fun ω _ => ?_
    rw [iterate_conj_sub, iterate_conj_norm]

theorem norm_integral_cubeProduct_sub_le [IsFiniteMeasure μ] {s : ℕ} {g g' : X → ℂ}
    (hg : Measurable g) (hg' : Measurable g') (hg1 : ∀ x, ‖g x‖ ≤ 1)
    (hg1' : ∀ x, ‖g' x‖ ≤ 1) (h : Fin s → Γ) :
    ‖∫ x, cubeProduct g h x ∂μ - ∫ x, cubeProduct g' h x ∂μ‖ ≤
      2 ^ s * ∫ x, ‖g x - g' x‖ ∂μ := by
  have hi : ∀ u : X → ℂ, Measurable u → (∀ x, ‖u x‖ ≤ 1) → Integrable (cubeProduct u h) μ :=
    fun u hu hu1 => integrable_of_bound (measurable_cubeProduct hu h) fun x =>
      (norm_cubeProduct_le hu1 h x).trans_eq (one_pow _)
  have hm : ∀ γ : Γ, Measurable fun x => ‖g (γ +ᵥ x) - g' (γ +ᵥ x)‖ := fun γ =>
    ((hg.comp (measurable_const_vadd γ)).sub (hg'.comp (measurable_const_vadd γ))).norm
  have hb : ∀ γ : Γ, ∀ x, ‖‖g (γ +ᵥ x) - g' (γ +ᵥ x)‖‖ ≤ 2 := fun γ x => by
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by linarith [hg1 (γ +ᵥ x), hg1' (γ +ᵥ x)])
  rw [← integral_sub (hi g hg hg1) (hi g' hg' hg1')]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ x, ‖cubeProduct g h x - cubeProduct g' h x‖ ∂μ
      ≤ ∫ x, ∑ ω : Fin s → Bool, ‖g ((∑ i, if ω i then h i else 0) +ᵥ x) -
          g' ((∑ i, if ω i then h i else 0) +ᵥ x)‖ ∂μ :=
        integral_mono ((hi g hg hg1).sub (hi g' hg' hg1')).norm
          (integrable_finsetSum _ fun ω _ => integrable_of_bound (hm _) (hb _))
          fun x => norm_cubeProduct_sub_le hg1 hg1' h x
    _ = ∑ ω : Fin s → Bool, ∫ x, ‖g ((∑ i, if ω i then h i else 0) +ᵥ x) -
          g' ((∑ i, if ω i then h i else 0) +ᵥ x)‖ ∂μ :=
        integral_finsetSum _ fun ω _ => integrable_of_bound (hm _) (hb _)
    _ = ∑ _ω : Fin s → Bool, ∫ x, ‖g x - g' x‖ ∂μ :=
        sum_congr rfl fun ω _ => integral_vadd_eq_self (μ := μ) fun x => ‖g x - g' x‖
    _ = 2 ^ s * ∫ x, ‖g x - g' x‖ ∂μ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem abs_cubeAverage_sub_le [IsFiniteMeasure μ] (H : AddSubgroup Γ) [Fintype H] {s : ℕ}
    {g g' : X → ℂ} (hg : Measurable g) (hg' : Measurable g') (hg1 : ∀ x, ‖g x‖ ≤ 1)
    (hg1' : ∀ x, ‖g' x‖ ≤ 1) :
    |Statements.cubeAverage μ H s g - Statements.cubeAverage μ H s g'| ≤
      2 ^ s * ∫ x, ‖g x - g' x‖ ∂μ := by
  show |(𝔼 h : Fin s → H, ∫ x, cubeProduct g (fun i => (h i : Γ)) x ∂μ).re -
    (𝔼 h : Fin s → H, ∫ x, cubeProduct g' (fun i => (h i : Γ)) x ∂μ).re| ≤ _
  rw [← Complex.sub_re, ← expect_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ((norm_expect_le_expect_norm _ _).trans ?_)
  refine (expect_le_expect fun h _ =>
    norm_integral_cubeProduct_sub_le hg hg' hg1 hg1' (fun i => (h i : Γ))).trans_eq ?_
  exact Fintype.expect_const _

theorem ghkPow_le_add [IsFiniteMeasure μ] (s : ℕ) {g g' : X → ℂ} (hg : Measurable g)
    (hg' : Measurable g') (hg1 : ∀ x, ‖g x‖ ≤ 1) (hg1' : ∀ x, ‖g' x‖ ≤ 1) :
    Statements.ghkPow (Γ := Γ) μ (s + 1) g ≤
      Statements.ghkPow (Γ := Γ) μ (s + 1) g' + 2 ^ (s + 1) * ∫ x, ‖g x - g' x‖ ∂μ := by
  have : Nonempty {H : AddSubgroup Γ // Finite H} := ⟨⟨⊥, inferInstance⟩⟩
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun H => ?_
  let : Fintype H.1 := @Fintype.ofFinite _ H.2
  have h1 : Statements.ghkPow (Γ := Γ) μ (s + 1) g ≤ Statements.cubeAverage μ H.1 (s + 1) g :=
    ghkPow_le_cubeAverage H.1 s hg hg1
  have h2 := abs_cubeAverage_sub_le (μ := μ) H.1 (s := s + 1) hg hg' hg1 hg1'
  have h3 : Statements.ghkPow (Γ := Γ) μ (s + 1) g - 2 ^ (s + 1) * ∫ x, ‖g x - g' x‖ ∂μ ≤
      Statements.cubeAverage μ H.1 (s + 1) g' := by
    linarith [(abs_le.1 h2).2]
  exact h3

omit [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] in
theorem norm_integral_le_one [IsProbabilityMeasure μ] {g : X → ℂ} (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    ‖∫ x, g x ∂μ‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hg1)
  simpa using this

omit [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] in
theorem norm_integral_sq_le_add [IsProbabilityMeasure μ] {g g' : X → ℂ} (hg : Measurable g)
    (hg' : Measurable g') (hg1 : ∀ x, ‖g x‖ ≤ 1) (hg1' : ∀ x, ‖g' x‖ ≤ 1) :
    ‖∫ x, g x ∂μ‖ ^ 2 ≤ ‖∫ x, g' x ∂μ‖ ^ 2 + 2 * ∫ x, ‖g x - g' x‖ ∂μ := by
  have hd : ‖∫ x, g x ∂μ - ∫ x, g' x ∂μ‖ ≤ ∫ x, ‖g x - g' x‖ ∂μ := by
    rw [← integral_sub (integrable_of_bound hg hg1) (integrable_of_bound hg' hg1')]
    exact norm_integral_le_integral_norm _
  have ha := norm_integral_le_one (μ := μ) hg1
  have hb := norm_integral_le_one (μ := μ) hg1'
  have hab := norm_sub_norm_le (∫ x, g x ∂μ) (∫ x, g' x ∂μ)
  have h0 := norm_nonneg (∫ x, g x ∂μ)
  have h0' := norm_nonneg (∫ x, g' x ∂μ)
  rcases le_total ‖∫ x, g x ∂μ‖ ‖∫ x, g' x ∂μ‖ with hle | hle
  · nlinarith [mul_nonneg (sub_nonneg.2 hle) (add_nonneg h0 h0'),
      (norm_nonneg _).trans hd]
  · nlinarith [mul_nonneg (sub_nonneg.2 hle) (by linarith : (0 : ℝ) ≤ 2 - (‖∫ x, g x ∂μ‖ +
      ‖∫ x, g' x ∂μ‖))]

theorem isErgodicAction_of_dense [IsProbabilityMeasure μ] (D : Set (X → ℂ))
    (hD : ∀ g ∈ D, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      Statements.ghkPow (Γ := Γ) μ 1 g = ‖∫ x, g x ∂μ‖ ^ 2)
    (hdense : ∀ A : Set X, MeasurableSet A → ∀ ε : ℝ, 0 < ε →
      ∃ g ∈ D, ∫ x, ‖A.indicator (1 : X → ℂ) x - g x‖ ∂μ < ε) :
    Statements.IsErgodicAction Γ μ := by
  refine isErgodicAction_of_ghkPow_one fun A hA => ?_
  have hum : Measurable (A.indicator (1 : X → ℂ)) := measurable_one.indicator hA
  have hu1 : ∀ x, ‖A.indicator (1 : X → ℂ) x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ A <;> simp [hx]
  have key : ∀ ε : ℝ, 0 < ε → ∃ g ∈ D,
      ∫ x, ‖A.indicator (1 : X → ℂ) x - g x‖ ∂μ < ε ∧
        ∫ x, ‖g x - A.indicator (1 : X → ℂ) x‖ ∂μ < ε := fun ε hε => by
    obtain ⟨g, hgD, hg⟩ := hdense A hA ε hε
    refine ⟨g, hgD, hg, ?_⟩
    rwa [integral_congr_ae (Eventually.of_forall fun x => norm_sub_rev (g x) _)]
  have hle : ∀ a b : ℝ, (∀ ε : ℝ, 0 < ε → a ≤ b + ε) → a ≤ b := fun a b h => by
    by_contra hab
    have := h ((a - b) / 2) (by linarith)
    linarith
  refine le_antisymm (hle _ _ fun ε hε => ?_) (hle _ _ fun ε hε => ?_)
  · obtain ⟨g, hgD, h1, h2⟩ := key (ε / 4) (by positivity)
    obtain ⟨hg, hg1, hgh⟩ := hD g hgD
    have a1 := ghkPow_le_add (Γ := Γ) (μ := μ) 0 hum hg hu1 hg1
    have a2 := norm_integral_sq_le_add (μ := μ) hg hum hg1 hu1
    simp only [zero_add, pow_one] at a1
    linarith
  · obtain ⟨g, hgD, h1, h2⟩ := key (ε / 4) (by positivity)
    obtain ⟨hg, hg1, hgh⟩ := hD g hgD
    have a1 := ghkPow_le_add (Γ := Γ) (μ := μ) 0 hg hum hg1 hu1
    have a2 := norm_integral_sq_le_add (μ := μ) hum hg hu1 hg1
    simp only [zero_add, pow_one] at a1
    linarith

end B0182
