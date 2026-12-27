module

public import B0142.Sharp.FiniteValues

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

theorem varianceCondExp_le_of_finite_labels {n : ℕ} {r η : ℝ} (hη : 0 < η) {ψ : ℝ → ℝ}
    (hψm : Measurable ψ)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψ3 : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B : Ω → Fin n) (X G : Ω → EuclideanSpace ℝ (Fin d))
      (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (w : Fin n → H), Measurable B → Measurable X → Measurable G →
      P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G (fun ω ↦ (B ω, X ω)) P →
      (∀ i, ‖w i‖ ≤ r) →
      Integrable (fun y ↦ ψ (marginalDensity P X y)) (stdGaussian (EuclideanSpace ℝ (Fin d))) →
      ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ δ →
      varianceCondExp P (fun ω ↦ w (B ω)) (X + G) ≤
        2 * √(∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) *
          covarianceHSNorm P (fun ω ↦ w (B ω)) +
        η * √(∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  by_contra! hcon
  have key : ∀ k : ℕ, ∃ (d : ℕ) (M : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (p : Fin n → ℝ)
      (g : Fin n → Fin n → ℝ) (J : ℝ) (I : Fin n → Fin n → ℝ),
      (∀ x i, 0 ≤ M x i) ∧ (∀ i, Continuous fun x ↦ M x i) ∧
      (∀ i, Integrable (fun x ↦ M x i) (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ i, ∫ x, M x i ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = p i) ∧ (∑ i, p i = 1) ∧
      (∀ A : Finset (Fin n), 0 < ∑ i ∈ A, p i → ∀ x, 0 < ∑ i ∈ A, M x i) ∧
      (∀ A : Finset (Fin n), 0 < ∑ i ∈ A, p i →
        ConvexOn ℝ univ fun x ↦ log (∑ i ∈ A, M x i)) ∧
      Integrable (fun x ↦ ψ (∑ i, M x i)) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ x, ψ (∑ i, M x i) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = J ∧
      J ≤ 1 / ((k : ℝ) + 64) ∧
      (∀ i j, ∫ x, (M x i - p i * ∑ l, M x l) * (M x j - p j * ∑ l, M x l) / ∑ l, M x l
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = I i j) ∧
      (∀ i, I i i ≤ 2 ^ 41 * (p i * √J + J)) ∧ (∀ i j, |g i j| ≤ r * r) ∧
      2 * √J * √(∑ i, ∑ j, p i * p j * centredGram p g i j ^ 2) + η * √J <
        ∑ i, ∑ j, g i j * I i j := by
    intro k
    obtain ⟨d, Ω, _, P, _, B, X, G, H, _, _, _, w, hB, hX, hG, hGlaw, hind, hw, hψi, hJδ,
      hlt⟩ := hcon (1 / ((k : ℝ) + 64)) (by positivity)
    set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
    set S := marginalDensity P X with hSdef
    set ind : Fin n → Ω → ℝ := fun i ↦ (B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ) with hinddef
    set M : EuclideanSpace ℝ (Fin d) → Fin n → ℝ := fun x i ↦ likelihood P X (ind i) x
      with hMdef
    set p : Fin n → ℝ := fun i ↦ P.real (B ⁻¹' {i}) with hpdef
    set J := ∫ y, ψ (S y) ∂γ with hJdef
    have hindm : ∀ i, Measurable (ind i) := fun i ↦
      measurable_const.indicator (hB (measurableSet_singleton i))
    have hindb : ∀ i ω, |ind i ω| ≤ 1 := fun i ω ↦ by
      by_cases h : ω ∈ B ⁻¹' {i} <;> simp [hinddef, h]
    have hind0 : ∀ i ω, 0 ≤ ind i ω := fun i ω ↦ by
      by_cases h : ω ∈ B ⁻¹' {i} <;> simp [hinddef, h]
    have hind1 : ∀ i ω, ind i ω ≤ 1 := fun i ω ↦ by
      by_cases h : ω ∈ B ⁻¹' {i} <;> simp [hinddef, h]
    have hindI : ∀ i, ∫ ω, ind i ω ∂P = p i := fun i ↦ by
      rw [hinddef, integral_indicator_const _ (hB (measurableSet_singleton i)), smul_eq_mul,
        mul_one]
    have hSsum : ∀ x, ∑ i, M x i = S x := fun x ↦ sum_likelihood_label_univ hX hB x
    have hp : ∀ i, ∫ x, M x i ∂γ = p i := fun i ↦ by
      rw [integral_likelihood hX (hindm i) (hindb i), hindI]
    have hMi : ∀ i, Integrable (fun x ↦ M x i) γ := fun i ↦
      integrable_likelihood hX (hindm i) (hindb i)
    have hsum : ∑ i, p i = 1 := by
      rw [← integral_marginalDensity (P := P) hX]
      simp_rw [← hp]
      rw [← integral_finsetSum _ fun i _ ↦ hMi i]
      exact integral_congr_ae (ae_of_all _ fun x ↦ hSsum x)
    have hA : ∀ A : Finset (Fin n), 0 < ∑ i ∈ A, p i →
        0 < ∫ ω, (B ⁻¹' (A : Set (Fin n))).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      intro A hpA
      have hm : Measurable ((B ⁻¹' (A : Set (Fin n))).indicator fun _ ↦ (1 : ℝ)) :=
        measurable_const.indicator (hB (Finset.measurableSet A))
      have hb : ∀ ω, |(B ⁻¹' (A : Set (Fin n))).indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 :=
        fun ω ↦ by by_cases h : ω ∈ B ⁻¹' (A : Set (Fin n)) <;> simp [h]
      rw [← integral_likelihood hX hm hb]
      have e : ∀ x, likelihood P X ((B ⁻¹' (A : Set (Fin n))).indicator fun _ ↦ (1 : ℝ)) x =
          ∑ i ∈ A, M x i := fun x ↦ (sum_likelihood_label hX hB A x).symm
      simp_rw [e]
      rw [integral_finsetSum _ fun i _ ↦ hMi i]
      simp_rw [hp]
      exact hpA
    have hposA : ∀ A : Finset (Fin n), 0 < ∑ i ∈ A, p i → ∀ x, 0 < ∑ i ∈ A, M x i := by
      intro A hpA x
      rw [sum_likelihood_label hX hB A x]
      exact likelihood_pos hX (C := 1) (measurable_const.indicator (hB (Finset.measurableSet A)))
        (fun ω ↦ by by_cases h : ω ∈ B ⁻¹' (A : Set (Fin n)) <;> simp [h])
        (fun ω ↦ by by_cases h : ω ∈ B ⁻¹' (A : Set (Fin n)) <;> simp [h]) (hA A hpA) x
    have hlogA : ∀ A : Finset (Fin n), 0 < ∑ i ∈ A, p i →
        ConvexOn ℝ univ fun x ↦ log (∑ i ∈ A, M x i) := by
      intro A hpA
      have e : ∀ x, ∑ i ∈ A, M x i =
          likelihood P X ((B ⁻¹' (A : Set (Fin n))).indicator fun _ ↦ (1 : ℝ)) x := fun x ↦
        sum_likelihood_label hX hB A x
      simp_rw [e]
      exact convexOn_log_likelihood hX (C := 1)
        (measurable_const.indicator (hB (Finset.measurableSet A)))
        (fun ω ↦ by by_cases h : ω ∈ B ⁻¹' (A : Set (Fin n)) <;> simp [h])
        (fun ω ↦ by by_cases h : ω ∈ B ⁻¹' (A : Set (Fin n)) <;> simp [h])
        fun x ↦ (e x) ▸ hposA A hpA x
    have hJ64 : J ≤ 1 / 64 :=
      hJδ.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)]))
    have hlin : ∀ i x, M x i - p i * S x = likelihood P X (fun ω ↦ ind i ω - p i) x :=
      fun i x ↦ likelihood_sub_mul_eq hX (hindm i) (hindb i) (p i) x
    refine ⟨d, M, p, fun i j ↦ ⟪w i, w j⟫, J, fun i j ↦ ∫ x, (M x i - p i * ∑ l, M x l) *
      (M x j - p j * ∑ l, M x l) / ∑ l, M x l ∂γ, fun x i ↦ likelihood_nonneg (hind0 i) x,
      fun i ↦ continuous_likelihood hX (hindm i) (hindb i), hMi, hp, hsum, hposA, hlogA,
      ?_, ?_, hJδ, fun i j ↦ rfl, ?_, ?_, ?_⟩
    · simp_rw [hSsum]
      exact hψi
    · rw [hJdef]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [hSsum])
    · intro i
      simp_rw [hSsum, hlin]
      have h := integral_sq_likelihood_sub_le hX (hindm i) (hind0 i) (hind1 i) hψm hψ1 hψ2 hψi
        hJ64
      rw [hindI] at h
      simp_rw [← sq]
      exact h
    · intro i j
      have hr : 0 ≤ r := (norm_nonneg _).trans (hw i)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hw i) (hw j) (norm_nonneg _) hr)
    · have hv := varianceCondExp_label_eq hB hX hG hGlaw hind w
      have hc := covarianceHSNorm_label (P := P) hB w
      simp_rw [inner_sub_sum_smul_eq_centredGram] at hc
      rw [hv, hc] at hlt
      simp_rw [hSsum]
      exact hlt
  choose d M p g J I hM0 hMc hMi hp hsum hpos hlog hψi hJ hJk hI hIi hg hviol using key
  exact false_of_finite_values hη hψm hψ1 hψ2 hψ3 hM0 hMc hMi hp hsum hpos hlog hψi hJ hJk hI
    hIi hg hviol

end B0142
