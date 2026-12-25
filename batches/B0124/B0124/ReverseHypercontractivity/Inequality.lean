module

public import B0124.ReverseHypercontractivity.Interpolation
public import B0070.Gaussian.Stein
public import B0070.OrnsteinUhlenbeck.Semigroup

@[expose] public section

namespace B0124

open MeasureTheory ProbabilityTheory Real Set Filter Topology B0070
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem integral_mul_ornsteinUhlenbeckTimeDerivative_eq {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hF1 : ∀ z, |F z| ≤ 1)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {P : EuclideanSpace ℝ (Fin n) → ℝ} {R : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hPm : Measurable P) (hRm : ∀ i, Measurable (R i)) {M M' : ℝ} (hP : ∀ y, |P y| ≤ M)
    (hR : ∀ i y, |R i y * ornsteinUhlenbeckGradient s F y (EuclideanSpace.basisFun (Fin n) ℝ i)|
      ≤ M')
    (hd : ∀ i y, HasDerivAt (fun θ : ℝ ↦ P (y + θ • EuclideanSpace.basisFun (Fin n) ℝ i))
      (R i y) 0) :
    s * ∫ y, P y * ornsteinUhlenbeckTimeDerivative s F y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ y, ∑ i, R i y * ornsteinUhlenbeckGradient s F y (EuclideanSpace.basisFun (Fin n) ℝ i)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set C := s / √(1 - s ^ 2)
  have hC : 0 ≤ C := by have := hs.1; positivity
  have hg' : ∀ y i, |ornsteinUhlenbeckGradient s F y (b i)| ≤ C := by
    intro y i
    have h := abs_ornsteinUhlenbeckGradient_le hF1 hs' y (b.orthonormal.1 i)
    rwa [abs_of_pos hs.1] at h
  have hM : ∀ y, 0 ≤ M := fun y ↦ (abs_nonneg _).trans (hP y)
  have hh : ∀ y i, |ornsteinUhlenbeckHessian s F y (b i)| ≤ 2 * (s ^ 2 / (1 - s ^ 2)) :=
    fun y i ↦ abs_ornsteinUhlenbeckHessian_le hF1 hs' y (b.orthonormal.1 i)
  have hbdd : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ}, Measurable f → (∀ y, |f y| ≤ K) →
      Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    intro f K hf hK
    exact (integrable_const K).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hK y)
  have hgm : ∀ i, Measurable fun y ↦ ornsteinUhlenbeckGradient s F y (b i) :=
    fun i ↦ measurable_ornsteinUhlenbeckGradient hF s (b i)
  have hhm : ∀ i, Measurable fun y ↦ ornsteinUhlenbeckHessian s F y (b i) :=
    fun i ↦ measurable_ornsteinUhlenbeckHessian hF s (b i)
  have hibp : ∀ i, ∫ y, ⟪b i, y⟫ * (P y * ornsteinUhlenbeckGradient s F y (b i))
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ y, (R i y * ornsteinUhlenbeckGradient s F y (b i) +
        P y * ornsteinUhlenbeckHessian s F y (b i)) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    intro i
    refine integral_inner_mul_eq_integral_deriv (b.orthonormal.1 i) (hPm.mul (hgm i))
      (((hRm i).mul (hgm i)).add (hPm.mul (hhm i))) (M := M * C)
      (M' := M' + M * (2 * (s ^ 2 / (1 - s ^ 2)))) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hP y) (hg' y i) (abs_nonneg _) (hM y)
    · refine (abs_add_le _ _).trans (add_le_add (hR i y) ?_)
      rw [abs_mul]
      exact mul_le_mul (hP y) (hh y i) (abs_nonneg _) (hM y)
    · have h3 := (hd i y).mul
        (hasDerivAt_ornsteinUhlenbeckGradient_line hF hF1 hs' y (b.orthonormal.1 i))
      simp only [zero_smul, add_zero] at h3
      exact h3
  have hT : ∀ y, s * ornsteinUhlenbeckTimeDerivative s F y =
      ∑ i, ⟪b i, y⟫ * ornsteinUhlenbeckGradient s F y (b i) -
        ∑ i, ornsteinUhlenbeckHessian s F y (b i) := fun y ↦
          ornsteinUhlenbeckTimeDerivative_eq hF hF1 hs' y
  have hint1 : ∀ i, Integrable (fun y ↦ ⟪b i, y⟫ * (P y * ornsteinUhlenbeckGradient s F y (b i)))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    intro i
    refine (integrable_inner_stdGaussian (b i)).mul_bdd (c := M * C)
      (hPm.mul (hgm i)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hP y) (hg' y i) (abs_nonneg _) (hM y)
  have hint2 : ∀ i, Integrable (fun y ↦ P y * ornsteinUhlenbeckHessian s F y (b i))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    intro i
    refine hbdd (hPm.mul (hhm i)) (K := M * (2 * (s ^ 2 / (1 - s ^ 2)))) fun y ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (hP y) (hh y i) (abs_nonneg _) (hM y)
  have hint3 : ∀ i, Integrable (fun y ↦ R i y * ornsteinUhlenbeckGradient s F y (b i))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    fun i ↦ hbdd ((hRm i).mul (hgm i)) (hR i)
  rw [← integral_const_mul]
  have e1 : (fun y ↦ s * (P y * ornsteinUhlenbeckTimeDerivative s F y)) = fun y ↦
      ∑ i, ⟪b i, y⟫ * (P y * ornsteinUhlenbeckGradient s F y (b i)) -
        ∑ i, P y * ornsteinUhlenbeckHessian s F y (b i) := by
    ext y
    rw [show s * (P y * ornsteinUhlenbeckTimeDerivative s F y) =
      P y * (s * ornsteinUhlenbeckTimeDerivative s F y) by ring, hT y, mul_sub,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  change ∫ y, s * (P y * ornsteinUhlenbeckTimeDerivative s F y)
    ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = _
  rw [e1, integral_sub (integrable_finsetSum _ fun i _ ↦ hint1 i)
    (integrable_finsetSum _ fun i _ ↦ hint2 i), integral_finsetSum _ fun i _ ↦ hint1 i,
    integral_finsetSum _ fun i _ ↦ hint2 i]
  simp_rw [hibp]
  have hint4 : ∀ i, Integrable (fun y ↦ R i y * ornsteinUhlenbeckGradient s F y (b i) +
      P y * ornsteinUhlenbeckHessian s F y (b i)) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    fun i ↦ (hint3 i).add (hint2 i)
  rw [← integral_finsetSum _ fun i _ ↦ hint4 i,
    ← integral_finsetSum _ fun i _ ↦ hint2 i,
    ← integral_sub (integrable_finsetSum _ fun i _ ↦ hint4 i)
      (integrable_finsetSum _ fun i _ ↦ hint2 i)]
  congr 1
  ext y
  rw [Finset.sum_add_distrib, add_sub_cancel_right]

theorem integrable_mul_ornsteinUhlenbeckTimeDerivative {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hF1 : ∀ z, |F z| ≤ 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {P : EuclideanSpace ℝ (Fin n) → ℝ} (hPm : Measurable P) {M : ℝ} (hP : ∀ y, |P y| ≤ M) :
    Integrable (fun y ↦ P y * ornsteinUhlenbeckTimeDerivative s F y)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hP 0)
  have hb : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ M * (2 * n * s / (1 - s ^ 2)) +
      M * (n / √(1 - s ^ 2)) * ‖y‖) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (integrable_const _).add ((IsGaussian.integrable_id.norm).const_mul _)
  refine hb.mono' (hPm.mul (measurable_ornsteinUhlenbeckTimeDerivative hF s)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hT := abs_ornsteinUhlenbeckTimeDerivative_le hF hF1 hs y
  have h0 := abs_nonneg (ornsteinUhlenbeckTimeDerivative s F y)
  have e : (n : ℝ) * ‖y‖ / √(1 - s ^ 2) = n / √(1 - s ^ 2) * ‖y‖ := by ring
  calc |P y| * |ornsteinUhlenbeckTimeDerivative s F y| ≤
      M * |ornsteinUhlenbeckTimeDerivative s F y| := mul_le_mul_of_nonneg_right (hP y) h0
    _ ≤ M * (2 * n * s / (1 - s ^ 2) + n / √(1 - s ^ 2) * ‖y‖) := by
        gcongr
        linarith
    _ = _ := by ring

theorem rpow_le_add_one_of_mem_Icc {x c e : ℝ} (hc : 0 < c) (hx : x ∈ Icc c 1) :
    x ^ e ≤ c ^ e + 1 := by
  have hx0 : 0 < x := lt_of_lt_of_le hc hx.1
  rcases le_total 0 e with he | he
  · have := Real.rpow_le_one hx0.le hx.2 he
    have := Real.rpow_nonneg hc.le e
    linarith
  · have := Real.rpow_le_rpow_of_nonpos hc hx.1 he
    linarith

theorem linearGrowth_of_abs_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ z, |f z| ≤ C) : LinearGrowth f := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0)
  refine ⟨hf, C, fun x ↦ (h x).trans ?_⟩
  have := norm_nonneg x
  nlinarith

theorem reverseHypercontractive_quadratic_nonneg {α r u v ξ η : ℝ} (hα : 1 ≤ α) (hr : 0 ≤ r)
    (hαr : α * r ≤ α - 1) (hu : 0 < u) (hv : 0 < v) :
    0 ≤ α * (α - 1) * u ^ (α - 1 - 1) * ξ ^ 2 * v ^ α +
      α * u ^ (α - 1) * r * ξ * (α * v ^ (α - 1) * η) +
      u ^ α * (α * (α - 1) * v ^ (α - 1 - 1) * η ^ 2) +
      α * u ^ (α - 1) * ξ * (α * v ^ (α - 1) * r * η) := by
  have e1 : u ^ (α - 1 - 1) * u = u ^ (α - 1) := by
    rw [Real.rpow_sub_one hu.ne', div_mul_cancel₀ _ hu.ne']
  have e2 : u ^ (α - 1) * u = u ^ α := by
    rw [Real.rpow_sub_one hu.ne', div_mul_cancel₀ _ hu.ne']
  have f1 : v ^ (α - 1 - 1) * v = v ^ (α - 1) := by
    rw [Real.rpow_sub_one hv.ne', div_mul_cancel₀ _ hv.ne']
  have f2 : v ^ (α - 1) * v = v ^ α := by
    rw [Real.rpow_sub_one hv.ne', div_mul_cancel₀ _ hv.ne']
  rw [← e2, ← f2, ← e1, ← f1]
  have hA := Real.rpow_pos_of_pos hu (α - 1 - 1)
  have hB := Real.rpow_pos_of_pos hv (α - 1 - 1)
  have hαr0 : 0 ≤ α * r := mul_nonneg (by linarith) hr
  have key : 0 ≤ (α - 1) * ((v * ξ) ^ 2 + (u * η) ^ 2) + 2 * (α * r) * ((v * ξ) * (u * η)) := by
    nlinarith [mul_nonneg hαr0 (sq_nonneg (v * ξ + u * η)),
      mul_nonneg (sub_nonneg.2 hαr) (add_nonneg (sq_nonneg (v * ξ)) (sq_nonneg (u * η)))]
  have e : α * (α - 1) * (u ^ (α - 1 - 1)) * ξ ^ 2 * (v ^ (α - 1 - 1) * v * v) +
      α * (u ^ (α - 1 - 1) * u) * r * ξ * (α * (v ^ (α - 1 - 1) * v) * η) +
      u ^ (α - 1 - 1) * u * u * (α * (α - 1) * v ^ (α - 1 - 1) * η ^ 2) +
      α * (u ^ (α - 1 - 1) * u) * ξ * (α * (v ^ (α - 1 - 1) * v) * r * η) =
      α * u ^ (α - 1 - 1) * v ^ (α - 1 - 1) *
        ((α - 1) * ((v * ξ) ^ 2 + (u * η) ^ 2) + 2 * (α * r) * ((v * ξ) * (u * η))) := by ring
  rw [e]
  exact mul_nonneg (by positivity) key

theorem integral_add_add_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B C D : X → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (hD : Integrable D μ) :
    (∫ x, A x ∂μ) + (∫ x, B x ∂μ) + (∫ x, C x ∂μ) + ∫ x, D x ∂μ =
      ∫ x, (A x + B x + C x + D x) ∂μ := by
  have h1 : ∫ x, (A x + B x + C x + D x) ∂μ = (∫ x, (A x + B x + C x) ∂μ) + ∫ x, D x ∂μ :=
    integral_add (f := fun x ↦ A x + B x + C x) ((hA.add hB).add hC) hD
  have h2 : ∫ x, (A x + B x + C x) ∂μ = (∫ x, (A x + B x) ∂μ) + ∫ x, C x ∂μ :=
    integral_add (f := fun x ↦ A x + B x) (hA.add hB) hC
  have h3 : ∫ x, (A x + B x) ∂μ = (∫ x, A x ∂μ) + ∫ x, B x ∂μ := integral_add hA hB
  rw [h1, h2, h3]

theorem integrable_comp_pair {r : ℝ} {a b : EuclideanSpace ℝ (Fin n) → ℝ} (ha : Measurable a)
    (hb : Measurable b) {A B : ℝ} (hA : ∀ z, |a z| ≤ A) (hB : ∀ z, |b z| ≤ B) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      a p.1 * b (r • p.1 + √(1 - r ^ 2) • p.2))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  refine (integrable_const (A * B)).mono' ((ha.comp measurable_fst).mul
    (hb.comp (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hA _) (hB _) (abs_nonneg _) hA0

theorem abs_ornsteinUhlenbeck_le_of_bounded {φ : EuclideanSpace ℝ (Fin n) → ℝ} {B : ℝ}
    (h : ∀ x, |φ x| ≤ B) {r : ℝ} (hr : |r| ≤ 1) (y : EuclideanSpace ℝ (Fin n)) :
    |ornsteinUhlenbeck r φ y| ≤ B := by
  have := abs_ornsteinUhlenbeck_le_of_abs_le (a := B) (b := 0) le_rfl
    (fun x ↦ by simpa using h x) hr y
  simpa using this

theorem integrable_mul_ornsteinUhlenbeck_of_abs_le {a b : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha : Measurable a) (hb : Measurable b) {A B : ℝ} (hA : ∀ z, |a z| ≤ A)
    (hB : ∀ z, |b z| ≤ B) {r : ℝ} (hr : |r| ≤ 1) :
    Integrable (fun y ↦ a y * ornsteinUhlenbeck r b y)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  refine (integrable_const (A * B)).mono'
    (ha.mul (measurable_ornsteinUhlenbeck hb r)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hA y) (abs_ornsteinUhlenbeck_le_of_bounded hB hr y) (abs_nonneg _) hA0

theorem reverseHypercontractive_pair_integral_nonneg {u v ξ η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hξ : Measurable ξ) (hη : Measurable η) {c K : ℝ}
    (hc : 0 < c) (huc : ∀ z, u z ∈ Icc c 1) (hvc : ∀ z, v z ∈ Icc c 1)
    (hξK : ∀ z, |ξ z| ≤ K) (hηK : ∀ z, |η z| ≤ K) {α r : ℝ} (hα : 1 ≤ α)
    (hr : r ∈ Icc (0 : ℝ) 1) (hαr : α * r ≤ α - 1) :
    0 ≤ (∫ y, (α * (α - 1) * u y ^ (α - 1 - 1) * ξ y ^ 2 *
        ornsteinUhlenbeck r (fun x ↦ v x ^ α) y + α * u y ^ (α - 1) * r * ξ y *
        ornsteinUhlenbeck r (fun x ↦ α * v x ^ (α - 1) * η x) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))) +
      ∫ y, (α * (α - 1) * v y ^ (α - 1 - 1) * η y ^ 2 *
        ornsteinUhlenbeck r (fun x ↦ u x ^ α) y + α * v y ^ (α - 1) * r * η y *
        ornsteinUhlenbeck r (fun x ↦ α * u x ^ (α - 1) * ξ x) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hξK 0)
  have hα0 : 0 ≤ α := by linarith
  have hα1 : 0 ≤ α - 1 := by linarith
  have hrI : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  set κ := c ^ (α - 1 - 1) + 1
  have hκ : 0 ≤ κ := by have := Real.rpow_nonneg hc.le (α - 1 - 1); simp only [κ]; linarith
  have bd1 : ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, (∀ z, w z ∈ Icc c 1) → ∀ z,
      |w z ^ (α - 1 - 1)| ≤ κ := fun w hw z ↦ by
    have h0 := lt_of_lt_of_le hc (hw z).1
    rw [abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    exact rpow_le_add_one_of_mem_Icc hc (hw z)
  have bdp : ∀ w : EuclideanSpace ℝ (Fin n) → ℝ, (∀ z, w z ∈ Icc c 1) → ∀ (e : ℝ), 0 ≤ e →
      ∀ z, |w z ^ e| ≤ 1 := fun w hw e he z ↦ by
    have h0 := lt_of_lt_of_le hc (hw z).1
    rw [abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    exact Real.rpow_le_one h0.le (hw z).2 he
  have hsq : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), (∀ z, |w z| ≤ K) → ∀ z, |w z ^ 2| ≤ K ^ 2 :=
    fun w hw z ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw z) 2
  have m1 : Measurable fun y ↦ α * (α - 1) * u y ^ (α - 1 - 1) * ξ y ^ 2 :=
    ((hu.pow_const _).const_mul _).mul (hξ.pow_const 2)
  have m2 : Measurable fun y ↦ α * u y ^ (α - 1) * r * ξ y :=
    (((hu.pow_const _).const_mul _).mul_const _).mul hξ
  have m3 : Measurable fun y ↦ α * (α - 1) * v y ^ (α - 1 - 1) * η y ^ 2 :=
    ((hv.pow_const _).const_mul _).mul (hη.pow_const 2)
  have m4 : Measurable fun y ↦ α * v y ^ (α - 1) * r * η y :=
    (((hv.pow_const _).const_mul _).mul_const _).mul hη
  have n1 : Measurable fun x ↦ v x ^ α := hv.pow_const α
  have n2 : Measurable fun x ↦ α * v x ^ (α - 1) * η x := ((hv.pow_const _).const_mul _).mul hη
  have n3 : Measurable fun x ↦ u x ^ α := hu.pow_const α
  have n4 : Measurable fun x ↦ α * u x ^ (α - 1) * ξ x := ((hu.pow_const _).const_mul _).mul hξ
  have b1 : ∀ z, |α * (α - 1) * u z ^ (α - 1 - 1) * ξ z ^ 2| ≤ α * (α - 1) * κ * K ^ 2 := by
    intro z
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hα1]
    gcongr
    · exact bd1 u huc z
    · exact hsq ξ hξK z
  have b2 : ∀ z, |α * u z ^ (α - 1) * r * ξ z| ≤ α * 1 * r * K := by
    intro z
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hr.1]
    have h1 := bdp u huc _ hα1 z
    calc α * |u z ^ (α - 1)| * r * |ξ z| = (α * r) * (|u z ^ (α - 1)| * |ξ z|) := by ring
      _ ≤ (α * r) * (1 * K) := mul_le_mul_of_nonneg_left
          (mul_le_mul h1 (hξK z) (abs_nonneg _) zero_le_one) (mul_nonneg hα0 hr.1)
      _ = α * 1 * r * K := by ring
  have b3 : ∀ z, |α * (α - 1) * v z ^ (α - 1 - 1) * η z ^ 2| ≤ α * (α - 1) * κ * K ^ 2 := by
    intro z
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hα1]
    gcongr
    · exact bd1 v hvc z
    · exact hsq η hηK z
  have b4 : ∀ z, |α * v z ^ (α - 1) * r * η z| ≤ α * 1 * r * K := by
    intro z
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hr.1]
    have h1 := bdp v hvc _ hα1 z
    calc α * |v z ^ (α - 1)| * r * |η z| = (α * r) * (|v z ^ (α - 1)| * |η z|) := by ring
      _ ≤ (α * r) * (1 * K) := mul_le_mul_of_nonneg_left
          (mul_le_mul h1 (hηK z) (abs_nonneg _) zero_le_one) (mul_nonneg hα0 hr.1)
      _ = α * 1 * r * K := by ring
  have c1 : ∀ z, |v z ^ α| ≤ 1 := bdp v hvc α hα0
  have c3 : ∀ z, |u z ^ α| ≤ 1 := bdp u huc α hα0
  have c2 : ∀ z, |α * v z ^ (α - 1) * η z| ≤ α * 1 * K := by
    intro z
    rw [abs_mul, abs_mul, abs_of_nonneg hα0]
    gcongr
    · exact bdp v hvc _ hα1 z
    · exact hηK z
  have c4 : ∀ z, |α * u z ^ (α - 1) * ξ z| ≤ α * 1 * K := by
    intro z
    rw [abs_mul, abs_mul, abs_of_nonneg hα0]
    gcongr
    · exact bdp u huc _ hα1 z
    · exact hξK z
  have hr' : |r| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], hr.2⟩
  rw [integral_add (integrable_mul_ornsteinUhlenbeck_of_abs_le m1 n1 b1 c1 hr')
      (integrable_mul_ornsteinUhlenbeck_of_abs_le m2 n2 b2 c2 hr'),
    integral_add (integrable_mul_ornsteinUhlenbeck_of_abs_le m3 n3 b3 c3 hr')
      (integrable_mul_ornsteinUhlenbeck_of_abs_le m4 n4 b4 c4 hr'), ← add_assoc]
  have e1 := integral_mul_ornsteinUhlenbeck_eq (linearGrowth_of_abs_le m1 b1)
    (linearGrowth_of_abs_le n1 c1) hrI
  have e2 := integral_mul_ornsteinUhlenbeck_eq (linearGrowth_of_abs_le m2 b2)
    (linearGrowth_of_abs_le n2 c2) hrI
  have e3 := integral_mul_ornsteinUhlenbeck_comm (linearGrowth_of_abs_le m3 b3)
    (linearGrowth_of_abs_le n3 c3) hrI
  have e3' := integral_mul_ornsteinUhlenbeck_eq (linearGrowth_of_abs_le n3 c3)
    (linearGrowth_of_abs_le m3 b3) hrI
  have e4 := integral_mul_ornsteinUhlenbeck_comm (linearGrowth_of_abs_le m4 b4)
    (linearGrowth_of_abs_le n4 c4) hrI
  have e4' := integral_mul_ornsteinUhlenbeck_eq (linearGrowth_of_abs_le n4 c4)
    (linearGrowth_of_abs_le m4 b4) hrI
  rw [e1, e2, e3, e3', e4, e4']
  have i1 := integrable_comp_pair (r := r) m1 n1 b1 c1
  have i2 := integrable_comp_pair (r := r) m2 n2 b2 c2
  have i3 := integrable_comp_pair (r := r) n3 m3 c3 b3
  have i4 := integrable_comp_pair (r := r) n4 m4 c4 b4
  rw [integral_add_add_add i1 i2 i3 i4]
  refine integral_nonneg fun p ↦ ?_
  have hu0 := lt_of_lt_of_le hc (huc p.1).1
  have hv0 := lt_of_lt_of_le hc (hvc (r • p.1 + √(1 - r ^ 2) • p.2)).1
  exact reverseHypercontractive_quadratic_nonneg hα hr.1 hαr hu0 hv0


theorem abs_reverseHypercontractive_term_le {α a g w b r t κ C T : ℝ} (hα : 0 ≤ α)
    (hα1 : 0 ≤ α - 1) (ha : |a| ≤ κ) (hg : |g| ≤ C) (hw : |w| ≤ 1) (hb : |b| ≤ 1)
    (ht : |t| ≤ T) :
    |(α * ((α - 1) * a * g) * w + α * b * (r * t)) * g| ≤
      (α * ((α - 1) * κ * C) + α * (|r| * T)) * C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans hg
  have hκ : 0 ≤ κ := (abs_nonneg _).trans ha
  have hT : 0 ≤ T := (abs_nonneg _).trans ht
  have h1 : |α * ((α - 1) * a * g) * w| ≤ α * ((α - 1) * κ * C) := by
    have e : |α * ((α - 1) * a * g) * w| = α * (α - 1) * (|a| * |g| * |w|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hα1]
      ring
    have h2 : |a| * |g| * |w| ≤ κ * C * 1 :=
      mul_le_mul (mul_le_mul ha hg (abs_nonneg _) hκ) hw (abs_nonneg _) (by positivity)
    rw [e]
    calc α * (α - 1) * (|a| * |g| * |w|) ≤ α * (α - 1) * (κ * C * 1) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hα hα1)
      _ = α * ((α - 1) * κ * C) := by ring
  have h3 : |α * b * (r * t)| ≤ α * (|r| * T) := by
    have e : |α * b * (r * t)| = α * (|b| * (|r| * |t|)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα]
      ring
    rw [e]
    have h4 : |b| * (|r| * |t|) ≤ 1 * (|r| * T) :=
      mul_le_mul hb (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
        (by positivity) zero_le_one
    calc α * (|b| * (|r| * |t|)) ≤ α * (1 * (|r| * T)) := mul_le_mul_of_nonneg_left h4 hα
      _ = α * (|r| * T) := by ring
  rw [abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (add_le_add h1 h3)) hg (abs_nonneg _)
    (by positivity)

theorem integral_mul_timeDerivative_reverseHypercontractive {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G) {c : ℝ} (hc : 0 < c) (hFc : ∀ z, F z ∈ Icc c 1)
    (hGc : ∀ z, G z ∈ Icc c 1) {α r : ℝ} (hα : 1 ≤ α) (hr : |r| ≤ 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    s * ∫ y, α * ornsteinUhlenbeck s F y ^ (α - 1) *
        ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y *
          ornsteinUhlenbeckTimeDerivative s F y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ y, ∑ i, (α * ((α - 1) * ornsteinUhlenbeck s F y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s F y (EuclideanSpace.basisFun (Fin n) ℝ i)) *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y +
        α * ornsteinUhlenbeck s F y ^ (α - 1) * (r * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s G x ^ (α - 1) *
            ornsteinUhlenbeckGradient s G x (EuclideanSpace.basisFun (Fin n) ℝ i)) y)) *
        ornsteinUhlenbeckGradient s F y (EuclideanSpace.basisFun (Fin n) ℝ i)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hF0 : ∀ z, F z ∈ Icc 0 1 := fun z ↦ ⟨hc.le.trans (hFc z).1, (hFc z).2⟩
  have hG0 : ∀ z, G z ∈ Icc 0 1 := fun z ↦ ⟨hc.le.trans (hGc z).1, (hGc z).2⟩
  have hF1 : ∀ z, |F z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hF0
  have hG1 : ∀ z, |G z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hG0
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hα1 : (0 : ℝ) ≤ α - 1 := by linarith
  have hU : ∀ y, ornsteinUhlenbeck s F y ∈ Icc c 1 :=
    ornsteinUhlenbeck_mem_Icc_of_mem_Icc hF hc.le hFc s
  have hV : ∀ y, ornsteinUhlenbeck s G y ∈ Icc c 1 :=
    ornsteinUhlenbeck_mem_Icc_of_mem_Icc hG hc.le hGc s
  have hUm := measurable_ornsteinUhlenbeck hF s
  have hVm := measurable_ornsteinUhlenbeck hG s
  set C := s / √(1 - s ^ 2)
  have hgF : ∀ y (e : EuclideanSpace ℝ (Fin n)), ‖e‖ = 1 →
      |ornsteinUhlenbeckGradient s F y e| ≤ C := fun y e he ↦ by
    have h := abs_ornsteinUhlenbeckGradient_le hF1 hs' y he
    rwa [abs_of_pos hs.1] at h
  have hgG : ∀ y (e : EuclideanSpace ℝ (Fin n)), ‖e‖ = 1 →
      |ornsteinUhlenbeckGradient s G y e| ≤ C := fun y e he ↦ by
    have h := abs_ornsteinUhlenbeckGradient_le hG1 hs' y he
    rwa [abs_of_pos hs.1] at h
  have hpow : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), (∀ y, w y ∈ Icc c 1) → ∀ (e : ℝ), 0 ≤ e →
      ∀ y, |w y ^ e| ≤ 1 := fun w hw e he y ↦ by
    have h0 := lt_of_lt_of_le hc (hw y).1
    rw [abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    exact Real.rpow_le_one h0.le (hw y).2 he
  have hW : ∀ y, |ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y| ≤ 1 :=
    abs_ornsteinUhlenbeck_le_of_bounded (hpow _ hV α hα0) hr
  have hT : ∀ (e : EuclideanSpace ℝ (Fin n)), ‖e‖ = 1 → ∀ y,
      |ornsteinUhlenbeck r (fun x ↦ α * ornsteinUhlenbeck s G x ^ (α - 1) *
        ornsteinUhlenbeckGradient s G x e) y| ≤ α * C := by
    intro e he y
    refine abs_ornsteinUhlenbeck_le_of_bounded (fun x ↦ ?_) hr y
    rw [abs_mul, abs_mul, abs_of_nonneg hα0]
    calc α * |ornsteinUhlenbeck s G x ^ (α - 1)| * |ornsteinUhlenbeckGradient s G x e| ≤
        α * 1 * C := mul_le_mul (mul_le_mul_of_nonneg_left (hpow _ hV _ hα1 x) hα0)
          (hgG x e he) (abs_nonneg _) (by positivity)
      _ = α * C := by ring
  have hκ : ∀ y, |ornsteinUhlenbeck s F y ^ (α - 1 - 1)| ≤ c ^ (α - 1 - 1) + 1 := fun y ↦ by
    have h0 := lt_of_lt_of_le hc (hU y).1
    rw [abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    exact rpow_le_add_one_of_mem_Icc hc (hU y)
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  refine integral_mul_ornsteinUhlenbeckTimeDerivative_eq hF hF1 hs
    (P := fun y ↦ α * ornsteinUhlenbeck s F y ^ (α - 1) *
      ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y)
    (R := fun i y ↦ α * ((α - 1) * ornsteinUhlenbeck s F y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s F y (b i)) *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y +
        α * ornsteinUhlenbeck s F y ^ (α - 1) * (r * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s G x ^ (α - 1) * ornsteinUhlenbeckGradient s G x (b i)) y))
    ?_ ?_ (M := α) (M' := (α * ((α - 1) * (c ^ (α - 1 - 1) + 1) * C) + α * (|r| * (α * C))) * C)
    (fun y ↦ ?_) (fun i y ↦ ?_) (fun i y ↦ ?_)
  · have h := ((hUm.pow_const (α - 1)).const_mul α).mul
      (measurable_ornsteinUhlenbeck (hVm.pow_const α) r)
    exact h
  · intro i
    have h := ((((hUm.pow_const (α - 1 - 1)).const_mul (α - 1)).mul
      (measurable_ornsteinUhlenbeckGradient hF s (b i))).const_mul α).mul
        (measurable_ornsteinUhlenbeck (hVm.pow_const α) r) |>.add
      (((hUm.pow_const (α - 1)).const_mul α).mul ((measurable_ornsteinUhlenbeck
        (((hVm.pow_const (α - 1)).const_mul α).mul
          (measurable_ornsteinUhlenbeckGradient hG s (b i))) r).const_mul r))
    exact h
  · rw [abs_mul, abs_mul, abs_of_nonneg hα0]
    calc α * |ornsteinUhlenbeck s F y ^ (α - 1)| *
          |ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y| ≤ α * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpow _ hU _ hα1 y) hα0) (hW y)
            (abs_nonneg _) (by positivity)
      _ = α := by ring
  · exact abs_reverseHypercontractive_term_le hα0 hα1 (hκ y) (hgF y _ (b.orthonormal.1 i))
      (hW y) (hpow _ hU _ hα1 y) (hT _ (b.orthonormal.1 i) y)
  · have hl := hasDerivAt_ornsteinUhlenbeck_line_of_abs_le_one hF hF1 hs' y (b i)
    have hne : ornsteinUhlenbeck s F (y + (0 : ℝ) • b i) ≠ 0 := by
      rw [zero_smul, add_zero]
      exact (lt_of_lt_of_le hc (hU y).1).ne'
    have hp := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hne)).comp 0 hl
    have hw := hasDerivAt_ornsteinUhlenbeck_rpow_line hG hG0 hα hs' r y (b.orthonormal.1 i)
    have h := (hp.const_mul α).mul hw
    simp only [Function.comp_def, zero_smul, add_zero] at h
    convert h using 1

theorem integrable_reverseHypercontractive_term {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G) {c : ℝ} (hc : 0 < c) (hFc : ∀ z, F z ∈ Icc c 1)
    (hGc : ∀ z, G z ∈ Icc c 1) {α r : ℝ} (hα : 1 ≤ α) (hr : |r| ≤ 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (i : Fin n) :
    Integrable (fun y ↦ (α * ((α - 1) * ornsteinUhlenbeck s F y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s F y (EuclideanSpace.basisFun (Fin n) ℝ i)) *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y +
        α * ornsteinUhlenbeck s F y ^ (α - 1) * (r * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s G x ^ (α - 1) *
            ornsteinUhlenbeckGradient s G x (EuclideanSpace.basisFun (Fin n) ℝ i)) y)) *
        ornsteinUhlenbeckGradient s F y (EuclideanSpace.basisFun (Fin n) ℝ i))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hF0 : ∀ z, F z ∈ Icc 0 1 := fun z ↦ ⟨hc.le.trans (hFc z).1, (hFc z).2⟩
  have hG0 : ∀ z, G z ∈ Icc 0 1 := fun z ↦ ⟨hc.le.trans (hGc z).1, (hGc z).2⟩
  have hF1 : ∀ z, |F z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hF0
  have hG1 : ∀ z, |G z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hG0
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hα1 : (0 : ℝ) ≤ α - 1 := by linarith
  have hU : ∀ y, ornsteinUhlenbeck s F y ∈ Icc c 1 :=
    ornsteinUhlenbeck_mem_Icc_of_mem_Icc hF hc.le hFc s
  have hV : ∀ y, ornsteinUhlenbeck s G y ∈ Icc c 1 :=
    ornsteinUhlenbeck_mem_Icc_of_mem_Icc hG hc.le hGc s
  have hUm := measurable_ornsteinUhlenbeck hF s
  have hVm := measurable_ornsteinUhlenbeck hG s
  set C := s / √(1 - s ^ 2)
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hgF : ∀ y, |ornsteinUhlenbeckGradient s F y (b i)| ≤ C := fun y ↦ by
    have h := abs_ornsteinUhlenbeckGradient_le hF1 hs' y (b.orthonormal.1 i)
    rwa [abs_of_pos hs.1] at h
  have hgG : ∀ y, |ornsteinUhlenbeckGradient s G y (b i)| ≤ C := fun y ↦ by
    have h := abs_ornsteinUhlenbeckGradient_le hG1 hs' y (b.orthonormal.1 i)
    rwa [abs_of_pos hs.1] at h
  have hpow : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), (∀ y, w y ∈ Icc c 1) → ∀ (e : ℝ), 0 ≤ e →
      ∀ y, |w y ^ e| ≤ 1 := fun w hw e he y ↦ by
    have h0 := lt_of_lt_of_le hc (hw y).1
    rw [abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    exact Real.rpow_le_one h0.le (hw y).2 he
  have hW : ∀ y, |ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y| ≤ 1 :=
    abs_ornsteinUhlenbeck_le_of_bounded (hpow _ hV α hα0) hr
  have hT : ∀ y, |ornsteinUhlenbeck r (fun x ↦ α * ornsteinUhlenbeck s G x ^ (α - 1) *
      ornsteinUhlenbeckGradient s G x (b i)) y| ≤ α * C := by
    intro y
    refine abs_ornsteinUhlenbeck_le_of_bounded (fun x ↦ ?_) hr y
    rw [abs_mul, abs_mul, abs_of_nonneg hα0]
    calc α * |ornsteinUhlenbeck s G x ^ (α - 1)| * |ornsteinUhlenbeckGradient s G x (b i)| ≤
        α * 1 * C := mul_le_mul (mul_le_mul_of_nonneg_left (hpow _ hV _ hα1 x) hα0)
          (hgG x) (abs_nonneg _) (by positivity)
      _ = α * C := by ring
  have hκ : ∀ y, |ornsteinUhlenbeck s F y ^ (α - 1 - 1)| ≤ c ^ (α - 1 - 1) + 1 := fun y ↦ by
    have h0 := lt_of_lt_of_le hc (hU y).1
    rw [abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    exact rpow_le_add_one_of_mem_Icc hc (hU y)
  have hm : Measurable fun y ↦ (α * ((α - 1) * ornsteinUhlenbeck s F y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s F y (b i)) *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y +
        α * ornsteinUhlenbeck s F y ^ (α - 1) * (r * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s G x ^ (α - 1) * ornsteinUhlenbeckGradient s G x (b i)) y)) *
        ornsteinUhlenbeckGradient s F y (b i) := by
    have h := (((((hUm.pow_const (α - 1 - 1)).const_mul (α - 1)).mul
      (measurable_ornsteinUhlenbeckGradient hF s (b i))).const_mul α).mul
        (measurable_ornsteinUhlenbeck (hVm.pow_const α) r) |>.add
      (((hUm.pow_const (α - 1)).const_mul α).mul ((measurable_ornsteinUhlenbeck
        (((hVm.pow_const (α - 1)).const_mul α).mul
          (measurable_ornsteinUhlenbeckGradient hG s (b i))) r).const_mul r))).mul
      (measurable_ornsteinUhlenbeckGradient hF s (b i))
    exact h
  refine (integrable_const ((α * ((α - 1) * (c ^ (α - 1 - 1) + 1) * C) +
    α * (|r| * (α * C))) * C)).mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_reverseHypercontractive_term_le hα0 hα1 (hκ y) (hgF y) (hW y) (hpow _ hU _ hα1 y)
    (hT y)

theorem integral_reverseHypercontractive_derivative_nonneg {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G) {c : ℝ} (hc : 0 < c) (hFc : ∀ z, F z ∈ Icc c 1)
    (hGc : ∀ z, G z ∈ Icc c 1) {α r : ℝ} (hα : 1 ≤ α) (hr : r ∈ Icc (0 : ℝ) 1)
    (hαr : α * r ≤ α - 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 ≤ ∫ y, (α * ornsteinUhlenbeck s F y ^ (α - 1) * ornsteinUhlenbeckTimeDerivative s F y *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y +
        ornsteinUhlenbeck s F y ^ α * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s G x ^ (α - 1) * ornsteinUhlenbeckTimeDerivative s G x) y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hr' : |r| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], hr.2⟩
  have hrI : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hF0 : ∀ z, F z ∈ Icc 0 1 := fun z ↦ ⟨hc.le.trans (hFc z).1, (hFc z).2⟩
  have hG0 : ∀ z, G z ∈ Icc 0 1 := fun z ↦ ⟨hc.le.trans (hGc z).1, (hGc z).2⟩
  have hF1 : ∀ z, |F z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hF0
  have hG1 : ∀ z, |G z| ≤ 1 := abs_le_one_of_mem_Icc le_rfl hG0
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hα1 : (0 : ℝ) ≤ α - 1 := by linarith
  have h1s := one_sub_sq_pos hs'
  have hU : ∀ y, ornsteinUhlenbeck s F y ∈ Icc c 1 :=
    ornsteinUhlenbeck_mem_Icc_of_mem_Icc hF hc.le hFc s
  have hV : ∀ y, ornsteinUhlenbeck s G y ∈ Icc c 1 :=
    ornsteinUhlenbeck_mem_Icc_of_mem_Icc hG hc.le hGc s
  have hUm := measurable_ornsteinUhlenbeck hF s
  have hVm := measurable_ornsteinUhlenbeck hG s
  have hpow : ∀ (w : EuclideanSpace ℝ (Fin n) → ℝ), (∀ y, w y ∈ Icc c 1) → ∀ (e : ℝ), 0 ≤ e →
      ∀ y, |w y ^ e| ≤ 1 := fun w hw e he y ↦ by
    have h0 := lt_of_lt_of_le hc (hw y).1
    rw [abs_of_nonneg (Real.rpow_nonneg h0.le _)]
    exact Real.rpow_le_one h0.le (hw y).2 he
  set C₀ := α * (2 * n * s / (1 - s ^ 2) + n / √(1 - s ^ 2))
  have hφlin : LinearGrowth (fun x ↦ α * ornsteinUhlenbeck s G x ^ (α - 1) *
      ornsteinUhlenbeckTimeDerivative s G x) := by
    refine ⟨((hVm.pow_const _).const_mul _).mul (measurable_ornsteinUhlenbeckTimeDerivative hG s),
      C₀, fun x ↦ ?_⟩
    have hT := abs_ornsteinUhlenbeckTimeDerivative_le hG hG1 hs x
    have hx := norm_nonneg x
    have hc1 : 0 ≤ n / √(1 - s ^ 2) := by positivity
    have hc2 : 0 ≤ 2 * n * s / (1 - s ^ 2) := by have := hs.1; positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hα0]
    have e : (n : ℝ) * ‖x‖ / √(1 - s ^ 2) = n / √(1 - s ^ 2) * ‖x‖ := by ring
    calc α * |ornsteinUhlenbeck s G x ^ (α - 1)| * |ornsteinUhlenbeckTimeDerivative s G x| ≤
        α * 1 * (n / √(1 - s ^ 2) * ‖x‖ + 2 * n * s / (1 - s ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpow _ hV _ hα1 x) hα0) (by linarith)
            (abs_nonneg _) (by positivity)
      _ ≤ C₀ * (1 + ‖x‖) := by
          simp only [C₀]
          nlinarith [mul_nonneg hα0 hc1, mul_nonneg hα0 hc2, mul_nonneg (mul_nonneg hα0 hc1) hx,
            mul_nonneg (mul_nonneg hα0 hc2) hx]
  have hUlin : LinearGrowth (fun x ↦ ornsteinUhlenbeck s F x ^ α) :=
    linearGrowth_of_abs_le (hUm.pow_const α) (hpow _ hU α hα0)
  have hW : ∀ y, |ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y| ≤ 1 :=
    abs_ornsteinUhlenbeck_le_of_bounded (hpow _ hV α hα0) hr'
  have hA : Integrable (fun y ↦ α * ornsteinUhlenbeck s F y ^ (α - 1) *
      ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y *
        ornsteinUhlenbeckTimeDerivative s F y) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine integrable_mul_ornsteinUhlenbeckTimeDerivative hF hF1 hs (M := α)
      (((hUm.pow_const _).const_mul _).mul (measurable_ornsteinUhlenbeck (hVm.pow_const α) r))
      fun y ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα0]
    calc α * |ornsteinUhlenbeck s F y ^ (α - 1)| *
          |ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y| ≤ α * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpow _ hU _ hα1 y) hα0) (hW y)
            (abs_nonneg _) (by positivity)
      _ = α := by ring
  have hB := hUlin.integrable_mul (linearGrowth_ornsteinUhlenbeck hφlin hr')
  have e0 : ∫ y, (α * ornsteinUhlenbeck s F y ^ (α - 1) * ornsteinUhlenbeckTimeDerivative s F y *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y +
        ornsteinUhlenbeck s F y ^ α * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s G x ^ (α - 1) * ornsteinUhlenbeckTimeDerivative s G x) y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ y, (α * ornsteinUhlenbeck s F y ^ (α - 1) *
        ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y *
          ornsteinUhlenbeckTimeDerivative s F y +
        ornsteinUhlenbeck s F y ^ α * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s G x ^ (α - 1) * ornsteinUhlenbeckTimeDerivative s G x) y)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have e1 := integral_mul_ornsteinUhlenbeck_comm hUlin hφlin hrI
  have e2 : ∫ y, α * ornsteinUhlenbeck s G y ^ (α - 1) * ornsteinUhlenbeckTimeDerivative s G y *
        ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s F x ^ α) y
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ y, α * ornsteinUhlenbeck s G y ^ (α - 1) *
        ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s F x ^ α) y *
          ornsteinUhlenbeckTimeDerivative s G y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  rw [e0, integral_add hA hB, e1, e2]
  have h1 := integral_mul_timeDerivative_reverseHypercontractive hF hG hc hFc hGc hα hr' hs
  have h2 := integral_mul_timeDerivative_reverseHypercontractive hG hF hc hGc hFc hα hr' hs
  rw [integral_finsetSum _ fun i _ ↦
    integrable_reverseHypercontractive_term hF hG hc hFc hGc hα hr' hs i] at h1
  rw [integral_finsetSum _ fun i _ ↦
    integrable_reverseHypercontractive_term hG hF hc hGc hFc hα hr' hs i] at h2
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hgF : ∀ i y, |ornsteinUhlenbeckGradient s F y (b i)| ≤ s / √(1 - s ^ 2) := fun i y ↦ by
    have h := abs_ornsteinUhlenbeckGradient_le hF1 hs' y (b.orthonormal.1 i)
    rwa [abs_of_pos hs.1] at h
  have hgG : ∀ i y, |ornsteinUhlenbeckGradient s G y (b i)| ≤ s / √(1 - s ^ 2) := fun i y ↦ by
    have h := abs_ornsteinUhlenbeckGradient_le hG1 hs' y (b.orthonormal.1 i)
    rwa [abs_of_pos hs.1] at h
  have hterm : ∀ i, 0 ≤
      (∫ y, (α * ((α - 1) * ornsteinUhlenbeck s F y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s F y (b i)) *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y +
        α * ornsteinUhlenbeck s F y ^ (α - 1) * (r * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s G x ^ (α - 1) * ornsteinUhlenbeckGradient s G x (b i)) y)) *
        ornsteinUhlenbeckGradient s F y (b i) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) +
      ∫ y, (α * ((α - 1) * ornsteinUhlenbeck s G y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s G y (b i)) *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s F x ^ α) y +
        α * ornsteinUhlenbeck s G y ^ (α - 1) * (r * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s F x ^ (α - 1) * ornsteinUhlenbeckGradient s F x (b i)) y)) *
        ornsteinUhlenbeckGradient s G y (b i) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    intro i
    have hab : 0 ≤ (∫ y, (α * (α - 1) * ornsteinUhlenbeck s F y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s F y (b i) ^ 2 *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y +
        α * ornsteinUhlenbeck s F y ^ (α - 1) * r * ornsteinUhlenbeckGradient s F y (b i) *
          ornsteinUhlenbeck r (fun x ↦ α * ornsteinUhlenbeck s G x ^ (α - 1) *
            ornsteinUhlenbeckGradient s G x (b i)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))) +
        ∫ y, (α * (α - 1) * ornsteinUhlenbeck s G y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s G y (b i) ^ 2 *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s F x ^ α) y +
        α * ornsteinUhlenbeck s G y ^ (α - 1) * r * ornsteinUhlenbeckGradient s G y (b i) *
          ornsteinUhlenbeck r (fun x ↦ α * ornsteinUhlenbeck s F x ^ (α - 1) *
            ornsteinUhlenbeckGradient s F x (b i)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
      reverseHypercontractive_pair_integral_nonneg hUm hVm
        (measurable_ornsteinUhlenbeckGradient hF s (b i))
        (measurable_ornsteinUhlenbeckGradient hG s (b i)) hc hU hV (hgF i) (hgG i) hα hr hαr
    have eA : ∫ y, (α * ((α - 1) * ornsteinUhlenbeck s F y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s F y (b i)) *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y +
        α * ornsteinUhlenbeck s F y ^ (α - 1) * (r * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s G x ^ (α - 1) * ornsteinUhlenbeckGradient s G x (b i)) y)) *
        ornsteinUhlenbeckGradient s F y (b i) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
        ∫ y, (α * (α - 1) * ornsteinUhlenbeck s F y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s F y (b i) ^ 2 *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s G x ^ α) y +
        α * ornsteinUhlenbeck s F y ^ (α - 1) * r * ornsteinUhlenbeckGradient s F y (b i) *
          ornsteinUhlenbeck r (fun x ↦ α * ornsteinUhlenbeck s G x ^ (α - 1) *
            ornsteinUhlenbeckGradient s G x (b i)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
      integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    have eB : ∫ y, (α * ((α - 1) * ornsteinUhlenbeck s G y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s G y (b i)) *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s F x ^ α) y +
        α * ornsteinUhlenbeck s G y ^ (α - 1) * (r * ornsteinUhlenbeck r (fun x ↦ α *
          ornsteinUhlenbeck s F x ^ (α - 1) * ornsteinUhlenbeckGradient s F x (b i)) y)) *
        ornsteinUhlenbeckGradient s G y (b i) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
        ∫ y, (α * (α - 1) * ornsteinUhlenbeck s G y ^ (α - 1 - 1) *
          ornsteinUhlenbeckGradient s G y (b i) ^ 2 *
          ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s F x ^ α) y +
        α * ornsteinUhlenbeck s G y ^ (α - 1) * r * ornsteinUhlenbeckGradient s G y (b i) *
          ornsteinUhlenbeck r (fun x ↦ α * ornsteinUhlenbeck s F x ^ (α - 1) *
            ornsteinUhlenbeckGradient s F x (b i)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
      integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    rw [eA, eB]
    exact hab
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_add_distrib, ← h1, ← h2] at hsum
  have hs0 := hs.1
  nlinarith

theorem monotoneOn_reverseHypercontractiveInterpolation {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G) {c : ℝ} (hc : 0 < c) (hFc : ∀ z, F z ∈ Icc c 1)
    (hGc : ∀ z, G z ∈ Icc c 1) {α r : ℝ} (hα : 1 ≤ α) (hr : r ∈ Icc (0 : ℝ) 1)
    (hαr : α * r ≤ α - 1) {s₁ : ℝ} (hs₁ : s₁ < 1) :
    MonotoneOn (reverseHypercontractiveInterpolation α r F G) (Icc 0 s₁) := by
  have hF0 : ∀ z, F z ∈ Icc 0 1 := fun z ↦ ⟨hc.le.trans (hFc z).1, (hFc z).2⟩
  have hG0 : ∀ z, G z ∈ Icc 0 1 := fun z ↦ ⟨hc.le.trans (hGc z).1, (hGc z).2⟩
  have hr' : |r| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], hr.2⟩
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s₁)
    (continuousOn_reverseHypercontractiveInterpolation hF hF0 hG hG0 hα r hs₁)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [interior_Icc] at hs
    exact (hasDerivAt_reverseHypercontractiveInterpolation hF hF0 hG hG0 hα hr'
      ⟨hs.1, lt_trans hs.2 hs₁⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hs
    rw [(hasDerivAt_reverseHypercontractiveInterpolation hF hF0 hG hG0 hα hr'
      ⟨hs.1, lt_trans hs.2 hs₁⟩).deriv]
    exact integral_reverseHypercontractive_derivative_nonneg hF hG hc hFc hGc hα hr hαr
      ⟨hs.1, lt_trans hs.2 hs₁⟩

theorem reverse_hypercontractivity_of_mem_Icc {F G : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Measurable F) (hG : Measurable G) {c : ℝ} (hc : 0 < c) (hFc : ∀ z, F z ∈ Icc c 1)
    (hGc : ∀ z, G z ∈ Icc c 1) {α r : ℝ} (hα : 1 ≤ α) (hr : r ∈ Icc (0 : ℝ) 1)
    (hαr : α * r ≤ α - 1) {s₁ : ℝ} (hs₁ : s₁ ∈ Ico (0 : ℝ) 1) :
    (∫ z, F z ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ α *
        (∫ z, G z ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ^ α ≤
      ∫ y, F y ^ α * ornsteinUhlenbeck (s₁ * (r * s₁)) (fun x ↦ G x ^ α) y
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hF0 : ∀ z, F z ∈ Icc 0 1 := fun z ↦ ⟨hc.le.trans (hFc z).1, (hFc z).2⟩
  have hG0 : ∀ z, G z ∈ Icc 0 1 := fun z ↦ ⟨hc.le.trans (hGc z).1, (hGc z).2⟩
  have hα0 : (0 : ℝ) ≤ α := by linarith
  have hr' : |r| ≤ 1 := abs_le.2 ⟨by linarith [hr.1], hr.2⟩
  have hs₁I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁.1, hs₁.2.le⟩
  have hs₁I' : s₁ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs₁.1], hs₁.2.le⟩
  have hFα : ∀ z, F z ^ α ∈ Icc (0 : ℝ) 1 := fun z ↦ rpow_mem_Icc (hF0 z) hα0
  have hGα : ∀ z, G z ^ α ∈ Icc (0 : ℝ) 1 := fun z ↦ rpow_mem_Icc (hG0 z) hα0
  have hFαm : Measurable fun z ↦ F z ^ α := hF.pow_const α
  have hGαm : Measurable fun z ↦ G z ^ α := hG.pow_const α
  have hlinF := linearGrowth_of_abs_le_one hFαm (abs_le_one_of_mem_Icc le_rfl hFα)
  have hlinG := linearGrowth_of_abs_le_one hGαm (abs_le_one_of_mem_Icc le_rfl hGα)
  have hmono := monotoneOn_reverseHypercontractiveInterpolation hF hG hc hFc hGc hα hr hαr
    hs₁.2 ⟨le_rfl, hs₁.1⟩ ⟨hs₁.1, le_rfl⟩ hs₁.1
  rw [reverseHypercontractiveInterpolation_zero] at hmono
  refine hmono.trans ?_
  have hVα : ∀ x, ornsteinUhlenbeck s₁ G x ^ α ∈ Icc (0 : ℝ) 1 := fun x ↦
    rpow_mem_Icc (ornsteinUhlenbeck_mem_Icc_of_mem_Icc hG le_rfl hG0 s₁ x) hα0
  have hVαm : Measurable fun x ↦ ornsteinUhlenbeck s₁ G x ^ α :=
    (measurable_ornsteinUhlenbeck hG s₁).pow_const α
  have hTG := linearGrowth_ornsteinUhlenbeck hlinG (abs_le.2 ⟨by linarith [hs₁.1], hs₁.2.le⟩)
  have hTF := linearGrowth_ornsteinUhlenbeck hlinF (abs_le.2 ⟨by linarith [hs₁.1], hs₁.2.le⟩)
  have hRG := linearGrowth_ornsteinUhlenbeck hTG hr'
  have hstep : reverseHypercontractiveInterpolation α r F G s₁ ≤
      ∫ y, ornsteinUhlenbeck s₁ (fun z ↦ F z ^ α) y *
        ornsteinUhlenbeck r (ornsteinUhlenbeck s₁ (fun z ↦ G z ^ α)) y
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    unfold reverseHypercontractiveInterpolation
    refine integral_mono ?_ (hTF.integrable_mul hRG) fun y ↦ ?_
    · exact (linearGrowth_of_abs_le_one ((measurable_ornsteinUhlenbeck hF s₁).pow_const α)
        (abs_le_one_of_mem_Icc le_rfl fun y ↦ rpow_mem_Icc
          (ornsteinUhlenbeck_mem_Icc_of_mem_Icc hF le_rfl hF0 s₁ y) hα0)).integrable_mul
        (linearGrowth_ornsteinUhlenbeck (linearGrowth_of_abs_le_one hVαm
          (abs_le_one_of_mem_Icc le_rfl hVα)) hr')
    · have h1 := rpow_ornsteinUhlenbeck_le hF hF0 hα s₁ y
      have h2 : ornsteinUhlenbeck r (fun x ↦ ornsteinUhlenbeck s₁ G x ^ α) y ≤
          ornsteinUhlenbeck r (ornsteinUhlenbeck s₁ (fun z ↦ G z ^ α)) y :=
        ornsteinUhlenbeck_mono (linearGrowth_of_abs_le_one hVαm (abs_le_one_of_mem_Icc le_rfl hVα))
          hTG (fun x ↦ rpow_ornsteinUhlenbeck_le hG hG0 hα s₁ x) r y
      have h3 := (ornsteinUhlenbeck_mem_Icc_of_mem_Icc
        ((measurable_ornsteinUhlenbeck hG s₁).pow_const α)
        le_rfl hVα r y).1
      have h4 := (ornsteinUhlenbeck_mem_Icc_of_mem_Icc hFαm le_rfl hFα s₁ y).1
      exact mul_le_mul h1 h2 h3 h4
  refine hstep.trans (le_of_eq ?_)
  have hc1 : ornsteinUhlenbeck r (ornsteinUhlenbeck s₁ (fun z ↦ G z ^ α)) =
      ornsteinUhlenbeck (r * s₁) (fun z ↦ G z ^ α) := ornsteinUhlenbeck_comp hlinG hr hs₁I
  have hc2 : ornsteinUhlenbeck s₁ (ornsteinUhlenbeck (r * s₁) (fun z ↦ G z ^ α)) =
      ornsteinUhlenbeck (s₁ * (r * s₁)) (fun z ↦ G z ^ α) :=
    ornsteinUhlenbeck_comp hlinG hs₁I ⟨mul_nonneg hr.1 hs₁.1, by nlinarith [hr.2, hs₁.2, hr.1,
      hs₁.1]⟩
  have hRG' := linearGrowth_ornsteinUhlenbeck hlinG (abs_le.2 ⟨by nlinarith [hr.2, hs₁.2, hr.1,
    hs₁.1], by nlinarith [hr.2, hs₁.2, hr.1, hs₁.1]⟩ : |r * s₁| ≤ 1)
  rw [hc1, ← hc2]
  have e := integral_mul_ornsteinUhlenbeck_comm hRG' hlinF hs₁I'
  rw [← e]
  congr 1
  ext y
  ring

end B0124
