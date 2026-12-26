module

public import B0129.NormalBounds
public import B0129.Statements.Main
public import B0070.Robust.SmallCorrelation
public import B0070.Normal.Quantile

@[expose] public section

namespace B0129

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace
open B0070

theorem phi_le_normalCdf_add_one_sub (b : ℝ) :
    phi (|b| + 1) ≤ normalCdf (b + 1) - normalCdf b := by
  have := phi_mul_sub_le_normalCdf_sub (R := |b| + 1) (x := b) (y := b + 1) (by linarith)
    (by cases abs_cases b <;> linarith) (by cases abs_cases b <;> linarith)
  rwa [show b + 1 - b = 1 by ring, mul_one] at this

theorem phi_le_normalCdf_sub_sub_one (b : ℝ) :
    phi (|b| + 1) ≤ normalCdf b - normalCdf (b - 1) := by
  have := phi_mul_sub_le_normalCdf_sub (R := |b| + 1) (x := b - 1) (y := b) (by linarith)
    (by cases abs_cases b <;> linarith) (by cases abs_cases b <;> linarith)
  rwa [show b - (b - 1) = 1 by ring, mul_one] at this

theorem normalQuantile_add_spec {b m : ℝ} (hm0 : 0 < m) (hm : m ≤ phi (|b| + 1)) :
    normalCdf (normalQuantile (normalCdf b + m)) = normalCdf b + m ∧
      b < normalQuantile (normalCdf b + m) ∧ normalQuantile (normalCdf b + m) ≤ b + 1 ∧
      phi (|b| + 1) * (normalQuantile (normalCdf b + m) - b) ≤ m := by
  have h1 := phi_le_normalCdf_add_one_sub b
  have h2 := normalCdf_lt_one (b + 1)
  have hq := normalCdf_normalQuantile (q := normalCdf b + m)
    ⟨by linarith [normalCdf_pos b], by linarith⟩
  set q := normalQuantile (normalCdf b + m)
  have hbq : b < q := strictMono_normalCdf.lt_iff_lt.1 (by rw [hq]; linarith)
  have hq1 : q ≤ b + 1 := by
    by_contra h
    have := strictMono_normalCdf (not_le.1 h)
    linarith
  refine ⟨hq, hbq, hq1, ?_⟩
  have := phi_mul_sub_le_normalCdf_sub (R := |b| + 1) hbq.le
    (by cases abs_cases b <;> linarith) (by cases abs_cases b <;> linarith)
  linarith

theorem normalQuantile_sub_spec {b m : ℝ} (hm0 : 0 < m) (hm : m ≤ phi (|b| + 1)) :
    normalCdf (normalQuantile (normalCdf b - m)) = normalCdf b - m ∧
      normalQuantile (normalCdf b - m) < b ∧ b - 1 ≤ normalQuantile (normalCdf b - m) ∧
      phi (|b| + 1) * (b - normalQuantile (normalCdf b - m)) ≤ m := by
  have h1 := phi_le_normalCdf_sub_sub_one b
  have h2 := normalCdf_pos (b - 1)
  have hp := normalCdf_normalQuantile (q := normalCdf b - m)
    ⟨by linarith, by linarith [normalCdf_lt_one b]⟩
  set p := normalQuantile (normalCdf b - m)
  have hpb : p < b := strictMono_normalCdf.lt_iff_lt.1 (by rw [hp]; linarith)
  have hp1 : b - 1 ≤ p := by
    by_contra h
    have := strictMono_normalCdf (not_le.1 h)
    linarith
  refine ⟨hp, hpb, hp1, ?_⟩
  have := phi_mul_sub_le_normalCdf_sub (R := |b| + 1) hpb.le
    (by cases abs_cases b <;> linarith) (by cases abs_cases b <;> linarith)
  linarith

variable {n : ℕ}

theorem indicator_halfSpace_eq_ite (u : EuclideanSpace ℝ (Fin n)) (q : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (halfSpace u q).indicator g x = if q ≤ ⟪u, x⟫ then g x else 0 := by
  simp only [Set.indicator_apply, halfSpace, mem_ofPred_eq]

theorem indicator_union_diff_halfSpace {u : EuclideanSpace ℝ (Fin n)} {p b q : ℝ} (hpb : p < b)
    (hbq : b < q) (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator g x =
      (halfSpace u p).indicator g x - (halfSpace u b).indicator g x +
        (halfSpace u q).indicator g x := by
  simp only [Set.indicator_apply, mem_union, mem_sdiff, halfSpace, mem_ofPred_eq]
  by_cases h1 : p ≤ ⟪u, x⟫ <;> by_cases h2 : b ≤ ⟪u, x⟫ <;> by_cases h3 : q ≤ ⟪u, x⟫ <;>
    simp [h1, h2, h3] <;> linarith

theorem measurableSet_union_diff_halfSpace (u : EuclideanSpace ℝ (Fin n)) (p b q : ℝ) :
    MeasurableSet ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q) :=
  ((measurableSet_halfSpace u p).diff (measurableSet_halfSpace u b)).union
    (measurableSet_halfSpace u q)

theorem integral_indicator_halfSpace_one {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (q : ℝ) : ∫ x, (halfSpace u q).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ∂γ[n] =
      1 - normalCdf q := by
  rw [integral_indicator_one (measurableSet_halfSpace u q), stdGaussian_real_halfSpace hu]

theorem stdGaussian_real_union_diff_halfSpace {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {p b q : ℝ} (hpb : p < b) (hbq : b < q)
    (hmeasure : normalCdf q - normalCdf b = normalCdf b - normalCdf p) :
    (γ[n]).real ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q) =
      (γ[n]).real (halfSpace u b) := by
  have hi : ∀ r, Integrable ((halfSpace u r).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (γ[n]) := fun r ↦ (linearGrowth_indicator (measurableSet_halfSpace u r)).integrable
  rw [← integral_indicator_one (measurableSet_union_diff_halfSpace u p b q),
    stdGaussian_real_halfSpace hu]
  simp_rw [indicator_union_diff_halfSpace hpb hbq]
  rw [integral_add (f := fun x ↦ (halfSpace u p).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
      (halfSpace u b).indicator 1 x) ((hi p).sub (hi b)) (hi q), integral_sub (hi p) (hi b),
    integral_indicator_halfSpace_one hu, integral_indicator_halfSpace_one hu,
    integral_indicator_halfSpace_one hu]
  linarith

theorem ornsteinUhlenbeck_indicator_sub_union_diff {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {p b q ρ : ℝ} (hpb : p < b) (hbq : b < q) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ (fun y ↦ (halfSpace u b).indicator 1 y -
        ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator 1 y) x =
      2 * normalCdf ((ρ * ⟪u, x⟫ - b) / √(1 - ρ ^ 2)) -
        normalCdf ((ρ * ⟪u, x⟫ - p) / √(1 - ρ ^ 2)) -
        normalCdf ((ρ * ⟪u, x⟫ - q) / √(1 - ρ ^ 2)) := by
  have hl : ∀ r, LinearGrowth ((halfSpace u r).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    fun r ↦ linearGrowth_indicator (measurableSet_halfSpace u r)
  have hfun : (fun y ↦ (halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y -
      ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator 1 y) =
      fun y ↦ 2 * (halfSpace u b).indicator 1 y - (halfSpace u p).indicator 1 y -
        (halfSpace u q).indicator 1 y := by
    funext y
    rw [indicator_union_diff_halfSpace hpb hbq]
    ring
  rw [hfun, ornsteinUhlenbeck_sub (((hl b).const_mul 2).sub (hl p)) (hl q),
    ornsteinUhlenbeck_sub ((hl b).const_mul 2) (hl p), ornsteinUhlenbeck_const_mul,
    ornsteinUhlenbeck_indicator_halfSpace hu b hρ, ornsteinUhlenbeck_indicator_halfSpace hu p hρ,
    ornsteinUhlenbeck_indicator_halfSpace hu q hρ]

theorem abs_add_sub_two_mul_le {p b q : ℝ}
    (hmeasure : normalCdf q - normalCdf b = normalCdf b - normalCdf p) :
    |q + p - 2 * b| ≤ ((q - b) ^ 2 + (p - b) ^ 2) / phi b := by
  have d1 := abs_normalCdf_sub_sub_le b (q - b)
  have d2 := abs_normalCdf_sub_sub_le b (p - b)
  rw [show b + (q - b) = q by ring] at d1
  rw [show b + (p - b) = p by ring] at d2
  have ht : phi b * (q + p - 2 * b) =
      -(normalCdf q - normalCdf b - phi b * (q - b)) -
        (normalCdf p - normalCdf b - phi b * (p - b)) := by linear_combination hmeasure
  rw [le_div_iff₀ (phi_pos b)]
  have e : |q + p - 2 * b| * phi b = |phi b * (q + p - 2 * b)| := by
    rw [abs_mul, abs_of_pos (phi_pos b), mul_comm]
  rw [e, ht]
  obtain ⟨h1, h2⟩ := abs_le.1 d1
  obtain ⟨h3, h4⟩ := abs_le.1 d2
  rw [abs_le]
  constructor <;> linarith

theorem abs_two_mul_normalCdf_sub_le {p b q a s : ℝ} (hs : 0 < s)
    (hmeasure : normalCdf q - normalCdf b = normalCdf b - normalCdf p) :
    |2 * normalCdf ((a - b) / s) - normalCdf ((a - p) / s) - normalCdf ((a - q) / s)| ≤
      ((q - b) ^ 2 + (p - b) ^ 2) * (1 / s ^ 2 + 1 / (s * phi b)) := by
  have e1 := abs_normalCdf_sub_div_sub_le a hs b (q - b)
  have e2 := abs_normalCdf_sub_div_sub_le a hs b (p - b)
  rw [show b + (q - b) = q by ring] at e1
  rw [show b + (p - b) = p by ring] at e2
  have ht := abs_add_sub_two_mul_le hmeasure
  set w := phi ((a - b) / s)
  have hw0 : 0 < w := phi_pos _
  have hw1 : w ≤ 1 := phi_le_one _
  have hid : 2 * normalCdf ((a - b) / s) - normalCdf ((a - p) / s) - normalCdf ((a - q) / s) =
      -(normalCdf ((a - q) / s) - normalCdf ((a - b) / s) + w / s * (q - b)) -
        (normalCdf ((a - p) / s) - normalCdf ((a - b) / s) + w / s * (p - b)) +
        w / s * (q + p - 2 * b) := by ring
  have h3 : |w / s * (q + p - 2 * b)| ≤ ((q - b) ^ 2 + (p - b) ^ 2) / (s * phi b) := by
    rw [abs_mul, abs_of_pos (div_pos hw0 hs)]
    calc w / s * |q + p - 2 * b| ≤ 1 / s * (((q - b) ^ 2 + (p - b) ^ 2) / phi b) :=
          mul_le_mul (div_le_div_of_nonneg_right hw1 hs.le) ht (abs_nonneg _) (by positivity)
      _ = ((q - b) ^ 2 + (p - b) ^ 2) / (s * phi b) := by
          field_simp
  rw [hid]
  obtain ⟨a1, a2⟩ := abs_le.1 e1
  obtain ⟨a3, a4⟩ := abs_le.1 e2
  obtain ⟨a5, a6⟩ := abs_le.1 h3
  have ex : ((q - b) ^ 2 + (p - b) ^ 2) * (1 / s ^ 2 + 1 / (s * phi b)) =
      (q - b) ^ 2 / s ^ 2 + (p - b) ^ 2 / s ^ 2 + ((q - b) ^ 2 + (p - b) ^ 2) / (s * phi b) := by
    ring
  rw [ex, abs_le]
  constructor <;> linarith

theorem abs_indicator_sub_union_diff_le {u : EuclideanSpace ℝ (Fin n)} {p b q : ℝ} (hpb : p < b)
    (hbq : b < q) (x : EuclideanSpace ℝ (Fin n)) :
    |(halfSpace u b).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
        ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator 1 x| ≤
      (halfSpace u p).indicator 1 x - (halfSpace u q).indicator 1 x := by
  rw [indicator_union_diff_halfSpace hpb hbq]
  simp only [indicator_halfSpace_eq_ite, Pi.one_apply]
  by_cases h1 : p ≤ ⟪u, x⟫ <;> by_cases h2 : b ≤ ⟪u, x⟫ <;> by_cases h3 : q ≤ ⟪u, x⟫ <;>
    simp [h1, h2, h3] <;> linarith

theorem abs_integral_indicator_sub_mul_le {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {p b q ρ : ℝ} (hpb : p < b) (hbq : b < q) (hρ : ρ ∈ Ioo (-1 : ℝ) 1)
    (hmeasure : normalCdf q - normalCdf b = normalCdf b - normalCdf p) :
    |∫ x, ((halfSpace u b).indicator 1 x -
        ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator 1 x) *
        ornsteinUhlenbeck ρ (fun y ↦ (halfSpace u b).indicator 1 y -
          ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator 1 y) x ∂γ[n]| ≤
      ((q - b) ^ 2 + (p - b) ^ 2) * (1 / (1 - ρ ^ 2) + 1 / (√(1 - ρ ^ 2) * phi b)) *
        (normalCdf q - normalCdf p) := by
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith [hρ.1, hρ.2])
  have hs2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
  set K := ((q - b) ^ 2 + (p - b) ^ 2) * (1 / (1 - ρ ^ 2) + 1 / (√(1 - ρ ^ 2) * phi b))
  have hK : 0 ≤ K := mul_nonneg (by positivity) (add_nonneg
    (div_nonneg zero_le_one (by nlinarith [hρ.1, hρ.2]))
    (div_nonneg zero_le_one (mul_nonneg hs.le (phi_pos b).le)))
  have hi : ∀ r, Integrable ((halfSpace u r).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (γ[n]) := fun r ↦ (linearGrowth_indicator (measurableSet_halfSpace u r)).integrable
  have hg : Integrable (fun x ↦ K * ((halfSpace u p).indicator
      (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - (halfSpace u q).indicator 1 x)) (γ[n]) :=
    ((hi p).sub (hi q)).const_mul K
  have h := norm_integral_le_of_norm_le (f := fun x ↦ ((halfSpace u b).indicator
      (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
        ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator 1 x) *
      ornsteinUhlenbeck ρ (fun y ↦ (halfSpace u b).indicator 1 y -
        ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator 1 y) x) hg
    (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, ornsteinUhlenbeck_indicator_sub_union_diff hu hpb hbq hρ, abs_mul]
    have h1 := abs_indicator_sub_union_diff_le (u := u) hpb hbq x
    have h2 := abs_two_mul_normalCdf_sub_le (a := ρ * ⟪u, x⟫) hs hmeasure
    rw [hs2] at h2
    calc _ ≤ ((halfSpace u p).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x -
          (halfSpace u q).indicator 1 x) * K :=
          mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = _ := by ring)
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_sub (hi p) (hi q), integral_indicator_halfSpace_one hu,
    integral_indicator_halfSpace_one hu]
  ring


theorem integral_indicator_sub_union_diff_ge {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {p b q ρ : ℝ} (hpb : p < b) (hbq : b < q) (hp1 : b - 1 ≤ p) (hq1 : q ≤ b + 1)
    (hmeasure : normalCdf q - normalCdf b = normalCdf b - normalCdf p) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ρ / √(1 - ρ ^ 2) * phi (|(ρ * b - b) / √(1 - ρ ^ 2)| + ρ / √(1 - ρ ^ 2)) *
        phi (|b| + 1) * ((q - b) ^ 2 + (p - b) ^ 2) / 4 ≤
      ∫ x, ((halfSpace u b).indicator 1 x -
          ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] := by
  have hA := measurableSet_union_diff_halfSpace u p b q
  rw [integral_indicator_sub_mul_ornsteinUhlenbeck hA hu
    (stdGaussian_real_union_diff_halfSpace hu hpb hbq hmeasure).symm hρ0.le hρ1]
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set s := √(1 - ρ ^ 2) with hs_def
  set z := (ρ * b - b) / s with hz_def
  set R := |z| + ρ / s with hR_def
  have hρs : 0 ≤ ρ / s := by positivity
  have hzR1 : -R ≤ z := by rw [hR_def]; cases abs_cases z <;> linarith
  have hzR2 : z ≤ R := by rw [hR_def]; cases abs_cases z <;> linarith
  have hφR := phi_pos R
  have hφB := phi_pos (|b| + 1)
  have hi : ∀ r, Integrable ((halfSpace u r).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
      (γ[n]) := fun r ↦ (linearGrowth_indicator (measurableSet_halfSpace u r)).integrable
  set c := ρ / s * phi R with hc_def
  have hc : 0 ≤ c := by positivity
  have hw : ∀ y : ℝ, (ρ * y - b) / s = z + ρ / s * (y - b) := fun y ↦ by rw [hz_def]; ring
  have hDa : ∀ y : ℝ, (b + q) / 2 ≤ y → y < q →
      c * ((q - b) / 2) ≤ normalCdf ((ρ * y - b) / s) - normalCdf z := by
    intro y ha hb'
    have h1 : ρ / s * ((q - b) / 2) ≤ ρ / s * (y - b) :=
      mul_le_mul_of_nonneg_left (by linarith) hρs
    have h2 : ρ / s * (y - b) ≤ ρ / s := mul_le_of_le_one_right hρs (by linarith)
    have h0 : 0 ≤ ρ / s * ((q - b) / 2) := mul_nonneg hρs (by linarith)
    rw [hw y]
    have hl := phi_mul_sub_le_normalCdf_sub (R := R) (x := z) (y := z + ρ / s * (y - b))
      (by linarith) hzR1 (by rw [hR_def]; cases abs_cases z <;> linarith)
    rw [add_sub_cancel_left] at hl
    calc c * ((q - b) / 2) = phi R * (ρ / s * ((q - b) / 2)) := by rw [hc_def]; ring
      _ ≤ phi R * (ρ / s * (y - b)) := mul_le_mul_of_nonneg_left h1 hφR.le
      _ ≤ _ := hl
  have hDb : ∀ y : ℝ, p ≤ y → y < (p + b) / 2 →
      c * ((b - p) / 2) ≤ normalCdf z - normalCdf ((ρ * y - b) / s) := by
    intro y ha hb'
    have h1 : ρ / s * ((b - p) / 2) ≤ ρ / s * (b - y) :=
      mul_le_mul_of_nonneg_left (by linarith) hρs
    have h2 : ρ / s * (b - y) ≤ ρ / s := mul_le_of_le_one_right hρs (by linarith)
    have h0 : 0 ≤ ρ / s * ((b - p) / 2) := mul_nonneg hρs (by linarith)
    have e : z + ρ / s * (y - b) = z - ρ / s * (b - y) := by ring
    rw [hw y, e]
    have hl := phi_mul_sub_le_normalCdf_sub (R := R) (x := z - ρ / s * (b - y)) (y := z)
      (by linarith) (by rw [hR_def]; cases abs_cases z <;> linarith) hzR2
    rw [sub_sub_cancel] at hl
    calc c * ((b - p) / 2) = phi R * (ρ / s * ((b - p) / 2)) := by rw [hc_def]; ring
      _ ≤ phi R * (ρ / s * (b - y)) := mul_le_mul_of_nonneg_left h1 hφR.le
      _ ≤ _ := hl
  have hlow : Integrable (fun x ↦ c * ((q - b) / 2) * ((halfSpace u ((b + q) / 2)).indicator
      (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - (halfSpace u q).indicator 1 x) +
      c * ((b - p) / 2) * ((halfSpace u p).indicator 1 x -
        (halfSpace u ((p + b) / 2)).indicator 1 x)) (γ[n]) :=
    (((hi _).sub (hi q)).const_mul _).add (((hi p).sub (hi _)).const_mul _)
  have hhigh := (linearGrowth_abs_indicator_sub _ (halfSpace u b) hA
    (measurableSet_halfSpace u b)).integrable_mul
    (linearGrowth_abs_normalCdf_affine_sub u ρ b s)
  have hpt : ∀ x, c * ((q - b) / 2) * ((halfSpace u ((b + q) / 2)).indicator
      (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - (halfSpace u q).indicator 1 x) +
      c * ((b - p) / 2) * ((halfSpace u p).indicator 1 x -
        (halfSpace u ((p + b) / 2)).indicator 1 x) ≤
      |(halfSpace u b).indicator 1 x -
          ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator 1 x| *
        |normalCdf ((ρ * ⟪u, x⟫ - b) / s) - normalCdf z| := by
    intro x
    have hD0 := abs_nonneg (normalCdf ((ρ * ⟪u, x⟫ - b) / s) - normalCdf z)
    rw [indicator_union_diff_halfSpace hpb hbq]
    simp only [indicator_halfSpace_eq_ite, Pi.one_apply]
    by_cases h1 : (b + q) / 2 ≤ ⟪u, x⟫ ∧ ⟪u, x⟫ < q
    · rw [ite_eq_left h1.1, ite_eq_right (not_le.2 h1.2),
        ite_eq_left (show p ≤ ⟪u, x⟫ by linarith [h1.1]),
        ite_eq_left (show (p + b) / 2 ≤ ⟪u, x⟫ by linarith [h1.1]),
        ite_eq_left (show b ≤ ⟪u, x⟫ by linarith [h1.1])]
      have := hDa _ h1.1 h1.2
      have := le_abs_self (normalCdf ((ρ * ⟪u, x⟫ - b) / s) - normalCdf z)
      norm_num
      linarith
    by_cases h2 : p ≤ ⟪u, x⟫ ∧ ⟪u, x⟫ < (p + b) / 2
    · rw [ite_eq_right (show ¬ (b + q) / 2 ≤ ⟪u, x⟫ by linarith [h2.2]),
        ite_eq_right (show ¬ q ≤ ⟪u, x⟫ by linarith [h2.2]), ite_eq_left h2.1,
        ite_eq_right (not_le.2 h2.2),
        ite_eq_right (show ¬ b ≤ ⟪u, x⟫ by linarith [h2.2])]
      have := hDb _ h2.1 h2.2
      have := neg_abs_le (normalCdf ((ρ * ⟪u, x⟫ - b) / s) - normalCdf z)
      norm_num
      linarith
    · have e1 : ((if (b + q) / 2 ≤ ⟪u, x⟫ then (1 : ℝ) else 0) -
          if q ≤ ⟪u, x⟫ then 1 else 0) = 0 := by
        by_cases h : q ≤ ⟪u, x⟫
        · rw [ite_eq_left h, ite_eq_left (show (b + q) / 2 ≤ ⟪u, x⟫ by linarith)]
          ring
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h1 ⟨h', not_le.1 h⟩)]
          ring
      have e2 : ((if p ≤ ⟪u, x⟫ then (1 : ℝ) else 0) -
          if (p + b) / 2 ≤ ⟪u, x⟫ then 1 else 0) = 0 := by
        by_cases h : (p + b) / 2 ≤ ⟪u, x⟫
        · rw [ite_eq_left h, ite_eq_left (show p ≤ ⟪u, x⟫ by linarith)]
          ring
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h2 ⟨h', not_le.1 h⟩)]
          ring
      rw [e1, e2, mul_zero, mul_zero, add_zero]
      exact mul_nonneg (abs_nonneg _) hD0
  refine le_trans ?_ (integral_mono hlow hhigh hpt)
  rw [integral_add (f := fun x ↦ c * ((q - b) / 2) * ((halfSpace u ((b + q) / 2)).indicator
      (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - (halfSpace u q).indicator 1 x))
    (g := fun x ↦ c * ((b - p) / 2) * ((halfSpace u p).indicator
      (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - (halfSpace u ((p + b) / 2)).indicator 1 x))
    (((hi _).sub (hi q)).const_mul _) (((hi p).sub (hi _)).const_mul _),
    integral_const_mul, integral_const_mul, integral_sub (hi _) (hi q),
    integral_sub (hi p) (hi _), integral_indicator_halfSpace_one hu,
    integral_indicator_halfSpace_one hu, integral_indicator_halfSpace_one hu,
    integral_indicator_halfSpace_one hu]
  have k1 := phi_mul_sub_le_normalCdf_sub (R := |b| + 1) (x := (b + q) / 2) (y := q)
    (by linarith) (by cases abs_cases b <;> linarith) (by cases abs_cases b <;> linarith)
  have k2 := phi_mul_sub_le_normalCdf_sub (R := |b| + 1) (x := p) (y := (p + b) / 2)
    (by linarith) (by cases abs_cases b <;> linarith) (by cases abs_cases b <;> linarith)
  have l1 : c * ((q - b) / 2) * (phi (|b| + 1) * (q - (b + q) / 2)) ≤
      c * ((q - b) / 2) * (1 - normalCdf ((b + q) / 2) - (1 - normalCdf q)) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc (by linarith))
  have l2 : c * ((b - p) / 2) * (phi (|b| + 1) * ((p + b) / 2 - p)) ≤
      c * ((b - p) / 2) * (1 - normalCdf p - (1 - normalCdf ((p + b) / 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc (by linarith))
  have e : c * phi (|b| + 1) * ((q - b) ^ 2 + (p - b) ^ 2) / 4 =
      c * ((q - b) / 2) * (phi (|b| + 1) * (q - (b + q) / 2)) +
        c * ((b - p) / 2) * (phi (|b| + 1) * ((p + b) / 2 - p)) := by ring
  rw [e]
  linarith

theorem exists_pos_le_sq_mul_le {K c B κ : ℝ} (hK : 0 < K) (hc : 0 < c) (hB : 0 < B)
    (hκ : κ < 2) : ∃ m : ℝ, 0 < m ∧ m ≤ B ^ 2 ∧ m * (16 * K) ≤ (2 - κ) * c * B := by
  have h2 : 0 < 2 - κ := by linarith
  refine ⟨min (B ^ 2) ((2 - κ) * c * B / (16 * K)), lt_min (by positivity) (by positivity),
    min_le_left _ _, ?_⟩
  rw [← le_div_iff₀ (by positivity)]
  exact min_le_right _ _

theorem deficit_gt_of_bounds {η χ Δ Q K D m c B κ : ℝ} (hΔ : Δ = 2 * η - χ)
    (hχ : |χ| ≤ Q * K * D) (hD : D = 2 * m) (hη : c * B * Q / 4 ≤ η) (hQ : 0 < Q)
    (hc : 0 < c) (hB : 0 < B) (hκ : κ < 2) (hmK : m * (16 * K) ≤ (2 - κ) * c * B) :
    0 < η ∧ κ * η < Δ := by
  have hcBQ : 0 < c * B * Q := mul_pos (mul_pos hc hB) hQ
  have hηpos : 0 < η := lt_of_lt_of_le (by linarith) hη
  refine ⟨hηpos, ?_⟩
  have hχ' : χ ≤ Q * (m * (16 * K)) / 8 := by
    have := le_abs_self χ
    rw [hD] at hχ
    linarith
  have h2 : Q * (m * (16 * K)) / 8 ≤ Q * ((2 - κ) * c * B) / 8 := by
    have := mul_le_mul_of_nonneg_left hmK hQ.le
    linarith
  have h3 : (2 - κ) * (c * B * Q / 4) ≤ (2 - κ) * η :=
    mul_le_mul_of_nonneg_left hη (by linarith)
  have h4 : 0 < (2 - κ) * (c * B * Q) := mul_pos (by linarith) hcBQ
  rw [hΔ]
  nlinarith

theorem exists_union_diff_deficit_gt {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (b : ℝ)
    {ρ κ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : κ < 2) :
    ∃ p q : ℝ, p < b ∧ b < q ∧ b - p ≤ phi (|b| + 1) ∧ q ≤ b + 1 ∧
      normalCdf q - normalCdf b = normalCdf b - normalCdf p ∧
      0 < ∫ x, ((halfSpace u b).indicator 1 x -
          ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] ∧
      κ * ∫ x, ((halfSpace u b).indicator 1 x -
          ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q).indicator 1 x) *
        ornsteinUhlenbeck ρ ((halfSpace u b).indicator 1) x ∂γ[n] <
        noiseStability ρ (halfSpace u b) -
          noiseStability ρ ((halfSpace u p \ halfSpace u b) ∪ halfSpace u q) := by
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hc : 0 < ρ / √(1 - ρ ^ 2) *
      phi (|(ρ * b - b) / √(1 - ρ ^ 2)| + ρ / √(1 - ρ ^ 2)) :=
    mul_pos (div_pos hρ0 hs) (phi_pos _)
  have hK : 0 < 1 / (1 - ρ ^ 2) + 1 / (√(1 - ρ ^ 2) * phi b) :=
    add_pos (div_pos one_pos h1ρ) (div_pos one_pos (mul_pos hs (phi_pos b)))
  have hB := phi_pos (|b| + 1)
  have hB1 := phi_le_one (|b| + 1)
  obtain ⟨m, hm0, hmB2, hmK⟩ := exists_pos_le_sq_mul_le hK hc hB hκ
  have hmB : m ≤ phi (|b| + 1) := hmB2.trans (by nlinarith)
  obtain ⟨hq, hbq, hq1, -⟩ := normalQuantile_add_spec hm0 hmB
  obtain ⟨hp, hpb, hp1, hpm⟩ := normalQuantile_sub_spec hm0 hmB
  generalize normalQuantile (normalCdf b + m) = q at hq hbq hq1
  generalize normalQuantile (normalCdf b - m) = p at hp hpb hp1 hpm
  have hmeasure : normalCdf q - normalCdf b = normalCdf b - normalCdf p := by rw [hq, hp]; ring
  have hbp : b - p ≤ phi (|b| + 1) := by
    have : phi (|b| + 1) * (b - p) ≤ phi (|b| + 1) * phi (|b| + 1) := by nlinarith
    exact le_of_mul_le_mul_left this hB
  have hA := measurableSet_union_diff_halfSpace u p b q
  have hη := integral_indicator_sub_union_diff_ge hu hpb hbq hp1 hq1 hmeasure hρ0 hρ1
  have hχ := abs_integral_indicator_sub_mul_le hu hpb hbq ⟨by linarith, hρ1⟩ hmeasure
  have hΔ := noiseStability_sub_noiseStability hA (measurableSet_halfSpace u b)
    (ρ := ρ) ⟨by linarith, hρ1.le⟩
  have hQ : 0 < (q - b) ^ 2 + (p - b) ^ 2 := by
    have : 0 < (q - b) ^ 2 := by nlinarith
    positivity
  have hD : normalCdf q - normalCdf p = 2 * m := by rw [hq, hp]; ring
  obtain ⟨h1, h2⟩ := deficit_gt_of_bounds hΔ hχ hD hη hQ hc hB hκ hmK
  exact ⟨p, q, hpb, hbq, hbp, hq1, hmeasure, h1, h2⟩

theorem eq_inner_single_smul (x : EuclideanSpace ℝ (Fin 1)) :
    x = ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), x⟫ •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  simp [EuclideanSpace.inner_single_left]

theorem setIntegral_union_diff_halfSpace_id {p b q : ℝ} (hpb : p < b) (hbq : b < q) :
    ∫ x in (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) p \
        halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) b) ∪
        halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) q, x ∂γ[1] =
      (phi p - phi b + phi q) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  set e := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hA := measurableSet_union_diff_halfSpace e p b q
  have hI : ∀ r, ∫ x in halfSpace e r, ⟪e, x⟫ ∂γ[1] = phi r := fun r ↦
    setIntegral_inner_Ici_inner he r
  have hg : ∀ r, Integrable ((halfSpace e r).indicator fun x ↦ ⟪e, x⟫) (γ[1]) := fun r ↦
    (integrable_inner_stdGaussian e).indicator (measurableSet_halfSpace e r)
  calc ∫ x in (halfSpace e p \ halfSpace e b) ∪ halfSpace e q, x ∂γ[1] =
        ∫ x in (halfSpace e p \ halfSpace e b) ∪ halfSpace e q, ⟪e, x⟫ • e ∂γ[1] :=
        integral_congr_ae (ae_of_all _ fun x ↦ eq_inner_single_smul x)
    _ = (∫ x in (halfSpace e p \ halfSpace e b) ∪ halfSpace e q, ⟪e, x⟫ ∂γ[1]) • e :=
        integral_smul_const _ _
    _ = (phi p - phi b + phi q) • e := by
        congr 1
        rw [← integral_indicator hA]
        simp_rw [indicator_union_diff_halfSpace hpb hbq]
        rw [integral_add (f := fun x ↦ (halfSpace e p).indicator (fun x ↦ ⟪e, x⟫) x -
            (halfSpace e b).indicator (fun x ↦ ⟪e, x⟫) x) ((hg p).sub (hg b)) (hg q),
          integral_sub (hg p) (hg b),
          integral_indicator (measurableSet_halfSpace e p),
          integral_indicator (measurableSet_halfSpace e b),
          integral_indicator (measurableSet_halfSpace e q), hI, hI, hI]

theorem deficit_upper_constant_sharp : Statements.DeficitUpperConstantSharp := by
  unfold Statements.DeficitUpperConstantSharp
  dsimp only
  intro b ρ κ hρ0 hρ1 hκ
  have he : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  obtain ⟨p, q, hpb, hbq, hbp, hq1, hmeasure, hηpos, hΔ⟩ :=
    exists_union_diff_deficit_gt he b hρ0 hρ1 hκ
  refine ⟨_, measurableSet_union_diff_halfSpace _ p b q,
    stdGaussian_real_union_diff_halfSpace he hpb hbq hmeasure,
    ⟨phi p - phi b + phi q, ?_, setIntegral_union_diff_halfSpace_id hpb hbq⟩, hηpos, hΔ⟩
  have h1 := abs_phi_sub_le p b
  rw [abs_of_neg (by linarith : p - b < 0)] at h1
  have h2 : phi (|b| + 1) ≤ phi q := by
    refine phi_le_phi_of_abs_le ?_
    rw [abs_of_pos (by positivity : (0 : ℝ) < |b| + 1), abs_le]
    constructor <;> cases abs_cases b <;> linarith
  linarith [(abs_le.1 h1).1]

end B0129
