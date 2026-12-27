module

public import B0142.Sharp.Minkowski
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

theorem max_sub_eq_sum_min (y : ℝ) (M : ℕ) :
    max y 0 = ∑ m ∈ Finset.range M, min (max (y - m) 0) 1 + max (y - M) 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    push_cast
    rcases le_total (y - M) 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith : y - (M + 1) ≤ 0)]
      simp
    rcases le_total (y - M) 1 with h' | h'
    · rw [max_eq_left h, min_eq_left h', max_eq_right (by linarith : y - (M + 1) ≤ 0)]
      ring
    · rw [max_eq_left h, min_eq_right h', max_eq_left (by linarith : 0 ≤ y - (M + 1))]
      ring

theorem sub_clip_eq (x : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    x - max (-L) (min x L) = max (x - L) 0 - max (-x - L) 0 := by
  rcases le_total x L with h | h
  · rw [min_eq_left h]
    rcases le_total (-L) x with h' | h'
    · rw [max_eq_right h', max_eq_right (by linarith : x - L ≤ 0),
        max_eq_right (by linarith : -x - L ≤ 0)]
      ring
    · rw [max_eq_left h', max_eq_right (by linarith : x - L ≤ 0),
        max_eq_left (by linarith : 0 ≤ -x - L)]
      ring
  · rw [min_eq_right h, max_eq_right (by linarith : -L ≤ L),
      max_eq_left (by linarith : 0 ≤ x - L), max_eq_right (by linarith : -x - L ≤ 0)]
    ring

theorem sq_sum_sqrt_le (M : ℕ) {p : ℕ → ℝ} (hp : ∀ m, 0 ≤ p m) :
    (∑ m ∈ Finset.range M, √(p m)) ^ 2 ≤ 2 * ∑ m ∈ Finset.range M, 2 ^ m * p m := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (fun m ↦ √((1 / 2 : ℝ) ^ m))
    (fun m ↦ √(2 ^ m * p m))
  have e1 : ∀ m, √((1 / 2 : ℝ) ^ m) * √(2 ^ m * p m) = √(p m) := fun m ↦ by
    rw [← Real.sqrt_mul (by positivity), ← mul_assoc, ← mul_pow]
    norm_num
  have e2 : ∀ m, √((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 2) ^ m := fun m ↦ Real.sq_sqrt (by positivity)
  have e3 : ∀ m, √(2 ^ m * p m) ^ 2 = 2 ^ m * p m := fun m ↦
    Real.sq_sqrt (mul_nonneg (by positivity) (hp m))
  simp only [e1, e2, e3] at h
  have hg := sum_geometric_two_le M
  have hs : 0 ≤ ∑ m ∈ Finset.range M, 2 ^ m * p m :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (hp m)
  calc (∑ m ∈ Finset.range M, √(p m)) ^ 2 ≤
        (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m) * ∑ m ∈ Finset.range M, 2 ^ m * p m := h
    _ ≤ 2 * ∑ m ∈ Finset.range M, 2 ^ m * p m := mul_le_mul_of_nonneg_right hg hs

variable {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : Ω → α} {G : Ω → EuclideanSpace ℝ (Fin d)}
  {χ : α → EuclideanSpace ℝ (Fin d)}

theorem varianceCondExp_clip_le (hT : Measurable T) (hG : Measurable G) (hχ : Measurable χ)
    (hGlaw : P.map G = stdGaussian (EuclideanSpace ℝ (Fin d))) (hind : IndepFun G T P)
    {ψ : ℝ → ℝ} (hψm : Measurable ψ) (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψi : Integrable (fun y ↦ ψ (marginalDensity P (fun ω ↦ χ (T ω)) y))
      (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hJ : ∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ 1 / 64)
    {x : α → ℝ} (hx : Measurable x) {B : ℝ} (hB : ∀ τ, |x τ| ≤ B) {L : ℝ} (hL : 0 ≤ L)
    (M : ℕ) :
    varianceCondExp P (fun ω ↦ x (T ω) - max (-L) (min (x (T ω)) L))
        (fun ω ↦ χ (T ω) + G ω) ≤
      3 * 2 ^ 44 * √(∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) *
        ∑ m ∈ Finset.range M,
          2 ^ m * ∫ ω, (if L + m < |x (T ω)| then (1 : ℝ) else 0) ∂P +
      3 * 2 ^ 43 * (M : ℝ) ^ 2 * ∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) +
      12 * ∫ ω, max (|x (T ω)| - (L + M)) 0 ^ 2 ∂P := by
  set Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ χ (T ω) + G ω with hY
  set J := ∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
    ∂stdGaussian (EuclideanSpace ℝ (Fin d)) with hJdef
  have hJ0 : 0 ≤ J := integral_nonneg fun y ↦
    nonneg_of_divergence_bounds hψ1 hψ2 (marginalDensity_pos (hχ.comp hT) y)
  set p : ℕ → ℝ := fun m ↦ ∫ ω, (if L + m < |x (T ω)| then (1 : ℝ) else 0) ∂P with hp
  set E := ∫ ω, max (|x (T ω)| - (L + M)) 0 ^ 2 ∂P with hE
  have hBτ : ∀ τ, 0 ≤ B := fun τ ↦ (abs_nonneg _).trans (hB τ)
  have hp0 : ∀ m, 0 ≤ p m := fun m ↦ integral_nonneg fun ω ↦ by split_ifs <;> norm_num
  have hE0 : 0 ≤ E := integral_nonneg fun ω ↦ sq_nonneg _
  have hindm : ∀ c : ℝ, Measurable fun ω ↦ if c < |x (T ω)| then (1 : ℝ) else 0 := fun c ↦
    Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hx.comp hT))) measurable_const measurable_const
  have hindi : ∀ c : ℝ, Integrable (fun ω ↦ if c < |x (T ω)| then (1 : ℝ) else 0) P :=
    fun c ↦ Integrable.of_bound (hindm c).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by split_ifs <;> simp)
  have hsl : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ m : ℕ,
      √(varianceCondExp P (fun ω ↦ min (max (σ * x (T ω) - L - m) 0) 1) Y) ≤
        √(2 ^ 41 * (p m * √J + J)) := by
    intro σ hσ m
    have hσa : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    have hwm : Measurable fun τ ↦ min (max (σ * x τ - L - m) 0) 1 :=
      (((measurable_const.mul hx).sub_const L).sub_const _).max measurable_const |>.min
        measurable_const
    have h0 : ∀ τ, 0 ≤ min (max (σ * x τ - L - m) 0) 1 := fun τ ↦
      le_min (le_max_right _ _) zero_le_one
    have h1 : ∀ τ, min (max (σ * x τ - L - m) 0) 1 ≤ 1 := fun τ ↦ min_le_right _ _
    have hq := varianceCondExp_le_of_unit hT hG hχ hGlaw hind hψm hψ1 hψ2 hψi hJ hwm h0 h1
    have hle : ∫ ω, min (max (σ * x (T ω) - L - m) 0) 1 ∂P ≤ p m := by
      refine integral_mono (Integrable.of_bound (hwm.comp hT).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
          exact h1 _)) (hindi _) fun ω ↦ ?_
      simp only
      split_ifs with hc
      · exact h1 _
      · have : σ * x (T ω) ≤ |x (T ω)| := by
          calc σ * x (T ω) ≤ |σ * x (T ω)| := le_abs_self _
            _ = |x (T ω)| := by rw [abs_mul, hσa, one_mul]
        rw [max_eq_right (by linarith [not_lt.1 hc]), min_eq_left zero_le_one]
    refine Real.sqrt_le_sqrt (hq.trans ?_)
    have := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg J)
    linarith
  have htail : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      √(varianceCondExp P (fun ω ↦ max (σ * x (T ω) - L - M) 0) Y) ≤ √E := by
    intro σ hσ
    have hσa : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    have hwm : Measurable fun τ ↦ max (σ * x τ - L - M) 0 :=
      ((measurable_const.mul hx).sub_const L).sub_const _ |>.max measurable_const
    have hb : ∀ τ, |max (σ * x τ - L - M) 0| ≤ B + L + M := fun τ ↦ by
      have h1 : σ * x τ ≤ B := (le_abs_self _).trans (by rw [abs_mul, hσa, one_mul]; exact hB τ)
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (by linarith [hBτ τ, Nat.cast_nonneg (α := ℝ) M])
    have hq := varianceCondExp_le_integral_sq hT hG hχ hGlaw hind hwm hb
    refine Real.sqrt_le_sqrt (hq.trans ?_)
    refine integral_mono (Integrable.of_bound ((hwm.comp hT).pow_const 2).aestronglyMeasurable
      ((B + L + M) ^ 2) (ae_of_all _ fun ω ↦ ?_)) (Integrable.of_bound
      ((((continuous_abs.measurable.comp (hx.comp hT)).sub_const _).max
        measurable_const).pow_const 2).aestronglyMeasurable ((B + L + M) ^ 2)
      (ae_of_all _ fun ω ↦ ?_)) fun ω ↦ ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [hB (T ω), Nat.cast_nonneg (α := ℝ) M])
          (by linarith [hBτ (T ω), Nat.cast_nonneg (α := ℝ) M])) 2
    · simp only
      have h1 : σ * x (T ω) ≤ |x (T ω)| := (le_abs_self _).trans (by rw [abs_mul, hσa, one_mul])
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2
  have hpos : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hneg : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hspm : ∀ (σ : ℝ) (m : ℕ), Measurable fun τ ↦ min (max (σ * x τ - L - m) 0) 1 :=
    fun σ m ↦ (((measurable_const.mul hx).sub_const L).sub_const _).max measurable_const |>.min
      measurable_const
  have hspb : ∀ (σ : ℝ) (m : ℕ) τ, |min (max (σ * x τ - L - m) 0) 1| ≤ 1 := fun σ m τ ↦ by
    rw [abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
    exact min_le_right _ _
  have htm : ∀ σ : ℝ, Measurable fun τ ↦ max (σ * x τ - L - M) 0 := fun σ ↦
    ((measurable_const.mul hx).sub_const L).sub_const _ |>.max measurable_const
  have htb : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ τ, |max (σ * x τ - L - M) 0| ≤ B + L + M := by
    intro σ hσ τ
    have hσa : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    have h1 : σ * x τ ≤ B := (le_abs_self _).trans (by rw [abs_mul, hσa, one_mul]; exact hB τ)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by linarith [hBτ τ, Nat.cast_nonneg (α := ℝ) M])
  have hhalf : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      √(varianceCondExp P (fun ω ↦ (∑ m ∈ Finset.range M,
          min (max (σ * x (T ω) - L - m) 0) 1) + max (σ * x (T ω) - L - M) 0) Y) ≤
        ∑ m ∈ Finset.range M, √(2 ^ 41 * (p m * √J + J)) + √E := by
    intro σ hσ
    have hsb : ∀ τ, |∑ m ∈ Finset.range M, min (max (σ * x τ - L - m) 0) 1| ≤
        M + B + L + M := fun τ ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun m _ ↦ hspb σ m τ).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      linarith [hBτ τ, Nat.cast_nonneg (α := ℝ) M]
    have h1 := sqrt_varianceCondExp_add_le hT hG hχ hGlaw hind
      (u := fun τ ↦ ∑ m ∈ Finset.range M, min (max (σ * x τ - L - m) 0) 1)
      (v := fun τ ↦ max (σ * x τ - L - M) 0)
      (Finset.measurable_sum _ fun m _ ↦ hspm σ m) (htm σ) hsb
      (fun τ ↦ (htb σ hσ τ).trans (by linarith [Nat.cast_nonneg (α := ℝ) M]))
    have h2 := sqrt_varianceCondExp_sum_le hT hG hχ hGlaw hind (Finset.range M)
      (u := fun m τ ↦ min (max (σ * x τ - L - m) 0) 1) (hspm σ) (hspb σ)
    have h3 := Finset.sum_le_sum fun m (_ : m ∈ Finset.range M) ↦ hsl σ hσ m
    have h4 := htail σ hσ
    exact h1.trans (by linarith)
  have hid : (fun ω ↦ x (T ω) - max (-L) (min (x (T ω)) L)) = fun ω ↦
      ((∑ m ∈ Finset.range M, min (max (1 * x (T ω) - L - m) 0) 1) +
        max (1 * x (T ω) - L - M) 0) + (-1) *
      ((∑ m ∈ Finset.range M, min (max (-1 * x (T ω) - L - m) 0) 1) +
        max (-1 * x (T ω) - L - M) 0) := by
    funext ω
    rw [sub_clip_eq _ hL, max_sub_eq_sum_min (x (T ω) - L) M,
      max_sub_eq_sum_min (-x (T ω) - L) M]
    simp only [one_mul, neg_one_mul, sub_sub]
    ring
  set A := ∑ m ∈ Finset.range M, √(2 ^ 41 * (p m * √J + J)) with hA
  set Qe := varianceCondExp P (fun ω ↦ x (T ω) - max (-L) (min (x (T ω)) L)) Y with hQe
  have hCb : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ τ,
      |(∑ m ∈ Finset.range M, min (max (σ * x τ - L - m) 0) 1) + max (σ * x τ - L - M) 0| ≤
        M + (B + L + M) := fun σ hσ τ ↦ by
    refine (abs_add_le _ _).trans (add_le_add ?_ (htb σ hσ τ))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun m _ ↦ hspb σ m τ).trans ?_
    simp
  have hmeas : ∀ σ : ℝ, Measurable fun τ ↦
      (∑ m ∈ Finset.range M, min (max (σ * x τ - L - m) 0) 1) + max (σ * x τ - L - M) 0 :=
    fun σ ↦ (Finset.measurable_sum _ fun m _ ↦ hspm σ m).add (htm σ)
  have hneg1 : ∀ τ, |(-1) * ((∑ m ∈ Finset.range M, min (max (-1 * x τ - L - m) 0) 1) +
      max (-1 * x τ - L - M) 0)| ≤ M + (B + L + M) := fun τ ↦ by
    rw [abs_mul, abs_neg, abs_one, one_mul]
    exact hCb (-1) hneg τ
  have hsplit : √Qe ≤ 2 * A + 2 * √E := by
    set U : α → ℝ := fun τ ↦ (∑ m ∈ Finset.range M, min (max (1 * x τ - L - m) 0) 1) +
      max (1 * x τ - L - M) 0 with hU
    set V : α → ℝ := fun τ ↦ (∑ m ∈ Finset.range M, min (max (-1 * x τ - L - m) 0) 1) +
      max (-1 * x τ - L - M) 0 with hV
    have h1 : √(varianceCondExp P (fun ω ↦ U (T ω) + (-1) * V (T ω)) Y) ≤
        √(varianceCondExp P (fun ω ↦ U (T ω)) Y) +
          √(varianceCondExp P (fun ω ↦ (-1) * V (T ω)) Y) :=
      sqrt_varianceCondExp_add_le hT hG hχ hGlaw hind (u := U) (v := fun τ ↦ (-1) * V τ)
        (hmeas 1) (measurable_const.mul (hmeas (-1))) (hCb 1 hpos) hneg1
    have h2 : varianceCondExp P (fun ω ↦ (-1) * V (T ω)) Y =
        (-1) ^ 2 * varianceCondExp P (fun ω ↦ V (T ω)) Y :=
      varianceCondExp_const_mul hT hG hχ hGlaw hind (w := V) (hmeas (-1)) (hCb (-1) hneg) (-1)
    rw [neg_one_sq, one_mul] at h2
    rw [h2] at h1
    have h3 : √(varianceCondExp P (fun ω ↦ U (T ω)) Y) ≤ A + √E := hhalf 1 hpos
    have h4 : √(varianceCondExp P (fun ω ↦ V (T ω)) Y) ≤ A + √E := hhalf (-1) hneg
    have h5 : Qe = varianceCondExp P (fun ω ↦ U (T ω) + (-1) * V (T ω)) Y := by
      rw [hQe, hid]
    rw [h5]
    linarith
  have hsa : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b := fun a b ha hb ↦ by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
    refine Real.sqrt_le_sqrt ?_
    have := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hsJ : 0 ≤ √J := Real.sqrt_nonneg J
  have hAle : A ≤ √(2 ^ 41) * √(√J) * ∑ m ∈ Finset.range M, √(p m) +
      √(2 ^ 41) * M * √J := by
    rw [hA, Finset.mul_sum]
    have : ∀ m ∈ Finset.range M, √(2 ^ 41 * (p m * √J + J)) ≤
        √(2 ^ 41) * √(√J) * √(p m) + √(2 ^ 41) * √J := fun m _ ↦ by
      rw [Real.sqrt_mul (by norm_num)]
      have h1 := hsa (p m * √J) J (mul_nonneg (hp0 m) hsJ) hJ0
      rw [Real.sqrt_mul (hp0 m)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (2 ^ 41 : ℝ))
      linarith
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  set X := √(2 ^ 41) * √(√J) * ∑ m ∈ Finset.range M, √(p m) with hX
  set Yv := √(2 ^ 41) * (M : ℝ) * √J with hYv
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun m _ ↦ Real.sqrt_nonneg _)
  have hY0 : 0 ≤ Yv := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hsJ
  have hE' : 0 ≤ √E := Real.sqrt_nonneg E
  have hQ0 : 0 ≤ Qe := varianceCondExp_nonneg _ _
  have h1 : √Qe ≤ 2 * (X + Yv + √E) := by linarith
  have h2 : Qe ≤ 4 * (X + Yv + √E) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt hQ0] at this
    linarith
  have h3 : (X + Yv + √E) ^ 2 ≤ 3 * (X ^ 2 + Yv ^ 2 + √E ^ 2) := by
    nlinarith [sq_nonneg (X - Yv), sq_nonneg (X - √E), sq_nonneg (Yv - √E)]
  have hX2 : X ^ 2 = 2 ^ 41 * √J * (∑ m ∈ Finset.range M, √(p m)) ^ 2 := by
    rw [hX, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hsJ]
  have hY2 : Yv ^ 2 = 2 ^ 41 * (M : ℝ) ^ 2 * J := by
    rw [hYv, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hJ0]
  have hE2 : √E ^ 2 = E := Real.sq_sqrt hE0
  have hcs := sq_sum_sqrt_le M hp0
  have h4 : 2 ^ 41 * √J * (∑ m ∈ Finset.range M, √(p m)) ^ 2 ≤
      2 ^ 41 * √J * (2 * ∑ m ∈ Finset.range M, 2 ^ m * p m) :=
    mul_le_mul_of_nonneg_left hcs (mul_nonneg (by norm_num) hsJ)
  rw [hX2, hY2, hE2] at h3
  nlinarith

end B0142
