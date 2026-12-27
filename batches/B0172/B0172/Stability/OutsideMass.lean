module

public import B0172.Propeller.Optimality
public import B0172.Gaussian.UnionOfCells
public import B0172.Gaussian.SmallBall
public import B0172.Stability.CellBound
public import B0172.Stability.Rearrangement

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

theorem sum_abs_sub_le_max (y₁ y₂ y₃ : ℝ) :
    (|y₁| + |y₂| + |y₃| - 3 * |y₁ + y₂ + y₃|) / 6 ≤ max (max y₁ y₂) y₃ := by
  have h1 := le_max_left (max y₁ y₂) y₃
  have h2 := le_max_right (max y₁ y₂) y₃
  have h3 := le_max_left y₁ y₂
  have h4 := le_max_right y₁ y₂
  rcases abs_cases y₁ with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases y₂ with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rcases abs_cases y₃ with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
    rcases abs_cases (y₁ + y₂ + y₃) with ⟨e4, _⟩ | ⟨e4, _⟩ <;> linarith

theorem integral_maxInner_le_half_add (hP : PropellerEquality)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (_hA : IsPartition A) [NeZero k] :
    ∫ x, maxInner (fun l ↦ moment (A l)) x ∂γ ≤
      (9 / (8 * π) + ∑ l, ‖moment (A l)‖ ^ 2) / 2 := by
  have hC : ∀ (k' : ℕ) (B : Fin k' → Set (EuclideanSpace ℝ (Fin n))),
      IsPartition B → ∑ l, ‖moment (B l)‖ ^ 2 ≤ 9 / (8 * π) :=
    fun k' B hB ↦ (hP n k' B hB).1
  have h := integral_maxInner_sq_le (fun l ↦ moment (A l)) hC
  have h0 : 0 ≤ ∫ x, maxInner (fun l ↦ moment (A l)) x ∂γ := expectedMaximum_nonneg _
  have hF : 0 ≤ ∑ l, ‖moment (A l)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hpi : 0 < 9 / (8 * π) := by positivity
  nlinarith [sq_nonneg (9 / (8 * π) - ∑ l, ‖moment (A l)‖ ^ 2)]

theorem sum_measureReal_compl_three_le (hP : PropellerEquality)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) {a b e : Fin k}
    (hD : 0 < ‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 - ⟪moment (A a), moment (A b)⟫ ^ 2)
    {τ : ℝ} (hτ : 0 < τ) :
    ∑ l ∈ ({a, b, e} : Finset (Fin k))ᶜ, (γ).real (A l) ≤
      2 * (24 * τ) ^ 2 / (π * √(‖moment (A a)‖ ^ 2 * ‖moment (A b)‖ ^ 2 -
        ⟪moment (A a), moment (A b)⟫ ^ 2)) +
      161280 * ‖moment (A a) + moment (A b) + moment (A e)‖ ^ 8 / (4 * τ) ^ 8 +
      ∑ l ∈ ({a, b, e} : Finset (Fin k))ᶜ, 161280 * ‖moment (A l)‖ ^ 8 / τ ^ 8 +
      (9 / (8 * π) - ∑ l, ‖moment (A l)‖ ^ 2) / (2 * τ) := by
  have : NeZero k := ⟨(pos_of_isPartition hA).ne'⟩
  set z : Fin k → EuclideanSpace ℝ (Fin n) := fun l ↦ moment (A l)
  set T : Finset (Fin k) := {a, b, e}
  set σ := z a + z b + z e
  set loss : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    maxInner z x - ∑ l, (A l).indicator (fun y ↦ ⟪z l, y⟫) x
  set S1 := {x : EuclideanSpace ℝ (Fin n) | ⟪z a, x⟫ ^ 2 + ⟪z b, x⟫ ^ 2 ≤ (24 * τ) ^ 2}
  set S2 := {x : EuclideanSpace ℝ (Fin n) | 4 * τ ≤ |⟪σ, x⟫|}
  set S3 := ⋃ l ∈ Tᶜ, {x : EuclideanSpace ℝ (Fin n) | τ ≤ |⟪z l, x⟫|}
  set S4 := {x : EuclideanSpace ℝ (Fin n) | τ ≤ loss x}
  have hloss : ∀ᵐ x ∂γ, ∀ l, x ∈ A l → loss x = maxInner z x - ⟪z l, x⟫ := by
    filter_upwards [hA.2] with x hx
    intro l hl
    obtain ⟨l₀, _, huniq⟩ := hx
    simp only [loss]
    congr 1
    rw [Finset.sum_eq_single l (fun m _ hm ↦ Set.indicator_of_notMem
      (fun h ↦ hm ((huniq m h).trans (huniq l hl).symm)) _) (fun h ↦ absurd (Finset.mem_univ l) h)]
    exact Set.indicator_of_mem hl _
  have hsub : ∀ᵐ x ∂γ, x ∈ ⋃ l ∈ Tᶜ, A l → x ∈ ((S1 ∪ S2) ∪ S3) ∪ S4 := by
    filter_upwards [hloss] with x hx hxE
    obtain ⟨l, hlT, hxl⟩ := Set.mem_iUnion₂.1 hxE
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcon
    simp only [S1, S2, S4, Set.mem_ofPred_eq, not_le] at h1 h2 h4
    have h3' : |⟪z l, x⟫| < τ := by
      by_contra h
      exact h3 (Set.mem_iUnion₂.2 ⟨l, hlT, not_lt.1 h⟩)
    have hmax := sum_abs_sub_le_max ⟪z a, x⟫ ⟪z b, x⟫ ⟪z e, x⟫
    have hs : ⟪z a, x⟫ + ⟪z b, x⟫ + ⟪z e, x⟫ = ⟪σ, x⟫ := by
      simp only [σ, inner_add_left]
    rw [hs] at hmax
    have hab : 24 * τ < |⟪z a, x⟫| + |⟪z b, x⟫| := by
      have hsq : (24 * τ) ^ 2 < (|⟪z a, x⟫| + |⟪z b, x⟫|) ^ 2 := by
        nlinarith [sq_abs ⟪z a, x⟫, sq_abs ⟪z b, x⟫, abs_nonneg ⟪z a, x⟫,
          abs_nonneg ⟪z b, x⟫]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hM : max (max ⟪z a, x⟫ ⟪z b, x⟫) ⟪z e, x⟫ ≤ maxInner z x :=
      max_le (max_le (inner_le_maxInner z x a) (inner_le_maxInner z x b))
        (inner_le_maxInner z x e)
    have hl := hx l hxl
    have := abs_nonneg ⟪z e, x⟫
    have := le_abs_self ⟪z l, x⟫
    linarith
  have hE : (γ).real (⋃ l ∈ Tᶜ, A l) ≤ (γ).real (((S1 ∪ S2) ∪ S3) ∪ S4) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  rw [sum_measureReal_eq_measureReal_biUnion hA]
  refine hE.trans ?_
  have hS1 : (γ).real S1 ≤ 2 * (24 * τ) ^ 2 / (π * √(‖moment (A a)‖ ^ 2 *
      ‖moment (A b)‖ ^ 2 - ⟪moment (A a), moment (A b)⟫ ^ 2)) :=
    measureReal_inner_sq_add_inner_sq_le hD (by positivity)
  have hS2 : (γ).real S2 ≤ 161280 * ‖σ‖ ^ 8 / (4 * τ) ^ 8 :=
    measureReal_le_abs_inner_le σ (by positivity)
  have hS3 : (γ).real S3 ≤ ∑ l ∈ Tᶜ, 161280 * ‖moment (A l)‖ ^ 8 / τ ^ 8 :=
    (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun l _ ↦ measureReal_le_abs_inner_le (z l) hτ)
  have hloss0 : 0 ≤ᵐ[γ] loss := by
    filter_upwards [hloss, hA.2] with x hx hx'
    obtain ⟨l, hl, _⟩ := hx'
    rw [Pi.zero_apply, hx l hl]
    exact sub_nonneg.2 (inner_le_maxInner z x l)
  have hint : Integrable loss γ :=
    (integrable_maxInner z).sub (integrable_finsetSum _ fun l _ ↦
      (integrable_inner_stdGaussian (z l)).indicator (hA.1 l))
  have hintloss : ∫ x, loss x ∂γ ≤ (9 / (8 * π) - ∑ l, ‖moment (A l)‖ ^ 2) / 2 := by
    have e1 : ∫ x, loss x ∂γ = ∫ x, maxInner z x ∂γ - ∑ l, ‖moment (A l)‖ ^ 2 := by
      simp only [loss]
      rw [integral_sub (integrable_maxInner z) (integrable_finsetSum _ fun l _ ↦
        (integrable_inner_stdGaussian (z l)).indicator (hA.1 l)),
        integral_finsetSum _ fun l _ ↦ (integrable_inner_stdGaussian (z l)).indicator (hA.1 l)]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_indicator (hA.1 l), ← inner_moment, real_inner_self_eq_norm_sq]
    rw [e1]
    have := integral_maxInner_le_half_add hP hA
    linarith
  have hS4 : (γ).real S4 ≤ (9 / (8 * π) - ∑ l, ‖moment (A l)‖ ^ 2) / (2 * τ) := by
    have h := mul_meas_ge_le_integral_of_nonneg hloss0 hint τ
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc (γ).real (((S1 ∪ S2) ∪ S3) ∪ S4)
      ≤ (γ).real ((S1 ∪ S2) ∪ S3) + (γ).real S4 := measureReal_union_le _ _
    _ ≤ ((γ).real (S1 ∪ S2) + (γ).real S3) + (γ).real S4 := by
        gcongr
        exact measureReal_union_le _ _
    _ ≤ (((γ).real S1 + (γ).real S2) + (γ).real S3) + (γ).real S4 := by
        gcongr
        exact measureReal_union_le _ _
    _ ≤ _ := by linarith

end B0172
