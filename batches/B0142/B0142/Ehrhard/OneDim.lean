module

public import B0142.Ehrhard.Calculus
public import B0142.Ehrhard.HeatFlow
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem ehrhard_minimum_conditions {θ μ ε κ δ t₀ x₀ y₀ : ℝ} (hθμ : θ + μ = 1) (hδ : 0 < δ)
    (ht₀ : 0 < t₀) (A B C A₁ B₁ C₁ A₂ B₂ C₂ : ℝ → ℝ → ℝ)
    (hdA : ∀ x, HasDerivAt (A t₀) (A₁ t₀ x) x) (hdB : ∀ x, HasDerivAt (B t₀) (B₁ t₀ x) x)
    (hdC : ∀ x, HasDerivAt (C t₀) (C₁ t₀ x) x)
    (hdA₁ : ∀ x, HasDerivAt (A₁ t₀) (A₂ t₀ x) x) (hdB₁ : ∀ x, HasDerivAt (B₁ t₀) (B₂ t₀ x) x)
    (hdC₁ : ∀ x, HasDerivAt (C₁ t₀) (C₂ t₀ x) x)
    (htA : ∀ x, HasDerivAt (fun s ↦ A s x) ((A₂ t₀ x - A t₀ x * A₁ t₀ x ^ 2) / 2) t₀)
    (htB : ∀ x, HasDerivAt (fun s ↦ B s x) ((B₂ t₀ x - B t₀ x * B₁ t₀ x ^ 2) / 2) t₀)
    (htC : ∀ x, HasDerivAt (fun s ↦ C s x) ((C₂ t₀ x - C t₀ x * C₁ t₀ x ^ 2) / 2) t₀)
    (hloc : ∀ t x y, 0 < t → t ≤ t₀ → |x - x₀| < δ → |y - y₀| < δ →
      C t₀ (θ * x₀ + μ * y₀) - θ * A t₀ x₀ - μ * B t₀ y₀ + ε * (x₀ ^ 2 + y₀ ^ 2) + κ * t₀ ≤
        C t (θ * x + μ * y) - θ * A t x - μ * B t y + ε * (x ^ 2 + y ^ 2) + κ * t) :
    θ * (A₁ t₀ x₀ - C₁ t₀ (θ * x₀ + μ * y₀)) = 2 * (ε * x₀) ∧
      μ * (B₁ t₀ y₀ - C₁ t₀ (θ * x₀ + μ * y₀)) = 2 * (ε * y₀) ∧
      0 ≤ C₂ t₀ (θ * x₀ + μ * y₀) - θ * A₂ t₀ x₀ - μ * B₂ t₀ y₀ + 4 * ε ∧
      (C₂ t₀ (θ * x₀ + μ * y₀) - C t₀ (θ * x₀ + μ * y₀) * C₁ t₀ (θ * x₀ + μ * y₀) ^ 2) / 2 -
        θ * ((A₂ t₀ x₀ - A t₀ x₀ * A₁ t₀ x₀ ^ 2) / 2) -
        μ * ((B₂ t₀ y₀ - B t₀ y₀ * B₁ t₀ y₀ ^ 2) / 2) + κ ≤ 0 := by
  set z₀ := θ * x₀ + μ * y₀ with hz₀
  have hball : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < δ := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with s hs
    exact abs_lt.2 hs
  have hlin : HasDerivAt (fun s : ℝ ↦ s) 1 0 := hasDerivAt_id' 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hCx : HasDerivAt (fun s ↦ C t₀ (θ * (x₀ + s) + μ * y₀)) (C₁ t₀ z₀ * (θ * 1)) 0 :=
      (hdC z₀).comp_of_eq 0 (((hlin.const_add x₀).const_mul θ).add_const (μ * y₀))
        (by simp [hz₀])
    have hAx : HasDerivAt (fun s ↦ A t₀ (x₀ + s)) (A₁ t₀ x₀ * 1) 0 :=
      (hdA x₀).comp_of_eq 0 (hlin.const_add x₀) (by simp)
    have hQx : HasDerivAt (fun s ↦ ε * ((x₀ + s) ^ 2 + y₀ ^ 2)) (ε * (2 * x₀)) 0 := by
      have := (((hlin.const_add x₀).pow 2).add_const (y₀ ^ 2)).const_mul ε
      refine this.congr_deriv ?_
      simp
    have hg := (((hCx.sub (hAx.const_mul θ)).sub (hasDerivAt_const (0 : ℝ) (μ * B t₀ y₀))).add
      hQx).add (hasDerivAt_const (0 : ℝ) (κ * t₀))
    have hmin0 : IsLocalMin (fun s ↦ C t₀ (θ * (x₀ + s) + μ * y₀) - θ * A t₀ (x₀ + s) -
        μ * B t₀ y₀ + ε * ((x₀ + s) ^ 2 + y₀ ^ 2) + κ * t₀) 0 := by
      filter_upwards [hball] with s hs
      simp only [add_zero]
      exact hloc t₀ (x₀ + s) y₀ ht₀ le_rfl (by simpa using hs) (by simpa using hδ)
    have := hmin0.hasDerivAt_eq_zero hg
    linear_combination -this
  · have hCy : HasDerivAt (fun s ↦ C t₀ (θ * x₀ + μ * (y₀ + s))) (C₁ t₀ z₀ * (μ * 1)) 0 :=
      (hdC z₀).comp_of_eq 0 (((hlin.const_add y₀).const_mul μ).const_add (θ * x₀))
        (by simp [hz₀])
    have hBy : HasDerivAt (fun s ↦ B t₀ (y₀ + s)) (B₁ t₀ y₀ * 1) 0 :=
      (hdB y₀).comp_of_eq 0 (hlin.const_add y₀) (by simp)
    have hQy : HasDerivAt (fun s ↦ ε * (x₀ ^ 2 + (y₀ + s) ^ 2)) (ε * (2 * y₀)) 0 := by
      have := (((hlin.const_add y₀).pow 2).const_add (x₀ ^ 2)).const_mul ε
      refine this.congr_deriv ?_
      simp
    have hg := (((hCy.sub (hasDerivAt_const (0 : ℝ) (θ * A t₀ x₀))).sub (hBy.const_mul μ)).add
      hQy).add (hasDerivAt_const (0 : ℝ) (κ * t₀))
    have hmin0 : IsLocalMin (fun s ↦ C t₀ (θ * x₀ + μ * (y₀ + s)) - θ * A t₀ x₀ -
        μ * B t₀ (y₀ + s) + ε * (x₀ ^ 2 + (y₀ + s) ^ 2) + κ * t₀) 0 := by
      filter_upwards [hball] with s hs
      simp only [add_zero]
      exact hloc t₀ x₀ (y₀ + s) ht₀ le_rfl (by simpa using hδ) (by simpa using hs)
    have := hmin0.hasDerivAt_eq_zero hg
    linear_combination -this
  · set g₁ : ℝ → ℝ := fun s ↦ C₁ t₀ (z₀ + s) - θ * A₁ t₀ (x₀ + s) - μ * B₁ t₀ (y₀ + s) +
      2 * ε * (x₀ + s + (y₀ + s)) with hg₁
    have hgd : ∀ s : ℝ, HasDerivAt (fun s ↦ C t₀ (θ * (x₀ + s) + μ * (y₀ + s)) -
        θ * A t₀ (x₀ + s) - μ * B t₀ (y₀ + s) + ε * ((x₀ + s) ^ 2 + (y₀ + s) ^ 2) + κ * t₀)
        (g₁ s) s := by
      intro s
      have hl : HasDerivAt (fun s : ℝ ↦ s) 1 s := hasDerivAt_id' s
      have hC : HasDerivAt (fun s ↦ C t₀ (θ * (x₀ + s) + μ * (y₀ + s)))
          (C₁ t₀ (z₀ + s) * (θ * 1 + μ * 1)) s :=
        (hdC (z₀ + s)).comp_of_eq s
          (((hl.const_add x₀).const_mul θ).add ((hl.const_add y₀).const_mul μ))
          (by rw [hz₀]; linear_combination (-s) * hθμ)
      have hA : HasDerivAt (fun s ↦ A t₀ (x₀ + s)) (A₁ t₀ (x₀ + s) * 1) s :=
        (hdA (x₀ + s)).comp_of_eq s (hl.const_add x₀) rfl
      have hB : HasDerivAt (fun s ↦ B t₀ (y₀ + s)) (B₁ t₀ (y₀ + s) * 1) s :=
        (hdB (y₀ + s)).comp_of_eq s (hl.const_add y₀) rfl
      have hQ := (((hl.const_add x₀).pow 2).add ((hl.const_add y₀).pow 2)).const_mul ε
      refine ((((hC.sub (hA.const_mul θ)).sub (hB.const_mul μ)).add hQ).add
        (hasDerivAt_const s (κ * t₀))).congr_deriv ?_
      simp only [hg₁]
      push_cast
      linear_combination C₁ t₀ (z₀ + s) * hθμ
    have hl0 : HasDerivAt (fun s : ℝ ↦ s) 1 0 := hasDerivAt_id' 0
    have hg₁d : HasDerivAt g₁ (C₂ t₀ z₀ - θ * A₂ t₀ x₀ - μ * B₂ t₀ y₀ + 4 * ε) 0 := by
      have hC := (hdC₁ z₀).comp_of_eq 0 (hl0.const_add z₀) (by simp)
      have hA := (hdA₁ x₀).comp_of_eq 0 (hl0.const_add x₀) (by simp)
      have hB := (hdB₁ y₀).comp_of_eq 0 (hl0.const_add y₀) (by simp)
      have hQ := ((hl0.const_add x₀).add (hl0.const_add y₀)).const_mul (2 * ε)
      refine (((hC.sub (hA.const_mul θ)).sub (hB.const_mul μ)).add hQ).congr_deriv ?_
      ring
    have hmin0 : IsLocalMin (fun s ↦ C t₀ (θ * (x₀ + s) + μ * (y₀ + s)) -
        θ * A t₀ (x₀ + s) - μ * B t₀ (y₀ + s) + ε * ((x₀ + s) ^ 2 + (y₀ + s) ^ 2) +
        κ * t₀) 0 := by
      filter_upwards [hball] with s hs
      simp only [add_zero]
      exact hloc t₀ (x₀ + s) (y₀ + s) ht₀ le_rfl (by simpa using hs) (by simpa using hs)
    exact nonneg_of_isLocalMin_of_hasDerivAt (Eventually.of_forall hgd) hg₁d hmin0
  · have hg := ((((htC z₀).sub ((htA x₀).const_mul θ)).sub ((htB y₀).const_mul μ)).add
      (hasDerivAt_const t₀ (ε * (x₀ ^ 2 + y₀ ^ 2)))).add ((hasDerivAt_id' t₀).const_mul κ)
    have h := nonpos_of_hasDerivAt_of_le_left hg ht₀ fun t ht ↦
      hloc t x₀ y₀ (by linarith [ht.1]) ht.2.le (by simpa using hδ) (by simpa using hδ)
    linarith

theorem ehrhard_minimum_contradiction {θ μ K L ε κ m r a b c p a₁ b₁ a₂ b₂ c₂ x y : ℝ}
    (hθ : 0 < θ) (hμ : 0 < μ) (hm : 0 < m) (hmθ : m ≤ θ) (hmμ : m ≤ μ) (hK : 0 ≤ K)
    (hε : 0 < ε) (hr : r = 2 * √(2 * K * ε)) (hκ : κ = 2 * (2 * ε + K * r * (2 * L + r / m)))
    (ha : |a| ≤ K) (hb : |b| ≤ K) (hp : |p| ≤ L) (hD : c - θ * a - μ * b < 0)
    (hx : |ε * x| ≤ √(2 * K * ε)) (hy : |ε * y| ≤ √(2 * K * ε))
    (h₁ : θ * (a₁ - p) = 2 * (ε * x)) (h₂ : μ * (b₁ - p) = 2 * (ε * y))
    (h₃ : 0 ≤ c₂ - θ * a₂ - μ * b₂ + 4 * ε)
    (h₄ : (c₂ - c * p ^ 2) / 2 - θ * ((a₂ - a * a₁ ^ 2) / 2) - μ * ((b₂ - b * b₁ ^ 2) / 2) +
      κ ≤ 0) :
    False := by
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrm : 0 ≤ r / m := div_nonneg hr0 hm.le
  have hL : 0 ≤ L := le_trans (abs_nonneg _) hp
  have he : (c₂ - c * p ^ 2) / 2 - θ * ((a₂ - a * a₁ ^ 2) / 2) - μ * ((b₂ - b * b₁ ^ 2) / 2) =
      (c₂ - θ * a₂ - μ * b₂) / 2 - (c - θ * a - μ * b) * p ^ 2 / 2 +
      a * (θ * (a₁ - p)) * (a₁ + p) / 2 + b * (μ * (b₁ - p)) * (b₁ + p) / 2 := by
    ring
  have hZ : (c - θ * a - μ * b) * p ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD.le (sq_nonneg _)
  have hpair : ∀ (e q w : ℝ) (k : ℝ), |k| ≤ K → e * (q - p) = 2 * w → |w| ≤ √(2 * K * ε) →
      m ≤ e → 0 < e → -(K * r * (2 * L + r / m)) ≤ k * (e * (q - p)) * (q + p) := by
    intro e q w k hk hq hw hme he0
    have h1 : |e * (q - p)| ≤ r := by
      rw [hq, abs_mul, abs_two, hr]
      linarith
    have h2 : |q - p| ≤ r / m := by
      have h3 : |e * (q - p)| = e * |q - p| := by rw [abs_mul, abs_of_pos he0]
      rw [le_div_iff₀ hm]
      have h4 : m * |q - p| ≤ e * |q - p| := mul_le_mul_of_nonneg_right hme (abs_nonneg _)
      linarith
    have h5 : |q + p| ≤ 2 * L + r / m := by
      have : q + p = (q - p) + 2 * p := by ring
      rw [this]
      have h6 := abs_add_le (q - p) (2 * p)
      rw [abs_mul, abs_two] at h6
      linarith
    have h7 : |k * (e * (q - p)) * (q + p)| ≤ K * r * (2 * L + r / m) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hk h1 (abs_nonneg _) hK) h5 (abs_nonneg _)
        (mul_nonneg hK hr0)
    linarith [neg_abs_le (k * (e * (q - p)) * (q + p))]
  have hY1 := hpair θ a₁ (ε * x) a ha h₁ hx hmθ hθ
  have hY2 := hpair μ b₁ (ε * y) b hb h₂ hy hmμ hμ
  have hW0 : 0 ≤ K * r * (2 * L + r / m) := mul_nonneg (mul_nonneg hK hr0) (by linarith)
  linarith

theorem mem_Ioo_of_sq_lt_sq {x R : ℝ} (hR : 0 < R) (h : x ^ 2 < R ^ 2) : x ∈ Ioo (-R) R := by
  constructor <;> nlinarith

theorem ehrhard_maximum_principle {θ K L : ℝ} (hθ : θ ∈ Ioo 0 1) (hK : 0 ≤ K)
    (A B C A₁ B₁ C₁ A₂ B₂ C₂ : ℝ → ℝ → ℝ)
    (hcA : Continuous fun p : ℝ × ℝ ↦ A p.1 p.2) (hcB : Continuous fun p : ℝ × ℝ ↦ B p.1 p.2)
    (hcC : Continuous fun p : ℝ × ℝ ↦ C p.1 p.2)
    (hbA : ∀ t x, |A t x| ≤ K) (hbB : ∀ t x, |B t x| ≤ K) (hbC : ∀ t x, |C t x| ≤ K)
    (hbC₁ : ∀ t x, |C₁ t x| ≤ L)
    (hdA : ∀ t, 0 < t → ∀ x, HasDerivAt (A t) (A₁ t x) x)
    (hdB : ∀ t, 0 < t → ∀ x, HasDerivAt (B t) (B₁ t x) x)
    (hdC : ∀ t, 0 < t → ∀ x, HasDerivAt (C t) (C₁ t x) x)
    (hdA₁ : ∀ t, 0 < t → ∀ x, HasDerivAt (A₁ t) (A₂ t x) x)
    (hdB₁ : ∀ t, 0 < t → ∀ x, HasDerivAt (B₁ t) (B₂ t x) x)
    (hdC₁ : ∀ t, 0 < t → ∀ x, HasDerivAt (C₁ t) (C₂ t x) x)
    (htA : ∀ t, 0 < t → ∀ x,
      HasDerivAt (fun s ↦ A s x) ((A₂ t x - A t x * A₁ t x ^ 2) / 2) t)
    (htB : ∀ t, 0 < t → ∀ x,
      HasDerivAt (fun s ↦ B s x) ((B₂ t x - B t x * B₁ t x ^ 2) / 2) t)
    (htC : ∀ t, 0 < t → ∀ x,
      HasDerivAt (fun s ↦ C s x) ((C₂ t x - C t x * C₁ t x ^ 2) / 2) t)
    (h0 : ∀ x y, θ * A 0 x + (1 - θ) * B 0 y ≤ C 0 (θ * x + (1 - θ) * y)) :
    θ * A 1 0 + (1 - θ) * B 1 0 ≤ C 1 0 := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 1 - θ := ⟨_, rfl⟩
  rw [← hμ] at h0 ⊢
  have hμ0 : 0 < μ := by linarith
  have hθμ : θ + μ = 1 := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = min θ μ := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min hθ0 hμ0
  have hmθ : m ≤ θ := by rw [hm]; exact min_le_left _ _
  have hmμ : m ≤ μ := by rw [hm]; exact min_le_right _ _
  by_contra hneg
  push Not at hneg
  have hL : 0 ≤ L := le_trans (abs_nonneg _) (hbC₁ 0 0)
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ,
      c = fun ε ↦ 2 * (2 * ε + K * (2 * √(2 * K * ε)) * (2 * L + 2 * √(2 * K * ε) / m)) :=
    ⟨_, rfl⟩
  have hcc : Continuous c := by rw [hc]; fun_prop
  have hc0 : c 0 = 0 := by simp [hc]
  have hlim : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    have := hcc.tendsto 0
    rw [hc0] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hcε, hε0⟩ :=
    ((hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) <
      θ * A 1 0 + μ * B 1 0 - C 1 0))).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε0
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * √(2 * K * ε) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * (2 * ε + K * r * (2 * L + r / m)) := ⟨_, rfl⟩
  have hκc : κ = c ε := by rw [hκ, hc, hr]
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    have : 0 ≤ K * r * (2 * L + r / m) :=
      mul_nonneg (mul_nonneg hK hr0) (by have := div_nonneg hr0 hm0.le; linarith)
    linarith
  have hlow : ∀ t x y : ℝ, -2 * K ≤ C t (θ * x + μ * y) - θ * A t x - μ * B t y := by
    intro t x y
    have h1 := (abs_le.1 (hbC t (θ * x + μ * y))).1
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 (hbA t x)).2 hθ0.le
    have h3 := mul_le_mul_of_nonneg_left (abs_le.1 (hbB t y)).2 hμ0.le
    have hsum : θ * K + μ * K = K := by rw [← add_mul, hθμ, one_mul]
    linarith
  obtain ⟨R, hR⟩ : ∃ R, R = √(2 * K / ε) + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hR2 : 2 * K < ε * R ^ 2 := by
    have hs : √(2 * K / ε) ^ 2 = 2 * K / ε := Real.sq_sqrt (by positivity)
    have h1 : 2 * K / ε < R ^ 2 := by rw [hR]; nlinarith [Real.sqrt_nonneg (2 * K / ε)]
    calc 2 * K = ε * (2 * K / ε) := by field_simp
      _ < ε * R ^ 2 := mul_lt_mul_of_pos_left h1 hε
  let D : ℝ × ℝ × ℝ → ℝ := fun q ↦ C q.1 (θ * q.2.1 + μ * q.2.2) - θ * A q.1 q.2.1 -
    μ * B q.1 q.2.2 + ε * (q.2.1 ^ 2 + q.2.2 ^ 2) + κ * q.1
  have hDc : Continuous D := by
    have h1 : Continuous fun q : ℝ × ℝ × ℝ ↦ C q.1 (θ * q.2.1 + μ * q.2.2) :=
      hcC.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ ↦ (q.1, θ * q.2.1 + μ * q.2.2))
    have h2 : Continuous fun q : ℝ × ℝ × ℝ ↦ A q.1 q.2.1 :=
      hcA.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1))
    have h3 : Continuous fun q : ℝ × ℝ × ℝ ↦ B q.1 q.2.2 :=
      hcB.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.2))
    exact (((h1.sub (continuous_const.mul h2)).sub (continuous_const.mul h3)).add
      (continuous_const.mul (by fun_prop))).add (continuous_const.mul continuous_fst)
  let S : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)
  have hSc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h100 : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ S :=
    ⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨⟨t₀, x₀, y₀⟩, hpS, hmin⟩ := hSc.exists_isMinOn ⟨_, h100⟩ hDc.continuousOn
  have hmin' := isMinOn_iff.1 hmin
  obtain ⟨⟨ht0, ht1⟩, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hpS
  dsimp only at ht0 ht1 hx1 hx2 hy1 hy2
  have hD100 : D (1, 0, 0) = C 1 0 - θ * A 1 0 - μ * B 1 0 + κ := by
    simp only [D, mul_zero, add_zero, zero_pow two_ne_zero, mul_one]
  have hDp : D (t₀, x₀, y₀) < 0 := by
    have := hmin' _ h100
    rw [hD100] at this
    linarith
  have hDp' : D (t₀, x₀, y₀) = (C t₀ (θ * x₀ + μ * y₀) - θ * A t₀ x₀ - μ * B t₀ y₀) +
      ε * (x₀ ^ 2 + y₀ ^ 2) + κ * t₀ := rfl
  have hlow0 := hlow t₀ x₀ y₀
  have hκt : 0 ≤ κ * t₀ := mul_nonneg hκ0 ht0
  have hεx0 : 0 ≤ ε * x₀ ^ 2 := by positivity
  have hεy0 : 0 ≤ ε * y₀ ^ 2 := by positivity
  have hεsplit : ε * (x₀ ^ 2 + y₀ ^ 2) = ε * x₀ ^ 2 + ε * y₀ ^ 2 := by ring
  have hD₀neg : C t₀ (θ * x₀ + μ * y₀) - θ * A t₀ x₀ - μ * B t₀ y₀ < 0 := by linarith
  have hεx2 : ε * x₀ ^ 2 < 2 * K := by linarith
  have hεy2 : ε * y₀ ^ 2 < 2 * K := by linarith
  have ht0pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht0 with h | h
    · exfalso
      have h0' := h0 x₀ y₀
      have hval : D (0, x₀, y₀) = (C 0 (θ * x₀ + μ * y₀) - θ * A 0 x₀ - μ * B 0 y₀) +
          ε * (x₀ ^ 2 + y₀ ^ 2) + κ * 0 := rfl
      rw [← h, hval] at hDp
      linarith
    · exact h
  have hxR : x₀ ∈ Ioo (-R) R := by
    refine mem_Ioo_of_sq_lt_sq hR0 ?_
    by_contra h
    push Not at h
    have : ε * R ^ 2 ≤ ε * x₀ ^ 2 := mul_le_mul_of_nonneg_left h hε.le
    linarith
  have hyR : y₀ ∈ Ioo (-R) R := by
    refine mem_Ioo_of_sq_lt_sq hR0 ?_
    by_contra h
    push Not at h
    have : ε * R ^ 2 ≤ ε * y₀ ^ 2 := mul_le_mul_of_nonneg_left h hε.le
    linarith
  have hεx : |ε * x₀| ≤ √(2 * K * ε) := by
    refine Real.abs_le_sqrt ?_
    calc (ε * x₀) ^ 2 = ε * (ε * x₀ ^ 2) := by ring
      _ ≤ ε * (2 * K) := mul_le_mul_of_nonneg_left hεx2.le hε.le
      _ = 2 * K * ε := by ring
  have hεy : |ε * y₀| ≤ √(2 * K * ε) := by
    refine Real.abs_le_sqrt ?_
    calc (ε * y₀) ^ 2 = ε * (ε * y₀ ^ 2) := by ring
      _ ≤ ε * (2 * K) := mul_le_mul_of_nonneg_left hεy2.le hε.le
      _ = 2 * K * ε := by ring
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (R - |x₀|) (R - |y₀|) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min (by linarith [abs_lt.2 hxR]) (by linarith [abs_lt.2 hyR])
  have hloc : ∀ t x y, 0 < t → t ≤ t₀ → |x - x₀| < δ → |y - y₀| < δ →
      C t₀ (θ * x₀ + μ * y₀) - θ * A t₀ x₀ - μ * B t₀ y₀ + ε * (x₀ ^ 2 + y₀ ^ 2) + κ * t₀ ≤
        C t (θ * x + μ * y) - θ * A t x - μ * B t y + ε * (x ^ 2 + y ^ 2) + κ * t := by
    intro t x y ht htt hx hy
    have hδx : δ ≤ R - |x₀| := by rw [hδ]; exact min_le_left _ _
    have hδy : δ ≤ R - |y₀| := by rw [hδ]; exact min_le_right _ _
    have hx' : |x| ≤ R := by
      have := abs_sub_abs_le_abs_sub x x₀
      linarith
    have hy' : |y| ≤ R := by
      have := abs_sub_abs_le_abs_sub y y₀
      linarith
    exact hmin' (t, x, y) ⟨⟨ht.le, by linarith⟩, abs_le.1 hx', abs_le.1 hy'⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ehrhard_minimum_conditions hθμ hδ0 ht0pos A B C A₁ B₁ C₁ A₂ B₂ C₂
    (hdA t₀ ht0pos) (hdB t₀ ht0pos) (hdC t₀ ht0pos) (hdA₁ t₀ ht0pos) (hdB₁ t₀ ht0pos)
    (hdC₁ t₀ ht0pos) (htA t₀ ht0pos) (htB t₀ ht0pos) (htC t₀ ht0pos) hloc
  exact ehrhard_minimum_contradiction hθ0 hμ0 hm0 hmθ hmμ hK hε hr hκ (hbA t₀ x₀) (hbB t₀ y₀)
    (hbC₁ t₀ (θ * x₀ + μ * y₀)) hD₀neg hεx hεy h₁ h₂ h₃ h₄

end B0142
