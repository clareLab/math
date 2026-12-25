module

public import B0082.Cone.Distance
public import B0082.CAT.Criterion

@[expose] public section

namespace B0082

open Real
open scoped NNReal

theorem cone_radicand_nonneg {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (α : ℝ) :
    0 ≤ r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos α := by
  have := Real.cos_le_one α
  nlinarith [mul_nonneg hr hr', sq_nonneg (r - r')]

theorem exists_comparison_angle {a θ b b₁ b₂ : ℝ} (ha : a < π) (hθ0 : 0 ≤ θ) (hθa : θ ≤ a)
    (hb : 0 ≤ b) (hbπ : b ≤ π) (hb₁π : b₁ ≤ π) (hb₂π : b₂ ≤ π)
    (F1 : b ≤ b₁ + θ) (F2 : b ≤ b₂ + (a - θ)) (F3 : θ ≤ b + b₁) (F4 : a - θ ≤ b + b₂)
    (hcase : b₁ + b₂ + a < 2 * π → b₁ = π ∨ b₂ = π ∨ b + θ ≤ b₁ ∨ b + (a - θ) ≤ b₂) :
    ∃ ψ, Real.cos (θ - ψ) ≤ Real.cos b ∧ Real.cos b₁ ≤ Real.cos ψ ∧
      Real.cos b₂ ≤ Real.cos (a - ψ) := by
  by_cases hA : 2 * π ≤ b₁ + b₂ + a
  · have h1 := le_max_left (2 * π - b₁) (θ + b)
    have h1' := le_max_right (2 * π - b₁) (θ + b)
    have h2 : max (2 * π - b₁) (θ + b) ≤ a + b₂ := max_le (by linarith) (by linarith)
    have h3 : max (2 * π - b₁) (θ + b) ≤ 2 * π + θ - b := max_le (by linarith) (by linarith)
    refine ⟨max (2 * π - b₁) (θ + b), ?_, ?_, ?_⟩
    · rw [show θ - max (2 * π - b₁) (θ + b) = -(max (2 * π - b₁) (θ + b) - θ) by ring,
        Real.cos_neg]
      exact cos_le_cos_of_mem hb (by linarith) (by linarith)
    · rw [← Real.cos_two_pi_sub (max (2 * π - b₁) (θ + b))]
      refine cos_le_cos_of_abs_le ?_ hb₁π
      rw [abs_le]
      constructor <;> linarith
    · refine cos_le_cos_of_abs_le ?_ hb₂π
      rw [abs_le]
      constructor <;> linarith
  · push Not at hA
    rcases hcase hA with h | h | h | h
    · refine ⟨a + b₂, ?_, ?_, ?_⟩
      · rw [show θ - (a + b₂) = -(a + b₂ - θ) by ring, Real.cos_neg]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hb (by linarith) (by linarith)
      · rw [h, Real.cos_pi]
        exact Real.neg_one_le_cos _
      · exact le_of_eq (by rw [show a - (a + b₂) = -b₂ by ring, Real.cos_neg])
    · refine ⟨-b₁, ?_, ?_, ?_⟩
      · rw [sub_neg_eq_add]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hb (by linarith) (by linarith)
      · exact le_of_eq (Real.cos_neg b₁).symm
      · rw [h, Real.cos_pi]
        exact Real.neg_one_le_cos _
    · refine ⟨θ + b, ?_, ?_, ?_⟩
      · exact le_of_eq (by rw [show θ - (θ + b) = -b by ring, Real.cos_neg])
      · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hb₁π (by linarith)
      · refine cos_le_cos_of_abs_le ?_ hb₂π
        rw [abs_le]
        constructor <;> linarith
    · refine ⟨θ - b, ?_, ?_, ?_⟩
      · exact le_of_eq (by rw [show θ - (θ - b) = b by ring])
      · refine cos_le_cos_of_abs_le ?_ hb₁π
        rw [abs_le]
        constructor <;> linarith
      · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hb₂π (by linarith)

theorem dist_congr_of_zero {X : Type*} {d : X → X → ℝ} (hds : ∀ x y, d x y = d y x)
    (hdt : ∀ x y z, d x z ≤ d x y + d y z) {a a' b b' : X} (ha : d a a' = 0)
    (hb : d b b' = 0) : d a b = d a' b' := by
  have e1 := hdt a a' b
  have e2 := hdt a' b' b
  have e3 := hdt a' a b'
  have e4 := hdt a b b'
  rw [hds b' b] at e2
  rw [hds a' a] at e3
  linarith

theorem isGeodesicPath_of_dist_eq_zero {X : Type*} {d : X → X → ℝ} (hd0 : ∀ x, d x x = 0)
    (hds : ∀ x y, d x y = d y x) (hdt : ∀ x y z, d x z ≤ d x y + d y z) {y z : X}
    (F : ℝ → X)
    (hF : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, d (F s) (F t) = |s - t| * d y z)
    (h0 : d y (F 0) = 0) (h1 : d (F 1) z = 0) :
    IsGeodesicPath d y z fun t => if t = 0 then y else if t = 1 then z else F t := by
  have hγ : ∀ t, d (if t = 0 then y else if t = 1 then z else F t) (F t) = 0 := by
    intro t
    by_cases ht0 : t = 0
    · rw [ite_eq_left ht0, ht0, h0]
    · rw [ite_eq_right ht0]
      by_cases ht1 : t = 1
      · rw [ite_eq_left ht1, ht1, hds, h1]
      · rw [ite_eq_right ht1, hd0]
  refine ⟨by simp, by simp, ?_⟩
  intro s hs t ht
  show d (if s = 0 then y else if s = 1 then z else F s)
    (if t = 0 then y else if t = 1 then z else F t) = |s - t| * d y z
  rw [dist_congr_of_zero hds hdt (hγ s) (hγ t), hF s hs t ht]

variable {Y : Type*} (δ : Y → Y → ℝ)

theorem euclideanConeDist_sq (x y : ℝ≥0 × Y) :
    euclideanConeDist δ x y ^ 2 =
      (x.1 : ℝ) ^ 2 + (y.1 : ℝ) ^ 2 - 2 * x.1 * y.1 * Real.cos (min π (δ x.2 y.2)) :=
  Real.sq_sqrt (cone_radicand_nonneg x.1.2 y.1.2 _)

theorem euclideanConeDist_same_ray (hδ0 : ∀ p, δ p p = 0) (r r' : ℝ≥0) (p : Y) :
    euclideanConeDist δ (r, p) (r', p) = |(r : ℝ) - r'| := by
  show √((r : ℝ) ^ 2 + (r' : ℝ) ^ 2 - 2 * r * r' * Real.cos (min π (δ p p))) = _
  rw [hδ0, min_eq_right Real.pi_pos.le, Real.cos_zero, ← Real.sqrt_sq_eq_abs]
  congr 1
  ring

theorem euclideanConeDist_opposite_ray {p q : Y} (h : π ≤ δ p q) (r r' : ℝ≥0) :
    euclideanConeDist δ (r, p) (r', q) = r + r' := by
  show √((r : ℝ) ^ 2 + (r' : ℝ) ^ 2 - 2 * r * r' * Real.cos (min π (δ p q))) = _
  rw [min_eq_left h, Real.cos_pi,
    show (r : ℝ) ^ 2 + r' ^ 2 - 2 * r * r' * -1 = (r + r') ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

theorem dist_eq_abs_of_between (hδs : ∀ p q, δ p q = δ q p)
    (hδt : ∀ p q r, δ p r ≤ δ p q + δ q r)
    (hT : ∀ o p₁ p₂ x, δ p₁ x + δ x p₂ = δ p₁ p₂ → δ o p₁ + δ o p₂ + δ p₁ p₂ < 2 * π →
      δ o x + δ x p₁ ≤ δ o p₁ ∨ δ o x + δ x p₂ ≤ δ o p₂)
    {p₁ p₂ z z' : Y} {θ θ' : ℝ} (ha : δ p₁ p₂ < π) (hz1 : δ p₁ z = θ)
    (hz2 : δ z p₂ = δ p₁ p₂ - θ) (hz1' : δ p₁ z' = θ') (hz2' : δ z' p₂ = δ p₁ p₂ - θ') :
    δ z z' = |θ - θ'| := by
  refine le_antisymm ?_ ?_
  · have hb : δ p₁ z' + δ z' p₂ = δ p₁ p₂ := by rw [hz1', hz2']; ring
    have hper : δ z p₁ + δ z p₂ + δ p₁ p₂ < 2 * π := by
      rw [hδs z p₁, hz1, hz2]
      linarith
    rcases hT z p₁ p₂ z' hb hper with h | h
    · rw [hδs z' p₁, hz1', hδs z p₁, hz1] at h
      exact (by linarith : δ z z' ≤ θ - θ').trans (le_abs_self _)
    · rw [hz2', hz2] at h
      exact (by linarith : δ z z' ≤ θ' - θ).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · rw [abs_le]
    constructor
    · have := hδt p₁ z z'
      linarith
    · have := hδt p₁ z' z
      rw [hδs z' z] at this
      linarith

theorem euclideanConeDist_mk (r r' : ℝ≥0) (p q : Y) :
    euclideanConeDist δ (r, p) (r', q) =
      √((r : ℝ) ^ 2 + (r' : ℝ) ^ 2 - 2 * r * r' * Real.cos (min π (δ p q))) := rfl

theorem polar_zero_angle (r : ℝ) : polar r 0 = (r : ℂ) :=
  Complex.ext (by simp [polar]) (by simp [polar])

theorem polar_eq_mul (r a : ℝ) :
    polar r a = (r : ℂ) * (Complex.cos (a : ℂ) + Complex.sin (a : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [polar, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem exists_isGeodesicPath_euclideanCone (hδ0 : ∀ p, δ p p = 0)
    (hδs : ∀ p q, δ p q = δ q p) (hδt : ∀ p q r, δ p r ≤ δ p q + δ q r)
    (hI : ∀ p r θ, 0 ≤ θ → θ ≤ δ p r → ∃ z, δ p z = θ ∧ δ z r = δ p r - θ)
    (hT : ∀ o p₁ p₂ x, δ p₁ x + δ x p₂ = δ p₁ p₂ → δ o p₁ + δ o p₂ + δ p₁ p₂ < 2 * π →
      δ o x + δ x p₁ ≤ δ o p₁ ∨ δ o x + δ x p₂ ≤ δ o p₂) (y z : ℝ≥0 × Y) :
    ∃ γ, IsGeodesicPath (euclideanConeDist δ) y z γ := by
  have hnn : ∀ p q, 0 ≤ δ p q := fun p q => by
    have := hδt p q p
    rw [hδ0, hδs q p] at this
    linarith
  have hd0 := euclideanConeDist_self δ hδ0
  have hds := euclideanConeDist_comm δ hδs
  have hdt := euclideanConeDist_triangle δ hδ0 hδs hδt
  obtain ⟨r₁, p₁⟩ := y
  obtain ⟨r₂, p₂⟩ := z
  rcases lt_or_ge (δ p₁ p₂) π with ha | ha
  · have ha0 := hnn p₁ p₂
    have hg : ∀ θ, ∃ q, 0 ≤ θ → θ ≤ δ p₁ p₂ → δ p₁ q = θ ∧ δ q p₂ = δ p₁ p₂ - θ := by
      intro θ
      by_cases h : 0 ≤ θ ∧ θ ≤ δ p₁ p₂
      · obtain ⟨q, hq⟩ := hI p₁ p₂ θ h.1 h.2
        exact ⟨q, fun _ _ => hq⟩
      · exact ⟨p₁, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose g hg using hg
    let w : ℝ → ℂ := fun t => AffineMap.lineMap (polar r₁ 0) (polar r₂ (δ p₁ p₂)) t
    have harg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ Complex.arg (w t) ∧ Complex.arg (w t) ≤ δ p₁ p₂ :=
      fun t ht => arg_lineMap_polar_mem (NNReal.coe_nonneg r₁) (NNReal.coe_nonneg r₂) ha0 ha
        ht.1 ht.2
    let F : ℝ → ℝ≥0 × Y := fun t => ((⟨‖w t‖, norm_nonneg _⟩ : ℝ≥0), g (Complex.arg (w t)))
    have hyz : euclideanConeDist δ (r₁, p₁) (r₂, p₂) = ‖polar r₁ 0 - polar r₂ (δ p₁ p₂)‖ := by
      rw [euclideanConeDist_eq_norm, min_eq_right ha.le]
    refine ⟨_, isGeodesicPath_of_dist_eq_zero hd0 hds hdt F ?_ ?_ ?_⟩
    · intro s hs t ht
      obtain ⟨hs1, hs2⟩ := hg _ (harg s hs).1 (harg s hs).2
      obtain ⟨ht1, ht2⟩ := hg _ (harg t ht).1 (harg t ht).2
      have hδg := dist_eq_abs_of_between δ hδs hδt hT ha hs1 hs2 ht1 ht2
      have habs : |Complex.arg (w s) - Complex.arg (w t)| ≤ π := by
        rw [abs_le]
        constructor <;> linarith [harg s hs, harg t ht]
      rw [hyz]
      show √(‖w s‖ ^ 2 + ‖w t‖ ^ 2 - 2 * ‖w s‖ * ‖w t‖ *
        Real.cos (min π (δ (g (Complex.arg (w s))) (g (Complex.arg (w t)))))) = _
      rw [hδg, min_eq_right habs, Real.cos_abs]
      rw [← norm_sub_sq_eq_arg, Real.sqrt_sq (norm_nonneg _), lineMap_polar_sub]
    · have hw0 : w 0 = polar r₁ 0 := AffineMap.lineMap_apply_zero _ _
      have harg0 : Complex.arg (w 0) = 0 := by
        rw [hw0, polar_zero_angle, Complex.arg_ofReal_of_nonneg (NNReal.coe_nonneg r₁)]
      have hn0 : ‖w 0‖ = r₁ := by rw [hw0, norm_polar (NNReal.coe_nonneg r₁)]
      obtain ⟨h1, -⟩ := hg 0 le_rfl ha0
      show √((r₁ : ℝ) ^ 2 + ‖w 0‖ ^ 2 - 2 * r₁ * ‖w 0‖ *
        Real.cos (min π (δ p₁ (g (Complex.arg (w 0)))))) = 0
      rw [harg0, h1, hn0, min_eq_right Real.pi_pos.le, Real.cos_zero,
        show (r₁ : ℝ) ^ 2 + r₁ ^ 2 - 2 * r₁ * r₁ * 1 = 0 by ring, Real.sqrt_zero]
    · have hw1 : w 1 = polar r₂ (δ p₁ p₂) := AffineMap.lineMap_apply_one _ _
      have hn1 : ‖w 1‖ = r₂ := by rw [hw1, norm_polar (NNReal.coe_nonneg r₂)]
      show √(‖w 1‖ ^ 2 + (r₂ : ℝ) ^ 2 - 2 * ‖w 1‖ * r₂ *
        Real.cos (min π (δ (g (Complex.arg (w 1))) p₂))) = 0
      rcases eq_or_lt_of_le (NNReal.coe_nonneg r₂) with h0 | hpos
      · rw [hn1, ← h0]
        simp
      · have harg1 : Complex.arg (w 1) = δ p₁ p₂ := by
          rw [hw1, polar_eq_mul]
          exact Complex.arg_mul_cos_add_sin_mul_I hpos ⟨by linarith [Real.pi_pos], ha.le⟩
        obtain ⟨-, h2⟩ := hg (δ p₁ p₂) ha0 le_rfl
        rw [harg1, h2, sub_self, hn1, min_eq_right Real.pi_pos.le, Real.cos_zero,
          show (r₂ : ℝ) ^ 2 + r₂ ^ 2 - 2 * r₂ * r₂ * 1 = 0 by ring, Real.sqrt_zero]
  · let ρ : ℝ → ℝ := fun t => (1 - t) * r₁ - t * r₂
    let F : ℝ → ℝ≥0 × Y := fun t =>
      if 0 ≤ ρ t then ((ρ t).toNNReal, p₁) else ((-ρ t).toNNReal, p₂)
    have hF1 : ∀ t, 0 ≤ ρ t → F t = ((ρ t).toNNReal, p₁) := fun t h => ite_eq_left h
    have hF2 : ∀ t, ¬0 ≤ ρ t → F t = ((-ρ t).toNNReal, p₂) := fun t h => ite_eq_right h
    have hneg : ∀ t, ¬0 ≤ ρ t → 0 ≤ -ρ t := fun t h => le_of_lt (neg_pos.mpr (lt_of_not_ge h))
    have ha' : π ≤ δ p₂ p₁ := by rwa [hδs]
    have hFd : ∀ s t, euclideanConeDist δ (F s) (F t) = |ρ s - ρ t| := by
      intro s t
      by_cases hs : 0 ≤ ρ s <;> by_cases ht : 0 ≤ ρ t
      · rw [hF1 s hs, hF1 t ht, euclideanConeDist_same_ray δ hδ0, Real.coe_toNNReal _ hs,
          Real.coe_toNNReal _ ht]
      · rw [hF1 s hs, hF2 t ht, euclideanConeDist_opposite_ray δ ha, Real.coe_toNNReal _ hs,
          Real.coe_toNNReal _ (hneg t ht),
          abs_of_nonneg (show 0 ≤ ρ s - ρ t by linarith [hneg t ht])]
        ring
      · rw [hF2 s hs, hF1 t ht, euclideanConeDist_opposite_ray δ ha',
          Real.coe_toNNReal _ (hneg s hs), Real.coe_toNNReal _ ht,
          abs_of_nonpos (show ρ s - ρ t ≤ 0 by linarith [hneg s hs])]
        ring
      · rw [hF2 s hs, hF2 t ht, euclideanConeDist_same_ray δ hδ0,
          Real.coe_toNNReal _ (hneg s hs), Real.coe_toNNReal _ (hneg t ht),
          show -ρ s - -ρ t = -(ρ s - ρ t) by ring, abs_neg]
    have hyz : euclideanConeDist δ (r₁, p₁) (r₂, p₂) = r₁ + r₂ :=
      euclideanConeDist_opposite_ray δ ha r₁ r₂
    refine ⟨_, isGeodesicPath_of_dist_eq_zero hd0 hds hdt F ?_ ?_ ?_⟩
    · intro s _ t _
      rw [hFd, hyz, show ρ s - ρ t = (t - s) * (r₁ + r₂) by simp only [ρ]; ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ r₁ + r₂), abs_sub_comm]
    · have h0 : 0 ≤ ρ 0 := by simp [ρ]
      rw [hF1 0 h0, euclideanConeDist_same_ray δ hδ0, Real.coe_toNNReal _ h0]
      simp [ρ]
    · rcases eq_or_lt_of_le (NNReal.coe_nonneg r₂) with h0 | hpos
      · have hρ : ρ 1 = 0 := by
          simp only [ρ]
          rw [← h0]
          ring
        have h1 : 0 ≤ ρ 1 := hρ.ge
        rw [hF1 1 h1, euclideanConeDist_mk, Real.coe_toNNReal _ h1, hρ, ← h0]
        simp
      · have h1 : ¬0 ≤ ρ 1 := by
          simp only [ρ]
          intro h
          linarith
        rw [hF2 1 h1, euclideanConeDist_same_ray δ hδ0, Real.coe_toNNReal _ (hneg 1 h1)]
        simp [ρ]

theorem euclideanConeDist_mk_sq (r r' : ℝ≥0) (p q : Y) :
    euclideanConeDist δ (r, p) (r', q) ^ 2 =
      (r : ℝ) ^ 2 + (r' : ℝ) ^ 2 - 2 * r * r' * Real.cos (min π (δ p q)) :=
  euclideanConeDist_sq δ (r, p) (r', q)

theorem exists_midpoint_euclideanCone (hδ0 : ∀ p, δ p p = 0)
    (hδs : ∀ p q, δ p q = δ q p) (hδt : ∀ p q r, δ p r ≤ δ p q + δ q r)
    (hI : ∀ p r θ, 0 ≤ θ → θ ≤ δ p r → ∃ z, δ p z = θ ∧ δ z r = δ p r - θ)
    (hT : ∀ o p₁ p₂ x, δ p₁ x + δ x p₂ = δ p₁ p₂ → δ o p₁ + δ o p₂ + δ p₁ p₂ < 2 * π →
      δ o x + δ x p₁ ≤ δ o p₁ ∨ δ o x + δ x p₂ ≤ δ o p₂) (y z : ℝ≥0 × Y) :
    ∃ m, ∀ x, euclideanConeDist δ x m ^ 2 ≤ euclideanConeDist δ x y ^ 2 / 2 +
      euclideanConeDist δ x z ^ 2 / 2 - euclideanConeDist δ y z ^ 2 / 4 := by
  have hnn : ∀ p q, 0 ≤ δ p q := fun p q => by
    have := hδt p q p
    rw [hδ0, hδs q p] at this
    linarith
  have hπ0 := Real.pi_pos
  have htri : ∀ p q r, min π (δ p r) ≤ min π (δ p q) + min π (δ q r) :=
    fun p q r => min_pi_le_add (hnn _ _) (hnn _ _) (hδt p q r)
  obtain ⟨r₁, p₁⟩ := y
  obtain ⟨r₂, p₂⟩ := z
  have hr₁ := NNReal.coe_nonneg r₁
  have hr₂ := NNReal.coe_nonneg r₂
  rcases lt_or_ge (δ p₁ p₂) π with ha | ha
  · have ha0 := hnn p₁ p₂
    set a := δ p₁ p₂
    set w : ℂ := AffineMap.lineMap (polar r₁ 0) (polar r₂ a) (1 / 2 : ℝ) with hw
    have harg : 0 ≤ Complex.arg w ∧ Complex.arg w ≤ a :=
      arg_lineMap_polar_mem hr₁ hr₂ ha0 ha (by norm_num) (by norm_num)
    set θ := Complex.arg w with hθ
    obtain ⟨q, hq1, hq2⟩ := hI p₁ p₂ θ harg.1 harg.2
    refine ⟨(‖w‖₊, q), fun x => ?_⟩
    obtain ⟨u, o⟩ := x
    have hu := NNReal.coe_nonneg u
    rw [euclideanConeDist_mk_sq, euclideanConeDist_mk_sq, euclideanConeDist_mk_sq,
      euclideanConeDist_mk_sq, coe_nnNorm, min_eq_right ha.le]
    have hθπ : min π θ = θ := min_eq_right (by linarith)
    have haθπ : min π (a - θ) = a - θ := min_eq_right (by linarith)
    have F1 : min π (δ o q) ≤ min π (δ o p₁) + θ := by
      have := htri o p₁ q
      rwa [hq1, hθπ] at this
    have F2 : min π (δ o q) ≤ min π (δ o p₂) + (a - θ) := by
      have := htri o p₂ q
      rwa [hδs p₂ q, hq2, haθπ] at this
    have F3 : θ ≤ min π (δ o q) + min π (δ o p₁) := by
      have := htri p₁ o q
      rw [hq1, hθπ, hδs p₁ o] at this
      linarith
    have F4 : a - θ ≤ min π (δ o q) + min π (δ o p₂) := by
      have := htri p₂ o q
      rw [hδs p₂ q, hq2, haθπ, hδs p₂ o] at this
      linarith
    have hcase : min π (δ o p₁) + min π (δ o p₂) + a < 2 * π →
        min π (δ o p₁) = π ∨ min π (δ o p₂) = π ∨ min π (δ o q) + θ ≤ min π (δ o p₁) ∨
          min π (δ o q) + (a - θ) ≤ min π (δ o p₂) := by
      intro hper
      by_cases h1 : π ≤ δ o p₁
      · exact Or.inl (min_eq_left h1)
      by_cases h2 : π ≤ δ o p₂
      · exact Or.inr (Or.inl (min_eq_left h2))
      push Not at h1 h2
      rw [min_eq_right h1.le, min_eq_right h2.le] at hper ⊢
      have hb : δ p₁ q + δ q p₂ = δ p₁ p₂ := by rw [hq1, hq2]; ring
      have hmq := min_le_right π (δ o q)
      rcases hT o p₁ p₂ q hb (by linarith) with h | h
      · rw [hδs q p₁, hq1] at h
        exact Or.inr (Or.inr (Or.inl (by linarith)))
      · rw [hq2] at h
        exact Or.inr (Or.inr (Or.inr (by linarith)))
    obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := exists_comparison_angle ha harg.1 harg.2
      (le_min hπ0.le (hnn o q)) (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)
      F1 F2 F3 F4 hcase
    have hre : w.re = (1 - 1 / 2) * r₁ + 1 / 2 * (r₂ * Real.cos a) :=
      lineMap_polar_re r₁ r₂ a (1 / 2)
    have him : w.im = 1 / 2 * (r₂ * Real.sin a) := lineMap_polar_im r₁ r₂ a (1 / 2)
    have e := norm_mul_cos_arg_sub w ψ
    rw [← hθ, hre, him] at e
    have hcs := Real.cos_sub a ψ
    have k1 := mul_le_mul_of_nonneg_left hψ1 (norm_nonneg w)
    have k2 := mul_le_mul_of_nonneg_left hψ2 hr₁
    have k3 := mul_le_mul_of_nonneg_left hψ3 hr₂
    have key : (r₁ * Real.cos (min π (δ o p₁)) + r₂ * Real.cos (min π (δ o p₂))) / 2 ≤
        ‖w‖ * Real.cos (min π (δ o q)) := by
      nlinarith
    have hw2 := norm_lineMap_polar_half_sq r₁ r₂ a
    rw [← hw, norm_polar_sub_polar_sq, zero_sub, Real.cos_neg] at hw2
    nlinarith [mul_le_mul_of_nonneg_left key hu]
  · have hπ : min π (δ p₁ p₂) = π := min_eq_left ha
    by_cases hr : (r₂ : ℝ) ≤ r₁
    · refine ⟨((((r₁ : ℝ) - r₂) / 2).toNNReal, p₁), fun x => ?_⟩
      obtain ⟨u, o⟩ := x
      have hu := NNReal.coe_nonneg u
      rw [euclideanConeDist_mk_sq, euclideanConeDist_mk_sq, euclideanConeDist_mk_sq,
        euclideanConeDist_mk_sq, Real.coe_toNNReal _ (by linarith), hπ, Real.cos_pi]
      have hsum : π ≤ min π (δ o p₁) + min π (δ o p₂) := by
        have := htri p₁ o p₂
        rwa [hπ, hδs p₁ o] at this
      have hcos : Real.cos (min π (δ o p₂)) ≤ -Real.cos (min π (δ o p₁)) := by
        rw [← Real.cos_pi_sub]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [min_le_left π (δ o p₁)])
          (min_le_left _ _) (by linarith)
      nlinarith [mul_nonneg (mul_nonneg hu hr₂)
        (by linarith : 0 ≤ -(Real.cos (min π (δ o p₁)) + Real.cos (min π (δ o p₂))))]
    · push Not at hr
      refine ⟨((((r₂ : ℝ) - r₁) / 2).toNNReal, p₂), fun x => ?_⟩
      obtain ⟨u, o⟩ := x
      have hu := NNReal.coe_nonneg u
      rw [euclideanConeDist_mk_sq, euclideanConeDist_mk_sq, euclideanConeDist_mk_sq,
        euclideanConeDist_mk_sq, Real.coe_toNNReal _ (by linarith), hπ, Real.cos_pi]
      have hsum : π ≤ min π (δ o p₁) + min π (δ o p₂) := by
        have := htri p₁ o p₂
        rwa [hπ, hδs p₁ o] at this
      have hcos : Real.cos (min π (δ o p₂)) ≤ -Real.cos (min π (δ o p₁)) := by
        rw [← Real.cos_pi_sub]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [min_le_left π (δ o p₁)])
          (min_le_left _ _) (by linarith)
      nlinarith [mul_nonneg (mul_nonneg hu hr₁)
        (by linarith : 0 ≤ -(Real.cos (min π (δ o p₁)) + Real.cos (min π (δ o p₂))))]

theorem isCATZero_euclideanConeDist (hδ0 : ∀ p, δ p p = 0)
    (hδs : ∀ p q, δ p q = δ q p) (hδt : ∀ p q r, δ p r ≤ δ p q + δ q r)
    (hI : ∀ p r θ, 0 ≤ θ → θ ≤ δ p r → ∃ z, δ p z = θ ∧ δ z r = δ p r - θ)
    (hT : ∀ o p₁ p₂ x, δ p₁ x + δ x p₂ = δ p₁ p₂ → δ o p₁ + δ o p₂ + δ p₁ p₂ < 2 * π →
      δ o x + δ x p₁ ≤ δ o p₁ ∨ δ o x + δ x p₂ ≤ δ o p₂) :
    IsCATZero (euclideanConeDist δ) :=
  isCATZero_of_midpoint (euclideanConeDist_self δ hδ0) (euclideanConeDist_comm δ hδs)
    (euclideanConeDist_triangle δ hδ0 hδs hδt)
    (exists_isGeodesicPath_euclideanCone δ hδ0 hδs hδt hI hT)
    (exists_midpoint_euclideanCone δ hδ0 hδs hδt hI hT)

end B0082
