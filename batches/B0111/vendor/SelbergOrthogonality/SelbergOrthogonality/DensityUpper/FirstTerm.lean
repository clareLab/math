module

public import SelbergOrthogonality.DensityUpper.Shift
public import SelbergOrthogonality.DensityUpper.Convolve
public import SelbergOrthogonality.OscillationStrip

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory Complex Asymptotics
open scoped Topology Interval
namespace Selberg

theorem lseries_eq_sum {f : ℕ → ℂ} {N : ℕ} (hf : ∀ n, N ≤ n → f n = 0) (s : ℂ) :
    LSeries f s = ∑ n ∈ Finset.range N, LSeries.term f s n := by
  unfold LSeries
  apply tsum_eq_sum
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  rw [LSeries.term_def, hf n hn]
  simp

theorem lseries_differentiable {f : ℕ → ℂ} {N : ℕ} (hf : ∀ n, N ≤ n → f n = 0) :
    Differentiable ℂ (LSeries f) := by
  have e : LSeries f = fun s => ∑ n ∈ Finset.range N, LSeries.term f s n :=
    funext (lseries_eq_sum hf)
  rw [e]
  apply Differentiable.fun_sum
  intro n _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [LSeries.term_zero]; exact differentiable_const _
  · simp only [LSeries.term_of_ne_zero hn.ne']
    intro s
    apply DifferentiableAt.div (differentiableAt_const _)
    · exact (differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast hn.ne'))
    · rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => absurd h.1 (by exact_mod_cast hn.ne')

theorem cutoff_support {a : Coeff} {Y : ℝ} (hY : 0 < Y) (n : ℕ) (hn : ⌊2 * Y⌋₊ + 1 ≤ n) :
    cutoff a Y n = 0 := by
  rw [cutoff_apply, V0c]
  have h1 : 2 * Y < n := by
    have := Nat.lt_floor_add_one (2 * Y)
    have h2 : ((⌊2 * Y⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have h3 : 2 ≤ |(n : ℝ) / Y| := by
    rw [abs_of_nonneg (by positivity), le_div_iff₀ hY]
    linarith
  rw [V0_zero h3]
  simp

theorem shiftKernel_norm {m : ℕ} {g : ℂ → ℂ} {s : ℂ} {Y : ℝ} (hY : 0 < Y) (z : ℂ) :
    ‖shiftKernel m g s Y z‖ = ‖value m g (s + z)‖ * Y ^ z.re * ‖Wb z‖ / ‖z‖ := by
  unfold shiftKernel Vt
  rw [norm_mul, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hY]
  ring

theorem value_norm_le {m : ℕ} {g : ℂ → ℂ} {z : ℂ} (hz : 1 ≤ ‖z - 1‖) :
    ‖value m g z‖ ≤ ‖g z‖ := by
  unfold value
  rw [norm_div, norm_pow]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ hz)

theorem one_le_norm_sub_one_of_im {z : ℂ} (hz : 1 ≤ z.im) : 1 ≤ ‖z - 1‖ := by
  have := Complex.abs_im_le_norm (z - 1)
  rw [Complex.sub_im, Complex.one_im, sub_zero, abs_of_pos (by linarith)] at this
  linarith

theorem one_le_norm_sub_one_of_re {z : ℂ} (hz : 2 ≤ z.re) : 1 ≤ ‖z - 1‖ := by
  have := Complex.abs_re_le_norm (z - 1)
  rw [Complex.sub_re, Complex.one_re, abs_of_pos (by linarith)] at this
  linarith

theorem hIntegral_norm_le {f : ℂ → ℂ} {x₀ c y₀ M : ℝ} (hxc : x₀ ≤ c)
    (hb : ∀ x : ℝ, x₀ ≤ x → x ≤ c → ‖f (x + y₀ * I)‖ ≤ M) :
    ‖HIntegral f x₀ c y₀‖ ≤ M * (c - x₀) := by
  unfold HIntegral
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := c) (C := M)
    (f := fun x : ℝ => f (x + y₀ * I)) (fun x hx => by
      rw [uIoc_of_le hxc] at hx
      exact hb x hx.1.le hx.2)
  rwa [abs_of_nonneg (by linarith)] at this

theorem tail_norm_le {f : ℝ → ℂ} (hf : Integrable f) {H M : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hb : ∀ y : ℝ, H ≤ |y| → ‖f y‖ ≤ M * (1 + y ^ 2)⁻¹) :
    ‖(∫ y, f y) - ∫ y in -H..H, f y‖ ≤ M * π := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_add_compl measurableSet_Ioc hf,
    add_sub_cancel_left]
  have hg : Integrable (fun y : ℝ => M * (1 + y ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul M
  have h1 : ‖∫ y in (Ioc (-H) H)ᶜ, f y‖ ≤ ∫ y in (Ioc (-H) H)ᶜ, M * (1 + y ^ 2)⁻¹ := by
    apply norm_integral_le_of_norm_le hg.integrableOn
    refine (ae_restrict_mem measurableSet_Ioc.compl).mono fun y hy => hb y ?_
    simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with hy | hy
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have h2 : ∫ y in (Ioc (-H) H)ᶜ, M * (1 + y ^ 2)⁻¹ ≤ ∫ y, M * (1 + y ^ 2)⁻¹ :=
    setIntegral_le_integral hg (ae_of_all _ fun y => by positivity)
  have h3 : ∫ y, M * (1 + y ^ 2)⁻¹ = M * π := by
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
  linarith

theorem value_continuous_line {m : ℕ} {g : ℂ → ℂ} (hg : Differentiable ℂ g) {x : ℝ} (hx : x ≠ 1) :
    Continuous fun τ : ℝ => value m g (line x τ) := by
  rw [continuous_iff_continuousAt]
  intro τ
  apply ContinuousAt.comp (g := value m g)
  · apply (value_differentiableAt hg m _).continuousAt
    intro h
    have := congrArg Complex.re h
    rw [line_re, Complex.one_re] at this
    exact hx this
  · unfold line; fun_prop

theorem rpow_le_of_le_three {T Y x : ℝ} {B : ℕ} (hY : 1 ≤ Y) (hYT : Y ≤ T ^ B) (hx : x ≤ 3) :
    Y ^ x ≤ T ^ (3 * B) := by
  calc Y ^ x ≤ Y ^ (3:ℝ) := Real.rpow_le_rpow_of_exponent_le hY hx
    _ = Y ^ 3 := by norm_cast
    _ ≤ (T ^ B) ^ 3 := pow_le_pow_left₀ (by linarith) hYT 3
    _ = T ^ (3 * B) := by rw [← pow_mul, mul_comm]

theorem decay_algebra {T K : ℝ} (hT : 1 ≤ T) (hK : 0 ≤ K) (k B j : ℕ) :
    T ^ k * T ^ (3 * B) * (K / (T / 4) ^ (k + 3 * B + 1 + j)) ≤ 4 ^ (k + 3 * B + 1 + j) * K / T := by
  have hT0 : 0 < T := by linarith
  have e : (T / 4) ^ (k + 3 * B + 1 + j) = T ^ k * T ^ (3 * B) * (T * T ^ j) / 4 ^ (k + 3 * B + 1 + j) := by
    rw [div_pow]
    congr 1
    rw [← pow_succ', ← pow_add, ← pow_add]
    congr 1
    ring
  rw [e]
  have hTj : 1 ≤ T ^ j := one_le_pow₀ hT
  have h1 : T ^ k * T ^ (3 * B) * (K / (T ^ k * T ^ (3 * B) * (T * T ^ j) / 4 ^ (k + 3 * B + 1 + j))) =
      4 ^ (k + 3 * B + 1 + j) * K / (T * T ^ j) := by
    field_simp
  rw [h1]
  apply div_le_div_of_nonneg_left (by positivity) hT0
  nlinarith

theorem horiz_bound {m : ℕ} {g : ℂ → ℂ} {Cg K₁ : ℝ} {k B : ℕ} (hCg : 0 ≤ Cg) (hK₁ : 0 ≤ K₁)
    (hgb : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 3 → ‖g z‖ ≤ Cg * (1 + |z.im|) ^ k)
    (hWb : ∀ z : ℂ, |z.re| ≤ 3 → ‖Wb z‖ * (1 + |z.im|) ^ (k + 3 * B + 1 + (k + 2)) ≤ K₁)
    {T Y v t y₀ : ℝ} (hT : 16 ≤ T) (hY1 : 1 ≤ Y) (hYT : Y ≤ T ^ B) (hv1 : 1/2 < v) (hv2 : v ≤ 2)
    (ht1 : T/2 ≤ t) (ht2 : t ≤ 4*T) (hy₀ : |y₀| = T/4) :
    ‖HIntegral (shiftKernel m g (line v t) Y) (1/2 - v) (3 - v) y₀‖ ≤
      (Cg * 5 ^ k * (4 ^ (k + 3 * B + 1 + (k + 2)) * K₁ / T)) * (5/2) := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hY0 : 0 < Y := by linarith
  have h := hIntegral_norm_le (f := shiftKernel m g (line v t) Y) (x₀ := 1/2 - v) (c := 3 - v)
    (y₀ := y₀) (M := Cg * 5 ^ k * (4 ^ (k + 3 * B + 1 + (k + 2)) * K₁ / T)) (by linarith) (by
    intro x hx1 hx2
    set z : ℂ := (x : ℂ) + y₀ * I with hz
    have hzre : z.re = x := by simp [hz]
    have hzim : z.im = y₀ := by simp [hz]
    rw [shiftKernel_norm hY0, hzre]
    set w := line v t + z with hw
    have hwre : w.re = v + x := by simp [hw, hzre]
    have hwim : w.im = t + y₀ := by simp [hw, hzim]
    have hy₀' : -(T/4) ≤ y₀ ∧ y₀ ≤ T/4 := abs_le.mp hy₀.le
    have hval : ‖value m g w‖ ≤ Cg * (5 * T) ^ k := by
      refine (value_norm_le (one_le_norm_sub_one_of_im (by rw [hwim]; linarith))).trans ?_
      refine (hgb w (by rw [hwre]; linarith) (by rw [hwre]; linarith)).trans ?_
      gcongr
      rw [hwim, abs_of_pos (by linarith)]
      linarith
    have hWz : ‖Wb z‖ ≤ K₁ / (T/4) ^ (k + 3 * B + 1 + (k + 2)) := by
      have h1 := hWb z (by rw [hzre, abs_le]; constructor <;> linarith)
      rw [hzim, hy₀] at h1
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ h1
      gcongr
      linarith
    have hz1 : 1 ≤ ‖z‖ := by
      have := Complex.abs_im_le_norm z
      rw [hzim, hy₀] at this
      linarith
    have hYx := rpow_le_of_le_three (x := x) hY1 hYT (by linarith)
    calc ‖value m g w‖ * Y ^ x * ‖Wb z‖ / ‖z‖ ≤ ‖value m g w‖ * Y ^ x * ‖Wb z‖ :=
          div_le_self (by positivity) hz1
      _ ≤ (Cg * (5 * T) ^ k) * T ^ (3 * B) * (K₁ / (T/4) ^ (k + 3 * B + 1 + (k + 2))) := by
          gcongr
      _ = Cg * 5 ^ k * (T ^ k * T ^ (3 * B) * (K₁ / (T/4) ^ (k + 3 * B + 1 + (k + 2)))) := by
          rw [mul_pow]; ring
      _ ≤ Cg * 5 ^ k * (4 ^ (k + 3 * B + 1 + (k + 2)) * K₁ / T) := by
          gcongr
          exact decay_algebra hT1 hK₁ k B (k + 2))
  calc _ ≤ _ := h
    _ = _ := by ring

theorem tail_bounds {m : ℕ} {g : ℂ → ℂ} (hg : Differentiable ℂ g) {Cg K₁ : ℝ} {k B : ℕ}
    (hCg : 0 ≤ Cg) (hK₁ : 0 ≤ K₁)
    (hgb : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 3 → ‖g z‖ ≤ Cg * (1 + |z.im|) ^ k)
    (hWb : ∀ z : ℂ, |z.re| ≤ 3 → ‖Wb z‖ * (1 + |z.im|) ^ (k + 3 * B + 1 + (k + 2)) ≤ K₁)
    {T Y v t : ℝ} (hT : 16 ≤ T) (hY1 : 1 ≤ Y) (hYT : Y ≤ T ^ B) (hv1 : 1/2 < v) (hv2 : v ≤ 2)
    (ht1 : T/2 ≤ t) (ht2 : t ≤ 4*T) :
    Integrable (fun y : ℝ => shiftKernel m g (line v t) Y (((3 - v : ℝ) : ℂ) + y * I)) ∧
    ∀ y : ℝ, T/4 ≤ |y| → ‖shiftKernel m g (line v t) Y (((3 - v : ℝ) : ℂ) + y * I)‖ ≤
      (Cg * 5 ^ k * (4 ^ (k + 3 * B + 1 + 0) * K₁ / T)) * (1 + y ^ 2)⁻¹ := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hY0 : 0 < Y := by linarith
  have hcore : ∀ y : ℝ, ‖shiftKernel m g (line v t) Y (((3 - v : ℝ) : ℂ) + y * I)‖ ≤
      Cg * 5 ^ k * (T ^ k * T ^ (3 * B) * (K₁ / (1 + |y|) ^ (k + 3 * B + 1 + 2))) := by
    intro y
    set z : ℂ := (((3 - v : ℝ) : ℂ)) + y * I with hz
    have hzre : z.re = 3 - v := by simp [hz]
    have hzim : z.im = y := by simp [hz]
    rw [shiftKernel_norm hY0, hzre]
    set w := line v t + z with hw
    have hwre : w.re = 3 := by simp [hw, hzre]
    have hwim : w.im = t + y := by simp [hw, hzim]
    have hy1 : 0 < 1 + |y| := by positivity
    have hval : ‖value m g w‖ ≤ Cg * (5 * T) ^ k * (1 + |y|) ^ k := by
      refine (value_norm_le (one_le_norm_sub_one_of_re (by rw [hwre]; norm_num))).trans ?_
      refine (hgb w (by rw [hwre]; norm_num) (by rw [hwre])).trans ?_
      rw [mul_assoc, ← mul_pow]
      gcongr
      rw [hwim]
      have : |t + y| ≤ t + |y| := by
        calc |t + y| ≤ |t| + |y| := abs_add_le _ _
          _ = t + |y| := by rw [abs_of_pos (by linarith)]
      nlinarith [abs_nonneg y]
    have hWz : ‖Wb z‖ ≤ K₁ / (1 + |y|) ^ (k + 3 * B + 1 + (k + 2)) := by
      have h1 := hWb z (by rw [hzre, abs_le]; constructor <;> linarith)
      rw [hzim] at h1
      rw [le_div_iff₀ (by positivity)]
      exact h1
    have hz1 : 1 ≤ ‖z‖ := by
      have := Complex.abs_re_le_norm z
      rw [hzre, abs_of_pos (by linarith)] at this
      linarith
    have hYx := rpow_le_of_le_three (x := 3 - v) hY1 hYT (by linarith)
    have hsplit : K₁ / (1 + |y|) ^ (k + 3 * B + 1 + (k + 2)) * (1 + |y|) ^ k =
        K₁ / (1 + |y|) ^ (k + 3 * B + 1 + 2) := by
      rw [show k + 3 * B + 1 + (k + 2) = (k + 3 * B + 1 + 2) + k by ring, pow_add]
      field_simp
    calc ‖value m g w‖ * Y ^ (3 - v) * ‖Wb z‖ / ‖z‖ ≤ ‖value m g w‖ * Y ^ (3 - v) * ‖Wb z‖ :=
          div_le_self (by positivity) hz1
      _ ≤ (Cg * (5 * T) ^ k * (1 + |y|) ^ k) * T ^ (3 * B) *
            (K₁ / (1 + |y|) ^ (k + 3 * B + 1 + (k + 2))) := by gcongr
      _ = Cg * 5 ^ k * (T ^ k * T ^ (3 * B) *
            (K₁ / (1 + |y|) ^ (k + 3 * B + 1 + (k + 2)) * (1 + |y|) ^ k)) := by
          rw [mul_pow]; ring
      _ = _ := by rw [hsplit]
  have hsq : ∀ y : ℝ, 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := fun y => by
    nlinarith [abs_nonneg y, sq_abs y]
  constructor
  · refine Integrable.mono' (integrable_inv_one_add_sq.const_mul
      (Cg * 5 ^ k * (T ^ k * T ^ (3 * B) * K₁))) ?_ (ae_of_all _ fun y => ?_)
    · apply Continuous.aestronglyMeasurable
      rw [continuous_iff_continuousAt]
      intro y
      apply ContinuousAt.comp (g := shiftKernel m g (line v t) Y)
      · apply (shiftKernel_differentiableAt hg m _ hY0 _ _).continuousAt
        · intro h
          have := congrArg Complex.re h
          simp at this
          try linarith
        · intro h
          have := congrArg Complex.re h
          simp at this
      · fun_prop
    · refine (hcore y).trans ?_
      have h1 : (1 + y ^ 2) ≤ (1 + |y|) ^ (k + 3 * B + 1 + 2) := by
        refine (hsq y).trans ?_
        exact pow_le_pow_right₀ (by linarith [abs_nonneg y]) (by omega)
      have h2 : K₁ / (1 + |y|) ^ (k + 3 * B + 1 + 2) ≤ K₁ * (1 + y ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hK₁ (by positivity) h1
      calc Cg * 5 ^ k * (T ^ k * T ^ (3 * B) * (K₁ / (1 + |y|) ^ (k + 3 * B + 1 + 2)))
          ≤ Cg * 5 ^ k * (T ^ k * T ^ (3 * B) * (K₁ * (1 + y ^ 2)⁻¹)) := by gcongr
        _ = _ := by ring
  · intro y hy
    refine (hcore y).trans ?_
    have h1 : (T/4) ^ (k + 3 * B + 1 + 0) * (1 + y ^ 2) ≤ (1 + |y|) ^ (k + 3 * B + 1 + 2) := by
      rw [pow_add (1 + |y|), add_zero]
      gcongr
      · linarith
      · exact hsq y
    have h2 : K₁ / (1 + |y|) ^ (k + 3 * B + 1 + 2) ≤
        K₁ / (T/4) ^ (k + 3 * B + 1 + 0) * (1 + y ^ 2)⁻¹ := by
      calc K₁ / (1 + |y|) ^ (k + 3 * B + 1 + 2) ≤ K₁ / ((T/4) ^ (k + 3 * B + 1 + 0) * (1 + y ^ 2)) :=
            div_le_div_of_nonneg_left hK₁ (by positivity) h1
        _ = K₁ / (T/4) ^ (k + 3 * B + 1 + 0) * (1 + y ^ 2)⁻¹ := by field_simp
    have h3 := decay_algebra hT1 hK₁ k B 0
    calc Cg * 5 ^ k * (T ^ k * T ^ (3 * B) * (K₁ / (1 + |y|) ^ (k + 3 * B + 1 + 2)))
        ≤ Cg * 5 ^ k * (T ^ k * T ^ (3 * B) * (K₁ / (T/4) ^ (k + 3 * B + 1 + 0) * (1 + y ^ 2)⁻¹)) := by
          gcongr
      _ = Cg * 5 ^ k * (T ^ k * T ^ (3 * B) * (K₁ / (T/4) ^ (k + 3 * B + 1 + 0))) * (1 + y ^ 2)⁻¹ := by
          ring
      _ ≤ Cg * 5 ^ k * (4 ^ (k + 3 * B + 1 + 0) * K₁ / T) * (1 + y ^ 2)⁻¹ := by gcongr

theorem left_bound {m : ℕ} {g : ℂ → ℂ} (hg : Differentiable ℂ g) {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hW2 : ∀ z : ℂ, |z.re| ≤ 3 → ‖Wb z‖ ≤ K₂ * (1 + z.im ^ 2)⁻¹)
    {Y v t H : ℝ} (hY : 0 < Y) (hv1 : 1/2 < v) (hv2 : v ≤ 2) (hH : 0 ≤ H) :
    ‖∫ y in -H..H, shiftKernel m g (line v t) Y (((1/2 - v : ℝ) : ℂ) + y * I)‖ ≤
      Y ^ (1/2 - v) * (K₂ / (v - 1/2)) *
        ∫ y in -H..H, (1 + y ^ 2)⁻¹ * ‖value m g (line (1/2) (t + y))‖ := by
  have hHH : -H ≤ H := by linarith
  have hφ : Continuous fun y : ℝ => (1 + y ^ 2)⁻¹ * ‖value m g (line (1/2) (t + y))‖ := by
    apply Continuous.mul
    · exact Continuous.inv₀ (by fun_prop) (fun y => by positivity)
    · exact ((value_continuous_line hg (x := 1/2) (by norm_num)).comp
        (continuous_const.add continuous_id)).norm
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hHH
  · refine ae_of_all _ fun y _ => ?_
    set z : ℂ := (((1/2 - v : ℝ) : ℂ)) + y * I with hz
    have hzre : z.re = 1/2 - v := by simp [hz]
    have hzim : z.im = y := by simp [hz]
    rw [shiftKernel_norm hY, hzre]
    have hw : line v t + z = line (1/2) (t + y) := by
      apply Complex.ext <;> simp [hz, line]
    rw [hw]
    have hWz : ‖Wb z‖ ≤ K₂ * (1 + y ^ 2)⁻¹ := by
      have := hW2 z (by rw [hzre, abs_le]; constructor <;> linarith)
      rwa [hzim] at this
    have hz1 : v - 1/2 ≤ ‖z‖ := by
      have := Complex.abs_re_le_norm z
      rw [hzre, abs_of_neg (by linarith)] at this
      linarith
    have hv0 : 0 < v - 1/2 := by linarith
    calc ‖value m g (line (1/2) (t + y))‖ * Y ^ (1/2 - v) * ‖Wb z‖ / ‖z‖
        ≤ ‖value m g (line (1/2) (t + y))‖ * Y ^ (1/2 - v) * (K₂ * (1 + y ^ 2)⁻¹) / (v - 1/2) := by
          gcongr
      _ = Y ^ (1/2 - v) * (K₂ / (v - 1/2)) * ((1 + y ^ 2)⁻¹ * ‖value m g (line (1/2) (t + y))‖) := by
          field_simp
  · exact (continuous_const.mul hφ).intervalIntegrable _ _

theorem Continuation.first_term_pointwise {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (ha : a 1 = 1) (hR : Ramanujan a) {u : ℝ} (hu : 1/2 < u) (B : ℕ) :
    ∃ E κ : ℝ, 0 ≤ E ∧ 0 ≤ κ ∧ ∀ T : ℝ, 16 ≤ T → ∀ Y : ℝ, 1 ≤ Y → Y ≤ T ^ B →
      ∀ v : ℝ, u ≤ v → v ≤ 2 → ∀ t : ℝ, T/2 ≤ t → t ≤ 4*T →
        ‖value m g (line v t) - LSeries (cutoff a Y) (line v t)‖ ≤
          E / T + κ * Y ^ (1/2 - v) *
            ∫ y in -(T/4)..(T/4), (1 + y ^ 2)⁻¹ * ‖value m g (line (1/2) (t + y))‖ := by
  obtain ⟨Cg, hCg, k, hgb⟩ := h.regularized_polynomial_on_strip ha (1/2) 3
  obtain ⟨K₁, hK₁, hWb⟩ := W_decay (k + 3 * B + 1 + (k + 2)) 3
  obtain ⟨K₂, hK₂, hW2⟩ := W_div_bound 3
  have hCg' : 0 ≤ Cg := hCg.le
  set Eh := Cg * 5 ^ k * (4 ^ (k + 3 * B + 1 + (k + 2)) * K₁) * (5/2) with hEh
  set Et := Cg * 5 ^ k * (4 ^ (k + 3 * B + 1 + 0) * K₁) with hEt
  have hu0 : 0 < u - 1/2 := by linarith
  refine ⟨(1 / (2 * π)) * (2 * Eh) + (1 / (2 * π)) * (Et * π), (1 / (2 * π)) * (K₂ / (u - 1/2)),
    by positivity, by positivity, ?_⟩
  intro T hT Y hY1 hYT v hv1 hv2 t ht1 ht2
  have hT0 : 0 < T := by linarith
  have hY0 : 0 < Y := by linarith
  have hv1' : 1/2 < v := by linarith
  have hid := h.shift_identity hR hY0 (s := line v t) (x₀ := 1/2 - v) (c := 3 - v) (H := T/4)
    (by linarith) (by linarith) (by rw [line_re]; linarith) (by positivity)
    (by rw [line_im]; linarith)
  rw [hid]
  have hpi : 0 < π := Real.pi_pos
  have n1 : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos hpi]
  have n2 : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos hpi]
  have hH1 := horiz_bound (m := m) (g := g) hCg.le hK₁ hgb hWb hT hY1 hYT hv1' hv2 ht1 ht2
    (y₀ := -(T/4)) (by rw [abs_neg, abs_of_pos (by positivity)])
  have hH2 := horiz_bound (m := m) (g := g) hCg.le hK₁ hgb hWb hT hY1 hYT hv1' hv2 ht1 ht2
    (y₀ := T/4) (by rw [abs_of_pos (by positivity)])
  obtain ⟨hint, htail⟩ := tail_bounds (m := m) h.entire hCg.le hK₁ hgb hWb hT hY1 hYT hv1' hv2 ht1 ht2
  have hT3 := tail_norm_le hint (H := T/4) (M := Cg * 5 ^ k * (4 ^ (k + 3 * B + 1 + 0) * K₁ / T))
    (by positivity) (by positivity) htail
  have hL := left_bound (m := m) h.entire hK₂ hW2 (t := t) (H := T/4) hY0 hv1' hv2 (by positivity)
  set Φ := ∫ y in -(T/4)..(T/4), (1 + y ^ 2)⁻¹ * ‖value m g (line (1/2) (t + y))‖ with hΦ
  have hΦ0 : 0 ≤ Φ := intervalIntegral.integral_nonneg (by linarith) fun y _ => by positivity
  have hKv : K₂ / (v - 1/2) ≤ K₂ / (u - 1/2) := div_le_div_of_nonneg_left hK₂ hu0 (by linarith)
  have hYv : 0 ≤ Y ^ (1/2 - v) := by positivity
  calc _ ≤ ‖(1 / (2 * π * I) : ℂ) * (HIntegral (shiftKernel m g (line v t) Y) (1/2 - v) (3 - v) (-(T/4)) -
          HIntegral (shiftKernel m g (line v t) Y) (1/2 - v) (3 - v) (T/4))‖ +
        ‖(1 / (2 * π) : ℂ) * ∫ y in -(T/4)..(T/4),
          shiftKernel m g (line v t) Y (((1/2 - v : ℝ) : ℂ) + y * I)‖ +
        ‖(1 / (2 * π) : ℂ) * ((∫ y : ℝ, shiftKernel m g (line v t) Y (((3 - v : ℝ) : ℂ) + y * I)) -
          ∫ y in -(T/4)..(T/4), shiftKernel m g (line v t) Y (((3 - v : ℝ) : ℂ) + y * I))‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ (1 / (2 * π)) * (2 * (Eh / T)) + (1 / (2 * π)) * (Y ^ (1/2 - v) * (K₂ / (u - 1/2)) * Φ) +
        (1 / (2 * π)) * (Et / T * π) := by
        rw [norm_mul, norm_mul, norm_mul, n1, n2]
        gcongr
        · refine (norm_sub_le _ _).trans ?_
          have e : Cg * 5 ^ k * (4 ^ (k + 3 * B + 1 + (k + 2)) * K₁ / T) * (5/2) = Eh / T := by
            rw [hEh]; ring
          rw [e] at hH1 hH2
          linarith
        · refine hL.trans ?_
          gcongr
        · have e : Cg * 5 ^ k * (4 ^ (k + 3 * B + 1 + 0) * K₁ / T) * π = Et / T * π := by
            rw [hEt]; ring
          rw [← e]
          exact hT3
    _ = ((1 / (2 * π)) * (2 * Eh) + (1 / (2 * π)) * (Et * π)) / T +
        (1 / (2 * π)) * (K₂ / (u - 1/2)) * Y ^ (1/2 - v) * Φ := by
        field_simp
        ring

theorem dyadic_sum {φ : ℝ → ℝ} (hφ : Continuous φ) {C₀ e : ℝ}
    (hC₀ : 0 ≤ C₀) (he : 0 ≤ e) (hrd : ∀ T : ℝ, 2 ≤ T → ∫ t in T..2*T, φ t ≤ C₀ * T ^ e)
    {T : ℝ} (hT : 2 ≤ T) (n : ℕ) :
    ∫ t in T..(2 ^ n * T), φ t ≤ n * C₀ * (2 ^ n * T) ^ e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2n : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2 ^ n * T)
      (hφ.intervalIntegrable _ _) (hφ.intervalIntegrable _ _)]
    have hpiece := hrd (2 ^ n * T) (by nlinarith)
    rw [show 2 * (2 ^ n * T) = 2 ^ (n + 1) * T by ring] at hpiece
    have hmono : (2 ^ n * T) ^ e ≤ (2 ^ (n + 1) * T) ^ e := by
      apply Real.rpow_le_rpow (by positivity) _ he
      rw [pow_succ]
      nlinarith
    calc _ ≤ n * C₀ * (2 ^ n * T) ^ e + C₀ * (2 ^ n * T) ^ e := add_le_add ih hpiece
      _ ≤ n * C₀ * (2 ^ (n + 1) * T) ^ e + C₀ * (2 ^ (n + 1) * T) ^ e := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * C₀ * (2 ^ (n + 1) * T) ^ e := by push_cast; ring

theorem weight_integral_le (H : ℝ) : ∫ y in -H..H, (1 + y ^ 2)⁻¹ ≤ π := by
  have := integral_inv_one_add_sq (a := -H) (b := H)
  rw [this, Real.arctan_neg]
  have := Real.arctan_lt_pi_div_two H
  linarith

theorem lseries_cutoff_continuous (a : Coeff) {Y : ℝ} (hY : 0 < Y) :
    Continuous (LSeries (cutoff a Y)) :=
  (lseries_differentiable (cutoff_support (a := a) hY)).continuous

theorem value_line_continuousOn {m : ℕ} {g : ℂ → ℂ} (hg : Differentiable ℂ g) (v : ℝ) {T : ℝ}
    (hT : 0 < T) : ContinuousOn (fun t : ℝ => value m g (line v t)) (Icc (T/2) (4*T)) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.comp (g := value m g)
  · apply (value_differentiableAt hg m _).continuousAt
    intro h
    have := congrArg Complex.im h
    rw [line_im, Complex.one_im] at this
    linarith [ht.1]
  · unfold line; fun_prop

theorem Continuation.first_term {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (ha : a 1 = 1) (hR : Ramanujan a) {u : ℝ} (hu : 1/2 < u) (B : ℕ)
    {C₀ e : ℝ} (hC₀ : 0 ≤ C₀) (he : 0 ≤ e)
    (hrd : ∀ T : ℝ, 2 ≤ T → ∫ t in T..2*T, ‖value m g (line (1/2) t)‖ ^ 2 ≤ C₀ * T ^ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 16 ≤ T → ∀ Y : ℝ, 1 ≤ Y → Y ≤ T ^ B →
      ∀ v : ℝ, u ≤ v → v ≤ 2 →
        ∫ t in (T/2)..(4*T), ‖value m g (line v t) - LSeries (cutoff a Y) (line v t)‖ ^ 2 ≤
          C * (Y ^ (1 - 2 * v) * T ^ e + 1) := by
  obtain ⟨E, κ, hE, hκ, hpt⟩ := h.first_term_pointwise ha hR hu B
  refine ⟨7 * E ^ 2 + 2 * κ ^ 2 * (π ^ 2 * (5 * C₀ * 8 ^ e)), by positivity, ?_⟩
  intro T hT Y hY1 hYT v hv1 hv2
  have hT0 : 0 < T := by linarith
  have hY0 : 0 < Y := by linarith
  set φ : ℝ → ℝ := fun τ => ‖value m g (line (1/2) τ)‖ with hφdef
  have hφ : Continuous φ := (value_continuous_line h.entire (x := 1/2) (by norm_num)).norm
  set w : ℝ → ℝ := fun y => (1 + y ^ 2)⁻¹ with hwdef
  have hw : Continuous w := Continuous.inv₀ (by fun_prop) (fun y => by positivity)
  have hw0 : ∀ y, 0 ≤ w y := fun y => by positivity
  set Φ : ℝ → ℝ := fun t => ∫ y in -(T/4)..(T/4), w y * φ (t + y) with hΦdef
  have hΦc : Continuous Φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  have hYsq : (Y ^ (1/2 - v)) ^ 2 = Y ^ (1 - 2 * v) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    congr 1
    push_cast
    ring
  have hptw : ∀ t ∈ Icc (T/2) (4*T),
      ‖value m g (line v t) - LSeries (cutoff a Y) (line v t)‖ ^ 2 ≤
        2 * (E / T) ^ 2 + 2 * κ ^ 2 * Y ^ (1 - 2 * v) * Φ t ^ 2 := by
    intro t ht
    have h1 := hpt T hT Y hY1 hYT v hv1 hv2 t ht.1 ht.2
    have h0 : 0 ≤ ‖value m g (line v t) - LSeries (cutoff a Y) (line v t)‖ := norm_nonneg _
    have h2 : ‖value m g (line v t) - LSeries (cutoff a Y) (line v t)‖ ^ 2 ≤
        (E / T + κ * Y ^ (1/2 - v) * Φ t) ^ 2 := pow_le_pow_left₀ h0 h1 2
    refine h2.trans ?_
    rw [← hYsq]
    nlinarith [sq_nonneg (E / T - κ * Y ^ (1/2 - v) * Φ t)]
  have hGi : IntervalIntegrable
      (fun t => ‖value m g (line v t) - LSeries (cutoff a Y) (line v t)‖ ^ 2) volume (T/2) (4*T) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    exact ((value_line_continuousOn h.entire v hT0).sub
      ((lseries_cutoff_continuous a hY0).comp (by unfold line; fun_prop)).continuousOn).norm.pow 2
  have hbi : IntervalIntegrable (fun t => 2 * (E / T) ^ 2 + 2 * κ ^ 2 * Y ^ (1 - 2 * v) * Φ t ^ 2)
      volume (T/2) (4*T) := (continuous_const.add (continuous_const.mul (hΦc.pow 2))).intervalIntegrable _ _
  have hconv := conv_sq_le hφ hw hw0 (a := T/2) (b := 4*T) (H := T/4) (by linarith) (by positivity)
  have hwi : ∫ y in -(T/4)..(T/4), w y ≤ π := weight_integral_le (T/4)
  have hwi0 : 0 ≤ ∫ y in -(T/4)..(T/4), w y :=
    intervalIntegral.integral_nonneg (by linarith) fun y _ => hw0 y
  have hφ2 : Continuous fun τ => φ τ ^ 2 := hφ.pow 2
  have hdy := dyadic_sum hφ2 hC₀ he hrd (T := T/4) (by linarith) 5
  have hext : ∫ τ in (T/2 - T/4)..(4*T + T/4), φ τ ^ 2 ≤ ∫ τ in (T/4)..(2 ^ 5 * (T/4)), φ τ ^ 2 := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ fun _ => sq_nonneg _) (hφ2.intervalIntegrable _ _)
  have h8 : (2 ^ 5 * (T/4)) ^ e = 8 ^ e * T ^ e := by
    rw [show (2:ℝ) ^ 5 * (T/4) = 8 * T by ring, Real.mul_rpow (by norm_num) hT0.le]
  have hΦ2 : ∫ t in (T/2)..(4*T), Φ t ^ 2 ≤ π ^ 2 * (5 * C₀ * 8 ^ e * T ^ e) := by
    calc ∫ t in (T/2)..(4*T), Φ t ^ 2 ≤ (∫ y in -(T/4)..(T/4), w y) ^ 2 *
          ∫ τ in (T/2 - T/4)..(4*T + T/4), φ τ ^ 2 := hconv
      _ ≤ π ^ 2 * (5 * C₀ * 8 ^ e * T ^ e) := by
          apply mul_le_mul (pow_le_pow_left₀ hwi0 hwi 2) _ (intervalIntegral.integral_nonneg
            (by linarith) fun _ _ => sq_nonneg _) (by positivity)
          refine hext.trans (hdy.trans ?_)
          rw [h8]
          push_cast
          ring_nf
          rfl
  have hTe : 0 ≤ T ^ e := by positivity
  have hYe : 0 ≤ Y ^ (1 - 2 * v) := by positivity
  calc ∫ t in (T/2)..(4*T), ‖value m g (line v t) - LSeries (cutoff a Y) (line v t)‖ ^ 2
      ≤ ∫ t in (T/2)..(4*T), (2 * (E / T) ^ 2 + 2 * κ ^ 2 * Y ^ (1 - 2 * v) * Φ t ^ 2) :=
        intervalIntegral.integral_mono_on (by linarith) hGi hbi hptw
    _ = 2 * (E / T) ^ 2 * (4*T - T/2) + 2 * κ ^ 2 * Y ^ (1 - 2 * v) * ∫ t in (T/2)..(4*T), Φ t ^ 2 := by
        rw [intervalIntegral.integral_add (f := fun _ => 2 * (E / T) ^ 2)
          (g := fun t => 2 * κ ^ 2 * Y ^ (1 - 2 * v) * Φ t ^ 2) intervalIntegrable_const
          ((hΦc.pow 2).intervalIntegrable (T/2) (4*T) |>.const_mul (2 * κ ^ 2 * Y ^ (1 - 2 * v))),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
        ring
    _ ≤ 7 * E ^ 2 + 2 * κ ^ 2 * Y ^ (1 - 2 * v) * (π ^ 2 * (5 * C₀ * 8 ^ e * T ^ e)) := by
        have h1 : 2 * (E / T) ^ 2 * (4*T - T/2) ≤ 7 * E ^ 2 := by
          have : 2 * (E / T) ^ 2 * (4*T - T/2) = 7 * E ^ 2 / T := by field_simp; ring
          rw [this, div_le_iff₀ hT0]
          nlinarith [sq_nonneg E]
        gcongr
    _ ≤ (7 * E ^ 2 + 2 * κ ^ 2 * (π ^ 2 * (5 * C₀ * 8 ^ e))) * (Y ^ (1 - 2 * v) * T ^ e + 1) := by
        nlinarith [mul_nonneg hYe hTe, sq_nonneg E, sq_nonneg κ,
          mul_nonneg (mul_nonneg (sq_nonneg κ) (sq_nonneg π)) (mul_nonneg hC₀ (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 8) e))]

end Selberg
