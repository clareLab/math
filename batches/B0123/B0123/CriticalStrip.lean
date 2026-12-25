module

public import B0123.HorizontalArgument
public import SelbergOrthogonality.OscillationStrip
public import SelbergOrthogonality.DegreeGrowth

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology B0072

theorem eventually_norm_value_sub_one_le {a : ArithmeticFunction ℂ} {m : ℕ} {g : ℂ → ℂ}
    (ha : a 1 = 1)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => a n) s (g s / (s - 1) ^ m))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ₀ : ℝ in atTop, ∀ s : ℂ, σ₀ ≤ s.re → ‖g s / (s - 1) ^ m - 1‖ ≤ ε := by
  have hd : ∀ s : ℂ, 1 < s.re →
      HasSum (LSeries.term (a - 1 : Selberg.Coeff) s) (g s / (s - 1) ^ m - 1) := by
    intro s hs'
    rw [Selberg.term_difference]
    exact HasSum.sub (hs s hs') (Selberg.unit_series s)
  have ht := Selberg.right_tail (a := a - 1)
    (by change a 1 - (1 : Selberg.Coeff) 1 = 0; simp [ha]) (hd 2 (by norm_num)).summable
  obtain ⟨B, hB⟩ := eventually_atTop.mp (ht.eventually (ge_mem_nhds hε))
  refine eventually_atTop.mpr ⟨max B 2, fun σ₀ hσ₀ s hs' => ?_⟩
  have h2 : 1 < s.re := by linarith [le_max_right B 2]
  have h₁ := hd s h2
  rw [← h₁.tsum_eq]
  refine (norm_tsum_le_tsum_norm h₁.summable.norm).trans ?_
  simp only [Selberg.norm_term]
  exact hB s.re (by linarith [le_max_left B 2])

theorem exists_abscissa {a b : ArithmeticFunction ℂ} {m m' : ℕ} {g h : ℂ → ℂ}
    (ha : a 1 = 1) (hb : b 1 = 1)
    (hga : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => a n) s (g s / (s - 1) ^ m))
    (hhb : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => b n) s (h s / (s - 1) ^ m')) :
    ∃ σ₀ : ℝ, 2 ≤ σ₀ ∧ ∀ s : ℂ, σ₀ ≤ s.re →
      ‖g s / (s - 1) ^ m - 1‖ ≤ 1 / 4 ∧ ‖h s / (s - 1) ^ m' - 1‖ ≤ 1 / 4 := by
  obtain ⟨σ₀, h1, h2, h3⟩ := ((eventually_ge_atTop 2).and
    ((eventually_norm_value_sub_one_le ha hga (by norm_num : (0 : ℝ) < 1 / 4)).and
      (eventually_norm_value_sub_one_le hb hhb (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  exact ⟨σ₀, h1, fun s hs => ⟨h2 s hs, h3 s hs⟩⟩

theorem exists_norm_mul_pow_le {a : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ}
    {g : ℂ → ℂ} (ha : a 1 = 1) (hfe : HasFunctionalEquation a G m g) (n : ℕ) {σ₁ : ℝ}
    (hσ₁ : 1 ≤ σ₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ k : ℕ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ σ₁ →
      ‖g z * (z - 1) ^ n‖ ≤ C * (1 + |z.im|) ^ k := by
  obtain ⟨C, hC, k, hb⟩ :=
    ((hasFunctionalEquation_iff a G m g).mp hfe).regularized_polynomial_on_strip ha 0 σ₁
  refine ⟨max 1 (C * σ₁ ^ n), le_max_left _ _, k + n, fun z h0 h1 => ?_⟩
  have hz : ‖z - 1‖ ≤ σ₁ * (1 + |z.im|) := by
    have h := Complex.norm_le_abs_re_add_abs_im (z - 1)
    have hre : |(z - 1).re| ≤ σ₁ := by
      rw [Complex.sub_re, Complex.one_re, abs_le]
      constructor <;> linarith
    rw [Complex.sub_im, Complex.one_im, sub_zero] at h
    nlinarith [abs_nonneg z.im, mul_nonneg (sub_nonneg.mpr hσ₁) (abs_nonneg z.im)]
  rw [norm_mul, norm_pow, pow_add]
  calc ‖g z‖ * ‖z - 1‖ ^ n ≤ C * (1 + |z.im|) ^ k * (σ₁ * (1 + |z.im|)) ^ n := by
        gcongr
        exact hb z h0 h1
    _ = C * σ₁ ^ n * ((1 + |z.im|) ^ k * (1 + |z.im|) ^ n) := by
        rw [mul_pow]; ring
    _ ≤ max 1 (C * σ₁ ^ n) * ((1 + |z.im|) ^ k * (1 + |z.im|) ^ n) := by
        gcongr
        exact le_max_right _ _

variable {a b : ArithmeticFunction ℂ} {G G' : GammaFactor} {m m' : ℕ} {g h : ℂ → ℂ}

theorem SelbergClass.isMultiplicative (hs : SelbergClass a) : a.IsMultiplicative :=
  hs.member.mult

theorem exp_logQuotient_eq (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b)
    (hsa : SelbergClass a) (hsb : SelbergClass b) (hfa : HasFunctionalEquation a G m g)
    (hfb : HasFunctionalEquation b G' m' h) {s : ℂ} (hs : 1 < s.re) :
    cexp (logQuotient Ea Eb s) = (g s / (s - 1) ^ m) / (h s / (s - 1) ^ m') := by
  have e := lSeries_eq_exp_logQuotient_mul Ea Eb hsa.2.1 hsb.2.1 (SelbergClass.isMultiplicative hsa)
    (SelbergClass.isMultiplicative hsb) hs
  rw [(hfa.2.2.1 s hs).LSeries_eq, (hfb.2.2.1 s hs).LSeries_eq] at e
  have hne : h s / (s - 1) ^ m' ≠ 0 := by
    rw [← (hfb.2.2.1 s hs).LSeries_eq]
    obtain ⟨θ, C, c, -, -, hc⟩ := hsb.2.2.1
    rw [(hc s hs).2]
    exact Complex.exp_ne_zero _
  rw [e, mul_div_cancel_right₀ _ hne]

theorem exists_abs_im_logQuotient_le (Ea : EulerLogCoefficients a)
    (Eb : EulerLogCoefficients b) (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, 1 / 2 < σ →
      |(logQuotient Ea Eb (σ + t * I)).im| ≤ C * Real.log (2 + |t|) + C := by
  obtain ⟨σ₀, hσ₀, hclose⟩ := exists_abscissa hsa.1 hsb.1 hfa.2.2.1 hfb.2.2.1
  obtain ⟨C₁, hC₁, k₁, hA⟩ := exists_norm_mul_pow_le hsa.1 hfa m' (σ₁ := 2 * σ₀) (by linarith)
  obtain ⟨C₂, hC₂, k₂, hB⟩ := exists_norm_mul_pow_le hsb.1 hfb m (σ₁ := 2 * σ₀) (by linarith)
  have hmono : ∀ z : ℂ, ∀ j : ℕ, j ≤ max k₁ k₂ → (1 + |z.im|) ^ j ≤ (1 + |z.im|) ^ max k₁ k₂ :=
    fun z j hj => pow_le_pow_right₀ (by linarith [abs_nonneg z.im]) hj
  have hpos : ∀ z : ℂ, 0 ≤ (1 + |z.im|) := fun z => by linarith [abs_nonneg z.im]
  have hl := differentiableOn_logQuotient Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1 hH
  obtain ⟨D, hD⟩ := abs_im_sub_le_of_jensen (ℓ := logQuotient Ea Eb)
    (A := fun s => g s * (s - 1) ^ m') (B := fun s => h s * (s - 1) ^ m) (σ₀ := σ₀)
    (C := max C₁ C₂) (k := max k₁ k₂) hσ₀ (le_max_of_le_left hC₁) hl.continuousOn
    (hfa.1.mul (by fun_prop)) (hfb.1.mul (by fun_prop))
    (fun s hs => by
      rw [eq_exp_logQuotient_mul Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1
        (SelbergClass.isMultiplicative hsa) (SelbergClass.isMultiplicative hsb) hH hfa.1 hfb.1
        hfa.2.2.1 hfb.2.2.1 hs]
      ring)
    (fun t => by
      set s : ℂ := σ₀ + t * I with hs
      have hsre : s.re = σ₀ := by simp [hs]
      rw [exp_logQuotient_eq Ea Eb hsa hsb hfa hfb (by linarith)]
      obtain ⟨h1, h2⟩ := hclose s hsre.ge
      set X := g s / (s - 1) ^ m
      set Y := h s / (s - 1) ^ m'
      have hY : 3 / 4 ≤ ‖Y‖ := by
        have := norm_sub_norm_le 1 Y
        rw [norm_one, norm_sub_rev] at this
        linarith
      have hY0 : Y ≠ 0 := norm_pos_iff.mp (by linarith)
      have hd : ‖X / Y - 1‖ ≤ 2 / 3 := by
        rw [show X / Y - 1 = (X - Y) / Y by field_simp, norm_div, div_le_iff₀ (by linarith)]
        have : ‖X - Y‖ ≤ ‖X - 1‖ + ‖Y - 1‖ := by
          rw [show X - Y = (X - 1) - (Y - 1) by ring]
          exact norm_sub_le _ _
        nlinarith
      have := Complex.abs_re_le_norm (X / Y - 1)
      rw [Complex.sub_re, Complex.one_re, abs_le] at this
      linarith)
    (fun t => by
      set s : ℂ := σ₀ + t * I with hs
      have hsre : s.re = σ₀ := by simp [hs]
      obtain ⟨-, h2⟩ := hclose s hsre.ge
      have hs1 : 1 ≤ ‖s - 1‖ := le_trans (by simp [hsre]; linarith)
        (Complex.re_le_norm (s - 1))
      have hne : (s - 1) ^ m' ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (by linarith))
      have hY : 3 / 4 ≤ ‖h s / (s - 1) ^ m'‖ := by
        have := norm_sub_norm_le 1 (h s / (s - 1) ^ m')
        rw [norm_one, norm_sub_rev] at this
        linarith
      have e : h s * (s - 1) ^ m = h s / (s - 1) ^ m' * ((s - 1) ^ m' * (s - 1) ^ m) := by
        field_simp
      show 1 / 2 ≤ ‖h s * (s - 1) ^ m‖
      rw [e, norm_mul, norm_mul, norm_pow, norm_pow]
      have h3 : 1 ≤ ‖s - 1‖ ^ m' * ‖s - 1‖ ^ m :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs1) (one_le_pow₀ hs1)
      nlinarith)
    (fun z h0 h1 => (hA z h0 h1).trans (mul_le_mul (le_max_left _ _)
      (hmono z k₁ (le_max_left _ _)) (pow_nonneg (hpos z) _)
      (zero_le_one.trans (le_max_of_le_left hC₁))))
    (fun z h0 h1 => (hB z h0 h1).trans (mul_le_mul (le_max_right _ _)
      (hmono z k₂ (le_max_right _ _)) (pow_nonneg (hpos z) _)
      (zero_le_one.trans (le_max_of_le_left hC₁))))
  set L₀ := ∑' i, logQuotientMajorant Ea Eb σ₀ i
  have hL₀ : ∀ t : ℝ, |(logQuotient Ea Eb (σ₀ + t * I)).im| ≤ L₀ := fun t =>
    (Complex.abs_im_le_norm _).trans (norm_logQuotient_le Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1 hH
      (by linarith) (by simp))
  have hD0 : 0 ≤ D := by
    have := hD 0 σ₀ (by linarith) le_rfl
    simp only [sub_self, abs_zero, add_zero] at this
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hL0 : 0 ≤ L₀ := (abs_nonneg _).trans (hL₀ 0)
  refine ⟨D + L₀, by positivity, fun σ t hσ => ?_⟩
  have hlog : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  rcases le_or_gt σ σ₀ with hle | hlt
  · have h1 := hD t σ hσ hle
    have h2 := hL₀ t
    have h3 := abs_sub_abs_le_abs_sub (logQuotient Ea Eb (σ + t * I)).im
      (logQuotient Ea Eb (σ₀ + t * I)).im
    nlinarith [mul_nonneg hL0 hlog, mul_nonneg hD0 hlog]
  · have := (Complex.abs_im_le_norm _).trans (norm_logQuotient_le Ea Eb hsa.2.1 hsb.2.1 hsa.1
      hsb.1 hH (σ := σ₀) (s := σ + t * I) (by linarith) (by simp; linarith))
    nlinarith [mul_nonneg hL0 hlog, mul_nonneg hD0 hlog]

end B0123
