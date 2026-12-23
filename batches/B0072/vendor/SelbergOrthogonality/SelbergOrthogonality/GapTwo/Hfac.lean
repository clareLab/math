module

public import SelbergOrthogonality.GapTwo.Defs
public import SelbergOrthogonality.GapTwo.GammaReduce

@[expose] public section

noncomputable section
open Real Complex
open scoped ComplexConjugate

namespace Selberg.GapTwo

def Hfac (A : Archimedean) (x : ℂ) : ℂ := A.root * conj (A.factor (1 - conj x)) / A.factor x

def beta (A : Archimedean) : ℝ := ∏ j, (A.weight j) ^ (2 * A.weight j)

def Bpow (A : Archimedean) (sg : ℝ) (x : ℂ) : ℂ :=
  cexp (x * (Real.log (A.degree ^ A.degree / (beta A * A.Q ^ 2)) + sg * I * π * A.degree / 2))

theorem hfac_num (A : Archimedean) (x : ℂ) :
    conj (A.factor (1 - conj x)) =
      (A.Q : ℂ) ^ (1 - x) * ∏ j, Complex.Gamma (A.weight j * (1 - x) + conj (A.shift j)) := by
  unfold Archimedean.factor
  rw [map_mul, map_prod]
  congr 1
  · have h := ofReal_cpow_conj A.hQ (1 - conj x)
    rw [← h]
    congr 1
    simp
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.Gamma_conj]
    congr 1
    simp

theorem hfac_eq (A : Archimedean) (x : ℂ) :
    Hfac A x = A.root * ((A.Q : ℂ) ^ (1 - x) *
      ∏ j, Complex.Gamma (A.weight j * (1 - x) + conj (A.shift j))) *
      (((A.Q : ℂ) ^ x)⁻¹ * ∏ j, (Complex.Gamma (A.weight j * x + A.shift j))⁻¹) := by
  unfold Hfac
  rw [hfac_num, div_eq_mul_inv]
  unfold Archimedean.factor
  rw [mul_inv, Finset.prod_inv_distrib]

theorem hfac_differentiableAt (A : Archimedean) {x : ℂ} (hx : x.re < 1) :
    DifferentiableAt ℂ (Hfac A) x := by
  have hQ0 : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 A.hQ.ne'
  have hfun : Hfac A = fun x => A.root * ((A.Q : ℂ) ^ (1 - x) *
      ∏ j, Complex.Gamma (A.weight j * (1 - x) + conj (A.shift j))) *
      (((A.Q : ℂ) ^ x)⁻¹ * ∏ j, (Complex.Gamma (A.weight j * x + A.shift j))⁻¹) := by
    funext x; exact hfac_eq A x
  rw [hfun]
  have hpow : (A.Q : ℂ) ^ x ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hQ0]; exact Complex.exp_ne_zero _
  have h1 : DifferentiableAt ℂ (fun x : ℂ => (A.Q : ℂ) ^ (1 - x)) x :=
    ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hQ0)
  have h2 : DifferentiableAt ℂ
      (fun x : ℂ => ∏ j, Complex.Gamma (A.weight j * (1 - x) + conj (A.shift j))) x := by
    refine DifferentiableAt.fun_finsetProd fun j _ => ?_
    refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).comp x
      (((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)).add
        (differentiableAt_const _))
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re,
      Complex.conj_re, Complex.neg_re, Complex.natCast_re] at hre
    have := A.hs j
    have := A.hw j
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : DifferentiableAt ℂ (fun x : ℂ => ((A.Q : ℂ) ^ x)⁻¹) x :=
    (differentiableAt_id.const_cpow (Or.inl hQ0)).inv hpow
  have h4 : DifferentiableAt ℂ
      (fun x : ℂ => ∏ j, (Complex.Gamma (A.weight j * x + A.shift j))⁻¹) x := by
    refine DifferentiableAt.fun_finsetProd fun j _ => ?_
    have hg : Differentiable ℂ fun s : ℂ => (Complex.Gamma s)⁻¹ := by
      simpa [one_div] using Complex.differentiable_one_div_Gamma
    exact (hg _).comp x (((differentiableAt_const _).mul differentiableAt_id).add
      (differentiableAt_const _))
  exact ((differentiableAt_const _).mul (h1.mul h2)).mul (h3.mul h4)

theorem rect_bound {f : ℂ → ℂ} {l r T : ℝ}
    (hf : ∀ x : ℂ, l ≤ x.re → x.re ≤ r → |x.im| ≤ T → ContinuousAt f x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℂ, l ≤ x.re → x.re ≤ r → |x.im| ≤ T → ‖f x‖ ≤ M := by
  have hK : IsCompact (Set.Icc l r ×ℂ Set.Icc (-T) T) := isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn f (Set.Icc l r ×ℂ Set.Icc (-T) T) := fun x hx => by
    rw [Complex.mem_reProdIm] at hx
    exact (hf x hx.1.1 hx.1.2 (abs_le.2 hx.2)).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun x h1 h2 h3 => ?_⟩
  exact (hM x (Complex.mem_reProdIm.2 ⟨⟨h1, h2⟩, abs_le.1 h3⟩)).trans (le_max_left _ _)

theorem rpow_le_pow_of_le {b y e : ℝ} {k : ℕ} (hb : 1 ≤ b) (hby : b ≤ y) (hek : e ≤ k) :
    b ^ e ≤ y ^ k := by
  calc b ^ e ≤ b ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hb hek
    _ ≤ y ^ (k : ℝ) := Real.rpow_le_rpow (by linarith) hby (Nat.cast_nonneg k)
    _ = y ^ k := Real.rpow_natCast y k

theorem gamma_ratio_bound {CΓ C₁ X T : ℝ} (hCΓ : 0 ≤ CΓ) (hC₁ : 0 < C₁)
    (hb : ∀ a t : ℝ, -X ≤ a → a ≤ X → T ≤ |t| →
      C₁ * (|t| ^ (a - 1 / 2) * Real.exp (-(π * |t| / 2))) ≤ ‖Complex.Gamma (a + t * I)‖ ∧
      ‖Complex.Gamma (a + t * I)‖ ≤ CΓ * (|t| ^ (a - 1 / 2) * Real.exp (-(π * |t| / 2))))
    {z w : ℂ} (hz1 : -X ≤ z.re) (hz2 : z.re ≤ X) (hw1 : -X ≤ w.re) (hw2 : w.re ≤ X)
    (him : |z.im| = |w.im|) (hT : T ≤ |w.im|) (hpos : 0 < |w.im|) :
    ‖Complex.Gamma z‖ * ‖Complex.Gamma w‖⁻¹ ≤ CΓ / C₁ * |w.im| ^ (z.re - w.re) := by
  have h1 := (hb z.re z.im hz1 hz2 (him ▸ hT)).2
  have h2 := (hb w.re w.im hw1 hw2 hT).1
  rw [Complex.re_add_im] at h1 h2
  rw [him] at h1
  set E := Real.exp (-(π * |w.im| / 2))
  have hE : 0 < E := Real.exp_pos _
  have hlow : 0 < C₁ * (|w.im| ^ (w.re - 1 / 2) * E) := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ (hlow.trans_le h2)]
  calc ‖Complex.Gamma z‖ ≤ CΓ * (|w.im| ^ (z.re - 1 / 2) * E) := h1
    _ = CΓ / C₁ * |w.im| ^ (z.re - w.re) * (C₁ * (|w.im| ^ (w.re - 1 / 2) * E)) := by
        rw [show z.re - 1 / 2 = (z.re - w.re) + (w.re - 1 / 2) by ring, Real.rpow_add hpos]
        field_simp
    _ ≤ CΓ / C₁ * |w.im| ^ (z.re - w.re) * ‖Complex.Gamma w‖ := by
        gcongr

theorem lin_aux (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    a * t + b ≤ (a + b + 1) * (1 + t) := by
  nlinarith [mul_nonneg hb ht]

theorem hfac_term_bound (A : Archimedean) (j : Fin A.r) {CΓ C₁ X T l r : ℝ} (hCΓ : 0 ≤ CΓ)
    (hC₁ : 0 < C₁)
    (hb : ∀ a t : ℝ, -X ≤ a → a ≤ X → T ≤ |t| →
      C₁ * (|t| ^ (a - 1 / 2) * Real.exp (-(π * |t| / 2))) ≤ ‖Complex.Gamma (a + t * I)‖ ∧
      ‖Complex.Gamma (a + t * I)‖ ≤ CΓ * (|t| ^ (a - 1 / 2) * Real.exp (-(π * |t| / 2))))
    (hXj : A.weight j * (1 + |l| + |r|) + (A.shift j).re ≤ X - 1) {x : ℂ} (hl : l ≤ x.re)
    (hr : x.re ≤ r) (hlarge : max T 1 + |(A.shift j).im| ≤ |x.im| * A.weight j) :
    ‖Complex.Gamma (A.weight j * (1 - x) + conj (A.shift j))‖ *
        ‖Complex.Gamma (A.weight j * x + A.shift j)‖⁻¹ ≤
      CΓ / C₁ * ((A.weight j + |(A.shift j).im| + 1) * (1 + |x.im|)) ^
        ⌈A.weight j * (1 - 2 * l)⌉₊ := by
  have hw := A.hw j
  have hs := A.hs j
  set z := (A.weight j : ℂ) * (1 - x) + conj (A.shift j)
  set w := (A.weight j : ℂ) * x + A.shift j
  have hzre : z.re = A.weight j * (1 - x.re) + (A.shift j).re := by simp [z]
  have hzim : z.im = -(A.weight j * x.im + (A.shift j).im) := by simp [z]; ring
  have hwre : w.re = A.weight j * x.re + (A.shift j).re := by simp [w]
  have hwim : w.im = A.weight j * x.im + (A.shift j).im := by simp [w]
  have habsl : |x.re| ≤ |l| + |r| := by
    rw [abs_le]; constructor <;> cases abs_cases l <;> cases abs_cases r <;> linarith
  have h1 := mul_le_mul_of_nonneg_left habsl hw.le
  have h2 := mul_le_mul_of_nonneg_left (neg_abs_le x.re) hw.le
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self x.re) hw.le
  have hβ : max T 1 ≤ |w.im| := by
    rw [hwim]
    have := abs_add_le (A.weight j * x.im + (A.shift j).im) (-(A.shift j).im)
    rw [abs_neg, show A.weight j * x.im + (A.shift j).im + -(A.shift j).im =
      A.weight j * x.im by ring, abs_mul, abs_of_pos hw] at this
    linarith
  have hT1 : 1 ≤ |w.im| := (le_max_right T 1).trans hβ
  have hTT : T ≤ |w.im| := (le_max_left T 1).trans hβ
  have hzw : |z.im| = |w.im| := by rw [hzim, hwim, abs_neg]
  have hgr := gamma_ratio_bound hCΓ hC₁ hb (z := z) (w := w)
    (by rw [hzre]; linarith) (by rw [hzre]; linarith) (by rw [hwre]; linarith)
    (by rw [hwre]; linarith) hzw hTT (by linarith)
  refine hgr.trans ?_
  gcongr
  refine rpow_le_pow_of_le hT1 ?_ ?_
  · rw [hwim]
    calc |A.weight j * x.im + (A.shift j).im| ≤ A.weight j * |x.im| + |(A.shift j).im| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos hw]
      _ ≤ (A.weight j + |(A.shift j).im| + 1) * (1 + |x.im|) := by
          have := lin_aux (A.weight j) |(A.shift j).im| |x.im| hw.le (abs_nonneg _) (abs_nonneg _)
          linarith
  · rw [hzre, hwre]
    have hle : A.weight j * (1 - x.re) + (A.shift j).re - (A.weight j * x.re + (A.shift j).re) ≤
        A.weight j * (1 - 2 * l) := by
      have := mul_le_mul_of_nonneg_left hl hw.le
      linarith
    exact hle.trans (Nat.le_ceil _)

theorem hfac_poly (A : Archimedean) {l r : ℝ} (hr : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x : ℂ, l ≤ x.re → x.re ≤ r →
      ‖Hfac A x‖ ≤ C * (1 + |x.im|) ^ k := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := gamma_norm_bounds
  set X := ∑ j, (A.weight j * (1 + |l| + |r|) + (A.shift j).re) + 1 with hX
  have hXj : ∀ j, A.weight j * (1 + |l| + |r|) + (A.shift j).re ≤ X - 1 := fun j => by
    rw [hX, add_sub_cancel_right]
    exact Finset.single_le_sum (f := fun j => A.weight j * (1 + |l| + |r|) + (A.shift j).re)
      (fun j _ => by have := A.hw j; have := A.hs j; positivity) (Finset.mem_univ j)
  have hX0 : 0 ≤ X := by
    rw [hX]
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) =>
      (by have := A.hw j; have := A.hs j; positivity :
        (0:ℝ) ≤ A.weight j * (1 + |l| + |r|) + (A.shift j).re))
    linarith
  obtain ⟨T, C₁, hT, hC₁, hb⟩ := hΓ X hX0
  set T' := max T 1
  set T₀ := ∑ j, ((T' + |(A.shift j).im|) / A.weight j) + 1 with hT₀
  have hT₀j : ∀ j, (T' + |(A.shift j).im|) / A.weight j ≤ T₀ - 1 := fun j => by
    rw [hT₀, add_sub_cancel_right]
    exact Finset.single_le_sum (f := fun j => (T' + |(A.shift j).im|) / A.weight j)
      (fun j _ => by have := A.hw j; positivity) (Finset.mem_univ j)
  set c : Fin A.r → ℝ := fun j => A.weight j + |(A.shift j).im| + 1
  set kj : Fin A.r → ℕ := fun j => ⌈A.weight j * (1 - 2 * l)⌉₊
  set k := ∑ j, kj j
  set CL := (A.Q ^ (1 - 2 * l) + A.Q ^ (1 - 2 * r)) * ‖A.root‖ * ∏ j, (CΓ / C₁ * c j ^ kj j)
  have hCL : 0 ≤ CL := by
    have := A.hQ
    have : ∀ j, 0 ≤ CΓ / C₁ * c j ^ kj j := fun j => by
      have := A.hw j; positivity
    have := Finset.prod_nonneg fun j (_ : j ∈ Finset.univ) => this j
    positivity
  have hcont : ∀ x : ℂ, l ≤ x.re → x.re ≤ r → |x.im| ≤ T₀ → ContinuousAt (Hfac A) x :=
    fun x _ h2 _ => (hfac_differentiableAt A (by linarith)).continuousAt
  obtain ⟨M, hM0, hM⟩ := rect_bound hcont
  refine ⟨max M CL, le_max_of_le_left hM0, k, fun x hl hr' => ?_⟩
  have hk1 : 1 ≤ (1 + |x.im|) ^ k := one_le_pow₀ (by linarith [abs_nonneg x.im])
  rcases le_or_gt |x.im| T₀ with hsmall | hlarge
  · calc ‖Hfac A x‖ ≤ M := hM x hl hr' hsmall
      _ ≤ max M CL * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ max M CL * (1 + |x.im|) ^ k := by gcongr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right M CL) (by positivity))
    have hQ0 : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 A.hQ.ne'
    rw [hfac_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_prod, norm_prod,
      Complex.norm_cpow_eq_rpow_re_of_pos A.hQ, Complex.norm_cpow_eq_rpow_re_of_pos A.hQ]
    simp only [norm_inv]
    have hQb : A.Q ^ (1 - x).re * (A.Q ^ x.re)⁻¹ ≤ A.Q ^ (1 - 2 * l) + A.Q ^ (1 - 2 * r) := by
      rw [← Real.rpow_neg A.hQ.le, ← Real.rpow_add A.hQ]
      simp only [Complex.sub_re, Complex.one_re]
      rcases le_or_gt 1 A.Q with hQ1 | hQ1
      · have := Real.rpow_le_rpow_of_exponent_le hQ1 (show 1 - x.re + -x.re ≤ 1 - 2 * l by linarith)
        have := Real.rpow_nonneg A.hQ.le (1 - 2 * r)
        linarith
      · have := Real.rpow_le_rpow_of_exponent_ge A.hQ hQ1.le
          (show 1 - 2 * r ≤ 1 - x.re + -x.re by linarith)
        have := Real.rpow_nonneg A.hQ.le (1 - 2 * l)
        linarith
    have hj : ∀ j, ‖Complex.Gamma (A.weight j * (1 - x) + conj (A.shift j))‖ *
        ‖Complex.Gamma (A.weight j * x + A.shift j)‖⁻¹ ≤
        CΓ / C₁ * c j ^ kj j * (1 + |x.im|) ^ kj j := by
      intro j
      have hlarge' : (T' + |(A.shift j).im|) / A.weight j ≤ |x.im| := by
        have := hT₀j j; linarith
      rw [div_le_iff₀ (A.hw j)] at hlarge'
      have := hfac_term_bound A j hCΓ.le hC₁ hb (hXj j) hl hr' hlarge'
      rw [mul_assoc, ← mul_pow]
      exact this
    calc ‖A.root‖ * (A.Q ^ (1 - x).re * ∏ j, ‖Complex.Gamma (A.weight j * (1 - x) +
          conj (A.shift j))‖) * ((A.Q ^ x.re)⁻¹ * ∏ j, ‖Complex.Gamma (A.weight j * x +
          A.shift j)‖⁻¹)
        = ‖A.root‖ * (A.Q ^ (1 - x).re * (A.Q ^ x.re)⁻¹) *
          ∏ j, (‖Complex.Gamma (A.weight j * (1 - x) + conj (A.shift j))‖ *
            ‖Complex.Gamma (A.weight j * x + A.shift j)‖⁻¹) := by
          rw [Finset.prod_mul_distrib]; ring
      _ ≤ ‖A.root‖ * (A.Q ^ (1 - 2 * l) + A.Q ^ (1 - 2 * r)) *
          ∏ j, (CΓ / C₁ * c j ^ kj j * (1 + |x.im|) ^ kj j) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hQb (norm_nonneg _))
            (Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => hj j)
            (Finset.prod_nonneg fun j _ => by
              have : 0 < c j := by simp only [c]; have := A.hw j; positivity
              positivity)
            (mul_nonneg (norm_nonneg _) (add_nonneg (Real.rpow_nonneg A.hQ.le _)
              (Real.rpow_nonneg A.hQ.le _)))
      _ = CL * (1 + |x.im|) ^ k := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          simp only [CL, k]
          ring

theorem gamma_inv_reflect {z : ℂ} (hz : z.im ≠ 0) :
    (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * Complex.sin (π * z) / π := by
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero fun m hm => by
    rw [hm] at hz; simp at hz
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : Complex.sin (π * z) ≠ 0 := by
    intro h
    rw [Complex.sin_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have : z = k := by
      have h2 : (π : ℂ) * (z - k) = 0 := by linear_combination hk
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hπ
      · linear_combination h3
    rw [this] at hz; simp at hz
  have h := Complex.Gamma_mul_Gamma_one_sub z
  have h1 : Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin (π * z) / π = 1 := by
    rw [h]; field_simp
  calc (Complex.Gamma z)⁻¹ = (Complex.Gamma z)⁻¹ *
        (Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin (π * z) / π) := by rw [h1, mul_one]
    _ = Complex.Gamma (1 - z) * Complex.sin (π * z) / π := by field_simp

theorem hfac_reflect (A : Archimedean) {x : ℂ}
    (hx : ∀ j, A.weight j * x.im + (A.shift j).im ≠ 0) :
    Hfac A x = A.root * A.Q * Complex.exp (-(2 * x * Real.log A.Q)) *
      (Gtilde A x * ∏ j, Complex.sin (π * (A.weight j * x + A.shift j))) / (π : ℂ) ^ A.r := by
  have hQ0 : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 A.hQ.ne'
  rw [hfac_eq]
  have hinv : ∀ j, (Complex.Gamma (A.weight j * x + A.shift j))⁻¹ =
      Complex.Gamma (1 - A.weight j * x - A.shift j) *
        Complex.sin (π * (A.weight j * x + A.shift j)) / π := by
    intro j
    rw [gamma_inv_reflect (by simpa using hx j)]
    congr 2
    ring_nf
  rw [Finset.prod_congr rfl fun j _ => hinv j, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (A.Q : ℂ) ^ (1 - x) * ((A.Q : ℂ) ^ x)⁻¹ =
      A.Q * Complex.exp (-(2 * x * Real.log A.Q)) := by
    rw [Complex.cpow_def_of_ne_zero hQ0, Complex.cpow_def_of_ne_zero hQ0, ← Complex.exp_neg,
      ← Complex.exp_add, ← Complex.ofReal_log A.hQ.le]
    rw [show (Real.log A.Q : ℂ) * (1 - x) + -((Real.log A.Q : ℂ) * x) =
      Real.log A.Q + -(2 * x * Real.log A.Q) by ring, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log A.hQ]
  unfold Gtilde
  rw [Finset.prod_mul_distrib]
  rw [show ∀ a b c d e f g : ℂ, a * (b * c) * (d * (e * f / g)) = a * (b * d) * (c * e * f) / g
    from fun a b c d e f g => by ring, hpow]
  ring

def logB (A : Archimedean) : ℝ := A.degree * Real.log A.degree - lbeta A - 2 * Real.log A.Q

theorem log_bpow (A : Archimedean) (hd : 0 < A.degree) :
    Real.log (A.degree ^ A.degree / (beta A * A.Q ^ 2)) = logB A := by
  have hb : 0 < beta A := Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (A.hw j) _
  rw [Real.log_div (Real.rpow_pos_of_pos hd _).ne' (by have := A.hQ; positivity),
    Real.log_mul hb.ne' (by have := A.hQ; positivity), Real.log_rpow hd, Real.log_pow]
  unfold beta logB lbeta
  rw [Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (A.hw j) _).ne')]
  simp only [Real.log_rpow (A.hw _)]
  push_cast
  ring

theorem bpow_eq (A : Archimedean) (hd : 0 < A.degree) (sg : ℝ) (x : ℂ) :
    Bpow A sg x = Complex.exp (x * logB A) * Complex.exp (sg * I * π * A.degree / 2 * x) := by
  unfold Bpow
  rw [log_bpow A hd, ← Complex.exp_add]
  congr 1
  ring

theorem bsh_re (A : Archimedean) (x : ℂ) :
    (Bsh A - A.degree * x).re = (A.degree + 1) / 2 - A.degree * x.re := by
  simp [Bsh]

theorem bsh_im (A : Archimedean) (x : ℂ) :
    (Bsh A - A.degree * x).im = -(theta A + A.degree * x.im) := by
  simp [Bsh]; ring

theorem gamma_main_bound (A : Archimedean) (hd : 0 < A.degree) :
    ∃ C T : ℝ, 0 ≤ C ∧ 1 ≤ T ∧ ∀ x : ℂ, -(1 / 2) ≤ x.re → x.re ≤ 0 → T ≤ |x.im| →
      ‖Complex.Gamma (Bsh A - A.degree * x)‖ ≤
        C * (|x.im| ^ (A.degree * (1 / 2 - x.re)) * Real.exp (-(π * A.degree * |x.im| / 2))) := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := gamma_norm_bounds
  obtain ⟨TΓ, C₁, hTΓ, hC₁, hb⟩ := hΓ (A.degree + 1) (by linarith)
  set d := A.degree
  set θ := theta A
  set D := d + |θ| + 1
  have hD : 1 ≤ D := by have := abs_nonneg θ; linarith
  refine ⟨CΓ * D ^ d * Real.exp (π * |θ| / 2), max 1 ((TΓ + |θ|) / d), by positivity,
    le_max_left _ _, fun x h1 h2 ht => ?_⟩
  have ht1 : 1 ≤ |x.im| := (le_max_left _ _).trans ht
  have ht2 : (TΓ + |θ|) / d ≤ |x.im| := (le_max_right _ _).trans ht
  rw [div_le_iff₀ hd] at ht2
  set z := Bsh A - d * x
  have hzre : z.re = (d + 1) / 2 - d * x.re := bsh_re A x
  have hzim : z.im = -(θ + d * x.im) := bsh_im A x
  have himlow : d * |x.im| - |θ| ≤ |z.im| := by
    rw [hzim, abs_neg]
    have := abs_add_le (θ + d * x.im) (-θ)
    rw [show θ + d * x.im + -θ = d * x.im by ring, abs_mul, abs_of_pos hd, abs_neg] at this
    linarith
  have himup : |z.im| ≤ (d + |θ|) * |x.im| := by
    rw [hzim, abs_neg]
    calc |θ + d * x.im| ≤ |θ| + d * |x.im| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hd]
      _ ≤ (d + |θ|) * |x.im| := by nlinarith [abs_nonneg θ]
  have hT : TΓ ≤ |z.im| := by linarith
  have hzpos : 0 < |z.im| := by linarith
  have hb2 := (hb z.re z.im (by rw [hzre]; nlinarith) (by rw [hzre]; nlinarith) hT).2
  rw [Complex.re_add_im] at hb2
  refine hb2.trans ?_
  have he : z.re - 1 / 2 = d * (1 / 2 - x.re) := by rw [hzre]; ring
  have he0 : 0 ≤ d * (1 / 2 - x.re) := by nlinarith
  have hed : d * (1 / 2 - x.re) ≤ d := by nlinarith
  rw [he]
  have hpow : |z.im| ^ (d * (1 / 2 - x.re)) ≤ D ^ d * |x.im| ^ (d * (1 / 2 - x.re)) := by
    calc |z.im| ^ (d * (1 / 2 - x.re)) ≤ ((d + |θ|) * |x.im|) ^ (d * (1 / 2 - x.re)) :=
          Real.rpow_le_rpow hzpos.le himup he0
      _ = (d + |θ|) ^ (d * (1 / 2 - x.re)) * |x.im| ^ (d * (1 / 2 - x.re)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ D ^ d * |x.im| ^ (d * (1 / 2 - x.re)) := by
          gcongr
          calc (d + |θ|) ^ (d * (1 / 2 - x.re)) ≤ D ^ (d * (1 / 2 - x.re)) :=
                Real.rpow_le_rpow (by positivity) (by linarith) he0
            _ ≤ D ^ d := Real.rpow_le_rpow_of_exponent_le hD hed
  have hexp : Real.exp (-(π * |z.im| / 2)) ≤
      Real.exp (π * |θ| / 2) * Real.exp (-(π * d * |x.im| / 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [Real.pi_pos]
  calc CΓ * (|z.im| ^ (d * (1 / 2 - x.re)) * Real.exp (-(π * |z.im| / 2))) ≤
      CΓ * ((D ^ d * |x.im| ^ (d * (1 / 2 - x.re))) *
        (Real.exp (π * |θ| / 2) * Real.exp (-(π * d * |x.im| / 2)))) := by gcongr
    _ = _ := by ring

theorem exp_neg_le_inv_sq {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hy.le
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) (by positivity), inv_div]
  nlinarith [sq_nonneg y]

theorem hfac_decomp {H G S Γ0 Γ1 P0 Bm Bp em ep eu R E2 EL root Q K c₁ c₂ eP s d πr : ℂ}
    (hπr : πr ≠ 0) (hs : s - 1 ≠ 0)
    (hH : H = root * Q * E2 * (G * S) / πr) (hG : G = K * EL * Γ0 * eu)
    (hS : S = c₁ * em + c₂ * ep + R) (hBm : Bm = P0 * em) (hBp : Bp = P0 * ep)
    (hP0 : E2 * EL = P0) (hΓ : Γ0 = (s - 1) * Γ1) :
    H - ((root * Q * K / πr * c₁ * Bm + root * Q * K / πr * c₂ * Bp) * Γ0 +
      (root * Q * K / πr * c₁ * (d * eP) * Bm + root * Q * K / πr * c₂ * (d * eP) * Bp) * Γ1) =
      root * Q * K / πr * Γ0 *
        ((c₁ * Bm + c₂ * Bp) * (eu - 1 - d * eP / (s - 1)) + P0 * eu * R) := by
  rw [hH, hG, hS, hBm, hBp, ← hP0]
  have hΓ1 : Γ1 = Γ0 / (s - 1) := by rw [hΓ]; field_simp
  rw [hΓ1]
  field_simp
  ring

theorem pow_shift_bound {t q : ℝ} (ht : 1 ≤ t) (hq1 : -2 ≤ q) (hq2 : q ≤ 0) :
    t ^ q ≤ 4 * (1 + t) ^ q := by
  have h1 : (2 * t) ^ q ≤ (1 + t) ^ q := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hq2
  have h2 : (2 : ℝ) ^ (-2 : ℝ) ≤ 2 ^ q := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1
  have h3 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
  have h4 : 0 ≤ t ^ q := Real.rpow_nonneg (by linarith) _
  have h5 := mul_le_mul_of_nonneg_right h2 h4
  rw [h3] at h5
  linarith

theorem lower_pow {t T q : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (hq : -2 ≤ q) :
    (1 + T) ^ (-2 : ℝ) ≤ (1 + t) ^ q :=
  (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hq)

theorem bpow_norm (A : Archimedean) (hd : 0 < A.degree) (sg : ℝ) (hsg : |sg| = 1) (x : ℂ)
    (hx : |x.re| ≤ 1 / 2) :
    ‖Bpow A sg x‖ ≤ Real.exp (|logB A| / 2) * Real.exp (π * A.degree * |x.im| / 2) := by
  rw [bpow_eq A hd, norm_mul, Complex.norm_exp, Complex.norm_exp]
  gcongr
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc x.re * logB A ≤ |x.re * logB A| := le_abs_self _
      _ = |x.re| * |logB A| := abs_mul _ _
      _ ≤ 1 / 2 * |logB A| := by gcongr
      _ = |logB A| / 2 := by ring
  · have : (sg * I * π * A.degree / 2 * x).re = -(sg * π * A.degree * x.im / 2) := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [this]
    have h1 : |sg * π * A.degree * x.im / 2| = π * A.degree * |x.im| / 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, hsg, abs_of_pos Real.pi_pos, abs_of_pos hd]
      norm_num
    have := neg_abs_le (sg * π * A.degree * x.im / 2)
    linarith

theorem pzero_norm (A : Archimedean) (x : ℂ) (hx : |x.re| ≤ 1 / 2) :
    ‖Complex.exp (x * logB A)‖ ≤ Real.exp (|logB A| / 2) := by
  rw [Complex.norm_exp]
  gcongr
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc x.re * logB A ≤ |x.re * logB A| := le_abs_self _
    _ = |x.re| * |logB A| := abs_mul _ _
    _ ≤ 1 / 2 * |logB A| := by gcongr
    _ = |logB A| / 2 := by ring

theorem eu_bound {eP E x B : ℂ} {Cg d θ : ℝ} (hd : 0 < d) (ht1 : 1 ≤ |x.im|)
    (htu : ‖eP‖ + Cg ≤ |x.im|) (htθ : 2 * |θ| ≤ d * |x.im|) (hCg : 0 ≤ Cg)
    (hE : ‖E‖ ≤ Cg / ‖-x‖ ^ 2) (hs : (B - d * x - 1).im = -(θ + d * x.im)) :
    ‖Complex.exp (eP / -x + E) - 1 - d * eP / (B - d * x - 1)‖ ≤
      ((‖eP‖ + Cg) ^ 2 + Cg + 2 * ‖eP‖ * ‖B - 1‖ / d) / |x.im| ^ 2 := by
  have hxn : |x.im| ≤ ‖x‖ := Complex.abs_im_le_norm x
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hxp : 0 < ‖x‖ := by linarith
  rw [norm_neg] at hE
  set u := eP / -x + E with hu
  have hun : ‖u‖ ≤ (‖eP‖ + Cg) / |x.im| := by
    calc ‖u‖ ≤ ‖eP / -x‖ + ‖E‖ := norm_add_le _ _
      _ ≤ ‖eP‖ / |x.im| + Cg / |x.im| := by
          gcongr
          · rw [norm_div, norm_neg]; gcongr
          · refine hE.trans (div_le_div_of_nonneg_left hCg (by linarith) ?_)
            nlinarith
      _ = (‖eP‖ + Cg) / |x.im| := by ring
  have hu1 : ‖u‖ ≤ 1 := hun.trans ((div_le_one (by linarith)).2 htu)
  have hsim : d * |x.im| / 2 ≤ ‖B - d * x - 1‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [hs, abs_neg]
    have := abs_add_le (θ + d * x.im) (-θ)
    rw [show θ + d * x.im + -θ = d * x.im by ring, abs_mul, abs_of_pos hd, abs_neg] at this
    linarith
  have hsne : B - d * x - 1 ≠ 0 := norm_pos_iff.1 (by nlinarith)
  have key0 : ∀ s1 : ℂ, s1 ≠ 0 →
      eP / -x - d * eP / s1 = -(eP * ((s1 + d * x + 1) - 1)) / (x * s1) := by
    intro s1 hs1
    field_simp
    ring
  have key : eP / -x - d * eP / (B - d * x - 1) = -(eP * (B - 1)) / (x * (B - d * x - 1)) := by
    have := key0 _ hsne
    rwa [show B - d * x - 1 + d * x + 1 - 1 = B - 1 by ring] at this
  have hid : Complex.exp u - 1 - d * eP / (B - d * x - 1) = (Complex.exp u - 1 - u) + E +
      (-(eP * (B - 1)) / (x * (B - d * x - 1))) := by
    rw [hu]; linear_combination key
  rw [hid]
  have h1 : ‖Complex.exp u - 1 - u‖ ≤ (‖eP‖ + Cg) ^ 2 / |x.im| ^ 2 := by
    refine (Complex.norm_exp_sub_one_sub_id_le hu1).trans ?_
    rw [← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hun 2
  have h2 : ‖E‖ ≤ Cg / |x.im| ^ 2 := by
    refine hE.trans ?_
    gcongr
  have h3 : ‖-(eP * (B - 1)) / (x * (B - d * x - 1))‖ ≤ 2 * ‖eP‖ * ‖B - 1‖ / d / |x.im| ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_mul]
    have : |x.im| * (d * |x.im| / 2) ≤ ‖x‖ * ‖B - d * x - 1‖ :=
      mul_le_mul hxn hsim (by positivity) (norm_nonneg _)
    have hP : 0 ≤ ‖eP‖ * ‖B - 1‖ := by positivity
    calc ‖eP‖ * ‖B - 1‖ / (‖x‖ * ‖B - d * x - 1‖) ≤ ‖eP‖ * ‖B - 1‖ / (|x.im| * (d * |x.im| / 2)) :=
          div_le_div_of_nonneg_left hP (by positivity) this
      _ = 2 * ‖eP‖ * ‖B - 1‖ / d / |x.im| ^ 2 := by field_simp
  calc ‖Complex.exp u - 1 - u + E + -(eP * (B - 1)) / (x * (B - d * x - 1))‖
      ≤ ‖Complex.exp u - 1 - u‖ + ‖E‖ + ‖-(eP * (B - 1)) / (x * (B - d * x - 1))‖ :=
        norm_add₃_le
    _ ≤ (‖eP‖ + Cg) ^ 2 / |x.im| ^ 2 + Cg / |x.im| ^ 2 + 2 * ‖eP‖ * ‖B - 1‖ / d / |x.im| ^ 2 := by
        gcongr
    _ = _ := by ring

theorem hfac_expand (A : Archimedean) (hd1 : 1 < A.degree) (hd2 : A.degree < 2) :
    ∃ (cp cm : Fin 2 → ℂ) (δ C : ℝ), cp 0 ≠ 0 ∧ cm 0 ≠ 0 ∧ 0 < δ ∧
      ∀ x : ℂ, -δ ≤ x.re → x.re ≤ 0 →
        ‖Hfac A x - ∑ ℓ : Fin 2, (cp ℓ * Bpow A (-1) x + cm ℓ * Bpow A 1 x) *
            Complex.Gamma ((A.degree + 1) / 2 - A.degree * x - I * theta A - ℓ)‖ ≤
          C * (1 + |x.im|) ^ (A.degree * (1 / 2 - x.re) - 2) := by
  have hd : 0 < A.degree := by linarith
  obtain ⟨K, eP, hK, hGall⟩ := gtilde_expand A hd
  obtain ⟨Yg, Cg, hYg, hCg, hGt⟩ := hGall 1 le_rfl
  obtain ⟨c₁, c₂, η, CS, hc₁, hc₂, hη, hCS, hS⟩ := sin_prod_expand A hd
  obtain ⟨CΓ, TΓ, hCΓ, hTΓ, hΓ⟩ := gamma_main_bound A hd
  set θ := theta A
  set πr : ℂ := (π : ℂ) ^ A.r with hπr_def
  have hπr : πr ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hroot : A.root ≠ 0 := by
    intro h; have := A.hr; rw [h, norm_zero] at this; norm_num at this
  have hQ0 : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 A.hQ.ne'
  set Λ : ℂ := A.root * A.Q * K / πr with hΛ_def
  have hΛ : Λ ≠ 0 := by
    rw [hΛ_def]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hroot hQ0) hK) hπr
  set cp : Fin 2 → ℂ := ![Λ * c₁, Λ * c₁ * (A.degree * eP)]
  set cm : Fin 2 → ℂ := ![Λ * c₂, Λ * c₂ * (A.degree * eP)]
  set Cu := (‖eP‖ + Cg) ^ 2 + Cg + 2 * ‖eP‖ * ‖Bsh A - 1‖ / A.degree
  set CL := ‖Λ‖ * CΓ * ((‖c₁‖ + ‖c₂‖) * Real.exp (|logB A| / 2) * Cu +
    Real.exp (|logB A| / 2) * Real.exp 1 * CS * (2 / (π * η) ^ 2))
  set T₁ := TΓ + Yg + 2 * |θ| / A.degree + ∑ j, |(A.shift j).im| / A.weight j + ‖eP‖ + Cg + 1
  have hsumμ : 0 ≤ ∑ j, |(A.shift j).im| / A.weight j :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (A.hw j).le
  have hθd : 0 ≤ 2 * |θ| / A.degree := by positivity
  have hT₁ : 1 ≤ T₁ := by linarith [norm_nonneg eP]
  set D : ℂ → ℂ := fun x => Hfac A x - ∑ ℓ : Fin 2, (cp ℓ * Bpow A (-1) x + cm ℓ * Bpow A 1 x) *
    Complex.Gamma ((A.degree + 1) / 2 - A.degree * x - I * theta A - ℓ) with hD
  have hcont : ∀ x : ℂ, -(1 / 2) ≤ x.re → x.re ≤ 0 → |x.im| ≤ T₁ → ContinuousAt D x := by
    intro x h1 h2 _
    refine ((hfac_differentiableAt A (by linarith)).continuousAt).sub ?_
    have hterm : ∀ ℓ : Fin 2, ContinuousAt (fun x : ℂ => (cp ℓ * Bpow A (-1) x + cm ℓ * Bpow A 1 x) *
        Complex.Gamma ((A.degree + 1) / 2 - A.degree * x - I * theta A - ℓ)) x := by
      intro ℓ
      refine ContinuousAt.mul (by unfold Bpow; fun_prop) ?_
      refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).continuousAt.comp (by fun_prop)
      have hre := congrArg Complex.re hm
      simp only [Complex.sub_re, Complex.div_re, Complex.add_re, Complex.ofReal_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
        Complex.natCast_re] at hre
      have hℓ : ((ℓ : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 ℓ.isLt
      norm_num at hre
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    simp only [Fin.sum_univ_two]
    exact (hterm 0).add (hterm 1)
  obtain ⟨M, hM0, hM⟩ := rect_bound hcont
  refine ⟨cp, cm, 1 / 2, max (4 * CL) (M * (1 + T₁) ^ (2 : ℝ)), by simp [cp, hΛ, hc₁],
    by simp [cm, hΛ, hc₂], by norm_num, fun x hx1 hx2 => ?_⟩
  change ‖D x‖ ≤ _
  set q := A.degree * (1 / 2 - x.re) - 2 with hq
  have hq1 : -2 ≤ q := by nlinarith
  have hq2 : q ≤ 0 := by nlinarith
  rcases le_or_gt |x.im| T₁ with hsmall | hlarge
  · refine (hM x (by linarith) hx2 hsmall).trans ?_
    have hlow := lower_pow (abs_nonneg x.im) hsmall hq1
    have hpos : 0 < (1 + T₁) ^ (2 : ℝ) := by positivity
    have hinv : (1 + T₁) ^ (-2 : ℝ) * (1 + T₁) ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc M = M * ((1 + T₁) ^ (2 : ℝ) * (1 + T₁) ^ (-2 : ℝ)) := by rw [mul_comm ((1 + T₁) ^ (2:ℝ)), hinv, mul_one]
      _ ≤ M * (1 + T₁) ^ (2 : ℝ) * (1 + |x.im|) ^ q := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hlow (by positivity)
      _ ≤ max (4 * CL) (M * (1 + T₁) ^ (2 : ℝ)) * (1 + |x.im|) ^ q :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (by linarith [abs_nonneg x.im]) _)
  · have ht1 : 1 ≤ |x.im| := by linarith
    have htΓ : TΓ ≤ |x.im| := by linarith [hYg.le, norm_nonneg eP]
    have htY : Yg ≤ |x.im| := by linarith [norm_nonneg eP]
    have htθ : 2 * |θ| ≤ A.degree * |x.im| := by
      have : 2 * |θ| / A.degree ≤ |x.im| := by linarith [norm_nonneg eP]
      rw [div_le_iff₀ hd] at this
      linarith
    have htu : ‖eP‖ + Cg ≤ |x.im| := by linarith
    have hrefl : ∀ j, A.weight j * x.im + (A.shift j).im ≠ 0 := by
      intro j h
      have hw := A.hw j
      have h1 : |(A.shift j).im| / A.weight j ≤ ∑ j, |(A.shift j).im| / A.weight j :=
        Finset.single_le_sum (f := fun j => |(A.shift j).im| / A.weight j)
          (fun j _ => div_nonneg (abs_nonneg _) (A.hw j).le) (Finset.mem_univ j)
      have h2 : |(A.shift j).im| / A.weight j < |x.im| := by linarith [norm_nonneg eP]
      rw [div_lt_iff₀ hw] at h2
      have h3 : |A.weight j * x.im| = |(A.shift j).im| := by
        rw [show A.weight j * x.im = -(A.shift j).im by linarith, abs_neg]
      rw [abs_mul, abs_of_pos hw] at h3
      linarith
    have hxre : |x.re| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨E, hE, hGx⟩ := hGt (-x) (by rw [Complex.neg_re, abs_neg]; linarith)
      (by rw [Complex.neg_im, abs_neg]; exact htY)
    rw [neg_neg] at hGx
    set s0 := Bsh A - A.degree * x with hs0
    have hs0im : (s0 - 1).im = -(θ + A.degree * x.im) := by
      rw [hs0, Complex.sub_im, Complex.one_im, sub_zero, bsh_im]
    have hs1 : s0 - 1 ≠ 0 := by
      intro h
      rw [h, Complex.zero_im] at hs0im
      have := abs_add_le (θ + A.degree * x.im) (-θ)
      rw [show θ + A.degree * x.im + -θ = A.degree * x.im by ring, abs_mul, abs_of_pos hd, abs_neg,
        show θ + A.degree * x.im = 0 by linarith, abs_zero] at this
      nlinarith
    set em := Complex.exp (-(π * A.degree / 2 * I * x))
    set ep := Complex.exp (π * A.degree / 2 * I * x)
    set P0 := Complex.exp (x * logB A)
    set eu := Complex.exp (eP / -x + E)
    set Sx := ∏ j, Complex.sin (π * (A.weight j * x + A.shift j))
    set R := Sx - c₁ * em - c₂ * ep with hR
    have hdec := hfac_decomp (H := Hfac A x) (G := Gtilde A x) (S := Sx) (Γ0 := Complex.Gamma s0)
      (Γ1 := Complex.Gamma (s0 - 1)) (P0 := P0) (Bm := Bpow A (-1) x) (Bp := Bpow A 1 x)
      (em := em) (ep := ep) (eu := eu) (R := R) (E2 := Complex.exp (-(2 * x * Real.log A.Q)))
      (EL := Complex.exp (-x * (lbeta A - A.degree * Real.log A.degree))) (root := A.root) (Q := A.Q) (K := K)
      (c₁ := c₁) (c₂ := c₂) (eP := eP) (s := s0) (d := A.degree) hπr hs1
      (hfac_reflect A hrefl)
      (by rw [hGx]; congr 2; rw [hs0]; ring_nf)
      (by rw [hR]; ring)
      (by rw [bpow_eq A hd]; congr 2; push_cast; ring)
      (by rw [bpow_eq A hd]; congr 2; push_cast; ring)
      (by rw [← Complex.exp_add]; congr 1; unfold logB; push_cast; ring)
      (by
        have := Complex.Gamma_add_one (s0 - 1) hs1
        rw [sub_add_cancel] at this
        exact this)
    have hsum : ∑ ℓ : Fin 2, (cp ℓ * Bpow A (-1) x + cm ℓ * Bpow A 1 x) *
        Complex.Gamma ((A.degree + 1) / 2 - A.degree * x - I * theta A - ℓ) =
        (Λ * c₁ * Bpow A (-1) x + Λ * c₂ * Bpow A 1 x) * Complex.Gamma s0 +
        (Λ * c₁ * (A.degree * eP) * Bpow A (-1) x + Λ * c₂ * (A.degree * eP) * Bpow A 1 x) *
          Complex.Gamma (s0 - 1) := by
      rw [Fin.sum_univ_two]
      simp only [cp, cm, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
        Nat.cast_zero, Nat.cast_one, sub_zero]
      congr 3
      · rw [hs0, Bsh]; ring
      · rw [hs0, Bsh]; ring
    change ‖Hfac A x - _‖ ≤ _
    rw [hsum, hdec]
    have hΓb := hΓ x (by linarith) hx2 htΓ
    have hBm := bpow_norm A hd (-1) (by norm_num) x hxre
    have hBp := bpow_norm A hd 1 (by norm_num) x hxre
    have hP0 := pzero_norm A x hxre
    have hEu : ‖eu - 1 - A.degree * eP / (s0 - 1)‖ ≤ Cu / |x.im| ^ 2 :=
      eu_bound (θ := θ) hd ht1 htu htθ hCg hE (by rw [hs0im])
    have heu : ‖eu‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]
      gcongr
      have hxn : |x.im| ≤ ‖x‖ := Complex.abs_im_le_norm x
      have hun : ‖eP / -x + E‖ ≤ 1 := by
        calc ‖eP / -x + E‖ ≤ ‖eP / -x‖ + ‖E‖ := norm_add_le _ _
          _ ≤ ‖eP‖ / |x.im| + Cg / |x.im| := by
              gcongr
              · rw [norm_div, norm_neg]; gcongr
              · refine hE.trans (div_le_div_of_nonneg_left hCg (by linarith) ?_)
                rw [norm_neg]; nlinarith
          _ = (‖eP‖ + Cg) / |x.im| := by ring
          _ ≤ 1 := (div_le_one (by linarith)).2 htu
      exact (Complex.re_le_norm _).trans hun
    have hRb : ‖R‖ ≤ CS * Real.exp (π * (A.degree / 2 - η) * |x.im|) := hS x
    have htail : Real.exp (-(π * η * |x.im|)) ≤ 2 / (π * η) ^ 2 / |x.im| ^ 2 := by
      have := exp_neg_le_inv_sq (y := π * η * |x.im|) (by positivity)
      rw [mul_pow] at this
      calc _ ≤ 2 / ((π * η) ^ 2 * |x.im| ^ 2) := this
        _ = 2 / (π * η) ^ 2 / |x.im| ^ 2 := by rw [div_div]
    set Ex := Real.exp (π * A.degree * |x.im| / 2)
    set Ex' := Real.exp (-(π * A.degree * |x.im| / 2))
    have hExx : Ex' * Ex = 1 := by rw [← Real.exp_add]; simp
    have hExR : Ex' * Real.exp (π * (A.degree / 2 - η) * |x.im|) = Real.exp (-(π * η * |x.im|)) := by
      rw [← Real.exp_add]; congr 1; ring
    set tp := |x.im| ^ (A.degree * (1 / 2 - x.re))
    have htp : 0 ≤ tp := Real.rpow_nonneg (abs_nonneg _) _
    have hmain : ‖Λ * Complex.Gamma s0 * ((c₁ * Bpow A (-1) x + c₂ * Bpow A 1 x) *
        (eu - 1 - A.degree * eP / (s0 - 1)) + P0 * eu * R)‖ ≤ CL * (tp / |x.im| ^ 2) := by
      have hcb : ‖c₁ * Bpow A (-1) x + c₂ * Bpow A 1 x‖ ≤
          (‖c₁‖ + ‖c₂‖) * (Real.exp (|logB A| / 2) * Ex) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, add_mul]
        gcongr
      have hrest : ‖P0 * eu * R‖ ≤ Real.exp (|logB A| / 2) * Real.exp 1 *
          (CS * Real.exp (π * (A.degree / 2 - η) * |x.im|)) := by
        rw [norm_mul, norm_mul]; gcongr
      have hY : ‖(c₁ * Bpow A (-1) x + c₂ * Bpow A 1 x) * (eu - 1 - A.degree * eP / (s0 - 1)) +
          P0 * eu * R‖ ≤ (‖c₁‖ + ‖c₂‖) * (Real.exp (|logB A| / 2) * Ex) *
            (Cu / |x.im| ^ 2) + Real.exp (|logB A| / 2) * Real.exp 1 *
            (CS * Real.exp (π * (A.degree / 2 - η) * |x.im|)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hrest)
        rw [norm_mul]
        exact mul_le_mul hcb hEu (norm_nonneg _) (by positivity)
      rw [norm_mul, norm_mul]
      calc ‖Λ‖ * ‖Complex.Gamma s0‖ * ‖(c₁ * Bpow A (-1) x + c₂ * Bpow A 1 x) *
            (eu - 1 - A.degree * eP / (s0 - 1)) + P0 * eu * R‖
          ≤ ‖Λ‖ * (CΓ * (tp * Ex')) * ((‖c₁‖ + ‖c₂‖) * (Real.exp (|logB A| / 2) * Ex) *
            (Cu / |x.im| ^ 2) + Real.exp (|logB A| / 2) * Real.exp 1 *
            (CS * Real.exp (π * (A.degree / 2 - η) * |x.im|))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΓb (norm_nonneg _)) hY (norm_nonneg _)
              (by positivity)
        _ = ‖Λ‖ * CΓ * tp * ((‖c₁‖ + ‖c₂‖) * Real.exp (|logB A| / 2) * (Ex' * Ex) *
            (Cu / |x.im| ^ 2) + Real.exp (|logB A| / 2) * Real.exp 1 * CS *
            (Ex' * Real.exp (π * (A.degree / 2 - η) * |x.im|))) := by ring
        _ ≤ ‖Λ‖ * CΓ * tp * ((‖c₁‖ + ‖c₂‖) * Real.exp (|logB A| / 2) * 1 *
            (Cu / |x.im| ^ 2) + Real.exp (|logB A| / 2) * Real.exp 1 * CS *
            (2 / (π * η) ^ 2 / |x.im| ^ 2)) := by
            rw [hExx, hExR]; gcongr
        _ = CL * (tp / |x.im| ^ 2) := by
            simp only [CL]; field_simp
    refine hmain.trans ?_
    have hconv : tp / |x.im| ^ 2 = |x.im| ^ q := by
      rw [hq, Real.rpow_sub (by linarith), Real.rpow_two]
    rw [hconv]
    have hCL : 0 ≤ CL := by positivity
    calc CL * |x.im| ^ q ≤ CL * (4 * (1 + |x.im|) ^ q) :=
          mul_le_mul_of_nonneg_left (pow_shift_bound ht1 hq1 hq2) hCL
      _ = 4 * CL * (1 + |x.im|) ^ q := by ring
      _ ≤ max (4 * CL) (M * (1 + T₁) ^ (2 : ℝ)) * (1 + |x.im|) ^ q :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (by linarith [abs_nonneg x.im]) _)

end Selberg.GapTwo
