module

public import SelbergOrthogonality.GapTwo.MellinBarnes
public import SelbergOrthogonality.GapTwo.RayMain
public import SelbergOrthogonality.GapTwo.Hfac
public import SelbergOrthogonality.DegreeOne.GammaScale

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology Asymptotics
open scoped ComplexConjugate

namespace Selberg.GapTwo

theorem factor_ne_zero (A : Archimedean) {x : ℂ} (h0 : 0 < x.re) : A.factor x ≠ 0 := by
  unfold Archimedean.factor
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => Complex.Gamma_ne_zero_of_re_pos ?_)
  · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro hx; rw [hx] at h0; simp at h0)).mpr (by exact_mod_cast A.hQ.ne')
  · simp only [Complex.add_re, Complex.re_ofReal_mul]
    have := A.hs j
    nlinarith [A.hw j]

theorem conj_comp_differentiableAt {g : ℂ → ℂ} (hg : Differentiable ℂ g) (x : ℂ) :
    DifferentiableAt ℂ (fun x => conj (g (1 - conj x))) x := by
  have hG : DifferentiableAt ℂ (fun z => g (1 - z)) (conj x) :=
    (hg (1 - conj x)).comp (conj x) ((differentiableAt_const _).sub differentiableAt_id)
  have := hG.conj_conj
  simpa [Function.comp_def] using this

theorem fe_left {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    {x : ℂ} (hx : x.re < 1) : g x = Hfac A x * conj (g (1 - conj x)) := by
  set U : Set ℂ := {x | x.re < 1}
  have hUo : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hUc : IsPreconnected U := (convex_halfSpace_re_lt (r := 1)).isPreconnected
  have hφ : DifferentiableOn ℂ (fun x => Hfac A x * conj (g (1 - conj x))) U := fun x hx =>
    ((hfac_differentiableAt A hx).mul (conj_comp_differentiableAt h.entire x)).differentiableWithinAt
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (h.entire.differentiableOn.analyticOnNhd hUo) (hφ.analyticOnNhd hUo) hUc
    (z₀ := (1 / 2 : ℂ)) (by show (1/2 : ℂ).re < 1; norm_num) ?_
  · exact heq hx
  have hS : IsOpen {x : ℂ | 0 < x.re ∧ x.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  filter_upwards [hS.mem_nhds (show (0 : ℝ) < (1/2 : ℂ).re ∧ (1/2 : ℂ).re < 1 by norm_num)]
    with y hy
  have he := h.equation y hy.1 hy.2
  simp only [pow_zero, div_one, map_mul] at he
  unfold Hfac
  have hne := factor_ne_zero A hy.1
  rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm, he]
  ring

theorem conj_series {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    {x : ℂ} (hx : x.re < 0) :
    conj (g (1 - conj x)) = ∑' n : ℕ, conj (a n) * (n : ℂ) ^ (x - 1) := by
  have hre : 1 < (1 - conj x).re := by simp; linarith
  rw [← show LSeries a (1 - conj x) = g (1 - conj x) by
    rw [(h.series _ hre).LSeries_eq]; simp]
  unfold LSeries
  rw [Complex.conj_tsum]
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [LSeries.term_of_ne_zero hn0, map_div₀]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hc : conj ((n : ℂ) ^ (1 - conj x)) = (n : ℂ) ^ (1 - x) := by
    have := ofReal_cpow_conj hn (1 - x)
    push_cast at this
    rw [show conj (1 - x) = 1 - conj x by simp] at this
    rw [this, Complex.conj_conj]
  rw [hc, div_eq_mul_inv, ← Complex.cpow_neg]
  congr 2
  ring

theorem norm_natCast_cpow_line (n : ℕ) (σ c v : ℝ) (hn : n ≠ 0) :
    ‖(n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1)‖ = (n : ℝ) ^ (σ + c - 1) := by
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

theorem MB_voronoi {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {c : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) {σ : ℝ} (hσ : σ + c < 0) :
    MBint g f X c σ = ∑' n : ℕ, conj (a n) * ∫ v : ℝ,
      Hfac A (σ + (c + v * I)) * (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) * MX f X (c + v * I) := by
  obtain ⟨CM, hCM⟩ := MX_decay hf hX hc hc'
  have hψ := psiX_pos hf hX
  have hMc := MX_line_continuous hf hX hc hc'
  obtain ⟨CH, hCH, k, hH⟩ := hfac_poly A (l := σ + c) (r := σ + c) (by linarith)
  have hline : ∀ v : ℝ, ((σ : ℂ) + (c + v * I)).re = σ + c := fun v => by simp
  have himv : ∀ v : ℝ, ((σ : ℂ) + (c + v * I)).im = v := fun v => by simp
  have hHc : Continuous fun v : ℝ => Hfac A (σ + (c + v * I)) := by
    rw [continuous_iff_continuousAt]
    intro v
    exact (hfac_differentiableAt A (by rw [hline]; linarith)).continuousAt.comp
      (f := fun v : ℝ => (σ : ℂ) + (c + v * I)) (by fun_prop)
  set B : ℝ → ℝ := fun v => CH * CM * ((1 + |v|) ^ k * Real.exp (-(psiX f X * |v|)))
  have hBi : Integrable B := integrable_poly_exp k hψ _
  have hHM : ∀ v : ℝ, ‖Hfac A (σ + (c + v * I)) * MX f X (c + v * I)‖ ≤ B v := by
    intro v
    rw [norm_mul]
    calc ‖Hfac A (σ + (c + v * I))‖ * ‖MX f X (c + v * I)‖
        ≤ (CH * (1 + |v|) ^ k) * (CM * Real.exp (-(psiX f X * |v|))) := by
          gcongr
          · have := hH (σ + (c + v * I)) (by rw [hline]) (by rw [hline])
            rwa [himv] at this
          · exact hCM v
      _ = B v := by unfold B; ring
  have hHMi : Integrable fun v : ℝ => ‖Hfac A (σ + (c + v * I)) * MX f X (c + v * I)‖ :=
    hBi.mono' (hHc.mul hMc).norm.aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [norm_norm]; exact hHM v)
  set F : ℕ → ℝ → ℂ := fun n v =>
    conj (a n) * (Hfac A (σ + (c + v * I)) * (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) *
      MX f X (c + v * I))
  have hFn : ∀ n : ℕ, ∀ v : ℝ, ‖F n v‖ =
      ‖LSeries.term a ((1 - σ - c : ℝ) : ℂ) n‖ * ‖Hfac A (σ + (c + v * I)) * MX f X (c + v * I)‖ := by
    intro n v
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F]
    simp only [F, norm_mul, Complex.norm_conj]
    rw [norm_natCast_cpow_line n σ c v hn0, LSeries.term_of_ne_zero hn0, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    simp only [Complex.ofReal_re]
    rw [show σ + c - 1 = -(1 - σ - c) by ring, Real.rpow_neg hn.le, div_eq_mul_inv]
    ring
  have hcont : ∀ n : ℕ, Continuous (F n) := by
    intro n
    refine continuous_const.mul ((hHc.mul ?_).mul hMc)
    rcases eq_or_ne n 0 with rfl | hn0
    · have : (fun v : ℝ => ((0 : ℕ) : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1)) = fun _ => 0 := by
        funext v
        rw [Nat.cast_zero, Complex.zero_cpow]
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      rw [this]; exact continuous_const
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hn0))
  have hsum : Summable fun n : ℕ => ‖LSeries.term a ((1 - σ - c : ℝ) : ℂ) n‖ :=
    ((h.series _ (by simp; linarith)).LSeriesSummable).norm
  unfold MBint
  have hint : ∀ v : ℝ, g (σ + (c + v * I)) * MX f X (c + v * I) = ∑' n, F n v := by
    intro v
    have hx : ((σ : ℂ) + (c + v * I)).re < 0 := by rw [hline]; exact hσ
    rw [fe_left h (by linarith [hx]), conj_series h hx, mul_comm (Hfac A _), mul_assoc,
      ← tsum_mul_right]
    congr 1
    funext n
    simp only [F]
    ring
  simp_rw [hint]
  rw [← integral_tsum_of_summable_integral_norm]
  · congr 1
    funext n
    simp only [F]
    rw [integral_const_mul]
  · intro n
    refine (hHMi.const_mul ‖LSeries.term a ((1 - σ - c : ℝ) : ℂ) n‖).mono'
      (hcont n).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [hFn]
  · simp_rw [hFn, integral_const_mul]
    exact hsum.mul_right _

theorem norm_bpow (A : Archimedean) (sg x₀ v : ℝ) :
    ‖Bpow A sg (x₀ + v * I)‖ = Real.exp (x₀ * Real.log (A.degree ^ A.degree / (beta A * A.Q ^ 2)) -
      sg * π * A.degree / 2 * v) := by
  unfold Bpow
  rw [Complex.norm_exp]
  congr 1
  simp
  ring

theorem gamma_bpow_poly (A : Archimedean) (hd : 0 < A.degree) {sg : ℝ} (hsg : |sg| ≤ 1) (α : ℂ)
    {x₀ : ℝ} (hu : 0 < α.re - A.degree * x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ v : ℝ,
      ‖Bpow A sg (x₀ + v * I) * Complex.Gamma (α - A.degree * (x₀ + v * I))‖ ≤
        C * (1 + |v|) ^ k := by
  set d := A.degree
  set u := α.re - d * x₀
  set L := Real.log (d ^ d / (beta A * A.Q ^ 2))
  have hz : ∀ v : ℝ, α - d * (x₀ + v * I) = Selberg.line u (α.im - d * v) := by
    intro v
    apply Complex.ext <;> simp [Selberg.line, u]
  obtain ⟨CG, hCG, hG⟩ := Selberg.DegreeOne.gamma_vertical_bound (a := u) (b := u)
    (by linarith) le_rfl
  have hcont : ContinuousOn (fun t : ℝ => Complex.Gamma (Selberg.line u t)) (Icc (-1) 1) := by
    intro t _
    refine ((Complex.differentiableAt_Gamma _ fun m hm => ?_).continuousAt.comp
      (by unfold Selberg.line; fun_prop)).continuousWithinAt
    have := congrArg Complex.re hm
    simp [Selberg.line] at this
    linarith [show (0:ℝ) ≤ m by positivity]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set k := ⌈u⌉₊
  set D := |α.im| + d + 1
  have hD : 1 ≤ D := by have := abs_nonneg α.im; unfold D; linarith
  set C₁ := CG * D ^ k * Real.exp (x₀ * L + π * |α.im| / 2)
  set C₂ := max M₀ 0 * Real.exp (x₀ * L + π * (|α.im| + 1) / 2)
  refine ⟨max C₁ C₂, le_max_of_le_right (by positivity), k, fun v => ?_⟩
  have hbp : ‖Bpow A sg (x₀ + v * I)‖ ≤ Real.exp (x₀ * L + π * d / 2 * |v|) := by
    rw [norm_bpow]
    refine Real.exp_le_exp.mpr ?_
    have : -(sg * π * d / 2 * v) ≤ π * d / 2 * |v| := by
      have h1 : |sg * v| ≤ |v| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg v) hsg
      have h2 : -(sg * v) ≤ |v| := (neg_le_abs _).trans h1
      have hp : 0 ≤ π * d / 2 := by positivity
      nlinarith
    unfold L d at *
    linarith
  have h1v : (1 : ℝ) ≤ (1 + |v|) ^ k := one_le_pow₀ (by linarith [abs_nonneg v])
  rw [norm_mul, hz]
  set t := α.im - d * v
  rcases le_or_gt 1 |t| with ht | ht
  · have hg := hG u t le_rfl le_rfl ht
    have hpow : |t| ^ (u - 1 / 2) ≤ D ^ k * (1 + |v|) ^ k := by
      calc |t| ^ (u - 1 / 2) ≤ |t| ^ (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht (by
              have := Nat.le_ceil u; linarith)
        _ = |t| ^ k := Real.rpow_natCast _ _
        _ ≤ (D * (1 + |v|)) ^ k := by
            gcongr
            unfold t D
            calc |α.im - d * v| ≤ |α.im| + d * |v| := by
                  rw [show α.im - d * v = α.im + (-(d * v)) by ring]
                  refine (abs_add_le _ _).trans ?_
                  rw [abs_neg, abs_mul, abs_of_pos hd]
              _ ≤ (|α.im| + d + 1) * (1 + |v|) := by
                  nlinarith [abs_nonneg α.im, abs_nonneg v, hd]
        _ = D ^ k * (1 + |v|) ^ k := mul_pow _ _ _
    have hexp : Real.exp (x₀ * L + π * d / 2 * |v|) * Real.exp (-(π * |t| / 2)) ≤
        Real.exp (x₀ * L + π * |α.im| / 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : d * |v| - |α.im| ≤ |t| := by
        unfold t
        have := abs_sub_abs_le_abs_sub (d * v) α.im
        rw [abs_mul, abs_of_pos hd, abs_sub_comm] at this
        linarith
      nlinarith [Real.pi_pos]
    calc ‖Bpow A sg (x₀ + v * I)‖ * ‖Complex.Gamma (Selberg.line u t)‖
        ≤ Real.exp (x₀ * L + π * d / 2 * |v|) *
            (CG * |t| ^ (u - 1 / 2) * Real.exp (-(π * |t| / 2))) := by
          gcongr
      _ = CG * |t| ^ (u - 1 / 2) *
            (Real.exp (x₀ * L + π * d / 2 * |v|) * Real.exp (-(π * |t| / 2))) := by ring
      _ ≤ CG * (D ^ k * (1 + |v|) ^ k) * Real.exp (x₀ * L + π * |α.im| / 2) := by
          gcongr
      _ = C₁ * (1 + |v|) ^ k := by unfold C₁; ring
      _ ≤ max C₁ C₂ * (1 + |v|) ^ k := by gcongr; exact le_max_left _ _
  · have hg : ‖Complex.Gamma (Selberg.line u t)‖ ≤ max M₀ 0 :=
      (hM₀ t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).trans (le_max_left _ _)
    have hv : π * d / 2 * |v| ≤ π * (|α.im| + 1) / 2 := by
      have : d * |v| ≤ |α.im| + 1 := by
        unfold t at ht
        have := abs_sub_abs_le_abs_sub (d * v) α.im
        rw [abs_mul, abs_of_pos hd, abs_sub_comm] at this
        linarith
      nlinarith [Real.pi_pos]
    calc ‖Bpow A sg (x₀ + v * I)‖ * ‖Complex.Gamma (Selberg.line u t)‖
        ≤ Real.exp (x₀ * L + π * (|α.im| + 1) / 2) * max M₀ 0 := by
          gcongr
          exact hbp.trans (Real.exp_le_exp.mpr (by linarith))
      _ = C₂ * 1 := by unfold C₂; ring
      _ ≤ max C₁ C₂ * (1 + |v|) ^ k := by gcongr; exact le_max_right _ _

def alphaL (A : Archimedean) (ℓ : ℕ) : ℂ := (A.degree + 1) / 2 - I * theta A - ℓ

def mainK (A : Archimedean) (cp cm : Fin 2 → ℂ) (x : ℂ) : ℂ :=
  ∑ ℓ : Fin 2, (cp ℓ * Bpow A (-1) x + cm ℓ * Bpow A 1 x) *
    Complex.Gamma (alphaL A ℓ - A.degree * x)

def Tm (A : Archimedean) (f : Phase) (X c σ sg : ℝ) (ℓ n : ℕ) : ℂ :=
  ∫ v : ℝ, Bpow A sg (σ + (c + v * I)) * Complex.Gamma (alphaL A ℓ - A.degree * (σ + (c + v * I))) *
    (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) * MX f X (c + v * I)

def Rm (A : Archimedean) (cp cm : Fin 2 → ℂ) (f : Phase) (X c σ : ℝ) (n : ℕ) : ℂ :=
  ∫ v : ℝ, (Hfac A (σ + (c + v * I)) - mainK A cp cm (σ + (c + v * I))) *
    (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) * MX f X (c + v * I)

theorem natCast_cpow_line_continuous (n : ℕ) (σ c : ℝ) (hσc : σ + c < 1) :
    Continuous fun v : ℝ => (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have : (fun v : ℝ => ((0 : ℕ) : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1)) = fun _ => 0 := by
      funext v
      rw [Nat.cast_zero, Complex.zero_cpow]
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    rw [this]; exact continuous_const
  · exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hn0))

theorem norm_natCast_cpow_line_le (n : ℕ) {σ c : ℝ} (hσc : σ + c < 1) (v : ℝ) :
    ‖(n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1)‖ ≤ (n : ℝ) ^ (σ + c - 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Nat.cast_zero, Nat.cast_zero, Complex.zero_cpow, Real.zero_rpow (by linarith)]
    · simp
    · intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
  · rw [norm_natCast_cpow_line n σ c v hn0]

theorem line_term_integrable {d₀ : ℝ} {f : Phase} (hf : f.Good d₀) {X : ℝ} (hX : 0 < X) {c : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) {σ : ℝ} (hσc : σ + c < 1) (n : ℕ) {F : ℝ → ℂ}
    (hF : Continuous F) {C : ℝ} {k : ℕ} (hFb : ∀ v, ‖F v‖ ≤ C * (1 + |v|) ^ k) :
    Integrable fun v : ℝ => F v * (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) * MX f X (c + v * I) := by
  obtain ⟨CM, hCM⟩ := MX_decay hf hX hc hc'
  have hψ := psiX_pos hf hX
  refine (integrable_poly_exp k hψ (C * (n : ℝ) ^ (σ + c - 1) * CM)).mono'
    ((hF.mul (natCast_cpow_line_continuous n σ c hσc)).mul
      (MX_line_continuous hf hX hc hc')).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_mul, norm_mul]
  have hC : 0 ≤ C := le_trans (norm_nonneg _) ((hFb 0).trans_eq (by simp))
  calc ‖F v‖ * ‖(n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1)‖ * ‖MX f X (c + v * I)‖
      ≤ (C * (1 + |v|) ^ k) * (n : ℝ) ^ (σ + c - 1) * (CM * Real.exp (-(psiX f X * |v|))) := by
        have hCk : 0 ≤ C * (1 + |v|) ^ k := by positivity
        have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ (σ + c - 1) := Real.rpow_nonneg (Nat.cast_nonneg n) _
        exact mul_le_mul (mul_le_mul (hFb v) (norm_natCast_cpow_line_le n hσc v) (norm_nonneg _)
          hCk) (hCM v) (norm_nonneg _) (mul_nonneg hCk hn0)
    _ = C * (n : ℝ) ^ (σ + c - 1) * CM * ((1 + |v|) ^ k * Real.exp (-(psiX f X * |v|))) := by ring

theorem bpow_gamma_continuous (A : Archimedean) (sg : ℝ) (ℓ : ℕ) {σ c : ℝ}
    (hα : 0 < (alphaL A ℓ).re - A.degree * (σ + c)) :
    Continuous fun v : ℝ => Bpow A sg (σ + (c + v * I)) *
      Complex.Gamma (alphaL A ℓ - A.degree * (σ + (c + v * I))) := by
  refine Continuous.mul (by unfold Bpow; fun_prop) ?_
  have := gamma_line_continuous (d := A.degree) (σ := σ) (c := c) (α := alphaL A ℓ) (by linarith)
  exact this

theorem alphaL_re (A : Archimedean) (ℓ : ℕ) : (alphaL A ℓ).re = (A.degree + 1) / 2 - ℓ := by
  unfold alphaL; simp

theorem voronoi_split {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) (hd : 0 < A.degree) {f : Phase} {d₀ : ℝ} (hf : f.Good d₀) {X : ℝ} (hX : 0 < X)
    {c σ : ℝ} (hc : -f.lowexp < c) (hc' : c < 0) (hσc : σ + c < 0)
    (hα : 0 < (A.degree + 1) / 2 - 1 - A.degree * (σ + c)) (cp cm : Fin 2 → ℂ) :
    FX a f X σ - g σ = (1 / (2 * π)) * ∑' n : ℕ, conj (a n) *
      (∑ ℓ : Fin 2, (cp ℓ * Tm A f X c σ (-1) ℓ n + cm ℓ * Tm A f X c σ 1 ℓ n) +
        Rm A cp cm f X c σ n) := by
  rw [FX_identity h ha hf hX hc hc' (σ : ℂ), MB_voronoi h hf hX hc hc' hσc]
  congr 2
  funext n
  congr 1
  have hσ1 : σ + c < 1 := by linarith
  have hαℓ : ∀ ℓ : Fin 2, 0 < (alphaL A ℓ).re - A.degree * (σ + c) := by
    intro ℓ
    rw [alphaL_re]
    have : (ℓ : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp ℓ.isLt
    linarith
  have hT : ∀ (sg : ℝ), |sg| ≤ 1 → ∀ ℓ : Fin 2, Integrable fun v : ℝ =>
      Bpow A sg (σ + (c + v * I)) * Complex.Gamma (alphaL A ℓ - A.degree * (σ + (c + v * I))) *
        (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) * MX f X (c + v * I) := by
    intro sg hsg ℓ
    obtain ⟨C, hC, k, hb⟩ := gamma_bpow_poly A hd hsg (alphaL A ℓ) (x₀ := σ + c) (hαℓ ℓ)
    refine (line_term_integrable hf hX hc hc' hσ1 n (bpow_gamma_continuous A sg ℓ (hαℓ ℓ))
      (C := C) (k := k) fun v => ?_)
    have := hb v
    rwa [show ((σ + c : ℝ) : ℂ) + v * I = (σ : ℂ) + (c + v * I) by push_cast; ring] at this
  have hH : Integrable fun v : ℝ => Hfac A (σ + (c + v * I)) *
      (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) * MX f X (c + v * I) := by
    obtain ⟨CH, hCH, k, hHb⟩ := hfac_poly A (l := σ + c) (r := σ + c) hσ1
    have hline : ∀ v : ℝ, ((σ : ℂ) + (c + v * I)).re = σ + c := fun v => by simp
    have hHc : Continuous fun v : ℝ => Hfac A (σ + (c + v * I)) := by
      rw [continuous_iff_continuousAt]
      intro v
      exact (hfac_differentiableAt A (by rw [hline]; linarith)).continuousAt.comp
        (f := fun v : ℝ => (σ : ℂ) + (c + v * I)) (by fun_prop)
    refine line_term_integrable hf hX hc hc' hσ1 n hHc (C := CH) (k := k) fun v => ?_
    have := hHb (σ + (c + v * I)) (by rw [hline]) (by rw [hline])
    simpa using this
  have hmain : ∫ v : ℝ, mainK A cp cm (σ + (c + v * I)) * (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) *
      MX f X (c + v * I) =
      ∑ ℓ : Fin 2, (cp ℓ * Tm A f X c σ (-1) ℓ n + cm ℓ * Tm A f X c σ 1 ℓ n) := by
    unfold mainK Tm
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun ℓ _ => ?_]
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp_rw [add_mul]
      rw [integral_add, ← integral_const_mul, ← integral_const_mul]
      · congr 1 <;> · congr 1; funext v; ring
      · exact ((hT (-1) (by norm_num) ℓ).const_mul (cp ℓ)).congr
          (Eventually.of_forall fun v => by ring)
      · exact ((hT 1 (by norm_num) ℓ).const_mul (cm ℓ)).congr
          (Eventually.of_forall fun v => by ring)
    · simp_rw [add_mul]
      exact (((hT (-1) (by norm_num) ℓ).const_mul (cp ℓ)).congr
          (Eventually.of_forall fun v => by ring)).add
        (((hT 1 (by norm_num) ℓ).const_mul (cm ℓ)).congr (Eventually.of_forall fun v => by ring))
  have hmainI : Integrable fun v : ℝ => mainK A cp cm (σ + (c + v * I)) *
      (n : ℂ) ^ ((σ : ℂ) + (c + v * I) - 1) * MX f X (c + v * I) := by
    unfold mainK
    simp_rw [Finset.sum_mul]
    refine integrable_finsetSum _ fun ℓ _ => ?_
    simp_rw [add_mul]
    exact (((hT (-1) (by norm_num) ℓ).const_mul (cp ℓ)).congr
        (Eventually.of_forall fun v => by ring)).add
      (((hT 1 (by norm_num) ℓ).const_mul (cm ℓ)).congr (Eventually.of_forall fun v => by ring))
  rw [← hmain]
  unfold Rm
  rw [← integral_add hmainI ((hH.sub hmainI).congr (Eventually.of_forall fun v => by
    simp only [Pi.sub_apply]; ring))]
  congr 1
  funext v
  ring

end Selberg.GapTwo
