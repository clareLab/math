module

public import SelbergOrthogonality.Recovery.Basic
public import SelbergOrthogonality.Recovery.Trigamma

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ComplexConjugate

namespace Selberg

def twistLogDeriv (d L e : ℕ) (s : ℂ) : ℂ :=
  (∑ j : Fin (d / 2), (Complex.digamma (s + (twistDiscreteShift d L j : ℂ)) -
    (Real.log (2 * Real.pi) : ℂ))) +
    ((d % 2 : ℕ) : ℂ) * (Complex.digamma ((s + e) / 2) / 2 - (Real.log Real.pi : ℂ) / 2)

def twistLogDeriv2 (d L e : ℕ) (s : ℂ) : ℂ :=
  (∑ j : Fin (d / 2), trigammaSeries (s + (twistDiscreteShift d L j : ℂ))) +
    ((d % 2 : ℕ) : ℂ) * (trigammaSeries ((s + e) / 2) / 4)

def gammaPhase (d L e : ℕ) (s : ℂ) : ℂ := twistLogDeriv d L e s + twistLogDeriv d L e (1 - s)

def gammaPhase2 (d L e : ℕ) (s : ℂ) : ℂ := twistLogDeriv2 d L e s - twistLogDeriv2 d L e (1 - s)

theorem slitPlane_add_real {s : ℂ} (hs : s ∈ Complex.slitPlane) {μ : ℝ} (hμ : 0 ≤ μ) :
    s + (μ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hs ⊢
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  rcases hs with h | h
  · left; linarith
  · right; exact h

theorem slitPlane_add_nat_half {s : ℂ} (hs : s ∈ Complex.slitPlane) (e : ℕ) :
    (s + e) / 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hs ⊢
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re, Complex.div_ofNat_im,
    Complex.add_im, Complex.natCast_im, add_zero]
  rcases hs with h | h
  · left; have := (e.cast_nonneg : (0 : ℝ) ≤ e); linarith
  · right; intro h'; apply h; linarith

theorem Gammaℂ_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.Gammaℂ
      ((Complex.digamma z - (Real.log (2 * Real.pi) : ℂ)) * Complex.Gammaℂ z) z := by
  have hG := Gamma_hasDerivAt_digamma hz
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    exact_mod_cast this.ne'
  have hc : HasDerivAt (fun w : ℂ => (2 * (Real.pi : ℂ)) ^ (-w))
      ((2 * (Real.pi : ℂ)) ^ (-z) * Complex.log (2 * Real.pi) * (-1)) z :=
    (hasDerivAt_id z).neg.const_cpow (Or.inl h2π)
  have h := (hc.const_mul 2).mul hG
  have e : Complex.Gammaℂ = fun w => 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w :=
    funext Complex.Gammaℂ_def
  rw [e]
  convert h using 1
  have hl : (Real.log (2 * Real.pi) : ℂ) = Complex.log (2 * Real.pi) := by
    rw [Complex.ofReal_log (by positivity)]
    push_cast
    rfl
  rw [hl]
  ring

theorem Gammaℝ_hasDerivAt {z : ℂ} (hz : z / 2 ∈ Complex.slitPlane) :
    HasDerivAt Complex.Gammaℝ
      ((Complex.digamma (z / 2) / 2 - (Real.log Real.pi : ℂ) / 2) * Complex.Gammaℝ z) z := by
  have hG : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2))
      (Complex.digamma (z / 2) * Complex.Gamma (z / 2) * (1 / 2)) z :=
    (Gamma_hasDerivAt_digamma hz).comp z ((hasDerivAt_id z).div_const 2)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hc : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2))
      ((Real.pi : ℂ) ^ (-z / 2) * Complex.log Real.pi * (-1 / 2)) z := by
    have h1 : HasDerivAt (fun w : ℂ => -w / 2) (-1 / 2) z := by
      simpa using (hasDerivAt_id z).neg.div_const 2
    exact h1.const_cpow (Or.inl hπ)
  have h := hc.mul hG
  have e : Complex.Gammaℝ = fun w => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
    funext Complex.Gammaℝ_def
  rw [e]
  convert h using 1
  rw [← Complex.ofReal_log Real.pi_pos.le]
  ring

theorem hasDerivAt_prod_logDeriv {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ → ℂ)
    (a : ι → ℂ) {z : ℂ} (h : ∀ i ∈ s, HasDerivAt (f i) (a i * f i z) z) :
    HasDerivAt (fun w => ∏ i ∈ s, f i w) ((∑ i ∈ s, a i) * ∏ i ∈ s, f i z) z := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const z (1 : ℂ)
  | insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hm := hi'.mul hs
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert hm using 1
    ring

theorem Gammaℂ_ne_zero' {z : ℂ} (hz : z ∈ Complex.slitPlane) : Complex.Gammaℂ z ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    exact_mod_cast this.ne'
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2π)))
    (Complex.Gamma_ne_zero (slitPlane_ne_neg_nat hz))

theorem Gammaℝ_ne_zero' {z : ℂ} (hz : z / 2 ∈ Complex.slitPlane) : Complex.Gammaℝ z ≠ 0 := by
  rw [Complex.Gammaℝ_def]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hπ))
    (Complex.Gamma_ne_zero (slitPlane_ne_neg_nat hz))

theorem twistGamma_ne_zero' (d L e : ℕ) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    twistGamma d L e s ≠ 0 := by
  unfold twistGamma
  apply mul_ne_zero
  · exact pow_ne_zero _ (Gammaℝ_ne_zero' (slitPlane_add_nat_half hs e))
  · rw [Finset.prod_ne_zero_iff]
    intro j _
    exact Gammaℂ_ne_zero' (slitPlane_add_real hs (twistDiscreteShift_nonneg d L j))

theorem twistGamma_hasDerivAt (d L e : ℕ) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    HasDerivAt (twistGamma d L e) (twistLogDeriv d L e s * twistGamma d L e s) s := by
  have hR : HasDerivAt (fun w : ℂ => Complex.Gammaℝ (w + e))
      ((Complex.digamma ((s + e) / 2) / 2 - (Real.log Real.pi : ℂ) / 2) *
        Complex.Gammaℝ (s + e)) s :=
    HasDerivAt.comp_add_const s (e : ℂ) (Gammaℝ_hasDerivAt (slitPlane_add_nat_half hs e))
  have hRp : HasDerivAt (fun w : ℂ => Complex.Gammaℝ (w + e) ^ (d % 2))
      (((d % 2 : ℕ) : ℂ) * (Complex.digamma ((s + e) / 2) / 2 - (Real.log Real.pi : ℂ) / 2) *
        Complex.Gammaℝ (s + e) ^ (d % 2)) s := by
    have h := hR.pow (d % 2)
    convert h using 1
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h0
    · simp [h0]
    · simp [h0]
  have hP : HasDerivAt (fun w : ℂ => ∏ j : Fin (d / 2), Complex.Gammaℂ (w + (twistDiscreteShift d L j : ℂ)))
      ((∑ j : Fin (d / 2), (Complex.digamma (s + (twistDiscreteShift d L j : ℂ)) -
        (Real.log (2 * Real.pi) : ℂ))) *
        ∏ j : Fin (d / 2), Complex.Gammaℂ (s + (twistDiscreteShift d L j : ℂ))) s := by
    apply hasDerivAt_prod_logDeriv
    intro j _
    exact HasDerivAt.comp_add_const s _
      (Gammaℂ_hasDerivAt (slitPlane_add_real hs (twistDiscreteShift_nonneg d L j)))
  have h := hRp.mul hP
  have e1 : twistGamma d L e = fun w => Complex.Gammaℝ (w + e) ^ (d % 2) *
      ∏ j : Fin (d / 2), Complex.Gammaℂ (w + (twistDiscreteShift d L j : ℂ)) := rfl
  rw [e1]
  convert h using 1
  unfold twistLogDeriv
  ring

theorem gammaQuot_hasDerivAt (d L e : ℕ) {s : ℂ} (hs : s ∈ Complex.slitPlane)
    (hs' : 1 - s ∈ Complex.slitPlane) :
    HasDerivAt (gammaQuot d L e) (gammaPhase d L e s * gammaQuot d L e s) s := by
  have h1 := twistGamma_hasDerivAt d L e hs
  have h2 : HasDerivAt (fun w => twistGamma d L e (1 - w))
      (-(twistLogDeriv d L e (1 - s) * twistGamma d L e (1 - s))) s :=
    HasDerivAt.comp_const_sub 1 s (twistGamma_hasDerivAt d L e hs')
  have hne := twistGamma_ne_zero' d L e hs'
  have h := h1.div h2 hne
  have e1 : gammaQuot d L e = fun w => twistGamma d L e w / twistGamma d L e (1 - w) := rfl
  rw [e1]
  convert h using 1
  unfold gammaPhase
  field_simp
  ring

theorem twistLogDeriv_hasDerivAt (d L e : ℕ) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    HasDerivAt (twistLogDeriv d L e) (twistLogDeriv2 d L e s) s := by
  have hS : HasDerivAt (fun w : ℂ => ∑ j : Fin (d / 2),
      (Complex.digamma (w + (twistDiscreteShift d L j : ℂ)) - (Real.log (2 * Real.pi) : ℂ)))
      (∑ j : Fin (d / 2), trigammaSeries (s + (twistDiscreteShift d L j : ℂ))) s := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (HasDerivAt.comp_add_const s _
      (hasDerivAt_digamma (slitPlane_add_real hs (twistDiscreteShift_nonneg d L j)))).sub_const _
  have hD : HasDerivAt (fun w : ℂ => Complex.digamma ((w + e) / 2) / 2 - (Real.log Real.pi : ℂ) / 2)
      (trigammaSeries ((s + e) / 2) / 4) s := by
    have h1 : HasDerivAt (fun w : ℂ => (w + e) / 2) (1 / 2) s := by
      simpa using ((hasDerivAt_id s).add_const (e : ℂ)).div_const 2
    have h2 : HasDerivAt (fun w : ℂ => Complex.digamma ((w + e) / 2))
        (trigammaSeries ((s + e) / 2) * (1 / 2)) s :=
      (hasDerivAt_digamma (slitPlane_add_nat_half hs e)).comp s h1
    convert (h2.div_const 2).sub_const ((Real.log Real.pi : ℂ) / 2) using 1
    ring
  have h := hS.add (hD.const_mul ((d % 2 : ℕ) : ℂ))
  exact h

theorem gammaPhase_hasDerivAt (d L e : ℕ) {s : ℂ} (hs : s ∈ Complex.slitPlane)
    (hs' : 1 - s ∈ Complex.slitPlane) :
    HasDerivAt (gammaPhase d L e) (gammaPhase2 d L e s) s := by
  have h1 := twistLogDeriv_hasDerivAt d L e hs
  have h2 : HasDerivAt (fun w => twistLogDeriv d L e (1 - w)) (-twistLogDeriv2 d L e (1 - s)) s :=
    HasDerivAt.comp_const_sub 1 s (twistLogDeriv_hasDerivAt d L e hs')
  have h := h1.add h2
  have e1 : gammaPhase d L e = fun w => twistLogDeriv d L e w + twistLogDeriv d L e (1 - w) := rfl
  rw [e1]
  convert h using 1
  unfold gammaPhase2
  ring

theorem twistLogDeriv_conj (d L e : ℕ) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    twistLogDeriv d L e (conj s) = conj (twistLogDeriv d L e s) := by
  unfold twistLogDeriv
  simp only [map_add, map_sum, map_sub, map_mul, map_div₀, map_natCast, Complex.conj_ofReal,
    map_ofNat]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← digamma_conj (slitPlane_add_real hs (twistDiscreteShift_nonneg d L j))]
    simp
  · rw [← digamma_conj (slitPlane_add_nat_half hs e)]
    have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    simp [h2]

theorem twistLogDeriv2_conj (d L e : ℕ) (s : ℂ) :
    twistLogDeriv2 d L e (conj s) = conj (twistLogDeriv2 d L e s) := by
  unfold twistLogDeriv2
  simp only [map_add, map_sum, map_mul, map_div₀, map_natCast, map_ofNat]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← trigammaSeries_conj]
    simp
  · rw [← trigammaSeries_conj]
    have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    simp [h2]

def trigammaBound (c : ℝ) : ℝ := ∑' n : ℕ, ((c + n) ^ 2)⁻¹

theorem trigammaBound_nonneg (c : ℝ) : 0 ≤ trigammaBound c :=
  tsum_nonneg (fun n => by positivity)

theorem card_half_le (d : ℕ) : ((d / 2 : ℕ) : ℝ) ≤ d := by
  exact_mod_cast Nat.div_le_self d 2

theorem mod_two_le_one (d : ℕ) : ((d % 2 : ℕ) : ℝ) ≤ 1 := by
  have : d % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt d two_pos)
  exact_mod_cast this

theorem twistLogDeriv2_norm_le_sum (d L e : ℕ) (s : ℂ) :
    ‖twistLogDeriv2 d L e s‖ ≤ (∑ j : Fin (d / 2), ‖trigammaSeries (s + (twistDiscreteShift d L j : ℂ))‖) +
      ‖trigammaSeries ((s + e) / 2)‖ / 4 := by
  unfold twistLogDeriv2
  refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
  rw [norm_mul, norm_div, Complex.norm_natCast]
  have h1 := mod_two_le_one d
  have h2 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h2]
  have h3 : 0 ≤ ‖trigammaSeries ((s + e) / 2)‖ / 4 := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) (d % 2)]

theorem twistLogDeriv2_norm_le_im (d L e : ℕ) {s : ℂ} (hs : 1 / 8 ≤ |s.im|) :
    ‖twistLogDeriv2 d L e s‖ ≤ 600 * (d + 1) / |s.im| := by
  have hb : 0 < |s.im| := by linarith
  refine (twistLogDeriv2_norm_le_sum d L e s).trans ?_
  have h1 : ∀ j : Fin (d / 2), ‖trigammaSeries (s + (twistDiscreteShift d L j : ℂ))‖ ≤ 600 / |s.im| := by
    intro j
    have := trigammaSeries_norm_le_of_one_le_im (z := s + (twistDiscreteShift d L j : ℂ))
      (by simp; linarith)
    simpa using this
  have h2 : ‖trigammaSeries ((s + e) / 2)‖ ≤ 600 / (|s.im| / 2) := by
    have h := trigammaSeries_norm_le_of_one_le_im (z := (s + e) / 2)
      (by simp [abs_div]; linarith)
    simpa [abs_div] using h
  have hsum : (∑ j : Fin (d / 2), ‖trigammaSeries (s + (twistDiscreteShift d L j : ℂ))‖) ≤
      (d / 2 : ℕ) * (600 / |s.im|) := by
    refine (Finset.sum_le_sum (fun j _ => h1 j)).trans (le_of_eq ?_)
    simp
  have hc := card_half_le d
  have e2 : 600 / (|s.im| / 2) / 4 = 300 / |s.im| := by field_simp; norm_num
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc (∑ j : Fin (d / 2), ‖trigammaSeries (s + (twistDiscreteShift d L j : ℂ))‖) +
        ‖trigammaSeries ((s + e) / 2)‖ / 4
      ≤ (d / 2 : ℕ) * (600 / |s.im|) + 600 / (|s.im| / 2) / 4 := by
        gcongr
    _ = ((d / 2 : ℕ) * 600 + 300) / |s.im| := by rw [e2]; field_simp
    _ ≤ 600 * (d + 1) / |s.im| := by
        apply div_le_div_of_nonneg_right _ hb.le
        nlinarith

theorem twistLogDeriv2_norm_le_re (d L e : ℕ) {s : ℂ} {x0 : ℝ} (hx0 : 0 < x0) (hs : x0 ≤ s.re) :
    ‖twistLogDeriv2 d L e s‖ ≤ (d + 1) * trigammaBound (x0 / 2) := by
  refine (twistLogDeriv2_norm_le_sum d L e s).trans ?_
  have hx2 : 0 < x0 / 2 := half_pos hx0
  have h1 : ∀ j : Fin (d / 2), ‖trigammaSeries (s + (twistDiscreteShift d L j : ℂ))‖ ≤
      trigammaBound (x0 / 2) := by
    intro j
    apply trigammaSeries_norm_le hx2
    have := twistDiscreteShift_nonneg d L j
    simp
    linarith
  have h2 : ‖trigammaSeries ((s + e) / 2)‖ ≤ trigammaBound (x0 / 2) := by
    apply trigammaSeries_norm_le hx2
    have := (e.cast_nonneg : (0 : ℝ) ≤ e)
    simp
    linarith
  have hsum : (∑ j : Fin (d / 2), ‖trigammaSeries (s + (twistDiscreteShift d L j : ℂ))‖) ≤
      (d / 2 : ℕ) * trigammaBound (x0 / 2) := by
    refine (Finset.sum_le_sum (fun j _ => h1 j)).trans (le_of_eq ?_)
    simp
  have hc := card_half_le d
  have hB := trigammaBound_nonneg (x0 / 2)
  nlinarith

theorem twistLogDeriv2_norm_le (d : ℕ) {x0 : ℝ} (hx0 : 0 < x0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ L e : ℕ, ∀ s : ℂ, x0 ≤ s.re → ‖twistLogDeriv2 d L e s‖ ≤ C / (1 + |s.im|) := by
  refine ⟨(d + 1) * (1200 + 2 * trigammaBound (x0 / 2)), by
    have := trigammaBound_nonneg (x0 / 2); positivity, fun L e s hs => ?_⟩
  have hB := trigammaBound_nonneg (x0 / 2)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [le_div_iff₀ (by positivity)]
  by_cases him : 1 ≤ |s.im|
  · have h := twistLogDeriv2_norm_le_im d L e (s := s) (by linarith)
    have h' : ‖twistLogDeriv2 d L e s‖ * |s.im| ≤ 600 * (d + 1) := by
      rwa [le_div_iff₀ (by linarith)] at h
    have hn := norm_nonneg (twistLogDeriv2 d L e s)
    nlinarith
  · push Not at him
    have h := twistLogDeriv2_norm_le_re d L e hx0 hs
    have hn := norm_nonneg (twistLogDeriv2 d L e s)
    have ha := abs_nonneg s.im
    nlinarith

theorem gammaPhase_ball_bound (d L e : ℕ) {c : ℂ} {ρ M : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ w ∈ Metric.closedBall c ρ, w ∈ Complex.slitPlane ∧ 1 - w ∈ Complex.slitPlane ∧
      ‖gammaPhase2 d L e w‖ ≤ M) :
    ∀ w ∈ Metric.closedBall c ρ, ‖gammaPhase d L e w - gammaPhase d L e c‖ ≤ M * ρ := by
  intro w hw
  have hc : c ∈ Metric.closedBall c ρ := Metric.mem_closedBall_self hρ
  have hd : ∀ x ∈ Metric.closedBall c ρ, HasDerivWithinAt (gammaPhase d L e) (gammaPhase2 d L e x)
      (Metric.closedBall c ρ) x := fun x hx =>
    (gammaPhase_hasDerivAt d L e (h x hx).1 (h x hx).2.1).hasDerivWithinAt
  have := (convex_closedBall c ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun x hx => (h x hx).2.2) hc hw
  have hM : 0 ≤ M := (norm_nonneg _).trans (h c hc).2.2
  calc ‖gammaPhase d L e w - gammaPhase d L e c‖ ≤ M * ‖w - c‖ := this
    _ ≤ M * ρ := mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hM

theorem one_sub_line_eq_conj (σ y : ℝ) :
    1 - line σ y = conj (((1 - σ : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
  unfold line
  apply Complex.ext <;> simp

theorem gammaPhase_line_im_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L e : ℕ, ∀ y : ℝ,
    |(gammaPhase d L e (line constructionVarpi y)).im| ≤ C / (1 + |y|) := by
  have hϖ : (0 : ℝ) < constructionVarpi := by norm_num [constructionVarpi]
  obtain ⟨C, hC0, hC⟩ := twistLogDeriv2_norm_le d hϖ
  refine ⟨C, hC0, fun L e y => ?_⟩
  set w1 : ℂ := ((1 - constructionVarpi : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hw1 : w1 ∈ Complex.slitPlane := mem_slitPlane_of_re_pos (by simp [w1, constructionVarpi]; norm_num)
  have hχ : gammaPhase d L e (line constructionVarpi y) =
      twistLogDeriv d L e (line constructionVarpi y) + conj (twistLogDeriv d L e w1) := by
    unfold gammaPhase
    rw [one_sub_line_eq_conj, twistLogDeriv_conj d L e hw1]
  set φ : ℝ → ℂ := fun t => twistLogDeriv d L e ((t : ℂ) + (y : ℂ) * Complex.I)
  have hφ : ∀ t ∈ Icc constructionVarpi (1 - constructionVarpi), HasDerivWithinAt φ
      (twistLogDeriv2 d L e ((t : ℂ) + (y : ℂ) * Complex.I)) (Icc constructionVarpi (1 - constructionVarpi)) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hϖ ht.1
    have hmem : (t : ℂ) + (y : ℂ) * Complex.I ∈ Complex.slitPlane :=
      mem_slitPlane_of_re_pos (by simpa using ht0)
    have h1 : HasDerivAt (fun w : ℂ => twistLogDeriv d L e (w + (y : ℂ) * Complex.I))
        (twistLogDeriv2 d L e ((t : ℂ) + (y : ℂ) * Complex.I)) (t : ℂ) :=
      HasDerivAt.comp_add_const (t : ℂ) _ (twistLogDeriv_hasDerivAt d L e hmem)
    exact h1.comp_ofReal.hasDerivWithinAt
  have hbd : ∀ t ∈ Ico constructionVarpi (1 - constructionVarpi),
      ‖twistLogDeriv2 d L e ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / (1 + |y|) := by
    intro t ht
    have := hC L e ((t : ℂ) + (y : ℂ) * Complex.I) (by simpa using ht.1)
    simpa using this
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hφ hbd (1 - constructionVarpi)
    ⟨by norm_num [constructionVarpi], le_rfl⟩
  have hφ0 : φ constructionVarpi = twistLogDeriv d L e (line constructionVarpi y) := by simp [φ, line]
  have hφ1 : φ (1 - constructionVarpi) = twistLogDeriv d L e w1 := rfl
  rw [hφ0, hφ1] at hmv
  rw [hχ, Complex.add_im, Complex.conj_im]
  have h1 : |(twistLogDeriv d L e (line constructionVarpi y)).im - (twistLogDeriv d L e w1).im| ≤
      ‖twistLogDeriv d L e w1 - twistLogDeriv d L e (line constructionVarpi y)‖ := by
    rw [abs_sub_comm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have h2 : C / (1 + |y|) * (1 - constructionVarpi - constructionVarpi) ≤ C / (1 + |y|) := by
    have : 0 ≤ C / (1 + |y|) := by positivity
    nlinarith [show (1 : ℝ) - constructionVarpi - constructionVarpi ≤ 1 by norm_num [constructionVarpi]]
  rw [← sub_eq_add_neg]
  linarith

theorem twistDiscreteShift_ge_one {d L : ℕ} (hL : 1 ≤ L) (j : Fin (d / 2)) :
    1 ≤ twistDiscreteShift d L j := by
  unfold twistDiscreteShift twistDiscreteWeight
  have : (4 : ℝ) ≤ ((2 * L + 2 * (j.val + 1) + d % 2 : ℕ) : ℝ) := by
    have : 4 ≤ 2 * L + 2 * (j.val + 1) + d % 2 := by omega
    exact_mod_cast this
  linarith

theorem twistDiscreteShift_zero_le {d L : ℕ} (hd : 1 ≤ d / 2) :
    twistDiscreteShift d L ⟨0, hd⟩ ≤ L + 1 := by
  unfold twistDiscreteShift twistDiscreteWeight
  have h1 := mod_two_le_one d
  show (((2 * L + 2 * (0 + 1) + d % 2 : ℕ) : ℝ) - 1) / 2 ≤ L + 1
  push_cast
  linarith

theorem twistLogDeriv2_im_eq (d L e : ℕ) (w : ℂ) :
    (twistLogDeriv2 d L e w).im = (∑ j : Fin (d / 2), (trigammaSeries (w + (twistDiscreteShift d L j : ℂ))).im) +
      ((d % 2 : ℕ) : ℝ) * ((trigammaSeries ((w + e) / 2)).im / 4) := by
  unfold twistLogDeriv2
  simp [Complex.im_sum]

theorem twistLogDeriv2_neg_im_nonneg (d L e : ℕ) {w : ℂ} (hre : 0 < w.re) (him : 0 ≤ w.im) :
    0 ≤ -(twistLogDeriv2 d L e w).im := by
  rw [twistLogDeriv2_im_eq]
  have h1 : ∀ j : Fin (d / 2), (trigammaSeries (w + (twistDiscreteShift d L j : ℂ))).im ≤ 0 := by
    intro j
    apply trigammaSeries_im_nonpos
    · have := twistDiscreteShift_nonneg d L j; simp; linarith
    · simpa using him
  have h2 : (trigammaSeries ((w + e) / 2)).im ≤ 0 := by
    apply trigammaSeries_im_nonpos
    · have := (e.cast_nonneg : (0 : ℝ) ≤ e); simp; linarith
    · simp; linarith
  have h3 : (∑ j : Fin (d / 2), (trigammaSeries (w + (twistDiscreteShift d L j : ℂ))).im) ≤ 0 :=
    Finset.sum_nonpos (fun j _ => h1 j)
  have h4 : ((d % 2 : ℕ) : ℝ) * ((trigammaSeries ((w + e) / 2)).im / 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
  linarith

theorem twistLogDeriv2_neg_im_ge (d L e : ℕ) (hd : 1 ≤ d / 2) (hL : 1 ≤ L) {w : ℂ}
    (hre : 0 < w.re) (him : 0 < w.im) :
    w.im / (16 * (w.re + twistDiscreteShift d L ⟨0, hd⟩ + w.im) ^ 2) ≤
      -(twistLogDeriv2 d L e w).im := by
  rw [twistLogDeriv2_im_eq]
  set j0 : Fin (d / 2) := ⟨0, hd⟩
  have h1 : ∀ j : Fin (d / 2), (trigammaSeries (w + (twistDiscreteShift d L j : ℂ))).im ≤ 0 := by
    intro j
    apply trigammaSeries_im_nonpos
    · have := twistDiscreteShift_nonneg d L j; simp; linarith
    · simpa using him.le
  have h2 : (trigammaSeries ((w + e) / 2)).im ≤ 0 := by
    apply trigammaSeries_im_nonpos
    · have := (e.cast_nonneg : (0 : ℝ) ≤ e); simp; linarith
    · simp; linarith
  have h3 : (∑ j : Fin (d / 2), (trigammaSeries (w + (twistDiscreteShift d L j : ℂ))).im) ≤
      (trigammaSeries (w + (twistDiscreteShift d L j0 : ℂ))).im := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin (d / 2) =>
      -(trigammaSeries (w + (twistDiscreteShift d L j : ℂ))).im)
      (Finset.subset_univ {j0}) (fun j _ _ => by linarith [h1 j])
    simp only [Finset.sum_singleton, Finset.sum_neg_distrib] at this
    linarith
  have h4 : ((d % 2 : ℕ) : ℝ) * ((trigammaSeries ((w + e) / 2)).im / 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
  have h5 := trigammaSeries_neg_im_ge (z := w + (twistDiscreteShift d L j0 : ℂ))
    (by have := twistDiscreteShift_ge_one hL j0; simp; linarith) (by simpa using him)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero] at h5
  linarith

theorem gammaPhase2_line_neg_im_ge (d L e : ℕ) (hd : 1 ≤ d / 2) (hL : 1 ≤ L) {y : ℝ} (hy : 0 < y) :
    y / (16 * (constructionVarpi + twistDiscreteShift d L ⟨0, hd⟩ + y) ^ 2) ≤
      -(gammaPhase2 d L e (line constructionVarpi y)).im := by
  set w1 : ℂ := ((1 - constructionVarpi : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have h1 : gammaPhase2 d L e (line constructionVarpi y) =
      twistLogDeriv2 d L e (line constructionVarpi y) - conj (twistLogDeriv2 d L e w1) := by
    unfold gammaPhase2
    rw [one_sub_line_eq_conj, twistLogDeriv2_conj]
  rw [h1, Complex.sub_im, Complex.conj_im]
  have h2 := twistLogDeriv2_neg_im_ge d L e hd hL (w := line constructionVarpi y)
    (by simp [line, constructionVarpi]) (by simpa [line] using hy)
  have h3 := twistLogDeriv2_neg_im_nonneg d L e (w := w1) (by simp [w1, constructionVarpi]; norm_num)
    (by simp [w1]; linarith)
  simp only [line_re, line_im] at h2
  linarith

def twistLogMain (d L e : ℕ) (w : ℂ) : ℝ :=
  (∑ j : Fin (d / 2), (Real.log ‖w + (twistDiscreteShift d L j : ℂ)‖ - Real.log (2 * Real.pi))) +
    ((d % 2 : ℕ) : ℝ) * (Real.log ‖(w + e) / 2‖ / 2 - Real.log Real.pi / 2)

theorem twistLogDeriv_re_eq (d L e : ℕ) (w : ℂ) :
    (twistLogDeriv d L e w).re =
      (∑ j : Fin (d / 2), ((Complex.digamma (w + (twistDiscreteShift d L j : ℂ))).re -
        Real.log (2 * Real.pi))) +
      ((d % 2 : ℕ) : ℝ) * ((Complex.digamma ((w + e) / 2)).re / 2 - Real.log Real.pi / 2) := by
  unfold twistLogDeriv
  simp [Complex.re_sum]

theorem twistLogDeriv_re_near (d L e : ℕ) {w : ℂ} {x0 : ℝ} (hx0 : 0 < x0) (hw : x0 ≤ w.re) :
    |(twistLogDeriv d L e w).re - twistLogMain d L e w| ≤ (d + 1) * trigammaBound (x0 / 2) := by
  rw [twistLogDeriv_re_eq]
  unfold twistLogMain
  have hx2 : 0 < x0 / 2 := half_pos hx0
  set B := trigammaBound (x0 / 2)
  have hB : 0 ≤ B := trigammaBound_nonneg _
  have h1 : ∀ j : Fin (d / 2), |(Complex.digamma (w + (twistDiscreteShift d L j : ℂ))).re -
      Real.log ‖w + (twistDiscreteShift d L j : ℂ)‖| ≤ B := by
    intro j
    apply digamma_re_sub_log_le hx2
    have := twistDiscreteShift_nonneg d L j
    simp
    linarith
  have h2 : |(Complex.digamma ((w + e) / 2)).re - Real.log ‖(w + e) / 2‖| ≤ B := by
    apply digamma_re_sub_log_le hx2
    have := (e.cast_nonneg : (0 : ℝ) ≤ e)
    simp
    linarith
  have e1 : ((∑ j : Fin (d / 2), ((Complex.digamma (w + (twistDiscreteShift d L j : ℂ))).re -
        Real.log (2 * Real.pi))) +
      ((d % 2 : ℕ) : ℝ) * ((Complex.digamma ((w + e) / 2)).re / 2 - Real.log Real.pi / 2)) -
      ((∑ j : Fin (d / 2), (Real.log ‖w + (twistDiscreteShift d L j : ℂ)‖ - Real.log (2 * Real.pi))) +
        ((d % 2 : ℕ) : ℝ) * (Real.log ‖(w + e) / 2‖ / 2 - Real.log Real.pi / 2)) =
      (∑ j : Fin (d / 2), ((Complex.digamma (w + (twistDiscreteShift d L j : ℂ))).re -
        Real.log ‖w + (twistDiscreteShift d L j : ℂ)‖)) +
      ((d % 2 : ℕ) : ℝ) * (((Complex.digamma ((w + e) / 2)).re - Real.log ‖(w + e) / 2‖) / 2) := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [e1]
  have hs : |∑ j : Fin (d / 2), ((Complex.digamma (w + (twistDiscreteShift d L j : ℂ))).re -
      Real.log ‖w + (twistDiscreteShift d L j : ℂ)‖)| ≤ (d / 2 : ℕ) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _ => h1 j)).trans (le_of_eq ?_)
    simp
  have hδ : |((d % 2 : ℕ) : ℝ) * (((Complex.digamma ((w + e) / 2)).re - Real.log ‖(w + e) / 2‖) / 2)| ≤ B := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_two]
    have := mod_two_le_one d
    have h0 : 0 ≤ |(Complex.digamma ((w + e) / 2)).re - Real.log ‖(w + e) / 2‖| / 2 := by positivity
    nlinarith
  have hc := card_half_le d
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (d / 2 : ℕ) * B + B := add_le_add hs hδ
    _ ≤ (d + 1) * B := by nlinarith

theorem abs_log_sub_le {a b K : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ K * b) (h2 : b ≤ K * a) :
    |Real.log a - Real.log b| ≤ Real.log K := by
  have hK : 0 < K := by
    by_contra h
    push Not at h
    nlinarith
  rw [abs_le]
  constructor
  · have := Real.log_le_log hb h2
    rw [Real.log_mul hK.ne' ha.ne'] at this
    linarith
  · have := Real.log_le_log ha h1
    rw [Real.log_mul hK.ne' hb.ne'] at this
    linarith

theorem shift_log_near {a b μ T : ℝ} (hμ : 1 ≤ μ) (ha1 : μ ≤ a) (ha2 : a ≤ μ + 1) (hT : 0 ≤ T)
    (hb : |b| ≤ 4 * (1 + T)) (hb' : 1 + T ≤ 8 * |b| ∨ T = 0) :
    |Real.log ‖(a : ℂ) + b * Complex.I‖ - Real.log ‖(μ : ℂ) + (1 + T) * Complex.I‖| ≤
      Real.log 10000 := by
  set X := ‖(a : ℂ) + b * Complex.I‖
  set Y := ‖(μ : ℂ) + (1 + T) * Complex.I‖
  have hXa : |a| ≤ X := by simpa using Complex.abs_re_le_norm ((a : ℂ) + b * Complex.I)
  have hXb : |b| ≤ X := by simpa using Complex.abs_im_le_norm ((a : ℂ) + b * Complex.I)
  have hX : X ≤ |a| + |b| := by simpa using Complex.norm_le_abs_re_add_abs_im ((a : ℂ) + b * Complex.I)
  have hYa : |μ| ≤ Y := by simpa using Complex.abs_re_le_norm ((μ : ℂ) + (1 + T) * Complex.I)
  have hYb : |1 + T| ≤ Y := by
    have := Complex.abs_im_le_norm ((μ : ℂ) + (1 + T) * Complex.I)
    simpa using this
  have hY : Y ≤ |μ| + |1 + T| := by
    have := Complex.norm_le_abs_re_add_abs_im ((μ : ℂ) + (1 + T) * Complex.I)
    simpa using this
  have ha0 : 0 < a := by linarith
  rw [abs_of_pos ha0] at hXa hX
  rw [abs_of_pos (by linarith : (0 : ℝ) < μ)] at hYa hY
  rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + T)] at hYb hY
  apply abs_log_sub_le (by linarith) (by linarith)
  · nlinarith
  · rcases hb' with h | h
    · nlinarith
    · rw [h] at hY; nlinarith

theorem half_log_near {a b T : ℝ} (ha1 : 1 / 2000 ≤ a) (ha2 : a ≤ 1) (hT : 0 ≤ T)
    (hb : |b| ≤ 2 * (1 + T)) (hb' : 1 + T ≤ 16 * |b| ∨ T = 0) :
    |Real.log ‖(a : ℂ) + b * Complex.I‖ - Real.log (1 + T)| ≤ Real.log 10000 := by
  set X := ‖(a : ℂ) + b * Complex.I‖
  have hXa : |a| ≤ X := by simpa using Complex.abs_re_le_norm ((a : ℂ) + b * Complex.I)
  have hXb : |b| ≤ X := by simpa using Complex.abs_im_le_norm ((a : ℂ) + b * Complex.I)
  have hX : X ≤ |a| + |b| := by simpa using Complex.norm_le_abs_re_add_abs_im ((a : ℂ) + b * Complex.I)
  have ha0 : 0 < a := by linarith
  rw [abs_of_pos ha0] at hXa hX
  apply abs_log_sub_le (by linarith) (by linarith)
  · nlinarith
  · rcases hb' with h | h
    · nlinarith
    · rw [h]; nlinarith

theorem gammaPhase_re_near (d L e : ℕ) (hL : 1 ≤ L) (he : e ≤ 1) {T y : ℝ} (hT : 0 ≤ T)
    (hy : |y| ≤ 4 * (1 + T)) (hy' : 1 + T ≤ 8 * |y| ∨ T = 0) :
    |(gammaPhase d L e (line constructionVarpi y)).re -
      ((∑ j : Fin (d / 2), 2 * Real.log ‖(twistDiscreteShift d L j : ℂ) + (1 + T) * Complex.I‖) +
        ((d % 2 : ℕ) : ℝ) * Real.log (1 + T))| ≤
      2 * ((d + 1) * trigammaBound (constructionVarpi / 2)) +
        (d * (2 * Real.log 10000 + 2 * |Real.log (2 * Real.pi)|) +
          (Real.log 10000 + |Real.log Real.pi|)) := by
  have hϖ : (0 : ℝ) < constructionVarpi := by norm_num [constructionVarpi]
  set s := line constructionVarpi y
  have hA1 := twistLogDeriv_re_near d L e (w := s) hϖ (by simp [s])
  have hA2 := twistLogDeriv_re_near d L e (w := 1 - s) hϖ (by simp [s, constructionVarpi]; norm_num)
  have hre : (gammaPhase d L e s).re = (twistLogDeriv d L e s).re + (twistLogDeriv d L e (1 - s)).re := by
    unfold gammaPhase; rw [Complex.add_re]
  set P := Real.log (2 * Real.pi)
  set Q := Real.log Real.pi
  have hK : 0 ≤ Real.log 10000 := Real.log_nonneg (by norm_num)
  have he' : (e : ℝ) ≤ 1 := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hy'' : 1 + T ≤ 8 * |y| ∨ T = 0 := hy'
  have hE : ∀ j : Fin (d / 2),
      |(Real.log ‖s + (twistDiscreteShift d L j : ℂ)‖ - P) +
        (Real.log ‖1 - s + (twistDiscreteShift d L j : ℂ)‖ - P) -
        2 * Real.log ‖(twistDiscreteShift d L j : ℂ) + (1 + T) * Complex.I‖| ≤ 2 * Real.log 10000 + 2 * |P| := by
    intro j
    set μ := twistDiscreteShift d L j
    have hμ : 1 ≤ μ := twistDiscreteShift_ge_one hL j
    have hs1 : s + (μ : ℂ) = ((constructionVarpi + μ : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      simp only [s, line]; push_cast; ring
    have hs2 : 1 - s + (μ : ℂ) = ((1 - constructionVarpi + μ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
      simp only [s, line]; push_cast; ring
    have h1 := shift_log_near (a := constructionVarpi + μ) (b := y) hμ (by linarith)
      (by norm_num [constructionVarpi]; linarith) hT hy hy''
    have h2 := shift_log_near (a := 1 - constructionVarpi + μ) (b := -y) hμ (by norm_num [constructionVarpi])
      (by norm_num [constructionVarpi]; linarith) hT (by rwa [abs_neg]) (by rwa [abs_neg])
    rw [hs1, hs2]
    have hP := abs_nonneg P
    rw [abs_le] at h1 h2 ⊢
    have := neg_abs_le P
    have := le_abs_self P
    constructor <;> linarith
  have hF : |(Real.log ‖(s + e) / 2‖ / 2 - Q / 2) + (Real.log ‖(1 - s + e) / 2‖ / 2 - Q / 2) -
      Real.log (1 + T)| ≤ Real.log 10000 + |Q| := by
    have hs3 : (s + e) / 2 = (((constructionVarpi + e) / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I := by
      simp only [s, line]; push_cast; ring
    have hs4 : (1 - s + e) / 2 = (((1 - constructionVarpi + e) / 2 : ℝ) : ℂ) + ((-y / 2 : ℝ) : ℂ) * Complex.I := by
      simp only [s, line]; push_cast; ring
    have hb3 : |y / 2| ≤ 2 * (1 + T) := by rw [abs_div, abs_two]; linarith
    have hb4 : |-y / 2| ≤ 2 * (1 + T) := by rw [abs_div, abs_two, abs_neg]; linarith
    have hc3 : 1 + T ≤ 16 * |y / 2| ∨ T = 0 := by
      rw [abs_div, abs_two]; rcases hy'' with h | h
      · left; linarith
      · right; exact h
    have hc4 : 1 + T ≤ 16 * |-y / 2| ∨ T = 0 := by
      rw [abs_div, abs_two, abs_neg]; rcases hy'' with h | h
      · left; linarith
      · right; exact h
    have h1 := half_log_near (a := (constructionVarpi + e) / 2) (by norm_num [constructionVarpi]; linarith)
      (by norm_num [constructionVarpi]; linarith) hT hb3 hc3
    have h2 := half_log_near (a := (1 - constructionVarpi + e) / 2) (by norm_num [constructionVarpi]; linarith)
      (by norm_num [constructionVarpi]; linarith) hT hb4 hc4
    rw [hs3, hs4]
    rw [abs_le] at h1 h2 ⊢
    have := neg_abs_le Q
    have := le_abs_self Q
    constructor <;> linarith
  have hM : twistLogMain d L e s + twistLogMain d L e (1 - s) -
      ((∑ j : Fin (d / 2), 2 * Real.log ‖(twistDiscreteShift d L j : ℂ) + (1 + T) * Complex.I‖) +
        ((d % 2 : ℕ) : ℝ) * Real.log (1 + T)) =
      (∑ j : Fin (d / 2), ((Real.log ‖s + (twistDiscreteShift d L j : ℂ)‖ - P) +
        (Real.log ‖1 - s + (twistDiscreteShift d L j : ℂ)‖ - P) -
        2 * Real.log ‖(twistDiscreteShift d L j : ℂ) + (1 + T) * Complex.I‖)) +
      ((d % 2 : ℕ) : ℝ) * ((Real.log ‖(s + e) / 2‖ / 2 - Q / 2) +
        (Real.log ‖(1 - s + e) / 2‖ / 2 - Q / 2) - Real.log (1 + T)) := by
    unfold twistLogMain
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hS : |∑ j : Fin (d / 2), ((Real.log ‖s + (twistDiscreteShift d L j : ℂ)‖ - P) +
        (Real.log ‖1 - s + (twistDiscreteShift d L j : ℂ)‖ - P) -
        2 * Real.log ‖(twistDiscreteShift d L j : ℂ) + (1 + T) * Complex.I‖)| ≤
      d * (2 * Real.log 10000 + 2 * |P|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun j _ => hE j)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := card_half_le d
    have : 0 ≤ 2 * Real.log 10000 + 2 * |P| := by positivity
    nlinarith
  have hδ : |((d % 2 : ℕ) : ℝ) * ((Real.log ‖(s + e) / 2‖ / 2 - Q / 2) +
        (Real.log ‖(1 - s + e) / 2‖ / 2 - Q / 2) - Real.log (1 + T))| ≤ Real.log 10000 + |Q| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have := mod_two_le_one d
    have h0 := abs_nonneg ((Real.log ‖(s + e) / 2‖ / 2 - Q / 2) +
        (Real.log ‖(1 - s + e) / 2‖ / 2 - Q / 2) - Real.log (1 + T))
    nlinarith
  have hMb := (abs_add_le _ _).trans (add_le_add hS hδ)
  rw [← hM] at hMb
  rw [hre]
  rw [abs_le] at hA1 hA2 hMb ⊢
  constructor <;> linarith

end Selberg
