module

public import SelbergDefinitions.Reflection.Map
public import SelbergOrthogonality.Reflection.Setup

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Reflection

namespace GammaData

variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

lemma E_le_sq (i : ι) (t : ℝ) : Γ.E i t ≤ Γ.E i t * Γ.ℓ i t ^ 2 := by
  have h1 := Γ.ℓ_one i t
  have h0 := Γ.E_nonneg i t
  nlinarith [mul_nonneg h0 (by nlinarith : 0 ≤ Γ.ℓ i t ^ 2 - 1)]

lemma Eℓ_le_sq (i : ι) (t : ℝ) : Γ.E i t * Γ.ℓ i t ≤ Γ.E i t * Γ.ℓ i t ^ 2 := by
  have h1 := Γ.ℓ_one i t
  have h0 := Γ.E_nonneg i t
  nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ Γ.ℓ i t)) (by linarith : 0 ≤ Γ.ℓ i t - 1)]

lemma sum_bound {g : ι → ℝ → ℂ} {c : ℝ} (hg : ∀ ν, AEStronglyMeasurable (g ν))
    (hb : ∀ ν t, ‖g ν t‖ ≤ c * (Γ.E ν t * Γ.ℓ ν t ^ 2)) :
    (∀ ν, Integrable (g ν)) ∧ Summable (fun ν => ∫ t, ‖g ν t‖) ∧
      Summable (fun ν => ‖∫ t, g ν t‖) ∧ ‖∑' ν, ∫ t, g ν t‖ ≤ c * Γ.η := by
  have hi : ∀ ν, Integrable (g ν) := fun ν =>
    ((Γ.int ν).const_mul c).mono' (hg ν) (Eventually.of_forall (hb ν))
  have hle : ∀ ν, ∫ t, ‖g ν t‖ ≤ c * ∫ t, Γ.E ν t * Γ.ℓ ν t ^ 2 := by
    intro ν
    rw [← integral_const_mul]
    exact integral_mono (hi ν).norm ((Γ.int ν).const_mul c) (hb ν)
  have hs : Summable (fun ν => ∫ t, ‖g ν t‖) :=
    Summable.of_nonneg_of_le (fun ν => integral_nonneg (fun t => norm_nonneg _)) hle
      (Γ.summ.mul_left c)
  have hs' : Summable (fun ν => ‖∫ t, g ν t‖) :=
    Summable.of_nonneg_of_le (fun ν => norm_nonneg _)
      (fun ν => norm_integral_le_integral_norm _) hs
  refine ⟨hi, hs, hs', ?_⟩
  calc ‖∑' ν, ∫ t, g ν t‖ ≤ ∑' ν, ‖∫ t, g ν t‖ := norm_tsum_le_tsum_norm hs'
    _ ≤ ∑' ν, c * ∫ t, Γ.E ν t * Γ.ℓ ν t ^ 2 :=
        Summable.tsum_le_tsum (fun ν => (norm_integral_le_integral_norm _).trans (hle ν)) hs'
          (Γ.summ.mul_left c)
    _ = c * Γ.η := by rw [tsum_mul_left]; rfl

lemma sum_sub_bound {g g' : ι → ℝ → ℂ} {c c' c'' : ℝ} (hg : ∀ ν, AEStronglyMeasurable (g ν))
    (hg' : ∀ ν, AEStronglyMeasurable (g' ν))
    (hb : ∀ ν t, ‖g ν t‖ ≤ c * (Γ.E ν t * Γ.ℓ ν t ^ 2))
    (hb' : ∀ ν t, ‖g' ν t‖ ≤ c' * (Γ.E ν t * Γ.ℓ ν t ^ 2))
    (hd : ∀ ν t, ‖g ν t - g' ν t‖ ≤ c'' * (Γ.E ν t * Γ.ℓ ν t ^ 2)) :
    ‖(∑' ν, ∫ t, g ν t) - ∑' ν, ∫ t, g' ν t‖ ≤ c'' * Γ.η := by
  obtain ⟨hi, -, hs, -⟩ := Γ.sum_bound hg hb
  obtain ⟨hi', -, hs', -⟩ := Γ.sum_bound hg' hb'
  obtain ⟨-, -, -, h⟩ := Γ.sum_bound (fun ν => (hg ν).sub (hg' ν)) hd
  rw [← (hs.of_norm).tsum_sub hs'.of_norm]
  simp_rw [← integral_sub (hi _) (hi' _)]
  exact h

lemma η_nonneg : 0 ≤ Γ.η :=
  tsum_nonneg fun i => integral_nonneg fun t =>
    mul_nonneg (Γ.E_nonneg i t) (sq_nonneg _)

lemma G_continuousAt {i : ι} {s : ℂ} (hs : 1 / 2 - P.θ ≤ s.re) : ContinuousAt (Γ.G i) s :=
  (Γ.G_an i s hs).continuousAt

lemma Rb_continuous {Dp Dm : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (i : ι) :
    Continuous (Γ.Rb Dp Dm i) := by
  have hθ := P.θ_pos
  have c1 : Continuous fun t : ℝ => Γ.G (X.bar i) (1 / 2 + pt (-P.θ) (-t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    apply ContinuousAt.comp (g := Γ.G (X.bar i)) (Γ.G_continuousAt (by simp))
    unfold pt
    fun_prop
  have c2 : Continuous fun t : ℝ => Γ.G i (1 / 2 + pt P.θ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    apply ContinuousAt.comp (g := Γ.G i) (Γ.G_continuousAt (by simp; linarith))
    unfold pt
    fun_prop
  have c3 : Continuous fun t : ℝ => Dm (X.bar i) (-t) := (h.cont_m _).comp continuous_neg
  have c4 := h.cont_p i
  unfold Rb
  refine Continuous.div (continuous_const.mul (c1.mul (Complex.continuous_exp.comp c3)))
    (c2.mul (Complex.continuous_exp.comp c4)) (fun t => ?_)
  exact mul_ne_zero (Γ.G_ne i _ (by simp; linarith)) (Complex.exp_ne_zero _)

lemma fb_continuous {Dp Dm : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (i : ι) :
    Continuous (Γ.fb Dp Dm i) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply ContinuousAt.clog ((continuous_const.add (Γ.Rb_continuous h i)).continuousAt)
  apply Complex.mem_slitPlane_of_norm_lt_one
  linarith [Γ.norm_Rb_le_half h i t]

end GammaData

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

def τ (p : Nat.Primes) : ℝ := Real.log p * (p : ℝ) ^ (A.P.θ - 1 / 2)

lemma prime_pos (p : Nat.Primes) : (0 : ℝ) < p := by exact_mod_cast p.2.pos

lemma prime_two_le (p : Nat.Primes) : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le

lemma norm_prime_cpow (p : Nat.Primes) (w : ℂ) : ‖(p : ℂ) ^ w‖ = (p : ℝ) ^ w.re :=
  Complex.norm_natCast_cpow_of_pos p.2.pos w

lemma τ_pos (p : Nat.Primes) : 0 < A.τ p :=
  mul_pos (Real.log_pos (by linarith [prime_two_le p]))
    (Real.rpow_pos_of_pos (prime_pos p) _)

lemma τ_nonneg (p : Nat.Primes) : 0 ≤ A.τ p :=
  mul_nonneg (Real.log_nonneg (by linarith [prime_two_le p]))
    (Real.rpow_nonneg (prime_pos p).le _)

lemma tCint_norm_le {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (p : Nat.Primes) (ν : ι) (t : ℝ) :
    ‖A.tCint Dp Dm p ν t‖ ≤ (2 * (p : ℝ) ^ A.P.θ / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by
  have hp := prime_pos p
  have hθ := A.P.θ_pos
  have h1 : (p : ℝ) ^ (-A.P.θ) ≤ (p : ℝ) ^ A.P.θ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [prime_two_le p]) (by linarith)
  have hf1 := A.Γ.norm_fb_le h ν t
  have hf2 := A.Γ.norm_fb_le h (A.X.bar ν) t
  rw [A.Γ.E_bar] at hf2
  have hE := A.Γ.E_le_sq ν t
  have hv := A.X.val_norm ν p
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hP : 0 < (p : ℝ) ^ A.P.θ := Real.rpow_pos_of_pos hp _
  have key : ‖A.Γ.fb Dp Dm ν t * (p : ℂ) ^ pt A.P.θ t -
      A.Γ.fb Dp Dm (A.X.bar ν) t * (p : ℂ) ^ (-pt A.P.θ t)‖ ≤ 4 * (p : ℝ) ^ A.P.θ * A.Γ.E ν t := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_prime_cpow, norm_prime_cpow]
    simp only [pt_re, Complex.neg_re]
    have e1 : ‖A.Γ.fb Dp Dm ν t‖ * (p : ℝ) ^ A.P.θ ≤ 2 * A.Γ.E ν t * (p : ℝ) ^ A.P.θ :=
      mul_le_mul_of_nonneg_right hf1 hP.le
    have e2 : ‖A.Γ.fb Dp Dm (A.X.bar ν) t‖ * (p : ℝ) ^ (-A.P.θ) ≤ 2 * A.Γ.E ν t * (p : ℝ) ^ A.P.θ :=
      mul_le_mul hf2 h1 (Real.rpow_nonneg hp.le _) (by linarith [norm_nonneg (A.Γ.fb Dp Dm (A.X.bar ν) t)])
    linarith
  unfold tCint
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_inv]
  have hn : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]; norm_num
  rw [hn]
  have hE0 := A.Γ.E_nonneg ν t
  calc ‖A.X.val ν p‖ * (2 * Real.pi)⁻¹ * ‖_‖ ≤ 1 * (2 * Real.pi)⁻¹ * (4 * (p : ℝ) ^ A.P.θ * A.Γ.E ν t) := by
        gcongr
    _ = (2 * (p : ℝ) ^ A.P.θ / Real.pi) * A.Γ.E ν t := by field_simp; ring
    _ ≤ (2 * (p : ℝ) ^ A.P.θ / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by gcongr

lemma τ_eq (p : Nat.Primes) :
    A.τ p = Real.log p / Real.sqrt p * (p : ℝ) ^ A.P.θ := by
  have hp := prime_pos p
  rw [τ, Real.sqrt_eq_rpow, Real.rpow_sub hp]
  ring

lemma tCint_meas {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (p : Nat.Primes) (ν : ι) :
    Continuous (A.tCint Dp Dm p ν) := by
  have hp : ((p : ℕ) : ℂ) ∈ slitPlane := Complex.natCast_mem_slitPlane.mpr p.2.ne_zero
  unfold tCint
  have c1 := A.Γ.fb_continuous h ν
  have c2 := A.Γ.fb_continuous h (A.X.bar ν)
  have c3 : Continuous fun t : ℝ => (p : ℂ) ^ pt A.P.θ t :=
    continuous_const.cpow (by unfold pt; fun_prop) (fun _ => hp)
  have c4 : Continuous fun t : ℝ => (p : ℂ) ^ (-pt A.P.θ t) :=
    continuous_const.cpow (by unfold pt; fun_prop) (fun _ => hp)
  exact continuous_const.mul ((c1.mul c3).sub (c2.mul c4))

lemma norm_sum_tCint_le {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (p : Nat.Primes) :
    ‖∑' ν, ∫ t, A.tCint Dp Dm p ν t‖ ≤ (2 * (p : ℝ) ^ A.P.θ / Real.pi) * A.Γ.η :=
  (A.Γ.sum_bound (fun ν => (A.tCint_meas h p ν).aestronglyMeasurable)
    (A.tCint_norm_le h p)).2.2.2

lemma norm_tC_le {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (p : Nat.Primes) :
    ‖A.tC Dp Dm p‖ ≤ 2 / Real.pi * A.Γ.η * A.τ p := by
  have hp := prime_pos p
  have hl : 0 ≤ Real.log p / Real.sqrt p :=
    div_nonneg (Real.log_nonneg (by linarith [prime_two_le p])) (Real.sqrt_nonneg _)
  unfold tC
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl, τ_eq]
  calc Real.log p / Real.sqrt p * ‖∑' ν, ∫ t, A.tCint Dp Dm p ν t‖
      ≤ Real.log p / Real.sqrt p * ((2 * (p : ℝ) ^ A.P.θ / Real.pi) * A.Γ.η) := by
        gcongr; exact A.norm_sum_tCint_le h p
    _ = _ := by ring

lemma tCint_sub_le {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (h' : A.Γ.Ball Dp' Dm')
    {ε : ℝ} (hp : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * A.Γ.ℓ j s)
    (hm : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * A.Γ.ℓ j s) (p : Nat.Primes) (ν : ι) (t : ℝ) :
    ‖A.tCint Dp Dm p ν t - A.tCint Dp' Dm' p ν t‖ ≤
      (4 * (p : ℝ) ^ A.P.θ * ε / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by
  have hp0 := prime_pos p
  have hθ := A.P.θ_pos
  have h1 : (p : ℝ) ^ (-A.P.θ) ≤ (p : ℝ) ^ A.P.θ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [prime_two_le p]) (by linarith)
  have hf1 := A.Γ.norm_fb_sub_le h h' hp hm ν t
  have hf2 := A.Γ.norm_fb_sub_le h h' hp hm (A.X.bar ν) t
  rw [A.Γ.E_bar, A.Γ.ℓ_bar] at hf2
  have hε : 0 ≤ ε := by
    have := (norm_nonneg _).trans (hp ν t)
    exact nonneg_of_mul_nonneg_left this (A.Γ.ℓ_pos ν t)
  have hE := A.Γ.Eℓ_le_sq ν t
  have hE0 := A.Γ.E_nonneg ν t
  have hℓ := A.Γ.ℓ_pos ν t
  have hv := A.X.val_norm ν p
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hP : 0 < (p : ℝ) ^ A.P.θ := Real.rpow_pos_of_pos hp0 _
  have key : ‖(A.Γ.fb Dp Dm ν t - A.Γ.fb Dp' Dm' ν t) * (p : ℂ) ^ pt A.P.θ t -
      (A.Γ.fb Dp Dm (A.X.bar ν) t - A.Γ.fb Dp' Dm' (A.X.bar ν) t) * (p : ℂ) ^ (-pt A.P.θ t)‖ ≤
        8 * (p : ℝ) ^ A.P.θ * (A.Γ.E ν t * A.Γ.ℓ ν t) * ε := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_prime_cpow, norm_prime_cpow]
    simp only [pt_re, Complex.neg_re]
    have e1 := mul_le_mul_of_nonneg_right hf1 hP.le
    have e2 := mul_le_mul hf2 h1 (Real.rpow_nonneg hp0.le _)
      (by positivity)
    nlinarith
  have heq : A.tCint Dp Dm p ν t - A.tCint Dp' Dm' p ν t = conj (A.X.val ν p) *
      (2 * Real.pi : ℂ)⁻¹ * ((A.Γ.fb Dp Dm ν t - A.Γ.fb Dp' Dm' ν t) * (p : ℂ) ^ pt A.P.θ t -
      (A.Γ.fb Dp Dm (A.X.bar ν) t - A.Γ.fb Dp' Dm' (A.X.bar ν) t) * (p : ℂ) ^ (-pt A.P.θ t)) := by
    unfold tCint; ring
  rw [heq, norm_mul, norm_mul, Complex.norm_conj, norm_inv]
  have hn : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]; norm_num
  rw [hn]
  calc ‖A.X.val ν p‖ * (2 * Real.pi)⁻¹ * ‖_‖ ≤ 1 * (2 * Real.pi)⁻¹ *
        (8 * (p : ℝ) ^ A.P.θ * (A.Γ.E ν t * A.Γ.ℓ ν t) * ε) := by gcongr
    _ = (4 * (p : ℝ) ^ A.P.θ * ε / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t) := by field_simp; ring
    _ ≤ _ := by gcongr

lemma norm_tC_sub_le {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (h' : A.Γ.Ball Dp' Dm')
    {ε : ℝ} (hp : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * A.Γ.ℓ j s)
    (hm : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * A.Γ.ℓ j s) (p : Nat.Primes) :
    ‖A.tC Dp Dm p - A.tC Dp' Dm' p‖ ≤ 4 / Real.pi * A.Γ.η * A.τ p * ε := by
  have hp0 := prime_pos p
  have hl : 0 ≤ Real.log p / Real.sqrt p :=
    div_nonneg (Real.log_nonneg (by linarith [prime_two_le p])) (Real.sqrt_nonneg _)
  have hs := A.Γ.sum_sub_bound (fun ν => (A.tCint_meas h p ν).aestronglyMeasurable)
    (fun ν => (A.tCint_meas h' p ν).aestronglyMeasurable) (A.tCint_norm_le h p)
    (A.tCint_norm_le h' p) (A.tCint_sub_le h h' hp hm p)
  unfold tC
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl, τ_eq]
  calc Real.log p / Real.sqrt p * ‖_‖
      ≤ Real.log p / Real.sqrt p * ((4 * (p : ℝ) ^ A.P.θ * ε / Real.pi) * A.Γ.η) := by
        gcongr
    _ = _ := by ring

end Data

end Selberg.Reflection
