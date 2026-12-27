module

public import SelbergOrthogonality.Reflection.Strip

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate

namespace Selberg.Reflection

namespace GammaData

variable {ι : Type*} {P : Params} {X : Chars ι} (Γ : GammaData P X)

def Bw (X : Chars ι) (hp hm : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ := hm (X.bar i) (-t) + hp i t

lemma norm_Rb_sub_fine {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (h' : Γ.Ball Dp' Dm')
    {ε : ℝ} {hp hm : ι → ℝ → ℝ}
    (hP : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * Γ.ℓ j s + hp j s)
    (hM : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * Γ.ℓ j s + hm j s) (i : ι) (t : ℝ) :
    ‖Γ.Rb Dp Dm i t - Γ.Rb Dp' Dm' i t‖ ≤ Γ.E i t * (2 * ε * Γ.ℓ i t + Bw X hp hm i t) := by
  set c := Γ.ω i * Γ.G (X.bar i) (1 / 2 + pt (-P.θ) (-t)) / Γ.G i (1 / 2 + pt P.θ t)
  set a := Dm (X.bar i) (-t) - Dp i t
  set b := Dm' (X.bar i) (-t) - Dp' i t
  have hR : ‖c‖ * ‖cexp a‖ ≤ Γ.E i t := by
    rw [← norm_mul]; have := Γ.norm_Rb_le h i t; rwa [Rb_eq_mul] at this
  have hR' : ‖c‖ * ‖cexp b‖ ≤ Γ.E i t := by
    rw [← norm_mul]; have := Γ.norm_Rb_le h' i t; rwa [Rb_eq_mul] at this
  have hab : ‖a - b‖ ≤ 2 * ε * Γ.ℓ i t + Bw X hp hm i t := by
    calc ‖a - b‖ = ‖(Dm (X.bar i) (-t) - Dm' (X.bar i) (-t)) - (Dp i t - Dp' i t)‖ := by
          congr 1; simp only [a, b]; ring
      _ ≤ ‖Dm (X.bar i) (-t) - Dm' (X.bar i) (-t)‖ + ‖Dp i t - Dp' i t‖ := norm_sub_le _ _
      _ ≤ (ε * Γ.ℓ (X.bar i) (-t) + hm (X.bar i) (-t)) + (ε * Γ.ℓ i t + hp i t) :=
          add_le_add (hM _ _) (hP _ _)
      _ = 2 * ε * Γ.ℓ i t + Bw X hp hm i t := by rw [Γ.ℓ_bar, Γ.ℓ_even, Bw]; ring
  rw [Rb_eq_mul, Rb_eq_mul, ← mul_sub, norm_mul]
  calc ‖c‖ * ‖cexp a - cexp b‖ ≤ ‖c‖ * (max ‖cexp a‖ ‖cexp b‖ * ‖a - b‖) := by
        gcongr; exact norm_exp_sub_exp_le a b
    _ = max (‖c‖ * ‖cexp a‖) (‖c‖ * ‖cexp b‖) * ‖a - b‖ := by
        rw [← mul_assoc, mul_max_of_nonneg _ _ (norm_nonneg _)]
    _ ≤ Γ.E i t * (2 * ε * Γ.ℓ i t + Bw X hp hm i t) := by
        gcongr
        · exact Γ.E_nonneg i t
        · exact max_le hR hR'

lemma norm_fb_sub_fine {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : Γ.Ball Dp Dm) (h' : Γ.Ball Dp' Dm')
    {ε : ℝ} {hp hm : ι → ℝ → ℝ}
    (hP : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * Γ.ℓ j s + hp j s)
    (hM : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * Γ.ℓ j s + hm j s) (i : ι) (t : ℝ) :
    ‖Γ.fb Dp Dm i t - Γ.fb Dp' Dm' i t‖ ≤
      4 * Γ.E i t * Γ.ℓ i t * ε + 2 * Γ.E i t * Bw X hp hm i t := by
  have h1 := norm_log_one_add_sub_le (Γ.norm_Rb_le_half h i t) (Γ.norm_Rb_le_half h' i t)
  have h2 := Γ.norm_Rb_sub_fine h h' hP hM i t
  simp only [fb]
  nlinarith

def wfun (hp hm : ι → ℝ → ℝ) (ν : ι) (t : ℝ) : ℝ :=
  Γ.E ν t * Γ.ℓ ν t * (Bw X hp hm ν t + Bw X hp hm (X.bar ν) t)

def Wt (hp hm : ι → ℝ → ℝ) : ℝ := ∑' ν, ∫ t, Γ.wfun hp hm ν t

lemma sum_sub_fine {g g' : ι → ℝ → ℂ} {c c' c'' c₃ : ℝ} (hg : ∀ ν, AEStronglyMeasurable (g ν))
    (hg' : ∀ ν, AEStronglyMeasurable (g' ν))
    (hb : ∀ ν t, ‖g ν t‖ ≤ c * (Γ.E ν t * Γ.ℓ ν t ^ 2))
    (hb' : ∀ ν t, ‖g' ν t‖ ≤ c' * (Γ.E ν t * Γ.ℓ ν t ^ 2))
    {w : ι → ℝ → ℝ} (hw : ∀ ν, Integrable (w ν)) (hws : Summable fun ν => ∫ t, w ν t)
    (hd : ∀ ν t, ‖g ν t - g' ν t‖ ≤ c'' * (Γ.E ν t * Γ.ℓ ν t ^ 2) + c₃ * w ν t) :
    ‖(∑' ν, ∫ t, g ν t) - ∑' ν, ∫ t, g' ν t‖ ≤ c'' * Γ.η + c₃ * ∑' ν, ∫ t, w ν t := by
  obtain ⟨hi, -, hs, -⟩ := Γ.sum_bound hg hb
  obtain ⟨hi', -, hs', -⟩ := Γ.sum_bound hg' hb'
  rw [← (hs.of_norm).tsum_sub hs'.of_norm]
  simp_rw [← integral_sub (hi _) (hi' _)]
  have hm : ∀ ν, Integrable (fun t => c'' * (Γ.E ν t * Γ.ℓ ν t ^ 2) + c₃ * w ν t) :=
    fun ν => ((Γ.int ν).const_mul c'').add ((hw ν).const_mul c₃)
  have hle : ∀ ν, ‖∫ t, (g ν t - g' ν t)‖ ≤
      c'' * (∫ t, Γ.E ν t * Γ.ℓ ν t ^ 2) + c₃ * ∫ t, w ν t := by
    intro ν
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono ((hi ν).sub (hi' ν)).norm (hm ν) (hd ν)).trans (le_of_eq ?_)
    rw [integral_add ((Γ.int ν).const_mul c'') ((hw ν).const_mul c₃), integral_const_mul,
      integral_const_mul]
  have hsum : Summable fun ν => c'' * (∫ t, Γ.E ν t * Γ.ℓ ν t ^ 2) + c₃ * ∫ t, w ν t :=
    (Γ.summ.mul_left c'').add (hws.mul_left c₃)
  have hs2 : Summable fun ν => ‖∫ t, (g ν t - g' ν t)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum
  calc ‖∑' ν, ∫ t, (g ν t - g' ν t)‖ ≤ ∑' ν, ‖∫ t, (g ν t - g' ν t)‖ :=
        norm_tsum_le_tsum_norm hs2
    _ ≤ ∑' ν, (c'' * (∫ t, Γ.E ν t * Γ.ℓ ν t ^ 2) + c₃ * ∫ t, w ν t) :=
        Summable.tsum_le_tsum hle hs2 hsum
    _ = c'' * Γ.η + c₃ * ∑' ν, ∫ t, w ν t := by
        rw [(Γ.summ.mul_left c'').tsum_add (hws.mul_left c₃), tsum_mul_left, tsum_mul_left]
        rfl

lemma E_aesm (ν : ι) : AEStronglyMeasurable (Γ.E ν) := by
  have h1 := (Γ.int ν).aestronglyMeasurable
  have h2 : Continuous fun t => (Γ.ℓ ν t ^ 2)⁻¹ :=
    ((Γ.ℓ_cont ν).pow 2).inv₀ fun t => pow_ne_zero 2 (Γ.ℓ_pos ν t).ne'
  have := h1.mul h2.aestronglyMeasurable
  refine this.congr (Eventually.of_forall fun t => ?_)
  have := (Γ.ℓ_pos ν t).ne'
  simp only [Pi.mul_apply]
  field_simp

lemma wfun_integrable {hp hm : ι → ℝ → ℝ} {B : ℝ}
    (hpm : ∀ ν, Measurable (hp ν)) (hmm : ∀ ν, Measurable (hm ν))
    (hp0 : ∀ ν t, 0 ≤ hp ν t) (hm0 : ∀ ν t, 0 ≤ hm ν t)
    (hpB : ∀ ν t, hp ν t ≤ B) (hmB : ∀ ν t, hm ν t ≤ B) (ν : ι) :
    Integrable (Γ.wfun hp hm ν) ∧ ∀ t, 0 ≤ Γ.wfun hp hm ν t ∧
      Γ.wfun hp hm ν t ≤ 4 * B * (Γ.E ν t * Γ.ℓ ν t ^ 2) := by
  have hbm : ∀ j, Measurable (Bw X hp hm j) := fun j =>
    ((hmm (X.bar j)).comp measurable_neg).add (hpm j)
  have hb0 : ∀ j t, 0 ≤ Bw X hp hm j t := fun j t => add_nonneg (hm0 _ _) (hp0 _ _)
  have hbB : ∀ j t, Bw X hp hm j t ≤ 2 * B := fun j t => by
    unfold Bw; linarith [hmB (X.bar j) (-t), hpB j t]
  have hpt : ∀ t, 0 ≤ Γ.wfun hp hm ν t ∧ Γ.wfun hp hm ν t ≤ 4 * B * (Γ.E ν t * Γ.ℓ ν t ^ 2) := by
    intro t
    have hE := Γ.E_nonneg ν t
    have hℓ := Γ.ℓ_one ν t
    have h1 := hb0 ν t
    have h2 := hb0 (X.bar ν) t
    have h3 := hbB ν t
    have h4 := hbB (X.bar ν) t
    have hEl : 0 ≤ Γ.E ν t * Γ.ℓ ν t := mul_nonneg hE (by linarith)
    have hsq := Γ.Eℓ_le_sq ν t
    unfold wfun
    constructor
    · positivity
    · have : Γ.E ν t * Γ.ℓ ν t * (Bw X hp hm ν t + Bw X hp hm (X.bar ν) t) ≤
          Γ.E ν t * Γ.ℓ ν t * (4 * B) := mul_le_mul_of_nonneg_left (by linarith) hEl
      have hB : 0 ≤ B := le_trans (hp0 ν t) (hpB ν t)
      nlinarith
  refine ⟨?_, hpt⟩
  refine ((Γ.int ν).const_mul (4 * B)).mono' ?_ (Eventually.of_forall fun t => ?_)
  · unfold wfun
    exact ((Γ.E_aesm ν).mul (Γ.ℓ_cont ν).aestronglyMeasurable).mul
      ((hbm ν).add (hbm (X.bar ν))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (hpt t).1]
    exact (hpt t).2

lemma wfun_summable {hp hm : ι → ℝ → ℝ} {B : ℝ}
    (hpm : ∀ ν, Measurable (hp ν)) (hmm : ∀ ν, Measurable (hm ν))
    (hp0 : ∀ ν t, 0 ≤ hp ν t) (hm0 : ∀ ν t, 0 ≤ hm ν t)
    (hpB : ∀ ν t, hp ν t ≤ B) (hmB : ∀ ν t, hm ν t ≤ B) :
    Summable fun ν => ∫ t, Γ.wfun hp hm ν t := by
  have h := fun ν => Γ.wfun_integrable hpm hmm hp0 hm0 hpB hmB ν
  refine Summable.of_nonneg_of_le (fun ν => integral_nonneg fun t => ((h ν).2 t).1)
    (fun ν => ?_) (Γ.summ.mul_left (4 * B))
  rw [← integral_const_mul]
  exact integral_mono (h ν).1 ((Γ.int ν).const_mul _) fun t => ((h ν).2 t).2

lemma Wt_nonneg {hp hm : ι → ℝ → ℝ} (hp0 : ∀ ν t, 0 ≤ hp ν t) (hm0 : ∀ ν t, 0 ≤ hm ν t) :
    0 ≤ Γ.Wt hp hm := by
  refine tsum_nonneg fun ν => integral_nonneg fun t => ?_
  have hE := Γ.E_nonneg ν t
  have hℓ := Γ.ℓ_pos ν t
  unfold wfun Bw
  have := hp0 ν t
  have := hm0 (X.bar ν) (-t)
  have := hp0 (X.bar ν) t
  have := hm0 (X.bar (X.bar ν)) (-t)
  positivity

end GammaData

namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma tCint_sub_fine {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (h' : A.Γ.Ball Dp' Dm')
    {ε : ℝ} (hε : 0 ≤ ε) {hp hm : ι → ℝ → ℝ}
    (hb0 : ∀ j t, 0 ≤ GammaData.Bw A.X hp hm j t)
    (hP : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * A.Γ.ℓ j s + hp j s)
    (hM : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * A.Γ.ℓ j s + hm j s) (p : Nat.Primes) (ν : ι) (t : ℝ) :
    ‖A.tCint Dp Dm p ν t - A.tCint Dp' Dm' p ν t‖ ≤
      (4 * (p : ℝ) ^ A.P.θ * ε / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) +
        ((p : ℝ) ^ A.P.θ / Real.pi) * A.Γ.wfun hp hm ν t := by
  have hp0 := prime_pos p
  have hθ := A.P.θ_pos
  have h1 : (p : ℝ) ^ (-A.P.θ) ≤ (p : ℝ) ^ A.P.θ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [prime_two_le p]) (by linarith)
  have hf1 := A.Γ.norm_fb_sub_fine h h' hP hM ν t
  have hf2 := A.Γ.norm_fb_sub_fine h h' hP hM (A.X.bar ν) t
  rw [A.Γ.E_bar, A.Γ.ℓ_bar] at hf2
  have hE := A.Γ.Eℓ_le_sq ν t
  have hE0 := A.Γ.E_nonneg ν t
  have hℓ := A.Γ.ℓ_one ν t
  have hv := A.X.val_norm ν p
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hP0 : 0 < (p : ℝ) ^ A.P.θ := Real.rpow_pos_of_pos hp0 _
  have hB1 := hb0 ν t
  have hB2 := hb0 (A.X.bar ν) t
  set S := 4 * A.Γ.E ν t * A.Γ.ℓ ν t * ε + 2 * A.Γ.E ν t * GammaData.Bw A.X hp hm ν t
  set S' := 4 * A.Γ.E ν t * A.Γ.ℓ ν t * ε + 2 * A.Γ.E ν t * GammaData.Bw A.X hp hm (A.X.bar ν) t
  have key : ‖(A.Γ.fb Dp Dm ν t - A.Γ.fb Dp' Dm' ν t) * (p : ℂ) ^ pt A.P.θ t -
      (A.Γ.fb Dp Dm (A.X.bar ν) t - A.Γ.fb Dp' Dm' (A.X.bar ν) t) * (p : ℂ) ^ (-pt A.P.θ t)‖ ≤
        (p : ℝ) ^ A.P.θ * (S + S') := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_prime_cpow, norm_prime_cpow]
    simp only [pt_re, Complex.neg_re]
    have e1 := mul_le_mul_of_nonneg_right hf1 hP0.le
    have hS' : 0 ≤ S' := by positivity
    have e2 := mul_le_mul hf2 h1 (Real.rpow_nonneg hp0.le _) hS'
    nlinarith
  have heq : A.tCint Dp Dm p ν t - A.tCint Dp' Dm' p ν t = conj (A.X.val ν p) *
      (2 * Real.pi : ℂ)⁻¹ * ((A.Γ.fb Dp Dm ν t - A.Γ.fb Dp' Dm' ν t) * (p : ℂ) ^ pt A.P.θ t -
      (A.Γ.fb Dp Dm (A.X.bar ν) t - A.Γ.fb Dp' Dm' (A.X.bar ν) t) * (p : ℂ) ^ (-pt A.P.θ t)) := by
    unfold tCint; ring
  rw [heq, norm_mul, norm_mul, Complex.norm_conj, norm_inv]
  have hn : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]; norm_num
  rw [hn]
  have hw : A.Γ.E ν t * (GammaData.Bw A.X hp hm ν t + GammaData.Bw A.X hp hm (A.X.bar ν) t) ≤
      A.Γ.wfun hp hm ν t := by
    unfold GammaData.wfun
    have : 0 ≤ A.Γ.E ν t * (GammaData.Bw A.X hp hm ν t + GammaData.Bw A.X hp hm (A.X.bar ν) t) := by
      positivity
    nlinarith
  calc ‖A.X.val ν p‖ * (2 * Real.pi)⁻¹ * ‖_‖ ≤ 1 * (2 * Real.pi)⁻¹ *
        ((p : ℝ) ^ A.P.θ * (S + S')) := by gcongr
    _ = (p : ℝ) ^ A.P.θ / Real.pi * (4 * A.Γ.E ν t * A.Γ.ℓ ν t * ε) +
        (p : ℝ) ^ A.P.θ / Real.pi * (A.Γ.E ν t *
          (GammaData.Bw A.X hp hm ν t + GammaData.Bw A.X hp hm (A.X.bar ν) t)) := by
        simp only [S, S']; field_simp; ring
    _ ≤ _ := by
        have e1 : (p : ℝ) ^ A.P.θ / Real.pi * (4 * A.Γ.E ν t * A.Γ.ℓ ν t * ε) ≤
            (4 * (p : ℝ) ^ A.P.θ * ε / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by
          have : (p : ℝ) ^ A.P.θ / Real.pi * (4 * A.Γ.E ν t * A.Γ.ℓ ν t * ε) =
              (4 * (p : ℝ) ^ A.P.θ * ε / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t) := by ring
          rw [this]
          gcongr
        have e2 := mul_le_mul_of_nonneg_left hw (div_nonneg hP0.le hpi.le)
        linarith

lemma Iint_sub_fine {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (h' : A.Γ.Ball Dp' Dm')
    {ε : ℝ} (hε : 0 ≤ ε) {hp hm : ι → ℝ → ℝ}
    (hb0 : ∀ j t, 0 ≤ GammaData.Bw A.X hp hm j t)
    (hP : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * A.Γ.ℓ j s + hp j s)
    (hM : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * A.Γ.ℓ j s + hm j s) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re)
    (ν : ι) (t : ℝ) :
    ‖A.Iint Dp Dm i z ν t - A.Iint Dp' Dm' i z ν t‖ ≤
      (4 * A.CH * ε * (A.Lz i z.im + 1) / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) +
        (A.CH * (A.Lz i z.im + 1) / Real.pi) * A.Γ.wfun hp hm ν t := by
  have hf1 := A.Γ.norm_fb_sub_fine h h' hP hM ν t
  have hf2 := A.Γ.norm_fb_sub_fine h h' hP hM (A.X.bar ν) t
  rw [A.Γ.E_bar, A.Γ.ℓ_bar] at hf2
  have hH1 := A.H_sub_le i ν hz t
  have hH2 := A.H_add_le i ν hz t
  have hL := A.Lz_nonneg i z.im
  have hCH := A.CH_nonneg
  have hE0 := A.Γ.E_nonneg ν t
  have hℓ := A.Γ.ℓ_one ν t
  have hB1 := hb0 ν t
  have hB2 := hb0 (A.X.bar ν) t
  set S := 4 * A.Γ.E ν t * A.Γ.ℓ ν t * ε + 2 * A.Γ.E ν t * GammaData.Bw A.X hp hm ν t
  set S' := 4 * A.Γ.E ν t * A.Γ.ℓ ν t * ε + 2 * A.Γ.E ν t * GammaData.Bw A.X hp hm (A.X.bar ν) t
  set M := A.CH * (A.Lz i z.im + A.Γ.ℓ ν t)
  have hM0 : 0 ≤ M := by positivity
  have key : ‖(A.Γ.fb Dp Dm ν t - A.Γ.fb Dp' Dm' ν t) * A.K.H i ν (1 + z - pt A.P.θ t) -
      (A.Γ.fb Dp Dm (A.X.bar ν) t - A.Γ.fb Dp' Dm' (A.X.bar ν) t) *
        A.K.H i ν (1 + z + pt A.P.θ t)‖ ≤ M * (S + S') := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := mul_le_mul hf1 (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hH1)
      (norm_nonneg _) (by positivity)
    have e2 := mul_le_mul hf2 (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hH2)
      (norm_nonneg _) (by positivity)
    nlinarith
  have heq : A.Iint Dp Dm i z ν t - A.Iint Dp' Dm' i z ν t = (2 * Real.pi : ℂ)⁻¹ *
      ((A.Γ.fb Dp Dm ν t - A.Γ.fb Dp' Dm' ν t) * A.K.H i ν (1 + z - pt A.P.θ t) -
      (A.Γ.fb Dp Dm (A.X.bar ν) t - A.Γ.fb Dp' Dm' (A.X.bar ν) t) *
        A.K.H i ν (1 + z + pt A.P.θ t)) := by
    unfold Iint; ring
  rw [heq, norm_mul, norm_two_pi_inv]
  have hpi := Real.pi_pos
  have hEL := A.EℓL_le ν t _ hL
  have hw : (A.Lz i z.im + A.Γ.ℓ ν t) * (A.Γ.E ν t *
      (GammaData.Bw A.X hp hm ν t + GammaData.Bw A.X hp hm (A.X.bar ν) t)) ≤
      (A.Lz i z.im + 1) * A.Γ.wfun hp hm ν t := by
    unfold GammaData.wfun
    have hx : 0 ≤ A.Γ.E ν t * (GammaData.Bw A.X hp hm ν t + GammaData.Bw A.X hp hm (A.X.bar ν) t) :=
      by positivity
    have : A.Lz i z.im + A.Γ.ℓ ν t ≤ (A.Lz i z.im + 1) * A.Γ.ℓ ν t := by nlinarith
    calc (A.Lz i z.im + A.Γ.ℓ ν t) * (A.Γ.E ν t *
          (GammaData.Bw A.X hp hm ν t + GammaData.Bw A.X hp hm (A.X.bar ν) t))
        ≤ ((A.Lz i z.im + 1) * A.Γ.ℓ ν t) * (A.Γ.E ν t *
          (GammaData.Bw A.X hp hm ν t + GammaData.Bw A.X hp hm (A.X.bar ν) t)) :=
          mul_le_mul_of_nonneg_right this hx
      _ = _ := by ring
  calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (M * (S + S')) := by gcongr
    _ = A.CH / Real.pi * (4 * ε * (A.Γ.E ν t * A.Γ.ℓ ν t * (A.Lz i z.im + A.Γ.ℓ ν t))) +
        A.CH / Real.pi * ((A.Lz i z.im + A.Γ.ℓ ν t) * (A.Γ.E ν t *
          (GammaData.Bw A.X hp hm ν t + GammaData.Bw A.X hp hm (A.X.bar ν) t))) := by
        simp only [M, S, S']; field_simp; ring
    _ ≤ _ := by
        have hc : 0 ≤ A.CH / Real.pi := div_nonneg hCH hpi.le
        have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEL
          (by linarith : (0 : ℝ) ≤ 4 * ε)) hc
        have e2 := mul_le_mul_of_nonneg_left hw hc
        have r1 : A.CH / Real.pi * (4 * ε * ((A.Lz i z.im + 1) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2))) =
            (4 * A.CH * ε * (A.Lz i z.im + 1) / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by ring
        have r2 : A.CH / Real.pi * ((A.Lz i z.im + 1) * A.Γ.wfun hp hm ν t) =
            (A.CH * (A.Lz i z.im + 1) / Real.pi) * A.Γ.wfun hp hm ν t := by ring
        linarith

end Data

end Selberg.Reflection
