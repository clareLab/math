module

public import SelbergOrthogonality.Artin.MovingCont
public import SelbergOrthogonality.Artin.MovingBounds
public import SelbergOrthogonality.TwistPrimitive.FixResp
public import SelbergOrthogonality.TwistPrimitive.MovingBasic
public import SelbergOrthogonality.TwistPrimitive.PeakSum

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Reflection.GammaData

section peak

variable {ι : Type*} {P : Params} {X : Chars ι}

lemma inv_pow_le_inv_sq (u : ℝ) {N : ℕ} (hN : 2 ≤ N) : ((1 + |u|) ^ N)⁻¹ ≤ (1 + u ^ 2)⁻¹ := by
  have h1 : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
  have h2 : (1 + |u|) ^ 2 ≤ (1 + |u|) ^ N :=
    pow_le_pow_right₀ (by linarith [abs_nonneg u]) hN
  exact inv_anti₀ (by positivity) (h1.trans h2)

lemma peak_pt (Γ : GammaData P X) (χ : ι) {CE bE cℓ : ℝ} (hbE : 0 ≤ bE)
    (hE : ∀ t, Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE)) (hℓ : ∀ t, Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|))
    {T c : ℝ} (hT : 0 < T) (hc1 : T ≤ |c|) (hc2 : |c| ≤ 2 * T) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    Γ.E χ t * Γ.ℓ χ t * ((1 + |t - c|) ^ N)⁻¹ ≤
      CE * (T / 2) ^ (-bE) * (cℓ + Real.log (2 + 3 * T)) * (1 + (t - c) ^ 2)⁻¹ +
        ((1 + T / 2) ^ N)⁻¹ * (Γ.E χ t * Γ.ℓ χ t ^ 2) := by
  have hE0 := Γ.E_nonneg χ t
  have hℓ1 := Γ.ℓ_one χ t
  have hi : 0 ≤ ((1 + |t - c|) ^ N)⁻¹ := by positivity
  have hsq := inv_pow_le_inv_sq (t - c) hN
  have hq0 : 0 ≤ (1 + (t - c) ^ 2)⁻¹ := by positivity
  have hK2 : 0 ≤ ((1 + T / 2) ^ N)⁻¹ * (Γ.E χ t * Γ.ℓ χ t ^ 2) := by positivity
  have hrpos : 0 < (2 + |t|) ^ (-bE) := Real.rpow_pos_of_pos (by positivity) _
  have hCE : 0 ≤ CE := by
    have := hE0.trans (hE t)
    exact nonneg_of_mul_nonneg_left this hrpos
  rcases le_or_gt |t - c| (|c| / 2) with h | h
  · have ht1 : T / 2 ≤ 2 + |t| := by
      have := abs_sub_abs_le_abs_sub c t
      rw [abs_sub_comm] at h
      linarith [abs_nonneg t]
    have ht2 : |t| ≤ 3 * T := by
      have := abs_sub_abs_le_abs_sub t c
      linarith
    have e1 : Γ.E χ t ≤ CE * (T / 2) ^ (-bE) := by
      refine (hE t).trans (mul_le_mul_of_nonneg_left ?_ hCE)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) ht1 (by linarith)
    have e2 : Γ.ℓ χ t ≤ cℓ + Real.log (2 + 3 * T) := by
      refine (hℓ t).trans ?_
      have := Real.log_le_log (by positivity) (show 2 + |t| ≤ 2 + 3 * T by linarith)
      linarith
    have hr0 : 0 ≤ CE * (T / 2) ^ (-bE) := hE0.trans e1
    have hk0 : 0 ≤ cℓ + Real.log (2 + 3 * T) := by linarith
    have m1 : Γ.E χ t * Γ.ℓ χ t ≤ CE * (T / 2) ^ (-bE) * (cℓ + Real.log (2 + 3 * T)) :=
      mul_le_mul e1 e2 (by linarith) hr0
    have : Γ.E χ t * Γ.ℓ χ t * ((1 + |t - c|) ^ N)⁻¹ ≤
        CE * (T / 2) ^ (-bE) * (cℓ + Real.log (2 + 3 * T)) * (1 + (t - c) ^ 2)⁻¹ :=
      mul_le_mul m1 hsq hi (mul_nonneg hr0 hk0)
    linarith
  · have hb : ((1 + |t - c|) ^ N)⁻¹ ≤ ((1 + T / 2) ^ N)⁻¹ := by
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hl2 : Γ.ℓ χ t ≤ Γ.ℓ χ t ^ 2 := by nlinarith
    have hK1 : 0 ≤ CE * (T / 2) ^ (-bE) * (cℓ + Real.log (2 + 3 * T)) * (1 + (t - c) ^ 2)⁻¹ := by
      have : 0 ≤ cℓ + Real.log (2 + 3 * T) := by
        have h6 := hℓ 0
        simp only [abs_zero, add_zero] at h6
        have h7 : Real.log 2 ≤ Real.log (2 + 3 * T) := Real.log_le_log (by norm_num) (by linarith)
        linarith [Γ.ℓ_one χ 0]
      positivity
    have : Γ.E χ t * Γ.ℓ χ t * ((1 + |t - c|) ^ N)⁻¹ ≤
        ((1 + T / 2) ^ N)⁻¹ * (Γ.E χ t * Γ.ℓ χ t ^ 2) := by
      calc Γ.E χ t * Γ.ℓ χ t * ((1 + |t - c|) ^ N)⁻¹ ≤
            Γ.E χ t * Γ.ℓ χ t ^ 2 * ((1 + T / 2) ^ N)⁻¹ := by gcongr
        _ = _ := by ring
    linarith

lemma peak_int (Γ : GammaData P X) (χ : ι) {CE bE cℓ : ℝ} (hbE : 0 ≤ bE)
    (hE : ∀ t, Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE)) (hℓ : ∀ t, Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|))
    {T c : ℝ} (hT : 0 < T) (hc1 : T ≤ |c|) (hc2 : |c| ≤ 2 * T) {N : ℕ} (hN : 2 ≤ N) :
    ∫ t, Γ.E χ t * Γ.ℓ χ t * ((1 + |t - c|) ^ N)⁻¹ ≤
      CE * (T / 2) ^ (-bE) * (cℓ + Real.log (2 + 3 * T)) * Real.pi +
        ((1 + T / 2) ^ N)⁻¹ * ∫ t, Γ.E χ t * Γ.ℓ χ t ^ 2 := by
  have hg1 : Integrable fun t : ℝ => (1 + (t - c) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_sub_right c
  have hg : Integrable fun t => CE * (T / 2) ^ (-bE) * (cℓ + Real.log (2 + 3 * T)) *
      (1 + (t - c) ^ 2)⁻¹ + ((1 + T / 2) ^ N)⁻¹ * (Γ.E χ t * Γ.ℓ χ t ^ 2) :=
    (hg1.const_mul _).add ((Γ.int χ).const_mul _)
  have hmono := integral_mono_of_nonneg (μ := volume)
    (f := fun t => Γ.E χ t * Γ.ℓ χ t * ((1 + |t - c|) ^ N)⁻¹)
    (Eventually.of_forall fun t => by
      have := Γ.E_nonneg χ t
      have := Γ.ℓ_one χ t
      show 0 ≤ Γ.E χ t * Γ.ℓ χ t * ((1 + |t - c|) ^ N)⁻¹
      positivity) hg
    (Eventually.of_forall fun t => peak_pt Γ χ hbE hE hℓ hT hc1 hc2 hN t)
  refine hmono.trans (le_of_eq ?_)
  rw [integral_add (hg1.const_mul _) ((Γ.int χ).const_mul _), integral_const_mul,
    integral_const_mul, integral_sub_right_eq_self (fun t : ℝ => (1 + t ^ 2)⁻¹) c,
    integral_univ_inv_one_add_sq]

end peak

end Selberg.Reflection.GammaData

namespace Selberg.Reflection.Data

variable {ι : Type*}

def vp (T : ℕ) (p : Nat.Primes) : ℝ := Real.log p / Real.log T

def du (X : Chars ι) (χ : ι) (α : ℝ → ℂ) (T : ℕ) (Y : ℝ) (p : Nat.Primes) : ℝ :=
  Real.log p / (Real.sqrt p * Real.log T) *
    (2 * (I * conj (X.val χ p) * (p : ℂ) ^ ((Y : ℂ) * I) * α (vp T p))).re

def dir (X : Chars ι) (χ : ι) (α : ℝ → ℂ) (ε : ℝ) (T : ℕ) (Y : ℝ) (p : Nat.Primes) : ℝ :=
  p * du X χ α T Y p / ε

def Sp (b : ℝ) (T : ℕ) : Finset Nat.Primes :=
  (Finset.range ⌈(T : ℝ) ^ b⌉₊).subtype Nat.Prime

section supp

variable {X : Chars ι} {χ : ι} {α : ℝ → ℂ} {a b : ℝ}

lemma du_ne_zero {T : ℕ} {Y : ℝ} {p : Nat.Primes}
    (hαa : ∀ v, v ≤ a → α v = 0) (hαb : ∀ v, b ≤ v → α v = 0) (h : du X χ α T Y p ≠ 0) :
    2 ≤ T ∧ (T : ℝ) ^ a < p ∧ (p : ℝ) < (T : ℝ) ^ b := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hlT : Real.log T ≠ 0 := by
    intro e
    apply h
    simp [du, e]
  have hT : 2 ≤ T := by
    by_contra hT
    push Not at hT
    interval_cases T <;> simp at hlT
  have hT1 : (1 : ℝ) < T := by exact_mod_cast hT
  have hlT0 : 0 < Real.log T := Real.log_pos hT1
  have hα : α (vp T p) ≠ 0 := by
    intro e
    apply h
    simp [du, e]
  have h1 : a < vp T p := by
    by_contra h1
    exact hα (hαa _ (not_lt.mp h1))
  have h2 : vp T p < b := by
    by_contra h2
    exact hα (hαb _ (not_lt.mp h2))
  unfold vp at h1 h2
  rw [lt_div_iff₀ hlT0] at h1
  rw [div_lt_iff₀ hlT0] at h2
  refine ⟨hT, ?_, ?_⟩
  · rw [← Real.exp_log hp0, Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_lt_exp.mpr (by linarith)
  · rw [← Real.exp_log hp0, Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_lt_exp.mpr (by linarith)

lemma mem_Sp {T : ℕ} {p : Nat.Primes} (h : (p : ℝ) < (T : ℝ) ^ b) : p ∈ Sp b T := by
  exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_ceil.mpr h))

lemma du_supp {T : ℕ} {Y : ℝ} {p : Nat.Primes}
    (hαa : ∀ v, v ≤ a → α v = 0) (hαb : ∀ v, b ≤ v → α v = 0) (hp : p ∉ Sp b T) :
    du X χ α T Y p = 0 := by
  by_contra h
  exact hp (mem_Sp (du_ne_zero hαa hαb h).2.2)

lemma dir_supp {ε : ℝ} {T : ℕ} {Y : ℝ} {p : Nat.Primes}
    (hαa : ∀ v, v ≤ a → α v = 0) (hαb : ∀ v, b ≤ v → α v = 0) (hp : p ∉ Sp b T) :
    dir X χ α ε T Y p = 0 := by
  simp [dir, du_supp hαa hαb hp]

lemma card_Sp_le (T : ℕ) : ((Sp b T).card : ℝ) ≤ (T : ℝ) ^ b + 1 := by
  unfold Sp
  have h1 : ((Finset.range ⌈(T : ℝ) ^ b⌉₊).subtype Nat.Prime).card ≤ ⌈(T : ℝ) ^ b⌉₊ :=
    (Finset.card_subtype _ _).le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
  have h2 : (⌈(T : ℝ) ^ b⌉₊ : ℝ) ≤ (T : ℝ) ^ b + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  exact (Nat.cast_le.mpr h1).trans h2

lemma uY_dirSum {ε : ℝ} (hε : ε ≠ 0) {T M : ℕ} {Y σ : Fin M → ℝ} {y : Nat.Primes → ℝ}
    (hy : y ∈ Explicit.cube Nat.Primes)
    (hy' : y + Explicit.dirSum (fun k => dir X χ α ε T (Y k)) σ ∈ Explicit.cube Nat.Primes)
    (p : Nat.Primes) :
    uY ε (y + Explicit.dirSum (fun k => dir X χ α ε T (Y k)) σ) p - uY ε y p =
      ∑ k, σ k * du X χ α T (Y k) p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  unfold uY
  rw [clampY_of_abs (hy' p), clampY_of_abs (hy p)]
  simp only [Pi.add_apply, Explicit.dirSum, dir]
  have e : ∑ k, σ k * ((p : ℝ) * du X χ α T (Y k) p / ε) =
      (p : ℝ) / ε * ∑ k, σ k * du X χ α T (Y k) p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [e]
  field_simp
  ring

end supp

section scale

open Explicit

def sc (α : ℝ → ℂ) (L : ℝ) : ℝ → ℂ := fun ξ => α (L⁻¹ * ξ)

def cj (α : ℝ → ℂ) : ℝ → ℂ := fun v => conj (α v)

lemma bump_sc {α : ℝ → ℂ} (hα : Bump α) {L : ℝ} (hL : L ≠ 0) : Bump (sc α L) where
  smooth := hα.smooth.comp (contDiff_const.mul contDiff_id)
  supp := by
    have := hα.supp.comp_smul (inv_ne_zero hL)
    show HasCompactSupport (fun ξ => α (L⁻¹ * ξ))
    simpa [smul_eq_mul] using this

lemma bump_cj {α : ℝ → ℂ} (hα : Bump α) : Bump (cj α) where
  smooth := Complex.conjCLE.contDiff.comp hα.smooth
  supp := hα.supp.comp_left (by simp)

lemma lap_sc (α : ℝ → ℂ) {L : ℝ} (hL : 0 < L) (s : ℂ) :
    lap (sc α L) s = L * lap α (1 / 2 + L * (s - 1 / 2)) := by
  have h := Measure.integral_comp_mul_left
    (fun y : ℝ => α y * cexp ((1 / 2 + L * (s - 1 / 2) - 1 / 2) * y)) L⁻¹
  rw [inv_inv, abs_of_pos hL] at h
  unfold lap sc
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [← smul_eq_mul (a := (L : ℂ)), Complex.coe_smul, ← h]
  congr 1
  funext ξ
  congr 2
  push_cast
  field_simp
  ring

lemma iter_sc {α : ℝ → ℂ} (hα : Bump α) (L : ℝ) (n : ℕ) :
    _root_.deriv^[n] (sc α L) = fun ξ => (L⁻¹ ^ n : ℝ) • _root_.deriv^[n] α (L⁻¹ * ξ) := by
  have := iteratedDeriv_comp_const_smul (n := n) (hα.smooth.of_le (by exact_mod_cast le_top)) L⁻¹
  simp only [iteratedDeriv_eq_iterate] at this
  exact this

lemma int_sc (f : ℝ → ℂ) {L : ℝ} (hL : 0 < L) :
    ∫ ξ, ‖f (L⁻¹ * ξ)‖ = L * ∫ v, ‖f v‖ := by
  have h := Measure.integral_comp_mul_left (fun y : ℝ => ‖f y‖) L⁻¹
  rw [inv_inv, abs_of_pos hL, smul_eq_mul] at h
  exact h

lemma int_iter_sc {α : ℝ → ℂ} (hα : Bump α) {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ∫ ξ, ‖_root_.deriv^[n] (sc α L) ξ‖ = L⁻¹ ^ n * L * ∫ v, ‖_root_.deriv^[n] α v‖ := by
  rw [iter_sc hα]
  simp only [norm_smul, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hL]
  rw [integral_const_mul, int_sc (_root_.deriv^[n] α) hL]
  ring

def Nα (α : ℝ → ℂ) : ℝ := (∫ v, ‖α v‖) + ∫ v, ‖_root_.deriv^[3] α v‖

lemma Nα_nonneg (α : ℝ → ℂ) : 0 ≤ Nα α :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

lemma N_sc_le {α : ℝ → ℂ} (hα : Bump α) {L : ℝ} (hL : 1 ≤ L) :
    (∫ ξ, ‖sc α L ξ‖) + ∫ ξ, ‖_root_.deriv^[3] (sc α L) ξ‖ ≤ L * Nα α := by
  have hL0 : 0 < L := by linarith
  have e1 : ∫ ξ, ‖sc α L ξ‖ = L * ∫ v, ‖α v‖ := int_sc α hL0
  rw [e1, int_iter_sc hα hL0, Nα, mul_add]
  have h3 : 0 ≤ ∫ v, ‖_root_.deriv^[3] α v‖ := integral_nonneg fun _ => norm_nonneg _
  have hi : L⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)
  have : L⁻¹ ^ 3 * L * ∫ v, ‖_root_.deriv^[3] α v‖ ≤ L * ∫ v, ‖_root_.deriv^[3] α v‖ := by
    have := mul_le_mul_of_nonneg_right hi (mul_nonneg hL0.le h3)
    nlinarith
  linarith

lemma Nα_cj (α : ℝ → ℂ) (hα : Bump α) : Nα (cj α) = Nα α := by
  have hd : ∀ n, _root_.deriv^[n] (cj α) = cj (_root_.deriv^[n] α) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext v
      have hd : DifferentiableAt ℝ (_root_.deriv^[n] α) v :=
        ((hα.iterate n).smooth.differentiable (by simp)) v
      exact (hd.hasDerivAt.star).deriv
  simp only [Nα, hd, cj, norm_conj]

end scale

section decay

open Explicit

lemma iter_zero_above {h : ℝ → ℂ} {B₀ : ℝ} (hs : ∀ ξ, B₀ < ξ → h ξ = 0) :
    ∀ N : ℕ, ∀ ξ, B₀ < ξ → (_root_.deriv^[N] h) ξ = 0 := by
  intro N
  induction N with
  | zero => simpa using hs
  | succ N ih =>
    intro ξ hξ
    rw [Function.iterate_succ_apply']
    have hev : (_root_.deriv^[N] h) =ᶠ[nhds ξ] fun _ => 0 :=
      eventually_of_mem (Ioi_mem_nhds hξ) fun x hx => ih x hx
    rw [hev.deriv_eq]
    simp

lemma lap_le_supp {h : ℝ → ℂ} (hi : Integrable fun ξ => ‖h ξ‖) {a b : ℝ}
    (ha : ∀ ξ, ξ < a → h ξ = 0) (hb : ∀ ξ, b < ξ → h ξ = 0) (s : ℂ) :
    ‖lap h s‖ ≤ Real.exp (max ((s.re - 1 / 2) * a) ((s.re - 1 / 2) * b)) * ∫ ξ, ‖h ξ‖ := by
  rw [lap, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, Complex.norm_exp, mul_comm]
  by_cases h1 : ξ < a
  · simp [ha ξ h1]
  by_cases h2 : b < ξ
  · simp [hb ξ h2]
  push Not at h1 h2
  gcongr
  have : ((s - 1 / 2) * (ξ : ℂ)).re = (s.re - 1 / 2) * ξ := by simp
  rw [this]
  rcases le_total 0 (s.re - 1 / 2) with hr | hr
  · exact (mul_le_mul_of_nonneg_left h2 hr).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left h1 hr).trans (le_max_left _ _)

lemma one_add_pow_le (x : ℝ) (hx : 0 ≤ x) (N : ℕ) : (1 + x) ^ N ≤ 2 ^ N * (1 + x ^ N) := by
  have h1 : 1 + x ≤ 2 * max 1 x := by
    have := le_max_left 1 x
    have := le_max_right 1 x
    linarith
  have h2 : (1 + x) ^ N ≤ (2 * max 1 x) ^ N := pow_le_pow_left₀ (by positivity) h1 N
  rw [mul_pow] at h2
  have h3 : max 1 x ^ N ≤ 1 + x ^ N := by
    rcases le_total 1 x with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg hx N]
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hx N]
  calc (1 + x) ^ N ≤ 2 ^ N * max 1 x ^ N := h2
    _ ≤ 2 ^ N * (1 + x ^ N) := by gcongr

lemma lap_decayN {h : ℝ → ℂ} (hb : Bump h) {a b : ℝ}
    (ha : ∀ ξ, ξ < a → h ξ = 0) (hbb : ∀ ξ, b < ξ → h ξ = 0) (N : ℕ) (s : ℂ) :
    (1 + |s.im|) ^ N * ‖lap h s‖ ≤
      2 ^ N * Real.exp (max ((s.re - 1 / 2) * a) ((s.re - 1 / 2) * b)) *
        ((∫ ξ, ‖h ξ‖) + ∫ ξ, ‖_root_.deriv^[N] h ξ‖) := by
  have h0 := lap_le_supp hb.integrable_norm ha hbb s
  have hN := lap_le_supp (hb.iterate N).integrable_norm (iterate_deriv_zero_below ha N)
    (iter_zero_above hbb N) s
  have hi := hb.lap_iterate N s
  have hn : ‖s - 1 / 2‖ ^ N * ‖lap h s‖ = ‖lap (_root_.deriv^[N] h) s‖ := by
    rw [← norm_pow, ← norm_mul, hi, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have him : |s.im| ≤ ‖s - 1 / 2‖ := by
    calc |s.im| = |(s - 1 / 2).im| := by simp
      _ ≤ ‖s - 1 / 2‖ := Complex.abs_im_le_norm _
  have hp := one_add_pow_le |s.im| (abs_nonneg _) N
  have hpow : |s.im| ^ N ≤ ‖s - 1 / 2‖ ^ N := pow_le_pow_left₀ (abs_nonneg _) him N
  have hL := norm_nonneg (lap h s)
  have hE := Real.exp_pos (max ((s.re - 1 / 2) * a) ((s.re - 1 / 2) * b))
  calc (1 + |s.im|) ^ N * ‖lap h s‖ ≤ 2 ^ N * (1 + ‖s - 1 / 2‖ ^ N) * ‖lap h s‖ := by
        gcongr
        exact hp.trans (by gcongr)
    _ = 2 ^ N * (‖lap h s‖ + ‖lap (_root_.deriv^[N] h) s‖) := by rw [← hn]; ring
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        nlinarith

end decay

section alg

variable [DecidableEq ι] {X : Chars ι} {χ : ι} {α : ℝ → ℂ} {a b : ℝ}

lemma linD_eq_sum (A : Data ι) (hαa : ∀ v, v ≤ a → α v = 0) (hαb : ∀ v, b ≤ v → α v = 0)
    (T : ℕ) (Y : ℝ) (i : ι) (z : ℂ) :
    A.linD (du X χ α T Y) i z = ∑ p ∈ Sp b T,
      (du X χ α T Y p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)) := by
  unfold linD
  exact tsum_eq_sum fun p hp => by simp [du_supp hαa hαb hp]

lemma dLin_dirSum (A : Data ι) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≠ 0) (hεκ : ε ≤ A.κ)
    (hαa : ∀ v, v ≤ a → α v = 0) (hαb : ∀ v, b ≤ v → α v = 0)
    {T M : ℕ} {Y σ : Fin M → ℝ} {y : Nat.Primes → ℝ}
    (hy : y ∈ Explicit.cube Nat.Primes)
    (hy' : y + Explicit.dirSum (fun k => dir X χ α ε T (Y k)) σ ∈ Explicit.cube Nat.Primes)
    (i : ι) (z : ℂ) :
    (A.atY hε0 hεκ y).dLin (uY ε (y + Explicit.dirSum (fun k => dir X χ α ε T (Y k)) σ)) i z =
      ∑ k, (σ k : ℂ) * A.linD (du X χ α T (Y k)) i z := by
  simp_rw [linD_eq_sum A hαa hαb, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold dLin
  rw [tsum_eq_sum (s := Sp b T) fun p hp => ?_]
  · refine Finset.sum_congr rfl fun p _ => ?_
    have e := uY_dirSum hε hy hy' p
    simp only [atY, withU] at e ⊢
    rw [e]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · have e := uY_dirSum hε hy hy' p
    simp only [atY, withU] at e ⊢
    rw [e]
    simp [du_supp hαa hαb hp]

end alg

section decomp

open Explicit

variable {X : Chars ι} {χ : ι} {α : ℝ → ℂ} {a b : ℝ}

lemma alpha_mem (hαb : ∀ v, b ≤ v → α v = 0) {T : ℕ}
    {p : Nat.Primes} (hL : Real.log T ≠ 0) (h : α (vp T p) ≠ 0) : p ∈ Sp b T := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  have hT : 2 ≤ T := by
    by_contra hT
    push Not at hT
    interval_cases T <;> simp at hL
  have hlT0 : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  have h2 : vp T p < b := by
    by_contra h2
    exact h (hαb _ (not_lt.mp h2))
  unfold vp at h2
  rw [div_lt_iff₀ hlT0] at h2
  refine mem_Sp ?_
  rw [← Real.exp_log hp0, Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < T))]
  exact Real.exp_lt_exp.mpr (by linarith)

lemma du_cterm (X : Chars ι) (χ ν : ι) (α : ℝ → ℂ) (T : ℕ) (Y : ℝ) (p : Nat.Primes) (z : ℂ) :
    ((du X χ α T Y p : ℝ) : ℂ) * X.val ν p * (p : ℂ) ^ (-(1 / 2 + z)) =
      I / (Real.log T : ℂ) * (X.val ν p * conj (X.val χ p) * (Real.log p : ℂ) *
        sc α (Real.log T) (Real.log p) * ((p : ℕ) : ℂ) ^ (-(1 + z - Y * I))) -
      I / (Real.log T : ℂ) * (X.val ν p * conj (X.val (X.bar χ) p) * (Real.log p : ℂ) *
        sc (cj α) (Real.log T) (Real.log p) * ((p : ℕ) : ℂ) ^ (-(1 + z + Y * I))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  rw [X.val_bar, Complex.conj_conj]
  simp only [sc, cj, du, vp, inv_mul_eq_div, cpow_prime_eq]
  set l := Real.log (p : ℝ) with hl
  set L := Real.log (T : ℝ) with hL
  set c := X.val χ p
  set n := X.val ν p
  set A := α (l / L)
  set E := cexp (Y * I * l)
  set e2 := cexp (-(1 / 2 + z) * l)
  set sq := cexp ((1 / 2 : ℂ) * l)
  have hs : ((Real.sqrt p : ℝ) : ℂ) = sq := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0, Complex.ofReal_exp]
    congr 1
    rw [Complex.ofReal_mul, mul_comm]
    congr 1
    norm_num
  have hsne : sq ≠ 0 := Complex.exp_ne_zero _
  have k1 : cexp (-(1 + z - Y * I) * l) = E * e2 / sq := by
    rw [eq_div_iff hsne, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have k2 : cexp (-(1 + z + Y * I) * l) = conj E * e2 / sq := by
    rw [eq_div_iff hsne, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [k1, k2, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.re_eq_add_conj,
    hs]
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_conj]
  by_cases hL0 : (L : ℂ) = 0
  · simp [hL0]
  field_simp
  ring

lemma linD_du_psum [DecidableEq ι] (A : Data ι) (hαa : ∀ v, v ≤ a → α v = 0)
    (hαb : ∀ v, b ≤ v → α v = 0) (χ : ι) (T : ℕ) (Y : ℝ) (ν : ι) (z : ℂ) :
    A.linD (du A.X χ α T Y) ν z =
      I / (Real.log T : ℂ) * psum A.X ν χ (sc α (Real.log T)) (1 + z - Y * I) -
      I / (Real.log T : ℂ) * psum A.X ν (A.X.bar χ) (sc (cj α) (Real.log T)) (1 + z + Y * I) := by
  by_cases hL : Real.log T = 0
  · have h0 : ∀ p, du A.X χ α T Y p = 0 := fun p => by simp [du, hL]
    simp [linD, h0, hL]
  have hz : ∀ p, p ∉ Sp b T → α (vp T p) = 0 := fun p hp => by
    by_contra h
    exact hp (alpha_mem hαb hL h)
  have hz' : ∀ p : Nat.Primes, p ∉ Sp b T → sc α (Real.log T) (Real.log p) = 0 := fun p hp => by
    have := hz p hp
    simp only [sc, inv_mul_eq_div]
    exact this
  have hz'' : ∀ p : Nat.Primes, p ∉ Sp b T → sc (cj α) (Real.log T) (Real.log p) = 0 :=
    fun p hp => by
      have := hz p hp
      simp only [sc, cj, inv_mul_eq_div]
      unfold vp at this
      rw [this, map_zero]
  rw [linD_eq_sum A hαa hαb, psum, psum, tsum_eq_sum (s := Sp b T) fun p hp => by simp [hz' p hp],
    tsum_eq_sum (s := Sp b T) fun p hp => by simp [hz'' p hp], Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => du_cterm A.X χ ν α T Y p z

end decomp

section gest

open Explicit

variable [DecidableEq ι] {α : ℝ → ℂ} {a b : ℝ}

lemma psum_sc_le (A : Data ι) {β : ℝ → ℂ} (hβ : Bump β) (ha : 0 ≤ a)
    (hβa : ∀ v, v ≤ a → β v = 0) {L : ℝ} (hL : 1 ≤ L) (i j : ι) {x t : ℝ}
    (hx : -A.P.θ ≤ x) (Y' : ℝ) :
    ‖psum A.X i j (sc β L) (1 + pt x t + Y' * I) -
        (if i = j then lap (sc β L) (1 / 2 - pt x t - Y' * I) else 0)‖ ≤
      2 * Real.exp (-(a * L) / 4) * L * Nα β *
        (A.CH * (Real.log (A.X.q i * A.X.q j * (2 + |t + Y'|)) + 1) + 4) := by
  have hθ := A.P.θ_pos
  have hθ' := A.P.θ_lt
  have hL0 : 0 < L := by linarith
  have hw_re : (1 + pt x t + Y' * I).re = 1 + x := by simp [pt]
  have hw_im : (1 + pt x t + Y' * I).im = t + Y' := by simp [pt]
  have hs : ∀ ξ, ξ < a * L → sc β L ξ = 0 := by
    intro ξ hξ
    simp only [sc]
    apply hβa
    rw [inv_mul_eq_div, div_le_iff₀ hL0]
    linarith
  have key := psum_sub_le A.K (by linarith) (bump_sc hβ hL0.ne') hs i j
    (w := 1 + pt x t + Y' * I) (c' := 1 / 4 - A.P.θ - x) (by linarith)
    (by rw [hw_re]; linarith) (by rw [hw_re]; linarith)
  rw [hw_re, hw_im, show (3 / 2 : ℂ) - (1 + pt x t + Y' * I) = 1 / 2 - pt x t - Y' * I by ring]
    at key
  refine key.trans ?_
  have hCH := kernel_CH_nonneg A.K i
  have hq := logq_nonneg A.X i j (t + Y')
  have e1 : Real.exp ((1 / 4 - A.P.θ - x - 1 / 2) * (a * L)) ≤ Real.exp (-(a * L) / 4) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ a * L := mul_nonneg ha hL0.le
    nlinarith
  have e2 : 1 / (3 / 2 - (1 + x) - (1 / 4 - A.P.θ - x)) ≤ 4 := by
    rw [show 3 / 2 - (1 + x) - (1 / 4 - A.P.θ - x) = 1 / 4 + A.P.θ by ring, div_le_iff₀ (by linarith)]
    linarith
  have e3 := N_sc_le hβ hL
  have hN : 0 ≤ (∫ ξ, ‖sc β L ξ‖) + ∫ ξ, ‖_root_.deriv^[3] (sc β L) ξ‖ :=
    add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have hd : 0 < 3 / 2 - (1 + x) - (1 / 4 - A.P.θ - x) := by linarith
  have hpos1 : 0 ≤ A.CH * (Real.log (A.X.q i * A.X.q j * (2 + |t + Y'|)) + 1) +
      1 / (3 / 2 - (1 + x) - (1 / 4 - A.P.θ - x)) := by positivity
  have hpos2 : 0 ≤ 2 * Real.exp (-(a * L) / 4) * (L * Nα β) := by
    have := Nα_nonneg β
    positivity
  calc 2 * Real.exp ((1 / 4 - A.P.θ - x - 1 / 2) * (a * L)) *
        ((∫ ξ, ‖sc β L ξ‖) + ∫ ξ, ‖_root_.deriv^[3] (sc β L) ξ‖) *
        (A.CH * (Real.log (A.X.q i * A.X.q j * (2 + |t + Y'|)) + 1) +
          1 / (3 / 2 - (1 + x) - (1 / 4 - A.P.θ - x)))
      ≤ 2 * Real.exp (-(a * L) / 4) * (L * Nα β) *
        (A.CH * (Real.log (A.X.q i * A.X.q j * (2 + |t + Y'|)) + 1) + 4) := by
        gcongr
    _ = _ := by ring

def mainP (A : Data ι) (χ : ι) (α : ℝ → ℂ) (T : ℕ) (Y : ℝ) (ν : ι) (z : ℂ) : ℂ :=
  I / (Real.log T : ℂ) * ((if ν = χ then lap (sc α (Real.log T)) (1 / 2 - z - (-Y) * I) else 0) -
    (if ν = A.X.bar χ then lap (sc (cj α) (Real.log T)) (1 / 2 - z - Y * I) else 0))

def errP (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a : ℝ) (T : ℕ) (Y : ℝ) (ν : ι) (t : ℝ) : ℝ :=
  2 * Real.exp (-(a * Real.log T) / 4) * Nα α *
    ((A.CH * (Real.log (A.X.q ν * A.X.q χ * (2 + |t + -Y|)) + 1) + 4) +
      (A.CH * (Real.log (A.X.q ν * A.X.q (A.X.bar χ) * (2 + |t + Y|)) + 1) + 4))

lemma g_sub_main (A : Data ι) (hα : Bump α) (ha : 0 ≤ a) (hαa : ∀ v, v ≤ a → α v = 0)
    (hαb : ∀ v, b ≤ v → α v = 0) (χ : ι) {T : ℕ} (hT : 1 ≤ Real.log T) (Y : ℝ) (ν : ι)
    {x t : ℝ} (hx : -A.P.θ ≤ x) :
    ‖A.linD (du A.X χ α T Y) ν (pt x t) - mainP A χ α T Y ν (pt x t)‖ ≤
      errP A χ α a T Y ν t := by
  have hL0 : 0 < Real.log T := by linarith
  have hcj : ∀ v, v ≤ a → cj α v = 0 := fun v hv => by simp [cj, hαa v hv]
  have k1 := psum_sc_le A hα ha hαa hT ν χ (t := t) hx (-Y)
  have k2 := psum_sc_le A (bump_cj hα) ha hcj hT ν (A.X.bar χ) (t := t) hx Y
  rw [Nα_cj α hα] at k2
  rw [linD_du_psum A hαa hαb χ T Y ν (pt x t), mainP,
    show 1 + pt x t - Y * I = 1 + pt x t + (-Y : ℝ) * I by push_cast; ring]
  have hn : ‖I / (Real.log T : ℂ)‖ = (Real.log T)⁻¹ := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hL0.le, one_div]
  have e : I / (Real.log T : ℂ) * psum A.X ν χ (sc α (Real.log T)) (1 + pt x t + (-Y : ℝ) * I) -
      I / (Real.log T : ℂ) * psum A.X ν (A.X.bar χ) (sc (cj α) (Real.log T)) (1 + pt x t + Y * I) -
      I / (Real.log T : ℂ) * ((if ν = χ then lap (sc α (Real.log T)) (1 / 2 - pt x t - (-Y) * I)
        else 0) - (if ν = A.X.bar χ then lap (sc (cj α) (Real.log T)) (1 / 2 - pt x t - Y * I)
        else 0)) =
      I / (Real.log T : ℂ) * ((psum A.X ν χ (sc α (Real.log T)) (1 + pt x t + (-Y : ℝ) * I) -
        (if ν = χ then lap (sc α (Real.log T)) (1 / 2 - pt x t - (-Y : ℝ) * I) else 0)) -
        (psum A.X ν (A.X.bar χ) (sc (cj α) (Real.log T)) (1 + pt x t + Y * I) -
        (if ν = A.X.bar χ then lap (sc (cj α) (Real.log T)) (1 / 2 - pt x t - Y * I) else 0))) := by
    push_cast
    ring
  rw [e, norm_mul, hn]
  have hsub := norm_sub_le
    (psum A.X ν χ (sc α (Real.log T)) (1 + pt x t + (-Y : ℝ) * I) -
      (if ν = χ then lap (sc α (Real.log T)) (1 / 2 - pt x t - (-Y : ℝ) * I) else 0))
    (psum A.X ν (A.X.bar χ) (sc (cj α) (Real.log T)) (1 + pt x t + Y * I) -
      (if ν = A.X.bar χ then lap (sc (cj α) (Real.log T)) (1 / 2 - pt x t - Y * I) else 0))
  have hinv : 0 ≤ (Real.log T)⁻¹ := inv_nonneg.mpr hL0.le
  calc (Real.log T)⁻¹ * ‖_‖ ≤ (Real.log T)⁻¹ *
        (2 * Real.exp (-(a * Real.log T) / 4) * Real.log T * Nα α *
          (A.CH * (Real.log (A.X.q ν * A.X.q χ * (2 + |t + -Y|)) + 1) + 4) +
        2 * Real.exp (-(a * Real.log T) / 4) * Real.log T * Nα α *
          (A.CH * (Real.log (A.X.q ν * A.X.q (A.X.bar χ) * (2 + |t + Y|)) + 1) + 4)) := by
        gcongr
        exact hsub.trans (add_le_add k1 k2)
    _ = _ := by
        unfold errP
        field_simp

def NN (α : ℝ → ℂ) (N : ℕ) : ℝ := (∫ v, ‖α v‖) + ∫ v, ‖_root_.deriv^[N] α v‖

lemma NN_nonneg (α : ℝ → ℂ) (N : ℕ) : 0 ≤ NN α N :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

lemma iter_cj {α : ℝ → ℂ} (hα : Bump α) (n : ℕ) :
    _root_.deriv^[n] (cj α) = cj (_root_.deriv^[n] α) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext v
    have hd : DifferentiableAt ℝ (_root_.deriv^[n] α) v :=
      ((hα.iterate n).smooth.differentiable (by simp)) v
    exact (hd.hasDerivAt.star).deriv

lemma NN_cj {α : ℝ → ℂ} (hα : Bump α) (N : ℕ) : NN (cj α) N = NN α N := by
  simp only [NN, iter_cj hα, cj, norm_conj]

lemma lap_main_le {β : ℝ → ℂ} (hβ : Bump β) (ha : 0 ≤ a) (hab : a ≤ b)
    (hβa : ∀ v, v ≤ a → β v = 0) (hβb : ∀ v, b ≤ v → β v = 0) {L θ : ℝ} (hL : 1 ≤ L)
    (hθ : 0 ≤ θ) {x : ℝ} (hx : -θ ≤ x) (u : ℝ) (N : ℕ) :
    (1 + |u|) ^ N * ‖lap β (1 / 2 - L * x + L * u * I)‖ ≤
      2 ^ N * Real.exp (L * θ * b) * NN β N := by
  have h := lap_decayN hβ (a := a) (b := b) (fun ξ hξ => hβa ξ hξ.le) (fun ξ hξ => hβb ξ hξ.le) N
    (1 / 2 - L * x + L * u * I)
  have hre : (1 / 2 - (L : ℂ) * x + L * u * I).re - 1 / 2 = -(L * x) := by simp
  have him : (1 / 2 - (L : ℂ) * x + L * u * I).im = L * u := by simp
  rw [hre, him] at h
  have hL0 : 0 ≤ L := by linarith
  have hm : max (-(L * x) * a) (-(L * x) * b) ≤ L * θ * b := by
    apply max_le
    · have h1 : -(L * x) ≤ L * θ := by nlinarith
      have h2 : -(L * x) * a ≤ L * θ * a := mul_le_mul_of_nonneg_right h1 ha
      have h3 : L * θ * a ≤ L * θ * b := mul_le_mul_of_nonneg_left hab (by positivity)
      linarith
    · have h1 : -(L * x) ≤ L * θ := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (ha.trans hab)
  have hu : (1 + |u|) ^ N ≤ (1 + |L * u|) ^ N := by
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_mul, abs_of_nonneg hL0]
    nlinarith [abs_nonneg u]
  calc (1 + |u|) ^ N * ‖lap β (1 / 2 - L * x + L * u * I)‖ ≤
        (1 + |L * u|) ^ N * ‖lap β (1 / 2 - L * x + L * u * I)‖ := by gcongr
    _ ≤ _ := h.trans (by
        unfold NN
        gcongr)

lemma mainP_term1 (α : ℝ → ℂ) {L : ℝ} (hL : 0 < L) (Y x t : ℝ) :
    I / (L : ℂ) * lap (sc α L) (1 / 2 - pt x t - (-Y) * I) =
      I * lap α (1 / 2 - L * x + L * (Y - t) * I) := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [lap_sc α hL]
  field_simp
  congr 2
  simp only [pt]
  ring

lemma mainP_term2 (α : ℝ → ℂ) {L : ℝ} (hL : 0 < L) (Y x t : ℝ) :
    I / (L : ℂ) * lap (sc (cj α) L) (1 / 2 - pt x t - Y * I) =
      I * lap (cj α) (1 / 2 - L * x + L * (-(t + Y)) * I) := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [lap_sc (cj α) hL]
  field_simp
  congr 2
  simp only [pt]
  ring

def MC (α : ℝ → ℂ) (θ b : ℝ) (N : ℕ) (T : ℕ) : ℝ := 2 ^ N * Real.exp (Real.log T * θ * b) * NN α N

lemma mainP_le (A : Data ι) (hα : Bump α) (ha : 0 ≤ a) (hab : a ≤ b)
    (hαa : ∀ v, v ≤ a → α v = 0) (hαb : ∀ v, b ≤ v → α v = 0) (χ : ι) {T : ℕ}
    (hT : 1 ≤ Real.log T) (Y : ℝ) (ν : ι) {x t : ℝ} (hx : -A.P.θ ≤ x) (N : ℕ) :
    ‖mainP A χ α T Y ν (pt x t)‖ ≤
      (if ν = χ then MC α A.P.θ b N T / (1 + |t - Y|) ^ N else 0) +
        (if ν = A.X.bar χ then MC α A.P.θ b N T / (1 + |t + Y|) ^ N else 0) := by
  have hL0 : 0 < Real.log T := by linarith
  have hθ := A.P.θ_pos.le
  have hcja : ∀ v, v ≤ a → cj α v = 0 := fun v hv => by simp [cj, hαa v hv]
  have hcjb : ∀ v, b ≤ v → cj α v = 0 := fun v hv => by simp [cj, hαb v hv]
  have b1 := lap_main_le hα ha hab hαa hαb hT hθ hx (Y - t) N
  have b2 := lap_main_le (bump_cj hα) ha hab hcja hcjb hT hθ hx (-(t + Y)) N
  rw [NN_cj hα] at b2
  have p1 : 0 < (1 + |Y - t|) ^ N := by positivity
  have p2 : 0 < (1 + |-(t + Y)|) ^ N := by positivity
  have c1 : ‖I * lap α (1 / 2 - Real.log T * x + Real.log T * (Y - t) * I)‖ ≤
      MC α A.P.θ b N T / (1 + |t - Y|) ^ N := by
    simp only [Complex.ofReal_sub] at b1
    rw [norm_mul, Complex.norm_I, one_mul, abs_sub_comm t Y]
    refine (le_div_iff₀ p1).mpr ?_
    rw [mul_comm]
    unfold MC
    exact b1
  have c2 : ‖I * lap (cj α) (1 / 2 - Real.log T * x + Real.log T * (-(t + Y)) * I)‖ ≤
      MC α A.P.θ b N T / (1 + |t + Y|) ^ N := by
    simp only [Complex.ofReal_neg, Complex.ofReal_add] at b2
    rw [norm_mul, Complex.norm_I, one_mul, ← abs_neg (t + Y)]
    refine (le_div_iff₀ p2).mpr ?_
    rw [mul_comm]
    unfold MC
    exact b2
  unfold mainP
  rw [mul_sub]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · rw [mainP_term1 α hL0]; exact c1
    · simp
  · split_ifs
    · rw [mainP_term2 α hL0]; exact c2
    · simp

lemma mainP_im (α : ℝ → ℂ) {T : ℕ} (hT : 0 < Real.log T) (Y t : ℝ) :
    (I / (Real.log T : ℂ) * lap (sc α (Real.log T)) (1 / 2 - pt 0 t - (-Y) * I)).im =
      (lap α (1 / 2 - ((t - Y) * Real.log T : ℝ) * I)).re := by
  rw [mainP_term1 α hT]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  congr 2
  push_cast
  ring

lemma log_qq_le (A : Data ι) (ν j : ι) (t Y : ℝ) :
    Real.log (A.X.q ν * A.X.q j * (2 + |t + Y|)) ≤
      A.Γ.ℓ ν t + Real.log (A.X.q j) + Real.log (1 + |Y|) := by
  have hq1 := A.X.q_ge ν
  have hq2 := A.X.q_ge j
  have h1 : 2 + |t + Y| ≤ (2 + |t|) * (1 + |Y|) := by
    have := abs_add_le t Y
    nlinarith [abs_nonneg t, abs_nonneg Y]
  have h2 : A.X.q ν * A.X.q j * (2 + |t + Y|) ≤ A.X.q ν * (2 + |t|) * A.X.q j * (1 + |Y|) := by
    have : A.X.q ν * A.X.q j * (2 + |t + Y|) ≤ A.X.q ν * A.X.q j * ((2 + |t|) * (1 + |Y|)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (x := A.X.q ν * (2 + |t|) * A.X.q j) (by positivity) (by positivity),
    Real.log_mul (x := A.X.q ν * (2 + |t|)) (by positivity) (by positivity)] at h3
  have h4 := A.Γ.ℓ_log ν t
  linarith

def cE (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a : ℝ) (T : ℕ) (Ym : ℝ) : ℝ :=
  2 * Real.exp (-(a * Real.log T) / 4) * Nα α *
    (A.CH * (Real.log (A.X.q χ) + Real.log (A.X.q (A.X.bar χ)) + 2 * Real.log (1 + Ym) + 4) + 8)

lemma cE_nonneg (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a : ℝ) (T : ℕ) {Ym : ℝ} (hYm : 0 ≤ Ym) :
    0 ≤ cE A χ α a T Ym := by
  have := Nα_nonneg α
  have := kernel_CH_nonneg A.K χ
  have := Real.log_nonneg (A.X.q_ge χ)
  have := Real.log_nonneg (A.X.q_ge (A.X.bar χ))
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Ym by linarith)
  unfold cE
  positivity

lemma errP_le (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a : ℝ) (T : ℕ) {Y Ym : ℝ} (hY : |Y| ≤ Ym)
    (ν : ι) (t : ℝ) : errP A χ α a T Y ν t ≤ cE A χ α a T Ym * A.Γ.ℓ ν t := by
  have hN := Nα_nonneg α
  have hCH := kernel_CH_nonneg A.K χ
  have hq1 := Real.log_nonneg (A.X.q_ge χ)
  have hq2 := Real.log_nonneg (A.X.q_ge (A.X.bar χ))
  have hY0 : 0 ≤ Ym := (abs_nonneg Y).trans hY
  have hlY : Real.log (1 + |Y|) ≤ Real.log (1 + Ym) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlY0 : 0 ≤ Real.log (1 + |Y|) := Real.log_nonneg (by linarith [abs_nonneg Y])
  have l1 := log_qq_le A ν χ t (-Y)
  have l2 := log_qq_le A ν (A.X.bar χ) t Y
  rw [abs_neg] at l1
  have hℓ := A.Γ.ℓ_one ν t
  have hE : 0 ≤ 2 * Real.exp (-(a * Real.log T) / 4) * Nα α := by positivity
  unfold errP cE
  rw [mul_assoc (2 * Real.exp (-(a * Real.log T) / 4) * Nα α)]
  apply mul_le_mul_of_nonneg_left _ hE
  have hlm : 0 ≤ Real.log (1 + Ym) := Real.log_nonneg (by linarith)
  set K := Real.log (A.X.q χ) + Real.log (A.X.q (A.X.bar χ)) + 2 * Real.log (1 + Ym)
  have hK : 0 ≤ K := by positivity
  have e1 : A.CH * (Real.log (A.X.q ν * A.X.q χ * (2 + |t + -Y|)) + 1) + 4 +
      (A.CH * (Real.log (A.X.q ν * A.X.q (A.X.bar χ) * (2 + |t + Y|)) + 1) + 4) ≤
      A.CH * (2 * A.Γ.ℓ ν t + K + 2) + 8 := by
    have : Real.log (A.X.q ν * A.X.q χ * (2 + |t + -Y|)) +
        Real.log (A.X.q ν * A.X.q (A.X.bar χ) * (2 + |t + Y|)) ≤ 2 * A.Γ.ℓ ν t + K := by
      simp only [K]
      linarith
    nlinarith
  refine e1.trans ?_
  nlinarith [mul_nonneg hCH hK]

def ip (N : ℕ) (u : ℝ) : ℝ := ((1 + |u|) ^ N)⁻¹

lemma ip_nonneg (N : ℕ) (u : ℝ) : 0 ≤ ip N u := by unfold ip; positivity

lemma ip_le_one (N : ℕ) (u : ℝ) : ip N u ≤ 1 := by
  unfold ip
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg u]))

lemma ip_continuous (N : ℕ) (c : ℝ) : Continuous fun t => ip N (t - c) := by
  unfold ip
  exact ((continuous_const.add ((continuous_id.sub continuous_const).abs)).pow N).inv₀
    fun t => (pow_pos (by positivity : (0 : ℝ) < 1 + |t - c|) N).ne'

def Bs (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a b : ℝ) (N T : ℕ) {M : ℕ} (Y σ : Fin M → ℝ)
    (ν : ι) (t : ℝ) : ℝ :=
  cE A χ α a T (2 * T) * (∑ k, |σ k|) * A.Γ.ℓ ν t +
    (if ν = χ ∨ ν = A.X.bar χ then
      MC α A.P.θ b N T * ∑ k, |σ k| * (ip N (t - Y k) + ip N (t + Y k)) else 0)

lemma Bs_neg (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a b : ℝ) (N T : ℕ) {M : ℕ} (Y σ : Fin M → ℝ)
    (ν : ι) (t : ℝ) : Bs A χ α a b N T Y σ ν (-t) = Bs A χ α a b N T Y σ ν t := by
  have e : ∑ k, |σ k| * (ip N (-t - Y k) + ip N (-t + Y k)) =
      ∑ k, |σ k| * (ip N (t - Y k) + ip N (t + Y k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold ip
    rw [show -t - Y k = -(t + Y k) by ring, show -t + Y k = -(t - Y k) by ring, abs_neg, abs_neg]
    ring
  unfold Bs
  rw [A.Γ.ℓ_even, e]

lemma Bs_bar (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a b : ℝ) (N T : ℕ) {M : ℕ} (Y σ : Fin M → ℝ)
    (ν : ι) (t : ℝ) : Bs A χ α a b N T Y σ (A.X.bar ν) t = Bs A χ α a b N T Y σ ν t := by
  unfold Bs
  rw [A.Γ.ℓ_bar]
  have e : (A.X.bar ν = χ ∨ A.X.bar ν = A.X.bar χ) ↔ (ν = χ ∨ ν = A.X.bar χ) := by
    constructor
    · rintro (h | h)
      · right; rw [← h, A.X.bar_bar]
      · left; rw [← A.X.bar_bar ν, h, A.X.bar_bar]
    · rintro (h | h)
      · right; rw [h]
      · left; rw [h, A.X.bar_bar]
  simp only [e]

lemma Bs_nonneg (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a b : ℝ) (N T : ℕ) {M : ℕ} (Y σ : Fin M → ℝ)
    (ν : ι) (t : ℝ) : 0 ≤ Bs A χ α a b N T Y σ ν t := by
  have h1 := cE_nonneg A χ α a T (Ym := 2 * T) (by positivity)
  have h2 : 0 ≤ MC α A.P.θ b N T := by
    have := NN_nonneg α N
    unfold MC
    positivity
  have h3 := A.Γ.ℓ_one ν t
  have h4 : 0 ≤ ∑ k, |σ k| * (ip N (t - Y k) + ip N (t + Y k)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _)
      (add_nonneg (ip_nonneg _ _) (ip_nonneg _ _))
  have h5 : 0 ≤ ∑ k, |σ k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have h6 : 0 ≤ cE A χ α a T (2 * T) * (∑ k, |σ k|) * A.Γ.ℓ ν t :=
    mul_nonneg (mul_nonneg h1 h5) (by linarith)
  unfold Bs
  split_ifs
  · exact add_nonneg h6 (mul_nonneg h2 h4)
  · simpa using h6

lemma Bs_le_ℓ (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a b : ℝ) (N T : ℕ) {M : ℕ} (Y σ : Fin M → ℝ)
    (ν : ι) (t : ℝ) : Bs A χ α a b N T Y σ ν t ≤
      (cE A χ α a T (2 * T) + 2 * MC α A.P.θ b N T) * (∑ k, |σ k|) * A.Γ.ℓ ν t := by
  have h1 := cE_nonneg A χ α a T (Ym := 2 * T) (by positivity)
  have h2 : 0 ≤ MC α A.P.θ b N T := by
    have := NN_nonneg α N
    unfold MC
    positivity
  have h3 := A.Γ.ℓ_one ν t
  have h5 : 0 ≤ ∑ k, |σ k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have h4 : ∑ k, |σ k| * (ip N (t - Y k) + ip N (t + Y k)) ≤ 2 * ∑ k, |σ k| := by
    calc ∑ k, |σ k| * (ip N (t - Y k) + ip N (t + Y k)) ≤ ∑ k, 2 * |σ k| := by
          refine Finset.sum_le_sum fun k _ => ?_
          have := ip_le_one N (t - Y k)
          have := ip_le_one N (t + Y k)
          nlinarith [abs_nonneg (σ k)]
      _ = 2 * ∑ k, |σ k| := (Finset.mul_sum _ _ _).symm
  have h6 : 0 ≤ ∑ k, |σ k| * (ip N (t - Y k) + ip N (t + Y k)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _)
      (add_nonneg (ip_nonneg _ _) (ip_nonneg _ _))
  unfold Bs
  split_ifs
  · nlinarith [mul_le_mul_of_nonneg_left h4 h2, mul_nonneg h2 h5]
  · nlinarith [mul_nonneg h2 h5]

lemma Bs_continuous (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a b : ℝ) (N T : ℕ) {M : ℕ}
    (Y σ : Fin M → ℝ) (ν : ι) : Continuous (Bs A χ α a b N T Y σ ν) := by
  unfold Bs
  refine (continuous_const.mul (A.Γ.ℓ_cont ν)).add ?_
  split_ifs
  · refine continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
    refine (ip_continuous N (Y k)).add ?_
    have := ip_continuous N (-Y k)
    simpa [sub_neg_eq_add] using this
  · exact continuous_const

lemma g_le_Bs (A : Data ι) (hα : Bump α) (ha : 0 ≤ a) (hab : a ≤ b)
    (hαa : ∀ v, v ≤ a → α v = 0) (hαb : ∀ v, b ≤ v → α v = 0) (χ : ι) {T : ℕ}
    (hT : 1 ≤ Real.log T) (N : ℕ) {M : ℕ} {Y σ : Fin M → ℝ} (hY : ∀ k, |Y k| ≤ 2 * T) (ν : ι)
    {x t : ℝ} (hx : -A.P.θ ≤ x) :
    ‖∑ k, (σ k : ℂ) * A.linD (du A.X χ α T (Y k)) ν (pt x t)‖ ≤ Bs A χ α a b N T Y σ ν t := by
  have hMC : 0 ≤ MC α A.P.θ b N T := by
    have := NN_nonneg α N
    unfold MC
    positivity
  have hk : ∀ k, ‖A.linD (du A.X χ α T (Y k)) ν (pt x t)‖ ≤
      cE A χ α a T (2 * T) * A.Γ.ℓ ν t + (if ν = χ ∨ ν = A.X.bar χ then
        MC α A.P.θ b N T * (ip N (t - Y k) + ip N (t + Y k)) else 0) := by
    intro k
    have e1 := g_sub_main A hα ha hαa hαb χ hT (Y k) ν (t := t) hx
    have e2 := errP_le A χ α a T (hY k) ν t
    have e3 := mainP_le A hα ha hab hαa hαb χ hT (Y k) ν (t := t) hx N
    have e4 : ‖A.linD (du A.X χ α T (Y k)) ν (pt x t)‖ ≤
        errP A χ α a T (Y k) ν t + ‖mainP A χ α T (Y k) ν (pt x t)‖ := by
      have := norm_le_insert' (A.linD (du A.X χ α T (Y k)) ν (pt x t))
        (mainP A χ α T (Y k) ν (pt x t))
      linarith
    refine e4.trans (add_le_add e2 (e3.trans ?_))
    have i1 := ip_nonneg N (t - Y k)
    have i2 := ip_nonneg N (t + Y k)
    have q1 : MC α A.P.θ b N T / (1 + |t - Y k|) ^ N = MC α A.P.θ b N T * ip N (t - Y k) := by
      rw [ip, div_eq_mul_inv]
    have q2 : MC α A.P.θ b N T / (1 + |t + Y k|) ^ N = MC α A.P.θ b N T * ip N (t + Y k) := by
      rw [ip, div_eq_mul_inv]
    rw [q1, q2]
    have m1 := mul_nonneg hMC i1
    have m2 := mul_nonneg hMC i2
    have m3 := mul_add (MC α A.P.θ b N T) (ip N (t - Y k)) (ip N (t + Y k))
    split_ifs with c1 c2 c3 <;> first | (exfalso; tauto) | linarith
  refine (norm_sum_le _ _).trans ?_
  have hs : ∀ k, ‖(σ k : ℂ) * A.linD (du A.X χ α T (Y k)) ν (pt x t)‖ ≤
      |σ k| * (cE A χ α a T (2 * T) * A.Γ.ℓ ν t + (if ν = χ ∨ ν = A.X.bar χ then
        MC α A.P.θ b N T * (ip N (t - Y k) + ip N (t + Y k)) else 0)) := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hk k) (abs_nonneg _)
  refine (Finset.sum_le_sum fun k _ => hs k).trans (le_of_eq ?_)
  unfold Bs
  split_ifs
  · simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp only [add_zero, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

lemma int_Eℓ_ip (A : Data ι) (ν : ι) (N : ℕ) (c : ℝ) :
    Integrable fun t => A.Γ.E ν t * A.Γ.ℓ ν t * ip N (t - c) := by
  refine (A.Γ.int ν).mono' (((A.Γ.E_aesm ν).mul (A.Γ.ℓ_cont ν).aestronglyMeasurable).mul
    (ip_continuous N c).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  have hE := A.Γ.E_nonneg ν t
  have hℓ := A.Γ.ℓ_one ν t
  have i0 := ip_nonneg N (t - c)
  have i1 := ip_le_one N (t - c)
  rw [Real.norm_of_nonneg (by positivity)]
  have : A.Γ.E ν t * A.Γ.ℓ ν t * ip N (t - c) ≤ A.Γ.E ν t * A.Γ.ℓ ν t * 1 :=
    mul_le_mul_of_nonneg_left i1 (by positivity)
  nlinarith [mul_nonneg hE (by linarith : (0 : ℝ) ≤ A.Γ.ℓ ν t - 1)]

lemma int_Eℓ_le_η (A : Data ι) (ν : ι) : ∫ t, A.Γ.E ν t * A.Γ.ℓ ν t ^ 2 ≤ A.Γ.η :=
  A.Γ.summ.le_tsum ν fun j _ => integral_nonneg fun t =>
    mul_nonneg (A.Γ.E_nonneg j t) (sq_nonneg _)

lemma CE_nonneg (A : Data ι) {χ : ι} {CE bE : ℝ} (hE : ∀ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE)) :
    0 ≤ CE :=
  nonneg_of_mul_nonneg_left ((A.Γ.E_nonneg χ 0).trans (hE 0)) (Real.rpow_pos_of_pos (by positivity) _)

lemma cl_nonneg (A : Data ι) {χ : ι} {cℓ : ℝ} (hℓ : ∀ t, A.Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|))
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ cℓ + Real.log (2 + u) := by
  have h1 := (A.Γ.ℓ_one χ 0).trans (hℓ 0)
  have h2 : Real.log (2 + |(0 : ℝ)|) ≤ Real.log (2 + u) :=
    Real.log_le_log (by norm_num) (by simp only [abs_zero]; linarith)
  linarith

def Pk (A : Data ι) (CE bE cℓ : ℝ) (N T : ℕ) : ℝ :=
  CE * ((T : ℝ) / 2) ^ (-bE) * (cℓ + Real.log (2 + 3 * T)) * Real.pi +
    ((1 + (T : ℝ) / 2) ^ N)⁻¹ * A.Γ.η

lemma int_Bs_le (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a b : ℝ) {N T : ℕ} (hN : 2 ≤ N) (hT : 0 < T)
    {M : ℕ} {Y σ : Fin M → ℝ} (hY1 : ∀ k, (T : ℝ) ≤ Y k) (hY2 : ∀ k, Y k ≤ 2 * T)
    {CE bE cℓ : ℝ} (hbE : 0 ≤ bE) (hE : ∀ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE))
    (hℓ : ∀ t, A.Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|)) (ν : ι) :
    ∫ t, A.Γ.E ν t * A.Γ.ℓ ν t * Bs A χ α a b N T Y σ ν t ≤
      cE A χ α a T (2 * T) * (∑ k, |σ k|) * (∫ t, A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) +
        ((if ν = χ then 2 * MC α A.P.θ b N T * (∑ k, |σ k|) * Pk A CE bE cℓ N T else 0) +
          (if ν = A.X.bar χ then 2 * MC α A.P.θ b N T * (∑ k, |σ k|) * Pk A CE bE cℓ N T
            else 0)) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hMC : 0 ≤ MC α A.P.θ b N T := by
    have := NN_nonneg α N
    unfold MC
    positivity
  have hS1 : 0 ≤ ∑ k, |σ k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  set c := cE A χ α a T (2 * T)
  set m := MC α A.P.θ b N T
  set P := Pk A CE bE cℓ N T
  have hpeak : ∀ j, (j = χ ∨ j = A.X.bar χ) → ∀ k,
      (∫ t, A.Γ.E j t * A.Γ.ℓ j t * ip N (t - Y k)) +
        ∫ t, A.Γ.E j t * A.Γ.ℓ j t * ip N (t + Y k) ≤ 2 * P := by
    intro j hj k
    have eE : ∀ t, A.Γ.E j t = A.Γ.E χ t := by
      rcases hj with rfl | rfl
      · exact fun t => rfl
      · exact fun t => A.Γ.E_bar χ t
    have eℓ : ∀ t, A.Γ.ℓ j t = A.Γ.ℓ χ t := by
      rcases hj with rfl | rfl
      · exact fun t => rfl
      · exact fun t => A.Γ.ℓ_bar χ t
    simp only [eE, eℓ]
    have hYk : T ≤ |Y k| := by rw [abs_of_pos (by linarith [hY1 k])]; exact hY1 k
    have hYk' : |Y k| ≤ 2 * T := by rw [abs_of_pos (by linarith [hY1 k])]; exact hY2 k
    have p1 := A.Γ.peak_int χ hbE hE hℓ hT0 (c := Y k) hYk hYk' hN
    have p2 := A.Γ.peak_int χ hbE hE hℓ hT0 (c := -Y k) (by rwa [abs_neg]) (by rwa [abs_neg]) hN
    simp only [sub_neg_eq_add] at p2
    have hη := int_Eℓ_le_η A χ
    have hinv : 0 ≤ ((1 + (T : ℝ) / 2) ^ N)⁻¹ := by positivity
    have q1 : ∫ t, A.Γ.E χ t * A.Γ.ℓ χ t * ip N (t - Y k) ≤ P := by
      refine p1.trans ?_
      unfold P Pk
      gcongr
    have q2 : ∫ t, A.Γ.E χ t * A.Γ.ℓ χ t * ip N (t + Y k) ≤ P := by
      refine p2.trans ?_
      unfold P Pk
      gcongr
    linarith
  have hP0 : 0 ≤ P := by
    have := CE_nonneg A hE
    have := cl_nonneg A hℓ (u := 3 * T) (by positivity)
    have := A.Γ.η_nonneg
    unfold P Pk
    positivity
  have hI2 : Integrable fun t => A.Γ.E ν t * A.Γ.ℓ ν t ^ 2 := A.Γ.int ν
  have hIk : ∀ k, Integrable fun t => A.Γ.E ν t * A.Γ.ℓ ν t * ip N (t - Y k) +
      A.Γ.E ν t * A.Γ.ℓ ν t * ip N (t + Y k) := fun k => by
    have := int_Eℓ_ip A ν N (-Y k)
    simp only [sub_neg_eq_add] at this
    exact (int_Eℓ_ip A ν N (Y k)).add this
  by_cases hS : ν = χ ∨ ν = A.X.bar χ
  · have e : (fun t => A.Γ.E ν t * A.Γ.ℓ ν t * Bs A χ α a b N T Y σ ν t) = fun t =>
        c * (∑ k, |σ k|) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) + m * ∑ k, |σ k| *
          (A.Γ.E ν t * A.Γ.ℓ ν t * ip N (t - Y k) + A.Γ.E ν t * A.Γ.ℓ ν t * ip N (t + Y k)) := by
      funext t
      simp only [Bs, hS, ↓reduceIte, Finset.mul_sum]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        ring
    rw [e, integral_add (hI2.const_mul _) ((integrable_finsetSum _ fun k _ =>
        (hIk k).const_mul _).const_mul _), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k _ => (hIk k).const_mul _]
    have hsum : ∑ k, ∫ t, |σ k| * (A.Γ.E ν t * A.Γ.ℓ ν t * ip N (t - Y k) +
        A.Γ.E ν t * A.Γ.ℓ ν t * ip N (t + Y k)) ≤ (∑ k, |σ k|) * (2 * P) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [integral_const_mul, integral_add (int_Eℓ_ip A ν N (Y k)) (by
        have := int_Eℓ_ip A ν N (-Y k)
        simp only [sub_neg_eq_add] at this
        exact this)]
      exact mul_le_mul_of_nonneg_left (hpeak ν hS k) (abs_nonneg _)
    have hQ : 0 ≤ 2 * m * (∑ k, |σ k|) * P := by positivity
    have hm1 : m * ∑ k, ∫ t, |σ k| * (A.Γ.E ν t * A.Γ.ℓ ν t * ip N (t - Y k) +
        A.Γ.E ν t * A.Γ.ℓ ν t * ip N (t + Y k)) ≤ 2 * m * (∑ k, |σ k|) * P := by
      have := mul_le_mul_of_nonneg_left hsum hMC
      linarith
    rcases hS with h | h
    · have : (if ν = χ then 2 * m * (∑ k, |σ k|) * P else 0) = 2 * m * (∑ k, |σ k|) * P := by
        simp [h]
      have h2 : 0 ≤ (if ν = A.X.bar χ then 2 * m * (∑ k, |σ k|) * P else 0) := by
        split_ifs <;> linarith
      linarith
    · have : (if ν = A.X.bar χ then 2 * m * (∑ k, |σ k|) * P else 0) =
          2 * m * (∑ k, |σ k|) * P := by simp [h]
      have h2 : 0 ≤ (if ν = χ then 2 * m * (∑ k, |σ k|) * P else 0) := by
        split_ifs <;> linarith
      linarith
  · have h1 : ν ≠ χ := fun h => hS (Or.inl h)
    have h2 : ν ≠ A.X.bar χ := fun h => hS (Or.inr h)
    have e : (fun t => A.Γ.E ν t * A.Γ.ℓ ν t * Bs A χ α a b N T Y σ ν t) = fun t =>
        c * (∑ k, |σ k|) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by
      funext t
      simp only [Bs, hS, ↓reduceIte, add_zero]
      ring
    rw [e, integral_const_mul]
    simp [h1, h2]

lemma Wt_le (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a b : ℝ) {N T : ℕ} (hN : 2 ≤ N) (hT : 0 < T)
    {M : ℕ} {Y σ : Fin M → ℝ} (hY1 : ∀ k, (T : ℝ) ≤ Y k) (hY2 : ∀ k, Y k ≤ 2 * T)
    {CE bE cℓ : ℝ} (hbE : 0 ≤ bE) (hE : ∀ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE))
    (hℓ : ∀ t, A.Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|)) {hp hm : ι → ℝ → ℝ} {B : ℝ}
    (hpm : ∀ ν, Measurable (hp ν)) (hmm : ∀ ν, Measurable (hm ν))
    (hp0 : ∀ ν t, 0 ≤ hp ν t) (hm0 : ∀ ν t, 0 ≤ hm ν t)
    (hpB : ∀ ν t, hp ν t ≤ B) (hmB : ∀ ν t, hm ν t ≤ B)
    (hpS : ∀ ν t, hp ν t ≤ Bs A χ α a b N T Y σ ν t)
    (hmS : ∀ ν t, hm ν t ≤ Bs A χ α a b N T Y σ ν t) :
    A.Γ.Wt hp hm ≤ 4 * (∑ k, |σ k|) *
      (cE A χ α a T (2 * T) * A.Γ.η + 4 * MC α A.P.θ b N T * Pk A CE bE cℓ N T) := by
  set c := cE A χ α a T (2 * T)
  set m := MC α A.P.θ b N T
  set P := Pk A CE bE cℓ N T
  set S1 := ∑ k, |σ k|
  set Q := 2 * m * S1 * P
  have hw := A.Γ.wfun_integrable hpm hmm hp0 hm0 hpB hmB
  have hws := A.Γ.wfun_summable hpm hmm hp0 hm0 hpB hmB
  have hBs : ∀ ν, Integrable fun t => A.Γ.E ν t * A.Γ.ℓ ν t * Bs A χ α a b N T Y σ ν t := by
    intro ν
    refine ((A.Γ.int ν).const_mul ((c + 2 * m) * S1)).mono'
      (((A.Γ.E_aesm ν).mul (A.Γ.ℓ_cont ν).aestronglyMeasurable).mul
        (Bs_continuous A χ α a b N T Y σ ν).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    have hE0 := A.Γ.E_nonneg ν t
    have hℓ1 := A.Γ.ℓ_one ν t
    have hb0 := Bs_nonneg A χ α a b N T Y σ ν t
    have hb1 := Bs_le_ℓ A χ α a b N T Y σ ν t
    rw [Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hb1 (mul_nonneg hE0 (by linarith : (0 : ℝ) ≤ A.Γ.ℓ ν t))
    calc A.Γ.E ν t * A.Γ.ℓ ν t * Bs A χ α a b N T Y σ ν t ≤
          A.Γ.E ν t * A.Γ.ℓ ν t * ((c + 2 * m) * S1 * A.Γ.ℓ ν t) := this
      _ = _ := by ring
  have hpt : ∀ ν t, A.Γ.wfun hp hm ν t ≤ 4 * (A.Γ.E ν t * A.Γ.ℓ ν t * Bs A χ α a b N T Y σ ν t) := by
    intro ν t
    have hE0 := A.Γ.E_nonneg ν t
    have hℓ1 := A.Γ.ℓ_one ν t
    have k1 : hm (A.X.bar ν) (-t) ≤ Bs A χ α a b N T Y σ ν t := by
      have := hmS (A.X.bar ν) (-t)
      rwa [Bs_bar, Bs_neg] at this
    have k2 := hpS ν t
    have k3 : hm (A.X.bar (A.X.bar ν)) (-t) ≤ Bs A χ α a b N T Y σ ν t := by
      have := hmS ν (-t)
      rw [Bs_neg] at this
      rwa [A.X.bar_bar]
    have k4 : hp (A.X.bar ν) t ≤ Bs A χ α a b N T Y σ ν t := by
      have := hpS (A.X.bar ν) t
      rwa [Bs_bar] at this
    unfold GammaData.wfun GammaData.Bw
    have hEl : 0 ≤ A.Γ.E ν t * A.Γ.ℓ ν t := mul_nonneg hE0 (by linarith)
    have := mul_le_mul_of_nonneg_left
      (show hm (A.X.bar ν) (-t) + hp ν t + (hm (A.X.bar (A.X.bar ν)) (-t) + hp (A.X.bar ν) t) ≤
        4 * Bs A χ α a b N T Y σ ν t by linarith) hEl
    linarith
  have hint : ∀ ν, ∫ t, A.Γ.wfun hp hm ν t ≤ 4 * (c * S1 * (∫ t, A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) +
      ((if ν = χ then Q else 0) + (if ν = A.X.bar χ then Q else 0))) := by
    intro ν
    have h1 := integral_mono (hw ν).1 ((hBs ν).const_mul 4) (hpt ν)
    rw [integral_const_mul] at h1
    have h2 := int_Bs_le A χ α a b hN hT hY1 hY2 hbE hE hℓ (σ := σ) ν
    linarith
  have hsQ : ∀ j : ι, Summable fun ν : ι => if ν = j then Q else 0 := fun j =>
    (hasSum_ite_eq j Q).summable
  have hsg : Summable fun ν => 4 * (c * S1 * (∫ t, A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) +
      ((if ν = χ then Q else 0) + (if ν = A.X.bar χ then Q else 0))) :=
    ((A.Γ.summ.mul_left (c * S1)).add ((hsQ χ).add (hsQ (A.X.bar χ)))).mul_left 4
  have hle := Summable.tsum_le_tsum hint hws hsg
  rw [tsum_mul_left, (A.Γ.summ.mul_left (c * S1)).tsum_add ((hsQ χ).add (hsQ (A.X.bar χ))),
    (hsQ χ).tsum_add (hsQ (A.X.bar χ)), tsum_mul_left, tsum_ite_eq, tsum_ite_eq] at hle
  have e : A.Γ.Wt hp hm = ∑' ν, ∫ t, A.Γ.wfun hp hm ν t := rfl
  rw [e]
  refine hle.trans (le_of_eq ?_)
  show 4 * (c * S1 * A.Γ.η + (Q + Q)) = _
  ring

omit [DecidableEq ι] in
lemma du_abs_le (X : Chars ι) (χ : ι) {α : ℝ → ℂ} {Mα : ℝ} (hMα : ∀ v, ‖α v‖ ≤ Mα) {T : ℕ}
    (hT : 0 ≤ Real.log T) (Y : ℝ) (p : Nat.Primes) :
    |du X χ α T Y p| ≤ 2 * Mα * (Real.log p / (Real.sqrt p * Real.log T)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  have hl : 0 ≤ Real.log p / (Real.sqrt p * Real.log T) :=
    div_nonneg (Real.log_nonneg hp1) (mul_nonneg (Real.sqrt_nonneg _) hT)
  have hw : ‖I * conj (X.val χ p) * (p : ℂ) ^ ((Y : ℂ) * I) * α (vp T p)‖ ≤ Mα := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_conj,
      norm_prime_cpow]
    have h1 := X.val_norm χ p
    have h2 : ((Y : ℂ) * I).re = 0 := by simp
    rw [h2, Real.rpow_zero]
    have h3 := hMα (vp T p)
    nlinarith [norm_nonneg (X.val χ p), norm_nonneg (α (vp T p))]
  unfold du
  rw [abs_mul, abs_of_nonneg hl, mul_comm]
  have h4 : |(2 * (I * conj (X.val χ p) * (p : ℂ) ^ ((Y : ℂ) * I) * α (vp T p))).re| ≤ 2 * Mα := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_two]
    linarith
  exact mul_le_mul_of_nonneg_right h4 hl

lemma du_tau (A : Data ι) (χ : ι) {α : ℝ → ℂ} {a b Mα : ℝ}
    (hαa : ∀ v, v ≤ a → α v = 0) (hαb : ∀ v, b ≤ v → α v = 0) (hMα : ∀ v, ‖α v‖ ≤ Mα) {T : ℕ}
    (hT : 0 < Real.log T) (Y : ℝ) (p : Nat.Primes) :
    |du A.X χ α T Y p| ≤
      2 * Mα * Real.exp (-(a * A.P.θ * Real.log T)) / Real.log T * A.τ p := by
  have hM : 0 ≤ Mα := (norm_nonneg _).trans (hMα 0)
  have hτ := A.τ_pos p
  by_cases h : du A.X χ α T Y p = 0
  · rw [h, abs_zero]
    have := Real.exp_pos (-(a * A.P.θ * Real.log T))
    positivity
  obtain ⟨-, hTa, -⟩ := du_ne_zero hαa hαb h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  have hθ := A.P.θ_pos
  refine (du_abs_le A.X χ hMα hT.le Y p).trans ?_
  have e : Real.log p / (Real.sqrt p * Real.log T) =
      A.τ p * (p : ℝ) ^ (-A.P.θ) / Real.log T := by
    rw [A.τ_eq, mul_assoc, ← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero, mul_one]
    field_simp
  rw [e]
  have hpθ : (p : ℝ) ^ (-A.P.θ) ≤ Real.exp (-(a * A.P.θ * Real.log T)) := by
    have hT0 : (0 : ℝ) < T := by
      by_contra h0
      push Not at h0
      have : (T : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
      rw [this, Real.log_zero] at hT
      exact lt_irrefl _ hT
    rw [Real.rpow_def_of_pos hp0]
    apply Real.exp_le_exp.mpr
    have h1 : a * Real.log T < Real.log p := by
      have := Real.log_lt_log (by positivity) hTa
      rwa [Real.log_rpow hT0] at this
    nlinarith
  have : 2 * Mα * (A.τ p * (p : ℝ) ^ (-A.P.θ) / Real.log T) ≤
      2 * Mα * (A.τ p * Real.exp (-(a * A.P.θ * Real.log T)) / Real.log T) := by
    gcongr
  refine this.trans (le_of_eq ?_)
  ring

def phiL (α : ℝ → ℂ) (x : ℝ) : ℝ := (lap α (1 / 2 - (x : ℂ) * I)).re

lemma mainP_chi_im (A : Data ι) (hα : Bump α) (ha : 0 ≤ a) (hab : a ≤ b)
    (hαa : ∀ v, v ≤ a → α v = 0) (hαb : ∀ v, b ≤ v → α v = 0) (χ : ι) {T : ℕ}
    (hT : 1 ≤ Real.log T) (Y t : ℝ) (N : ℕ) :
    |(mainP A χ α T Y χ (pt 0 t)).im - phiL α ((t - Y) * Real.log T)| ≤
      2 ^ N * NN α N / (1 + |t + Y|) ^ N := by
  have hL0 : 0 < Real.log T := by linarith
  have hcja : ∀ v, v ≤ a → cj α v = 0 := fun v hv => by simp [cj, hαa v hv]
  have hcjb : ∀ v, b ≤ v → cj α v = 0 := fun v hv => by simp [cj, hαb v hv]
  have b2 := lap_main_le (bump_cj hα) ha hab hcja hcjb hT (le_refl (0 : ℝ))
    (x := 0) (by norm_num) (-(t + Y)) N
  rw [NN_cj hα] at b2
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one] at b2
  have p2 : 0 < (1 + |-(t + Y)|) ^ N := by positivity
  have c2 : ‖I / (Real.log T : ℂ) * lap (sc (cj α) (Real.log T)) (1 / 2 - pt 0 t - Y * I)‖ ≤
      2 ^ N * NN α N / (1 + |t + Y|) ^ N := by
    rw [mainP_term2 α hL0, norm_mul, Complex.norm_I, one_mul, ← abs_neg (t + Y),
      le_div_iff₀ p2, mul_comm]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_neg,
      Complex.ofReal_add] at b2 ⊢
    exact b2
  have e1 := mainP_im α hL0 Y t
  unfold phiL
  unfold mainP
  simp only [↓reduceIte]
  rw [mul_sub, Complex.sub_im, e1]
  have e2 : (((t - Y) * Real.log T : ℝ) : ℂ) = (((t - Y) * Real.log T : ℝ) : ℂ) := rfl
  split_ifs
  · have := Complex.abs_im_le_norm
      (I / (Real.log T : ℂ) * lap (sc (cj α) (Real.log T)) (1 / 2 - pt 0 t - Y * I))
    rw [sub_sub_cancel_left, abs_neg]
    linarith
  · simp only [mul_zero, Complex.zero_im, sub_zero, sub_self, abs_zero]
    have := NN_nonneg α N
    positivity

def lu0 (A : Data ι) (Mα a : ℝ) (T : ℕ) : ℝ :=
  2 * Mα * Real.exp (-(a * A.P.θ * Real.log T)) / Real.log T

def R1 (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a b Mα CE bE cℓ : ℝ) (N T : ℕ) : ℝ :=
  2 * ((A.CU + 2 * A.CH) / Real.pi *
      (4 * (cE A χ α a T (2 * T) * A.Γ.η + 4 * MC α A.P.θ b N T * Pk A CE bE cℓ N T)) +
    A.CU * lu0 A Mα a T)

theorem resp_core (A : Data ι) (hS : A.Small) {ε : ℝ} (hε0 : 0 < ε) (hεκ : ε ≤ A.κ)
    (hα : Bump α) (ha : 0 ≤ a) (hab : a ≤ b) (hαa : ∀ v, v ≤ a → α v = 0)
    (hαb : ∀ v, b ≤ v → α v = 0) {Mα : ℝ} (hMα : ∀ v, ‖α v‖ ≤ Mα) (χ : ι) {T : ℕ}
    (hT : 1 ≤ Real.log T) {N : ℕ} (hN : 2 ≤ N) {CE bE cℓ : ℝ} (hbE : 0 ≤ bE)
    (hE : ∀ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE))
    (hℓ : ∀ t, A.Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|)) {M : ℕ} {Y σ : Fin M → ℝ}
    (hY1 : ∀ k, (T : ℝ) ≤ Y k) (hY2 : ∀ k, Y k ≤ 2 * T) {y : Nat.Primes → ℝ}
    (hy : y ∈ Explicit.cube Nat.Primes)
    (hy' : y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ ∈ Explicit.cube Nat.Primes)
    (t : ℝ) :
    ‖(A.solY hS hε0.le hεκ (y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ)).D χ (pt 0 t) -
        (A.solY hS hε0.le hεκ y).D χ (pt 0 t) -
        ∑ k, (σ k : ℂ) * A.linD (du A.X χ α T (Y k)) χ (pt 0 t)‖ ≤
      (∑ k, |σ k|) * R1 A χ α a b Mα CE bE cℓ N T * A.Γ.ℓ χ t := by
  have hL0 : 0 < Real.log T := by linarith
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hL0
      exact absurd hL0 (lt_irrefl 0)
    · exact h
  have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
  have hθ := A.P.θ_pos
  set y' := y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ
  set A' := A.atY hε0.le hεκ y
  have hS' : A'.Small := A.small_withU hS _
  set u' := uY ε y'
  have hu' : ∀ p : Nat.Primes, |u' p| ≤ A'.κ / (p : ℝ) := A.uY_le hε0.le hεκ y'
  set S1 := ∑ k, |σ k|
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hlu : ∀ p, |u' p - A'.u p| ≤ (S1 * lu0 A Mα a T) * A'.τ p := by
    intro p
    have e : u' p - A'.u p = ∑ k, σ k * du A.X χ α T (Y k) p :=
      uY_dirSum hε0.ne' hy hy' p
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ k, |σ k * du A.X χ α T (Y k) p| ≤ |σ k| * (lu0 A Mα a T * A.τ p) := by
      intro k
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (du_tau A χ hαa hαb hMα hL0 (Y k) p) (abs_nonneg _)
    refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]
    show S1 * (lu0 A Mα a T * A.τ p) = S1 * lu0 A Mα a T * A.τ p
    ring
  set B0 := 2 * (A.κ * A.Zl)
  set hp : ι → ℝ → ℝ := fun ν s => min (Bs A χ α a b N T Y σ ν s) B0
  have hB0 : 0 ≤ B0 := by have := A.κ_nonneg; have := A.Zl_nonneg; positivity
  have hpm : ∀ ν, Measurable (hp ν) := fun ν =>
    ((Bs_continuous A χ α a b N T Y σ ν).min continuous_const).measurable
  have hp0 : ∀ ν s, 0 ≤ hp ν s := fun ν s => le_min (Bs_nonneg A χ α a b N T Y σ ν s) hB0
  have hpB : ∀ ν s, hp ν s ≤ B0 := fun ν s => min_le_right _ _
  have hpS : ∀ ν s, hp ν s ≤ Bs A χ α a b N T Y σ ν s := fun ν s => min_le_left _ _
  have hYa : ∀ k, |Y k| ≤ 2 * T := fun k => by
    rw [abs_of_nonneg (by linarith [hY1 k])]; exact hY2 k
  have hd : ∀ x : ℝ, -A.P.θ ≤ x → A.lo ≤ x → ∀ j s, ‖A'.dLin u' j (pt x s)‖ ≤ hp j s := by
    intro x hx hlx j s
    refine le_min ?_ (A'.dLin_norm_le hu' j (by rw [pt_re]; exact hlx))
    rw [dLin_dirSum A hε0.le hε0.ne' hεκ hαa hαb hy hy' j (pt x s)]
    exact g_le_Bs A hα ha hab hαa hαb χ hT N hYa j hx
  have hlo : A.lo ≤ -A.P.θ := by rw [A.lo_eq]; linarith [A.rc_pos]
  have hpd : ∀ j s, ‖A'.dLin u' j (pt A.P.θ s)‖ ≤ hp j s :=
    hd A.P.θ (by linarith) (by linarith)
  have hmd : ∀ j s, ‖A'.dLin u' j (pt (-A.P.θ) s)‖ ≤ hp j s :=
    hd (-A.P.θ) le_rfl hlo
  have hz : A'.lo ≤ (pt 0 t).re := by rw [pt_re]; show A.lo ≤ 0; linarith
  have key := fix_resp hS' hu' (A'.fixF hS') ((A'.withU u' hu').fixF (A'.small_withU hS' hu'))
    hlu hpm hpm hp0 hp0 hpB hpB hpd hmd χ hz
  have hW := Wt_le A χ α a b hN hT0 hY1 hY2 hbE hE hℓ hpm hpm hp0 hp0 hpB hpB hpS hpS
  rw [dLin_dirSum A hε0.le hε0.ne' hεκ hαa hαb hy hy' χ (pt 0 t)] at key
  refine key.trans ?_
  rw [pt_im]
  have hCU := A.CU_nonneg
  have hCH := A.CH_nonneg
  have hpi := Real.pi_pos
  have hK : 2 * K0 (A := A') hp hp (S1 * lu0 A Mα a T) ≤ S1 * R1 A χ α a b Mα CE bE cℓ N T := by
    have e1 : K0 (A := A') hp hp (S1 * lu0 A Mα a T) =
        (A.CU + 2 * A.CH) / Real.pi * A.Γ.Wt hp hp + A.CU * (S1 * lu0 A Mα a T) := rfl
    rw [e1]
    have h2 : (A.CU + 2 * A.CH) / Real.pi * A.Γ.Wt hp hp ≤ (A.CU + 2 * A.CH) / Real.pi *
        (4 * S1 * (cE A χ α a T (2 * T) * A.Γ.η +
          4 * MC α A.P.θ b N T * Pk A CE bE cℓ N T)) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    unfold R1
    nlinarith
  exact mul_le_mul_of_nonneg_right hK (zero_le_one.trans (A.Γ.ℓ_one χ t))

theorem local_resp (A : Data ι) (hS : A.Small) {ε : ℝ} (hε0 : 0 < ε) (hεκ : ε ≤ A.κ)
    (hα : Bump α) (ha : 0 ≤ a) (hab : a ≤ b) (hαa : ∀ v, v ≤ a → α v = 0)
    (hαb : ∀ v, b ≤ v → α v = 0) {Mα : ℝ} (hMα : ∀ v, ‖α v‖ ≤ Mα) (χ : ι) {T : ℕ}
    (hT : 1 ≤ Real.log T) {N : ℕ} (hN : 2 ≤ N) {CE bE cℓ : ℝ} (hbE : 0 ≤ bE)
    (hE : ∀ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE))
    (hℓ : ∀ t, A.Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|)) {M : ℕ} {Y σ : Fin M → ℝ}
    (hY1 : ∀ k, (T : ℝ) ≤ Y k) (hY2 : ∀ k, Y k ≤ 2 * T) {y : Nat.Primes → ℝ}
    (hy : y ∈ Explicit.cube Nat.Primes)
    (hy' : y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ ∈ Explicit.cube Nat.Primes)
    (t : ℝ) :
    |(A.solY hS hε0.le hεκ (y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ)).phase χ t -
        (A.solY hS hε0.le hεκ y).phase χ t - ∑ k, σ k * phiL α ((t - Y k) * Real.log T)| ≤
      (∑ k, |σ k|) * (R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T)) * A.Γ.ℓ χ t +
        ∑ k, |σ k| * (2 ^ N * NN α N * ip N (t + Y k)) := by
  have core := resp_core A hS hε0 hεκ hα ha hab hαa hαb hMα χ hT hN hbE hE hℓ hY1 hY2 hy hy' t
  rw [Sol.phase_sub]
  set D' := (A.solY hS hε0.le hεκ (y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ)).D χ
    (pt 0 t)
  set D := (A.solY hS hε0.le hεκ y).D χ (pt 0 t)
  set g : Fin M → ℂ := fun k => A.linD (du A.X χ α T (Y k)) χ (pt 0 t)
  have hYa : ∀ k, |Y k| ≤ 2 * T := fun k => by
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    rw [abs_of_nonneg (by linarith [hY1 k])]; exact hY2 k
  have hk : ∀ k, |(g k).im - phiL α ((t - Y k) * Real.log T)| ≤
      cE A χ α a T (2 * T) * A.Γ.ℓ χ t + 2 ^ N * NN α N * ip N (t + Y k) := by
    intro k
    have e1 := g_sub_main A hα ha hαa hαb χ hT (Y k) χ (t := t) (x := 0)
      (by linarith [A.P.θ_pos])
    have e2 := errP_le A χ α a T (hYa k) χ t
    have e3 := mainP_chi_im A hα ha hab hαa hαb χ hT (Y k) t N
    have e4 := Complex.abs_im_le_norm (g k - mainP A χ α T (Y k) χ (pt 0 t))
    rw [Complex.sub_im] at e4
    have e5 : 2 ^ N * NN α N / (1 + |t + Y k|) ^ N = 2 ^ N * NN α N * ip N (t + Y k) := by
      rw [ip, div_eq_mul_inv]
    rw [e5] at e3
    calc |(g k).im - phiL α ((t - Y k) * Real.log T)| =
          |((g k).im - (mainP A χ α T (Y k) χ (pt 0 t)).im) +
            ((mainP A χ α T (Y k) χ (pt 0 t)).im - phiL α ((t - Y k) * Real.log T))| := by
          ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (e4.trans (e1.trans e2)) e3)
  have hG : (∑ k, (σ k : ℂ) * g k).im = ∑ k, σ k * (g k).im := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.im_ofReal_mul]
  have h1 := Complex.abs_im_le_norm (D' - D - ∑ k, (σ k : ℂ) * g k)
  have h2 : |∑ k, σ k * (g k).im - ∑ k, σ k * phiL α ((t - Y k) * Real.log T)| ≤
      ∑ k, |σ k| * (cE A χ α a T (2 * T) * A.Γ.ℓ χ t + 2 ^ N * NN α N * ip N (t + Y k)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hk k) (abs_nonneg _)
  have e : (D' - D).im - ∑ k, σ k * phiL α ((t - Y k) * Real.log T) =
      (D' - D - ∑ k, (σ k : ℂ) * g k).im +
        (∑ k, σ k * (g k).im - ∑ k, σ k * phiL α ((t - Y k) * Real.log T)) := by
    rw [Complex.sub_im (D' - D), hG]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h3 : ∑ k, |σ k| * (cE A χ α a T (2 * T) * A.Γ.ℓ χ t + 2 ^ N * NN α N * ip N (t + Y k)) =
      (∑ k, |σ k|) * cE A χ α a T (2 * T) * A.Γ.ℓ χ t +
        ∑ k, |σ k| * (2 ^ N * NN α N * ip N (t + Y k)) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have := h1.trans core
  linarith


theorem local_crude (A : Data ι) (hS : A.Small) {ε : ℝ} (hε0 : 0 < ε) (hεκ : ε ≤ A.κ)
    (hα : Bump α) (ha : 0 ≤ a) (hab : a ≤ b) (hαa : ∀ v, v ≤ a → α v = 0)
    (hαb : ∀ v, b ≤ v → α v = 0) {Mα : ℝ} (hMα : ∀ v, ‖α v‖ ≤ Mα) (χ : ι) {T : ℕ}
    (hT : 1 ≤ Real.log T) {N : ℕ} (hN : 2 ≤ N) {CE bE cℓ : ℝ} (hbE : 0 ≤ bE)
    (hE : ∀ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE))
    (hℓ : ∀ t, A.Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|)) {M : ℕ} {Y σ : Fin M → ℝ}
    (hY1 : ∀ k, (T : ℝ) ≤ Y k) (hY2 : ∀ k, Y k ≤ 2 * T) {y : Nat.Primes → ℝ}
    (hy : y ∈ Explicit.cube Nat.Primes)
    (hy' : y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ ∈ Explicit.cube Nat.Primes)
    (t : ℝ) :
    |(A.solY hS hε0.le hεκ (y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ)).phase χ t -
        (A.solY hS hε0.le hεκ y).phase χ t| ≤
      (∑ k, |σ k|) * (R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T) +
        2 * MC α A.P.θ b N T) * A.Γ.ℓ χ t := by
  have core := resp_core A hS hε0 hεκ hα ha hab hαa hαb hMα χ hT hN hbE hE hℓ hY1 hY2 hy hy' t
  rw [Sol.phase_sub]
  set D' := (A.solY hS hε0.le hεκ (y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ)).D χ
    (pt 0 t)
  set D := (A.solY hS hε0.le hεκ y).D χ (pt 0 t)
  set G := ∑ k, (σ k : ℂ) * A.linD (du A.X χ α T (Y k)) χ (pt 0 t)
  have hYa : ∀ k, |Y k| ≤ 2 * T := fun k => by
    have : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    rw [abs_of_nonneg (by linarith [hY1 k])]; exact hY2 k
  have hg := g_le_Bs A hα ha hab hαa hαb χ hT N hYa (σ := σ) χ (t := t) (x := 0)
    (by linarith [A.P.θ_pos])
  have hb := Bs_le_ℓ A χ α a b N T Y σ χ t
  have h1 := Complex.abs_im_le_norm (D' - D - G)
  have h2 := Complex.abs_im_le_norm G
  have e : (D' - D).im = (D' - D - G).im + G.im := by rw [Complex.sub_im (D' - D)]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := h1.trans core
  have := h2.trans (hg.trans hb)
  nlinarith

lemma ev_le (K : ℝ) (n : ℕ) {g ρ c : ℝ} (hg : ρ < g) (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, K * Real.log T ^ n * (T : ℝ) ^ (-g) ≤ c * (T : ℝ) ^ (-ρ) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (n : ℝ) (sub_pos.mpr hg)).def'
    (c := c / (|K| + 1)) (by positivity)).bound
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 0),
    eventually_gt_atTop 0] with T hT hl hT0
  have hx : (0 : ℝ) < T := by exact_mod_cast hT0
  have hl' : 0 ≤ Real.log T := hl
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl' _), Real.norm_of_nonneg (by positivity),
    Real.rpow_natCast] at hT
  have e : (T : ℝ) ^ (g - ρ) * (T : ℝ) ^ (-g) = (T : ℝ) ^ (-ρ) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hK : |K| * (c / (|K| + 1)) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg K]
  have hxg : 0 < (T : ℝ) ^ (-g) := Real.rpow_pos_of_pos hx _
  have hxr : 0 < (T : ℝ) ^ (-ρ) := Real.rpow_pos_of_pos hx _
  calc K * Real.log T ^ n * (T : ℝ) ^ (-g) ≤ |K| * Real.log T ^ n * (T : ℝ) ^ (-g) := by
        gcongr
        exact le_abs_self K
    _ ≤ |K| * (c / (|K| + 1) * (T : ℝ) ^ (g - ρ)) * (T : ℝ) ^ (-g) := by gcongr
    _ = |K| * (c / (|K| + 1)) * (T : ℝ) ^ (-ρ) := by rw [← e]; ring
    _ ≤ c * (T : ℝ) ^ (-ρ) := mul_le_mul_of_nonneg_right hK hxr.le

lemma log_two_add_le {x c u : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c) (hu : 0 ≤ u) (hux : u ≤ c * x) :
    Real.log (2 + u) ≤ Real.log (2 + c) + Real.log x := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by nlinarith)

lemma le_mul_L {v c K L : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K) (h : v ≤ c + K + L) :
    v ≤ (|c| + K + 1) * L := by
  nlinarith [le_abs_self c, abs_nonneg c, mul_nonneg (add_nonneg (abs_nonneg c) hK)
    (sub_nonneg.mpr hL)]

lemma one_le_of_log {T : ℕ} (hT : 1 ≤ Real.log T) : (1 : ℝ) ≤ T := by
  by_contra h
  push Not at h
  have := Real.log_nonpos (Nat.cast_nonneg T) h.le
  linarith

lemma exp_log_mul {T : ℕ} (hT : (0 : ℝ) < T) (c : ℝ) :
    Real.exp (Real.log T * c) = (T : ℝ) ^ c := by
  rw [Real.rpow_def_of_pos hT]

lemma R1_nonneg (A : Data ι) (χ : ι) (α : ℝ → ℂ) (a b : ℝ) {Mα CE bE cℓ : ℝ} (hMα : 0 ≤ Mα)
    (hE : ∀ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE))
    (hℓ : ∀ t, A.Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|)) (N T : ℕ) :
    0 ≤ R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T) := by
  have h1 := cE_nonneg A χ α a T (Ym := 2 * T) (by positivity)
  have h2 : 0 ≤ MC α A.P.θ b N T := by have := NN_nonneg α N; unfold MC; positivity
  have h3 : 0 ≤ Pk A CE bE cℓ N T := by
    have := CE_nonneg A hE
    have := cl_nonneg A hℓ (u := 3 * T) (by positivity)
    have := A.Γ.η_nonneg
    unfold Pk
    positivity
  have h4 : 0 ≤ lu0 A Mα a T := by
    have := Real.log_natCast_nonneg T
    unfold lu0; positivity
  have := A.CU_nonneg
  have := A.CH_nonneg
  have := A.Γ.η_nonneg
  have := Real.pi_pos
  unfold R1
  positivity

lemma ev_R (A : Data ι) (χ : ι) (α : ℝ → ℂ) {a b : ℝ} {Mα CE bE cℓ : ℝ}
    (hE : ∀ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE))
    (hℓ : ∀ t, A.Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|)) (N : ℕ) {ρ : ℝ} (hρ1 : ρ < a / 4)
    (hρ2 : ρ < a * A.P.θ) (hρ3 : ρ < bE - A.P.θ * b) (hρ4 : ρ < N - A.P.θ * b) {c : ℝ}
    (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, (R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T)) * Real.log T ≤
      c * (T : ℝ) ^ (-ρ) := by
  set θ := A.P.θ with hθdef
  have hθ : 0 < θ := A.P.θ_pos
  have hCE := CE_nonneg A hE
  have hCU := A.CU_nonneg
  have hCH := A.CH_nonneg
  have hη := A.Γ.η_nonneg
  have hpi := Real.pi_pos
  have hNα := Nα_nonneg α
  have hNN := NN_nonneg α N
  set c1 := (A.CU + 2 * A.CH) / Real.pi
  have hc1 : 0 ≤ c1 := by positivity
  set lq := Real.log (A.X.q χ) + Real.log (A.X.q (A.X.bar χ))
  have hlq : 0 ≤ lq := add_nonneg (Real.log_nonneg (A.X.q_ge χ)) (Real.log_nonneg (A.X.q_ge _))
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  set KA0 := A.CH * (lq + 2 * Real.log 3 + 4) + 8 + 2 * A.CH
  set Kℓ := |cℓ| + Real.log 6 + 1
  have hKℓ : 0 ≤ Kℓ := by positivity
  set K1 := (8 * c1 * A.Γ.η + 1) * (2 * Nα α * KA0)
  set K2 := 32 * c1 * (2 ^ N * NN α N) * (CE * 2 ^ bE * Kℓ * Real.pi)
  set K3 := 32 * c1 * (2 ^ N * NN α N) * (2 ^ N * A.Γ.η)
  set K4 := 4 * A.CU * Mα
  have hc4 : 0 < c / 4 := by positivity
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    ev_le K1 2 hρ1 hc4, ev_le K2 2 hρ3 hc4, ev_le K3 1 hρ4 hc4, ev_le K4 0 hρ2 hc4]
    with T hT e1 e2 e3 e4
  have hT' : 1 ≤ Real.log T := hT
  have hx1 : (1 : ℝ) ≤ T := one_le_of_log hT'
  set L := Real.log T
  set x : ℝ := (T : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  set cEv := cE A χ α a T (2 * T)
  set MCv := MC α θ b N T
  set Pv := Pk A CE bE cℓ N T
  set luv := lu0 A Mα a T
  have eR : (R1 A χ α a b Mα CE bE cℓ N T + cEv) * L =
      (8 * c1 * A.Γ.η + 1) * (cEv * L) + 32 * c1 * (MCv * Pv * L) + 2 * A.CU * (luv * L) := by
    unfold R1; ring
  rw [eR]
  have bE1 : cEv * L ≤ 2 * Nα α * KA0 * (L ^ 2 * x ^ (-(a / 4))) := by
    have ee : Real.exp (-(a * L) / 4) = x ^ (-(a / 4)) := by
      rw [← exp_log_mul hx0]; congr 1; ring
    have h1 : Real.log (1 + 2 * x) ≤ Real.log 3 + L := by
      rw [← Real.log_mul (by norm_num) hx0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    have hin : A.CH * (lq + 2 * Real.log (1 + 2 * x) + 4) + 8 ≤ KA0 * L := by
      have k1 := mul_le_mul_of_nonneg_left h1 hCH
      have k2 := mul_nonneg (by positivity : (0 : ℝ) ≤ A.CH * (lq + 2 * Real.log 3 + 4) + 8)
        (sub_nonneg.mpr hT')
      have e3 : KA0 * L = (A.CH * (lq + 2 * Real.log 3 + 4) + 8) * (L - 1) +
          (A.CH * (lq + 2 * Real.log 3 + 4) + 8) + 2 * A.CH * L := by ring
      rw [e3]
      linarith
    have hxa : 0 < x ^ (-(a / 4)) := Real.rpow_pos_of_pos hx0 _
    have e2 : cEv = 2 * x ^ (-(a / 4)) * Nα α *
        (A.CH * (lq + 2 * Real.log (1 + 2 * x) + 4) + 8) := by
      show cE A χ α a T (2 * T) = _
      unfold cE; rw [ee]
    rw [e2]
    have k1 := mul_le_mul_of_nonneg_left hin (by positivity : (0 : ℝ) ≤ 2 * x ^ (-(a / 4)) * Nα α)
    have k2 := mul_le_mul_of_nonneg_right k1 hL0.le
    refine k2.trans (le_of_eq ?_)
    ring
  have bE2 : MCv * Pv * L ≤ (2 ^ N * NN α N) * (CE * 2 ^ bE * Kℓ * Real.pi) *
        (L ^ 2 * x ^ (-(bE - θ * b))) +
      (2 ^ N * NN α N) * (2 ^ N * A.Γ.η) * (L ^ 1 * x ^ (-(N - θ * b))) := by
    have eM : MCv = 2 ^ N * NN α N * x ^ (θ * b) := by
      show MC α θ b N T = _
      have e0 : Real.exp (Real.log T * θ * b) = x ^ (θ * b) := by
        rw [mul_assoc]; exact exp_log_mul hx0 _
      unfold MC; rw [e0]; ring
    have hdiv : (x / 2) ^ (-bE) = 2 ^ bE * x ^ (-bE) := by
      rw [Real.div_rpow hx0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    have hcl : cℓ + Real.log (2 + 3 * x) ≤ Kℓ * L :=
      le_mul_L hT' hl6 (by
        have := log_two_add_le hx1 (by norm_num : (0 : ℝ) ≤ 4) (u := 3 * x) (by positivity)
          (by linarith)
        norm_num at this ⊢
        linarith)
    have hcl0 := cl_nonneg A hℓ (u := 3 * x) (by positivity)
    have hinv : ((1 + x / 2) ^ N)⁻¹ ≤ 2 ^ N * x ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
      have e : (2 : ℝ) ^ N * (x ^ N)⁻¹ = ((x / 2) ^ N)⁻¹ := by rw [div_pow]; field_simp
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) N)
    have hP : Pv ≤ CE * 2 ^ bE * Kℓ * Real.pi * (L * x ^ (-bE)) +
        2 ^ N * A.Γ.η * x ^ (-(N : ℝ)) := by
      show Pk A CE bE cℓ N T ≤ _
      unfold Pk
      rw [hdiv]
      have hxb : 0 < x ^ (-bE) := Real.rpow_pos_of_pos hx0 _
      have k1 : CE * (2 ^ bE * x ^ (-bE)) * (cℓ + Real.log (2 + 3 * x)) * Real.pi ≤
          CE * (2 ^ bE * x ^ (-bE)) * (Kℓ * L) * Real.pi := by gcongr
      have k2 := mul_le_mul_of_nonneg_right hinv hη
      nlinarith
    have hMC0 : 0 ≤ 2 ^ N * NN α N * x ^ (θ * b) := by positivity
    rw [eM]
    have k3 := mul_le_mul_of_nonneg_left hP hMC0
    have k4 := mul_le_mul_of_nonneg_right k3 hL0.le
    have r1 : x ^ (θ * b) * x ^ (-bE) = x ^ (-(bE - θ * b)) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have r2 : x ^ (θ * b) * x ^ (-(N : ℝ)) = x ^ (-(N - θ * b)) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    refine k4.trans (le_of_eq ?_)
    rw [← r1, ← r2]
    ring
  have bE3 : luv * L = 2 * Mα * x ^ (-(a * θ)) := by
    show lu0 A Mα a T * L = _
    unfold lu0
    rw [show -(a * A.P.θ * Real.log T) = Real.log T * (-(a * θ)) by ring, exp_log_mul hx0]
    exact div_mul_cancel₀ _ hL0.ne'
  have hK1 : 0 ≤ (8 * c1 * A.Γ.η + 1) := by positivity
  have f1 := mul_le_mul_of_nonneg_left bE1 hK1
  have f2 := mul_le_mul_of_nonneg_left bE2 (by positivity : (0 : ℝ) ≤ 32 * c1)
  rw [bE3]
  simp only [pow_one, pow_zero, mul_one] at e3 e4
  have g1 : K1 * L ^ 2 * x ^ (-(a / 4)) = (8 * c1 * A.Γ.η + 1) *
      (2 * Nα α * KA0 * (L ^ 2 * x ^ (-(a / 4)))) := by ring
  have g2 : K2 * L ^ 2 * x ^ (-(bE - θ * b)) + K3 * L * x ^ (-(N - θ * b)) = 32 * c1 *
      ((2 ^ N * NN α N) * (CE * 2 ^ bE * Kℓ * Real.pi) * (L ^ 2 * x ^ (-(bE - θ * b))) +
        (2 ^ N * NN α N) * (2 ^ N * A.Γ.η) * (L ^ 1 * x ^ (-(N - θ * b)))) := by ring
  have g4 : K4 * x ^ (-(a * θ)) = 2 * A.CU * (2 * Mα * x ^ (-(a * θ))) := by ring
  linarith

theorem ev_response (A : Data ι) (hS : A.Small) {ε : ℝ} (hε0 : 0 < ε) (hεκ : ε ≤ A.κ)
    (hα : Bump α) (ha : 0 < a) (hab : a ≤ b) (hαa : ∀ v, v ≤ a → α v = 0)
    (hαb : ∀ v, b ≤ v → α v = 0) {Mα : ℝ} (hMα : ∀ v, ‖α v‖ ≤ Mα) (χ : ι) {N : ℕ}
    (hN : 2 ≤ N) {CE bE cℓ : ℝ} (hbE : 0 ≤ bE) (hE : ∀ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE))
    (hℓ : ∀ t, A.Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|)) {ρ : ℝ} (hρ1 : ρ < a / 4)
    (hρ2 : ρ < a * A.P.θ) (hρ3 : ρ < bE - A.P.θ * b) (hρ4 : ρ < N - A.P.θ * b) :
    ∀ᶠ T : ℕ in atTop, ∀ (M : ℕ) (Y σ : Fin M → ℝ) (y : Nat.Primes → ℝ),
      y ∈ Explicit.cube Nat.Primes →
      y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ ∈ Explicit.cube Nat.Primes →
      (∀ k, Y k ∈ Icc (T : ℝ) (2 * T)) → ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
      |(A.solY hS hε0.le hεκ (y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ)).phase χ t -
        (A.solY hS hε0.le hεκ y).phase χ t - ∑ k, σ k * phiL α ((t - Y k) * Real.log T)| ≤
        (T : ℝ) ^ (-ρ) * ∑ k, |σ k| := by
  have hθb : 0 ≤ A.P.θ * b := mul_nonneg A.P.θ_pos.le (by linarith)
  have hMα0 : 0 ≤ Mα := (norm_nonneg _).trans (hMα 0)
  have hl6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  set Kℓ := |cℓ| + Real.log 6 + 1
  have hKℓ : 0 < Kℓ := by positivity
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    ev_R A χ α hE hℓ N (Mα := Mα) hρ1 hρ2 hρ3 hρ4 (c := 1 / (2 * Kℓ)) (by positivity),
    ev_le (2 ^ N * NN α N) 0 (g := N) (ρ := ρ) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]
    with T hT e1 e2
  intro M Y σ y hy hy' hY t ht
  have hT' : 1 ≤ Real.log T := hT
  have hx1 : (1 : ℝ) ≤ T := one_le_of_log hT'
  have main := local_resp A hS hε0 hεκ hα ha.le hab hαa hαb hMα χ hT' hN hbE hE hℓ
    (fun k => (hY k).1) (fun k => (hY k).2) hy hy' t
  refine main.trans ?_
  set L := Real.log T
  set x : ℝ := (T : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  set S1 := ∑ k, |σ k|
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hNN := NN_nonneg α N
  have hip : ∀ k, ip N (t + Y k) ≤ x ^ (-(N : ℝ)) := by
    intro k
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
    unfold ip
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hx0.le ?_ N)
    have := (hY k).1
    have := ht.1
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hsum : ∑ k, |σ k| * (2 ^ N * NN α N * ip N (t + Y k)) ≤
      S1 * (2 ^ N * NN α N * x ^ (-(N : ℝ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (hip k) (by positivity)
  have hℓt : A.Γ.ℓ χ t ≤ Kℓ * L := by
    refine le_mul_L hT' hl6 ((hℓ t).trans ?_)
    have := log_two_add_le hx1 (by norm_num : (0 : ℝ) ≤ 4) (u := |t|) (abs_nonneg t) (by
      rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.2)
    norm_num at this ⊢
    linarith
  have hR0 := R1_nonneg A χ α a b hMα0 hE hℓ N T
  have k1 := mul_le_mul_of_nonneg_left hℓt (mul_nonneg hS1 hR0)
  simp only [pow_zero, mul_one] at e2
  have k2 : (R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T)) * (Kℓ * L) ≤
      1 / 2 * x ^ (-ρ) := by
    have := mul_le_mul_of_nonneg_left e1 hKℓ.le
    have e : Kℓ * (1 / (2 * Kℓ) * x ^ (-ρ)) = 1 / 2 * x ^ (-ρ) := by field_simp
    rw [e] at this
    linarith
  have k3 := mul_le_mul_of_nonneg_left k2 hS1
  have k4 := mul_le_mul_of_nonneg_left e2 hS1
  have e3 : S1 * (R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T)) * (Kℓ * L) =
      S1 * ((R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T)) * (Kℓ * L)) := by ring
  nlinarith

theorem ev_crude (A : Data ι) (hS : A.Small) {ε : ℝ} (hε0 : 0 < ε) (hεκ : ε ≤ A.κ)
    (hα : Bump α) (ha : 0 < a) (hab : a ≤ b) (hαa : ∀ v, v ≤ a → α v = 0)
    (hαb : ∀ v, b ≤ v → α v = 0) {Mα : ℝ} (hMα : ∀ v, ‖α v‖ ≤ Mα) (χ : ι) {N : ℕ}
    (hN : 2 ≤ N) {CE bE cℓ : ℝ} (hbE : 0 ≤ bE) (hE : ∀ t, A.Γ.E χ t ≤ CE * (2 + |t|) ^ (-bE))
    (hℓ : ∀ t, A.Γ.ℓ χ t ≤ cℓ + Real.log (2 + |t|)) (h3 : A.P.θ * b < bE)
    (h4 : A.P.θ * b < N) {K : ℝ} (hK : A.P.θ * b < K) :
    ∀ᶠ T : ℕ in atTop, ∀ (M : ℕ) (Y σ : Fin M → ℝ) (y : Nat.Primes → ℝ),
      y ∈ Explicit.cube Nat.Primes →
      y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ ∈ Explicit.cube Nat.Primes →
      (∀ k, Y k ∈ Icc (T : ℝ) (2 * T)) → ∀ t, |t| ≤ (T : ℝ) ^ 2 →
      |(A.solY hS hε0.le hεκ (y + Explicit.dirSum (fun k => dir A.X χ α ε T (Y k)) σ)).phase χ t -
        (A.solY hS hε0.le hεκ y).phase χ t| ≤ (T : ℝ) ^ K * ∑ k, |σ k| := by
  have hθ := A.P.θ_pos
  have hθb : 0 ≤ A.P.θ * b := mul_nonneg hθ.le (by linarith)
  have hK0 : 0 ≤ K := by linarith
  have hMα0 : 0 ≤ Mα := (norm_nonneg _).trans (hMα 0)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set Kℓ := |cℓ| + Real.log 3 + 1
  have hKℓ : 0 < Kℓ := by positivity
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    ev_R A χ α (a := a) (b := b) hE hℓ N (Mα := Mα) (ρ := 0) (by linarith) (mul_pos ha hθ)
      (by linarith) (by linarith) (c := 1 / (4 * Kℓ)) (by positivity),
    ev_le (2 * (2 * Kℓ) * (2 ^ N * NN α N)) 2 (g := -(A.P.θ * b)) (ρ := -K) (by linarith)
      (by norm_num : (0 : ℝ) < 1 / 2)]
    with T hT e1 e2
  intro M Y σ y hy hy' hY t ht
  have hT' : 1 ≤ Real.log T := hT
  have hx1 : (1 : ℝ) ≤ T := one_le_of_log hT'
  have main := local_crude A hS hε0 hεκ hα ha.le hab hαa hαb hMα χ hT' hN hbE hE hℓ
    (fun k => (hY k).1) (fun k => (hY k).2) hy hy' t
  refine main.trans ?_
  set L := Real.log T
  set x : ℝ := (T : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  set S1 := ∑ k, |σ k|
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hNN := NN_nonneg α N
  have hℓt : A.Γ.ℓ χ t ≤ (2 * Kℓ) * L := by
    have h1 : Real.log (2 + |t|) ≤ Real.log 3 + 2 * L := by
      have := Real.log_le_log (by positivity) (show 2 + |t| ≤ 3 * x ^ 2 by nlinarith)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
      push_cast at this
      linarith
    have h2 := hℓ t
    have h3 := mul_le_mul_of_nonneg_left hT' (abs_nonneg cℓ)
    have h4 := mul_le_mul_of_nonneg_left hT' hl3
    have h5 := le_abs_self cℓ
    have h6 := abs_nonneg cℓ
    have e : 2 * Kℓ * L = 2 * (|cℓ| * L) + 2 * (Real.log 3 * L) + 2 * L := by ring
    rw [e]
    linarith
  have hR0 := R1_nonneg A χ α a b hMα0 hE hℓ N T
  have hMC0 : 0 ≤ MC α A.P.θ b N T := by unfold MC; positivity
  have eM : MC α A.P.θ b N T = 2 ^ N * NN α N * x ^ (A.P.θ * b) := by
    have e0 : Real.exp (Real.log T * A.P.θ * b) = x ^ (A.P.θ * b) := by
      rw [mul_assoc]; exact exp_log_mul hx0 _
    unfold MC; rw [e0]; ring
  have k1 := mul_le_mul_of_nonneg_left hℓt (mul_nonneg hS1 (by linarith :
    (0 : ℝ) ≤ R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T) + 2 * MC α A.P.θ b N T))
  rw [neg_zero, Real.rpow_zero] at e1
  rw [neg_neg, neg_neg] at e2
  have hxK : 1 ≤ x ^ K := Real.one_le_rpow hx1 hK0
  have k2 : (R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T)) * (2 * Kℓ * L) ≤
      1 / 2 * x ^ K := by
    have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 2 * Kℓ)
    have e : 2 * Kℓ * (1 / (4 * Kℓ) * 1) = 1 / 2 := by field_simp; norm_num
    rw [e] at this
    have e' : (R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T)) * (2 * Kℓ * L) =
        2 * Kℓ * ((R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T)) * L) := by ring
    rw [e']
    linarith
  have k3 : 2 * MC α A.P.θ b N T * (2 * Kℓ * L) ≤ 1 / 2 * x ^ K := by
    rw [eM]
    have hL1 : L ≤ L ^ 2 := by
      have := mul_le_mul_of_nonneg_left hT' (by linarith : (0 : ℝ) ≤ L)
      rw [sq]; linarith
    have := mul_le_mul_of_nonneg_left hL1
      (by positivity : (0 : ℝ) ≤ 2 * (2 * Kℓ) * (2 ^ N * NN α N) * x ^ (A.P.θ * b))
    calc 2 * (2 ^ N * NN α N * x ^ (A.P.θ * b)) * (2 * Kℓ * L) =
          2 * (2 * Kℓ) * (2 ^ N * NN α N) * x ^ (A.P.θ * b) * L := by ring
      _ ≤ 2 * (2 * Kℓ) * (2 ^ N * NN α N) * x ^ (A.P.θ * b) * L ^ 2 := this
      _ = 2 * (2 * Kℓ) * (2 ^ N * NN α N) * L ^ 2 * x ^ (A.P.θ * b) := by ring
      _ ≤ 1 / 2 * x ^ K := e2
  have k4 := mul_le_mul_of_nonneg_left (add_le_add k2 k3) hS1
  calc S1 * (R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T) + 2 * MC α A.P.θ b N T) *
        A.Γ.ℓ χ t ≤ S1 * (R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T) +
          2 * MC α A.P.θ b N T) * (2 * Kℓ * L) := k1
    _ = S1 * ((R1 A χ α a b Mα CE bE cℓ N T + cE A χ α a T (2 * T)) * (2 * Kℓ * L) +
          2 * MC α A.P.θ b N T * (2 * Kℓ * L)) := by ring
    _ ≤ S1 * (1 / 2 * x ^ K + 1 / 2 * x ^ K) := k4
    _ = x ^ K * S1 := by ring

omit [DecidableEq ι] in
lemma dir_le_pow (X : Chars ι) (χ : ι) (hαa : ∀ v, v ≤ a → α v = 0)
    (hαb : ∀ v, b ≤ v → α v = 0) {ε : ℝ} (hε : 0 < ε) {Mα : ℝ}
    (hMα : ∀ v, ‖α v‖ ≤ Mα) {K : ℝ} (hK : b / 2 ≤ K) (hC : 2 * Mα * b / ε ≤ 2 ^ (K - b / 2))
    (T : ℕ) (Y : ℝ) (p : Nat.Primes) : |dir X χ α ε T Y p| ≤ (T : ℝ) ^ K := by
  have hM : 0 ≤ Mα := (norm_nonneg _).trans (hMα 0)
  by_cases h : du X χ α T Y p = 0
  · simp only [dir, h, mul_zero, zero_div, abs_zero]
    positivity
  obtain ⟨hT2, -, hpb⟩ := du_ne_zero hαa hαb h
  have hT : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hT0 : (0 : ℝ) < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast p.prop.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlp : Real.log p ≤ b * Real.log T := by
    have := Real.log_le_log hp0 hpb.le
    rwa [Real.log_rpow hT0] at this
  have hlp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hsq : Real.sqrt p ≤ (T : ℝ) ^ (b / 2) := by
    rw [Real.sqrt_eq_rpow, show b / 2 = b * (1 / 2) by ring, Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow hp0.le hpb.le (by norm_num)
  have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hd := du_abs_le X χ hMα hL.le Y p
  have e : |dir X χ α ε T Y p| = p * |du X χ α T Y p| / ε := by
    unfold dir
    rw [abs_div, abs_mul, abs_of_pos hp0, abs_of_pos hε]
  rw [e, div_le_iff₀ hε]
  have k1 : (p : ℝ) * (Real.log p / (Real.sqrt p * Real.log T)) =
      Real.sqrt p * (Real.log p / Real.log T) := by
    field_simp
    rw [Real.sq_sqrt hp0.le]
    ring
  have k2 : Real.log p / Real.log T ≤ b := by rw [div_le_iff₀ hL]; exact hlp
  have k3 : (p : ℝ) * |du X χ α T Y p| ≤ 2 * Mα * (Real.sqrt p * (Real.log p / Real.log T)) := by
    rw [← k1]
    nlinarith [mul_le_mul_of_nonneg_left hd hp0.le]
  have k4 : 2 * Mα * (Real.sqrt p * (Real.log p / Real.log T)) ≤
      2 * Mα * b * (T : ℝ) ^ (b / 2) := by
    have := mul_le_mul hsq k2 (by positivity) (by positivity)
    nlinarith
  have k5 : 2 * Mα * b ≤ 2 ^ (K - b / 2) * ε := by rwa [div_le_iff₀ hε] at hC
  have k6 : (2 : ℝ) ^ (K - b / 2) ≤ (T : ℝ) ^ (K - b / 2) :=
    Real.rpow_le_rpow (by norm_num) hT (by linarith)
  have k7 : (T : ℝ) ^ (K - b / 2) * (T : ℝ) ^ (b / 2) = (T : ℝ) ^ K := by
    rw [← Real.rpow_add hT0]; congr 1; ring
  have hTb : 0 ≤ (T : ℝ) ^ (b / 2) := by positivity
  have k8 := mul_le_mul_of_nonneg_right k5 hTb
  have k9 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k6 hε.le) hTb
  nlinarith

omit [DecidableEq ι] in
lemma ev_card (hb : 0 ≤ b) {K : ℝ} (hK : b < K) :
    ∀ᶠ T : ℕ in atTop, ((Sp b T).card : ℝ) ≤ (T : ℝ) ^ K := by
  filter_upwards [ev_le 2 0 (g := -b) (ρ := -K) (by linarith) (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop 1] with T e hT
  have hx : (1 : ℝ) ≤ T := by exact_mod_cast hT
  simp only [pow_zero, mul_one, neg_neg, one_mul] at e
  have h1 : 1 ≤ (T : ℝ) ^ b := Real.one_le_rpow hx hb
  have := card_Sp_le (b := b) T
  linarith

end gest

end Selberg.Reflection.Data
