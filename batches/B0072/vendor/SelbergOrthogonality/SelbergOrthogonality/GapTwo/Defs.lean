module

public import SelbergOrthogonality.Factorization
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

noncomputable section
open Real Complex
open scoped ComplexConjugate

namespace Selberg.GapTwo

def theta (A : Archimedean) : ℝ := 2 * ∑ j, (A.shift j).im

def cond (A : Archimedean) : ℝ :=
  (2*π)^A.degree * A.Q^2 * ∏ j, (A.weight j)^(2*A.weight j)

def qPar (A : Archimedean) : ℝ := cond A * (2*π*A.degree)^(-A.degree)

abbrev Phase := ℝ →₀ ℝ

namespace Phase

def eval (f : Phase) (x : ℝ) : ℝ := f.sum fun e c => c * x ^ e

def lexp (f : Phase) : ℝ := if h : f.support.Nonempty then f.support.max' h else 0

def lead (f : Phase) : ℝ := f (lexp f)

def Good (d : ℝ) (f : Phase) : Prop :=
  f.support.Nonempty ∧ 1 < d * lexp f ∧ 0 < lead f ∧ ∀ e ∈ f.support, 0 < e

def flat (f : Phase) : Phase := f.filter (0 < ·)

def S (m : ℤ) (f : Phase) : Phase := f + Finsupp.single 1 (m : ℝ)

def sStar (d : ℝ) (f : Phase) (s : ℂ) : ℂ := (s + d * lexp f / 2 - 1) / (d * lexp f - 1)

end Phase

def twist (a : Coeff) (f : ℝ → ℝ) : ℂ → ℂ :=
  LSeries fun n => a n * cexp (-(2*π*I) * (f n : ℂ))

def conjCoeff (a : Coeff) : Coeff := ⟨fun n => conj (a n), by simp⟩

def nAlpha (A : Archimedean) (α : ℝ) : ℝ := cond A * A.degree^(-A.degree) * α^A.degree

def Spec (a : Coeff) (A : Archimedean) (α : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) = nAlpha A α ∧ a n ≠ 0

def stdPhase (d α : ℝ) : Phase := Finsupp.single (1/d) α

theorem Phase.eval_S (f : Phase) (m : ℤ) (x : ℝ) : (f.S m).eval x = f.eval x + m * x := by
  rw [Phase.S, Phase.eval, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_single_index (by simp), Real.rpow_one]
  rfl

theorem twist_S (a : Coeff) (f : Phase) (m : ℤ) : twist a (f.S m).eval = twist a f.eval := by
  funext s
  unfold twist
  congr 1
  funext n
  rw [Phase.eval_S]
  congr 1
  push_cast
  rw [mul_add, Complex.exp_add]
  have : cexp (-(2*π*I) * (m * n)) = 1 := by
    rw [show -(2*π*I) * ((m:ℂ) * n) = ((-(m * n : ℤ) : ℤ) : ℂ) * (2*π*I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-(m * n : ℤ))
  rw [this, mul_one]

theorem twist_summable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (f : ℝ → ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => a n * cexp (-(2*π*I) * (f n : ℂ))) s := by
  have hn : Summable fun n => ‖LSeries.term a s n‖ :=
    summable_norm_iff.mpr (h.series s hs).LSeriesSummable
  refine Summable.of_norm_bounded hn fun n => le_of_eq ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div, norm_mul,
    Complex.norm_exp]
  simp

theorem twist_differentiableOn {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (f : ℝ → ℝ) :
    DifferentiableOn ℂ (twist a f) {s | 1 < s.re} := by
  have hab : LSeries.abscissaOfAbsConv (fun n => a n * cexp (-(2*π*I) * (f n : ℂ))) ≤ (1:ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      twist_summable h f (by simpa using hy)
  refine (LSeries_differentiableOn _).mono fun s hs => ?_
  change _ < (s.re : EReal)
  exact hab.trans_lt (by exact_mod_cast hs)

def conjA (A : Archimedean) : Archimedean where
  Q := A.Q
  hQ := A.hQ
  r := A.r
  weight := A.weight
  shift := fun j => conj (A.shift j)
  hw := A.hw
  hs := fun j => by simpa using A.hs j
  root := conj A.root
  hr := by rw [Complex.norm_conj]; exact A.hr

theorem ofReal_cpow_conj {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ conj s = conj ((x : ℂ) ^ s) := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm),
    Complex.conj_ofReal]

theorem factor_conjA (A : Archimedean) (s : ℂ) :
    (conjA A).factor s = conj (A.factor (conj s)) := by
  simp only [Archimedean.factor, map_mul, map_prod]
  congr 1
  · rw [← ofReal_cpow_conj A.hQ, Complex.conj_conj]
    rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.Gamma_conj]
    congr 1
    simp [conjA]

theorem Continuation.conjC {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) :
    Continuation (conjCoeff a) (conjA A) m (fun s => conj (g (conj s))) where
  entire := fun s => by
    have := DifferentiableAt.conj_conj (h.entire (conj s))
    simpa [Function.comp_def] using this
  order := by
    obtain ⟨C, hC, d, hd⟩ := h.order
    exact ⟨C, hC, d, fun s => by simpa using hd (conj s)⟩
  series := fun s hs => by
    have hc := Complex.hasSum_conj'.mpr (h.series (conj s) (by simpa using hs))
    have ht : (fun n => conj (LSeries.term a (conj s) n)) = LSeries.term (conjCoeff a) s := by
      funext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, map_div₀]
      congr 1
      have := ofReal_cpow_conj (x := (n:ℝ)) (by exact_mod_cast Nat.pos_of_ne_zero hn0) s
      push_cast at this
      rw [this, Complex.conj_conj]
    have hw : conj (g (conj s) / (conj s - 1) ^ m) = conj (g (conj s)) / (s - 1) ^ m := by
      simp [map_div₀]
    rw [ht, hw] at hc
    exact hc
  equation := fun s h0 h1 => by
    have he := congrArg conj (h.equation (conj s) (by simpa using h0) (by simpa using h1))
    simp only [map_mul, map_div₀, map_pow, map_sub, map_one, Complex.conj_conj] at he
    rw [factor_conjA, factor_conjA]
    simp only [map_mul, map_div₀, map_pow, map_sub, map_one, Complex.conj_conj]
    rw [he]
    rfl

def vshiftA (A : Archimedean) (τ : ℝ) : Archimedean where
  Q := A.Q
  hQ := A.hQ
  r := A.r
  weight := A.weight
  shift := fun j => A.shift j + A.weight j * τ * I
  hw := A.hw
  hs := fun j => by simpa using A.hs j
  root := A.root * (A.Q : ℂ) ^ (-(2 * τ * I))
  hr := by
    rw [norm_mul, A.hr, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos A.hQ]
    simp

def vshiftCoeff (a : Coeff) (τ : ℝ) : Coeff := ⟨fun n => a n * (n : ℂ) ^ (-(τ * I)), by simp⟩

theorem degree_vshiftA (A : Archimedean) (τ : ℝ) : (vshiftA A τ).degree = A.degree := rfl

theorem theta_vshiftA (A : Archimedean) (τ : ℝ) :
    theta (vshiftA A τ) = theta A + τ * A.degree := by
  simp only [theta, vshiftA, Archimedean.degree, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Finset.sum_add_distrib,
    Finset.mul_sum]
  ring_nf
  simp [Finset.mul_sum, mul_comm, mul_left_comm]
  rfl

theorem factor_vshiftA (A : Archimedean) (τ : ℝ) (s : ℂ) :
    (vshiftA A τ).factor s = (A.Q : ℂ) ^ (-(τ * I)) * A.factor (s + τ * I) := by
  have hQ : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.hQ.ne'
  simp only [Archimedean.factor, vshiftA]
  rw [← mul_assoc, ← Complex.cpow_add _ _ hQ]
  congr 1
  · ring_nf
  · refine Finset.prod_congr rfl fun j _ => ?_
    ring_nf

theorem Continuation.vshift {a : Coeff} {A : Archimedean} {g : ℂ → ℂ}
    (h : Continuation a A 0 g) (τ : ℝ) :
    Continuation (vshiftCoeff a τ) (vshiftA A τ) 0 (fun s => g (s + τ * I)) where
  entire := h.entire.comp (differentiable_id.add_const _)
  order := by
    obtain ⟨C, hC, d, hd⟩ := h.order
    refine ⟨C * (1 + ‖(τ:ℂ) * I‖) ^ d, by positivity, d, fun s => (hd _).trans ?_⟩
    apply Real.exp_le_exp.mpr
    rw [mul_assoc, ← mul_pow]
    have he : 1 + ‖s + τ * I‖ ≤ (1 + ‖(τ:ℂ) * I‖) * (1 + ‖s‖) := by
      nlinarith [norm_add_le s ((τ:ℂ) * I), mul_nonneg (norm_nonneg ((τ:ℂ) * I)) (norm_nonneg s)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he d) hC.le
  series := fun s hs => by
    have hh := h.series (s + τ * I) (by simpa using hs)
    simp only [pow_zero, div_one] at hh ⊢
    refine hh.congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, Complex.cpow_add _ _ hn]
    change a n * (n : ℂ) ^ (-(τ * I)) / (n : ℂ) ^ s = _
    rw [Complex.cpow_neg]
    field_simp
  equation := fun s h0 h1 => by
    have hQ : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.hQ.ne'
    have he := h.equation (s + τ * I) (by simpa using h0) (by simpa using h1)
    simp only [pow_zero, div_one] at he ⊢
    rw [factor_vshiftA, factor_vshiftA]
    have hc : 1 - conj (s + τ * I) = 1 - conj s + τ * I := by simp; ring
    rw [hc] at he
    simp only [vshiftA, map_mul]
    rw [mul_assoc, he, ← ofReal_cpow_conj A.hQ]
    have hpow : (A.Q : ℂ) ^ (-(2 * τ * I)) * (A.Q : ℂ) ^ conj (-(τ * I)) = (A.Q : ℂ) ^ (-(τ * I)) := by
      rw [← Complex.cpow_add _ _ hQ]
      congr 1
      simp
      ring
    rw [← hpow]
    simp only [map_mul]
    ring

theorem Continuation.lower {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A (m+1) g) (h1 : g 1 = 0) : Continuation a A m (dslope g 1) := by
  have hv (s : ℂ) (hs : s ≠ 1) : dslope g 1 s / (s - 1) ^ m = g s / (s - 1) ^ (m + 1) := by
    rw [dslope_of_ne _ hs, slope_def_field, h1, sub_zero, pow_succ]
    field_simp
  have hd : Differentiable ℂ (dslope g 1) := fun s =>
    ((differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr h.entire.differentiableOn s
      (Set.mem_univ _)).differentiableAt Filter.univ_mem
  refine ⟨hd, ?_, fun s hs => ?_, fun s h0 h1' => ?_⟩
  · obtain ⟨C, hC, d, hb⟩ := h.order
    obtain ⟨M, hM⟩ := (isCompact_closedBall (1:ℂ) 1).exists_bound_of_continuousOn hd.continuous.continuousOn
    have hl : 0 ≤ Real.log (max M 1) := Real.log_nonneg (le_max_right _ _)
    refine ⟨C + Real.log (max M 1), by linarith, d, fun s => ?_⟩
    have h1s : (1:ℝ) ≤ (1 + ‖s‖) ^ d := one_le_pow₀ (by linarith [norm_nonneg s])
    have hX : (C + Real.log (max M 1)) * 1 ≤ (C + Real.log (max M 1)) * (1 + ‖s‖) ^ d :=
      mul_le_mul_of_nonneg_left h1s (by linarith)
    rcases le_or_gt ‖s - 1‖ 1 with hs | hs
    · refine (hM s (by simpa [dist_eq_norm] using hs)).trans ((le_max_left M 1).trans ?_)
      refine (Real.exp_log (by positivity : (0:ℝ) < max M 1)).symm.le.trans ?_
      exact Real.exp_le_exp.mpr (by linarith)
    · have hne : s ≠ 1 := fun he => by rw [he, sub_self, norm_zero] at hs; linarith
      rw [dslope_of_ne _ hne, slope_def_field, h1, sub_zero, norm_div]
      refine (div_le_self (norm_nonneg _) hs.le).trans ((hb s).trans (Real.exp_le_exp.mpr ?_))
      nlinarith
  · have hne : s ≠ 1 := fun he => by simp [he] at hs
    rw [hv s hne]
    exact h.series s hs
  · have hne : s ≠ 1 := fun he => by simp [he] at h1'
    have hne' : 1 - conj s ≠ 1 := fun he => by
      have := congrArg Complex.re he
      simp at this
      linarith
    rw [hv s hne, hv _ hne']
    exact h.equation s h0 h1'

end Selberg.GapTwo
