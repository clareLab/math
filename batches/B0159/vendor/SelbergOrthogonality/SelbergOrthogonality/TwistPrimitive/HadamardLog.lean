module

public import SelbergOrthogonality.TwistPrimitive.Growth
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Summability
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorConvergence
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Divisor
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

noncomputable section

open Complex Complex.Hadamard Filter Set
open scoped Topology

namespace Selberg.Explicit

lemma logDeriv_weierstrassFactor (q : ℕ) {x : ℂ} (hx : x ≠ 1) :
    logDeriv (weierstrassFactor q) x = -(x ^ q / (1 - x)) := by
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hE : weierstrassFactor q = (fun w : ℂ => 1 - w) * fun w => cexp (partialLogSum q w) := by
    funext w; simp [weierstrassFactor_def]
  rw [hE, logDeriv_mul (f := fun w : ℂ => 1 - w) (g := fun w => cexp (partialLogSum q w)) x hx1
    (Complex.exp_ne_zero _) (by fun_prop) ((differentiable_partialLogSum q).cexp x)]
  have h1 : logDeriv (fun w : ℂ => 1 - w) x = -1 / (1 - x) := by
    rw [logDeriv_apply]
    have : deriv (fun w : ℂ => 1 - w) x = -1 := by
      simp
    rw [this]
  have h2 : logDeriv (fun w : ℂ => cexp (partialLogSum q w)) x =
      ∑ j ∈ Finset.range q, x ^ j := by
    rw [logDeriv_apply, ((hasDerivAt_partialLogSum q x).cexp).deriv]
    field_simp
  rw [h1, h2]
  have hg := mul_neg_geom_sum x q
  field_simp
  linear_combination hg

lemma logDeriv_weierstrassFactor_div (q : ℕ) {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    logDeriv (fun w : ℂ => weierstrassFactor q (w / a)) z = (z / a) ^ q / (z - a) := by
  have hx : z / a ≠ 1 := by
    intro h; exact hz ((div_eq_one_iff_eq ha).1 h)
  have hcomp : (fun w : ℂ => weierstrassFactor q (w / a)) =
      weierstrassFactor q ∘ fun w : ℂ => w / a := rfl
  rw [hcomp, logDeriv_comp ((differentiable_weierstrassFactor q) _) (by fun_prop),
    logDeriv_weierstrassFactor q hx]
  have hd : deriv (fun w : ℂ => w / a) z = 1 / a := by
    simp
  rw [hd]
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hz
  have h1 : 1 - z / a ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp
  ring

lemma norm_hadamardTerm_le (q : ℕ) {s ρ : ℂ} (hρ : ρ ≠ 0) (hsρ : 1 ≤ ‖s - ρ‖) :
    ‖(s / ρ) ^ q / (s - ρ)‖ ≤ 2 * (1 + ‖s‖) ^ (q + 1) * ‖ρ‖⁻¹ ^ (q + 1) := by
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  set y := ‖ρ‖⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr hρn
  have hd0 : 0 < ‖s - ρ‖ := by linarith
  rw [norm_div, norm_pow, norm_div, div_eq_mul_inv ‖s‖, mul_pow]
  have hs1 : ‖s‖ ≤ 1 + ‖s‖ := by linarith
  have hS : ‖s‖ ^ q ≤ (1 + ‖s‖) ^ q := by gcongr
  by_cases h : 2 * ‖s‖ ≤ ‖ρ‖
  · have htri : ‖ρ‖ ≤ ‖s‖ + ‖s - ρ‖ := by
      have := norm_sub_le s (s - ρ)
      simp only [sub_sub_cancel] at this
      linarith
    have hinv : ‖s - ρ‖⁻¹ ≤ 2 * y := by
      rw [hy, inv_le_comm₀ hd0 (by positivity)]
      rw [mul_inv, inv_inv]
      linarith
    calc ‖s‖ ^ q * y ^ q / ‖s - ρ‖ = ‖s‖ ^ q * y ^ q * ‖s - ρ‖⁻¹ := div_eq_mul_inv _ _
      _ ≤ ‖s‖ ^ q * y ^ q * (2 * y) := by gcongr
      _ = 2 * ‖s‖ ^ q * y ^ (q + 1) := by ring
      _ ≤ 2 * (1 + ‖s‖) ^ (q + 1) * y ^ (q + 1) := by
          gcongr
          calc ‖s‖ ^ q ≤ (1 + ‖s‖) ^ q := hS
            _ ≤ (1 + ‖s‖) ^ (q + 1) := pow_le_pow_right₀ (by linarith [norm_nonneg s]) (by omega)
  · push Not at h
    have h1 : 1 ≤ 2 * ‖s‖ * y := by
      rw [hy, ← div_eq_mul_inv, le_div_iff₀ hρn]; linarith
    calc ‖s‖ ^ q * y ^ q / ‖s - ρ‖ ≤ ‖s‖ ^ q * y ^ q / 1 := by gcongr
      _ = ‖s‖ ^ q * y ^ q * 1 := by ring
      _ ≤ ‖s‖ ^ q * y ^ q * (2 * ‖s‖ * y) := by gcongr
      _ = 2 * ‖s‖ ^ (q + 1) * y ^ (q + 1) := by ring
      _ ≤ 2 * (1 + ‖s‖) ^ (q + 1) * y ^ (q + 1) := by gcongr

lemma eventually_far {f : ℂ → ℂ} (B : ℝ) :
    ∀ᶠ p : divisorZeroIndex₀ f univ in cofinite, B < ‖divisorZeroIndex₀_val p‖ := by
  have hfin := divisorZeroIndex₀_norm_le_finite (f := f) (U := univ) B (by simp)
  filter_upwards [hfin.eventually_cofinite_notMem] with p hp
  simpa using hp

instance countable_divisorZeroIndex₀ (f : ℂ → ℂ) : Countable (divisorZeroIndex₀ f univ) := by
  rw [← Set.countable_univ_iff]
  have e : (univ : Set (divisorZeroIndex₀ f univ)) =
      ⋃ n : ℕ, {p | ‖divisorZeroIndex₀_val p‖ ≤ (n : ℝ)} := by
    ext p
    simp only [mem_univ, mem_iUnion, true_iff]
    exact exists_nat_ge (‖divisorZeroIndex₀_val p‖ : ℝ)
  rw [e]
  exact countable_iUnion fun n =>
    (divisorZeroIndex₀_norm_le_finite (f := f) (U := univ) (n : ℝ) (by simp)).countable

lemma summable_hadamardTerms (q : ℕ) {f : ℂ → ℂ}
    (h_sum : Summable fun p : divisorZeroIndex₀ f univ => ‖divisorZeroIndex₀_val p‖⁻¹ ^ (q + 1))
    (z : ℂ) :
    Summable fun p : divisorZeroIndex₀ f univ =>
      (z / divisorZeroIndex₀_val p) ^ q / (z - divisorZeroIndex₀_val p) := by
  refine (h_sum.mul_left (2 * (1 + ‖z‖) ^ (q + 1))).of_norm_bounded_eventually ?_
  filter_upwards [eventually_far (f := f) (2 * ‖z‖ + 2)] with p hp
  refine norm_hadamardTerm_le q (divisorZeroIndex₀_val_ne_zero p) ?_
  have := norm_sub_norm_le (divisorZeroIndex₀_val p) z
  rw [norm_sub_rev] at this
  linarith [norm_nonneg z]

theorem logDeriv_divisorCanonicalProduct (q : ℕ) {f : ℂ → ℂ}
    (h_sum : Summable fun p : divisorZeroIndex₀ f univ => ‖divisorZeroIndex₀_val p‖⁻¹ ^ (q + 1))
    {z : ℂ} (hz : ∀ p : divisorZeroIndex₀ f univ, z ≠ divisorZeroIndex₀_val p) :
    logDeriv (divisorCanonicalProduct q f univ) z =
      ∑' p : divisorZeroIndex₀ f univ,
        (z / divisorZeroIndex₀_val p) ^ q / (z - divisorZeroIndex₀_val p) := by
  let Φ : divisorZeroIndex₀ f univ → ℂ → ℂ :=
    fun p w => weierstrassFactor q (w / divisorZeroIndex₀_val p)
  have hf : ∀ p, Φ p z ≠ 0 := fun p => weierstrassFactor_ne_zero_of_ne_one q (by
    intro h; exact hz p ((div_eq_one_iff_eq (divisorZeroIndex₀_val_ne_zero p)).1 h))
  have hd : ∀ p, DifferentiableOn ℂ (Φ p) univ := fun p =>
    ((differentiable_weierstrassFactor q).comp (differentiable_id.div_const _)).differentiableOn
  have hm' : Summable fun p => logDeriv (Φ p) z :=
    (summable_hadamardTerms q h_sum z).congr fun p =>
      (logDeriv_weierstrassFactor_div q (divisorZeroIndex₀_val_ne_zero p) (hz p)).symm
  have htend : MultipliableLocallyUniformlyOn Φ univ :=
    (hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ q f h_sum).multipliableLocallyUniformlyOn
  have hnez : (∏' p, Φ p z) ≠ 0 := divisorCanonicalProduct_ne_zero_of_forall_ne q f h_sum hz
  have hlog := logDeriv_tprod_eq_tsum (s := univ) isOpen_univ (mem_univ z) hf hd hm' htend hnez
  change logDeriv (fun x => ∏' p, Φ p x) z = _
  rw [hlog]
  exact tsum_congr fun p => logDeriv_weierstrassFactor_div q (divisorZeroIndex₀_val_ne_zero p) (hz p)

theorem logDeriv_hadamard {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z, f z ≠ 0)
    {D : ℕ} (hord : EntireOfOrderAtMost D f) :
    ∃ P : Polynomial ℂ,
      Summable (fun p : divisorZeroIndex₀ f univ => ‖divisorZeroIndex₀_val p‖⁻¹ ^ (D + 1)) ∧
      (∀ p : divisorZeroIndex₀ f univ, f (divisorZeroIndex₀_val p) = 0) ∧
      ∀ z : ℂ, f z ≠ 0 → logDeriv f z = P.derivative.eval z + (analyticOrderNatAt f 0 : ℂ) / z +
        ∑' p : divisorZeroIndex₀ f univ,
          (z / divisorZeroIndex₀_val p) ^ D / (z - divisorZeroIndex₀_val p) := by
  obtain ⟨P, -, hP⟩ := hadamard_factorization_of_order (Nat.cast_nonneg D) hnot hord
  have hfl : Nat.floor (D : ℝ) = D := Nat.floor_natCast D
  rw [hfl] at hP
  obtain ⟨C, hC, hb⟩ := hord.exists_bound (ε := 1 / 2) (by norm_num)
  have h_sum : Summable fun p : divisorZeroIndex₀ f univ =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (D + 1) := by
    have hgrowth : ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ ((D : ℝ) + 1 / 2) := by
      refine ⟨C + 1, by positivity, fun z => ?_⟩
      set Y := C * (1 + ‖z‖) ^ ((D : ℝ) + 1 / 2)
      have hY : 0 ≤ Y := by positivity
      have hge : 1 ≤ (1 + ‖z‖) ^ ((D : ℝ) + 1 / 2) :=
        Real.one_le_rpow (by linarith [norm_nonneg z]) (by positivity)
      have h1 : 1 + ‖f z‖ ≤ Real.exp (1 + Y) := by
        have := hb z
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        rw [Real.exp_add]
        have h3 : 1 ≤ Real.exp Y := Real.one_le_exp hY
        nlinarith
      calc Real.log (1 + ‖f z‖) ≤ 1 + Y := by
            rw [Real.log_le_iff_le_exp (by positivity)]; exact h1
        _ ≤ (C + 1) * (1 + ‖z‖) ^ ((D : ℝ) + 1 / 2) := by
            simp only [Y]; nlinarith
    have := summable_norm_inv_pow_divisorZeroIndex₀_of_growth (f := f) (ρ := (D : ℝ) + 1 / 2)
      (by positivity) hf hnot hgrowth
    have e : Nat.floor ((D : ℝ) + 1 / 2) = D := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
    rwa [e] at this
  have hzero : ∀ p : divisorZeroIndex₀ f univ, f (divisorZeroIndex₀_val p) = 0 := by
    intro p
    rw [hP, divisorCanonicalProduct_eq_zero_at_index D f h_sum p, mul_zero]
  refine ⟨P, h_sum, hzero, fun z hz => ?_⟩
  set k := analyticOrderNatAt f 0 with hk
  have hfun : f = ((fun w => cexp (P.eval w)) * fun w => w ^ k) *
      divisorCanonicalProduct D f univ := by
    funext w; exact hP w
  have hne : cexp (P.eval z) * z ^ k * divisorCanonicalProduct D f univ z ≠ 0 := by
    rw [← hP]; exact hz
  have hA : cexp (P.eval z) * z ^ k ≠ 0 := left_ne_zero_of_mul hne
  have hB : divisorCanonicalProduct D f univ z ≠ 0 := right_ne_zero_of_mul hne
  have hzp : z ^ k ≠ 0 := right_ne_zero_of_mul hA
  have hzv : ∀ p : divisorZeroIndex₀ f univ, z ≠ divisorZeroIndex₀_val p := by
    intro p h; rw [h] at hz; exact hz (hzero p)
  have hlog : logDeriv f z = logDeriv ((fun w => cexp (P.eval w)) * fun w => w ^ k) z +
      logDeriv (divisorCanonicalProduct D f univ) z := by
    conv_lhs => rw [hfun]
    exact logDeriv_mul z hA hB (by fun_prop)
      (differentiableAt_divisorCanonicalProduct_univ D f h_sum z)
  rw [hlog, logDeriv_mul (f := fun w => cexp (P.eval w)) (g := fun w => w ^ k) z
    (Complex.exp_ne_zero _) hzp (by fun_prop) (by fun_prop),
    Polynomial.logDeriv_exp_eval, logDeriv_pow, logDeriv_divisorCanonicalProduct D h_sum hzv]

end Selberg.Explicit
