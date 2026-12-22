module

public import B0042.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace B0042

open Matrix Complex Statements

noncomputable section

section Parties

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem entropy_eq (S : Finset κ) (ψ : Idx d → ℂ) : entropy S ψ = vnEntropy (idxEquiv S) ψ := rfl

end Parties

variable {V T₁ T₂ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]

def complexModularFlow (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (z : ℂ) : V → ℂ := fun x =>
  ∑ k, cexp (z * centeredLogEig e ψ k) * eigv e ψ k (e.symm x).1 *
    coef e (eigv e ψ) ψ k (e.symm x).2

def modularFlow (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (t : ℝ) : V → ℂ := fun x =>
  ∑ k, cexp (I * t * Real.log (eig e ψ k)) * eigv e ψ k (e.symm x).1 *
    coef e (eigv e ψ) ψ k (e.symm x).2

theorem flow_eq {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (X : Finset κ)
    (ψ : Idx d → ℂ) (t : ℝ) : flow X ψ t = modularFlow (idxEquiv X) ψ t := rfl

theorem norm_cexp_mul_I (a b : ℝ) : ‖cexp (a * b * I)‖ = 1 := by
  rw [show (a : ℂ) * b * I = ((a * b : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [Fintype V] in
theorem complexModularFlow_apply (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (z : ℂ) (u : T₁) (v : T₂) :
    complexModularFlow e ψ z (e (u, v)) =
      ∑ k, cexp (z * centeredLogEig e ψ k) * eigv e ψ k u * coef e (eigv e ψ) ψ k v := by
  simp only [complexModularFlow, Equiv.symm_apply_apply]

omit [Fintype V] in
theorem coef_complexModularFlow (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (z : ℂ) (k : T₁) :
    coef e (eigv e ψ) (complexModularFlow e ψ z) k =
      cexp (z * centeredLogEig e ψ k) • coef e (eigv e ψ) ψ k := by
  have h : ∀ u v, complexModularFlow e ψ z (e (u, v)) =
      ∑ l, eigv e ψ l u * (cexp (z * centeredLogEig e ψ l) • coef e (eigv e ψ) ψ l) v := by
    intro u v
    rw [complexModularFlow_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  exact coef_eq_of_expansion (isONB_eigv e ψ) e
    (f := fun l => cexp (z * centeredLogEig e ψ l) • coef e (eigv e ψ) ψ l) h k

omit [Fintype V] in
theorem complexModularFlow_zero (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) : complexModularFlow e ψ 0 = ψ := by
  funext x
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
  rw [complexModularFlow_apply, eq_sum_coef (isONB_eigv e ψ) e ψ u v]
  exact Finset.sum_congr rfl fun k _ => by rw [zero_mul, Complex.exp_zero, one_mul]

omit [Fintype V] in
theorem complexModularFlow_differentiable (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (x : V) :
    Differentiable ℂ fun z => complexModularFlow e ψ z x := by
  simp only [complexModularFlow]
  exact Differentiable.fun_sum fun k _ => by fun_prop

omit [Fintype V] in
theorem complexModularFlow_I (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (t : ℝ) :
    complexModularFlow e ψ (t * I) = cexp (t * vnEntropy e ψ * I) • modularFlow e ψ t := by
  funext x
  simp only [complexModularFlow, modularFlow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (t : ℂ) * I * (centeredLogEig e ψ k : ℂ) =
      (t : ℂ) * (vnEntropy e ψ : ℂ) * I + I * t * (Real.log (eig e ψ k) : ℂ) := by
    simp only [centeredLogEig, Complex.ofReal_add]
    ring
  rw [h, Complex.exp_add]
  ring

omit [Fintype V] in
theorem modularFlow_zero (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) : modularFlow e ψ 0 = ψ := by
  funext x
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
  simp only [modularFlow, Equiv.symm_apply_apply, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, one_mul]
  exact (eq_sum_coef (isONB_eigv e ψ) e ψ u v).symm

theorem sqNorm_complexModularFlow (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (z : ℂ) :
    sqNorm (complexModularFlow e ψ z) =
      ∑ k, eig e ψ k * Real.exp (2 * z.re * centeredLogEig e ψ k) := by
  rw [← sum_sqNorm_coef (isONB_eigv e ψ) e (complexModularFlow e ψ z)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hre : (z * (centeredLogEig e ψ k : ℂ)).re = z.re * centeredLogEig e ψ k := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have h2 : Real.exp (z.re * centeredLogEig e ψ k) ^ 2 =
      Real.exp (2 * z.re * centeredLogEig e ψ k) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [coef_complexModularFlow, sqNorm_smul, ← eig_eq_sqNorm, Complex.norm_exp, hre, h2]
  exact mul_comm _ _

theorem sum_eig_exp_le_lin (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℝ}
    (hK : LogRatioLE (eig e ψ) K) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k, eig e ψ k * Real.exp (2 * x * centeredLogEig e ψ k) ≤ Real.exp (2 * (K * x)) := by
  calc ∑ k, eig e ψ k * Real.exp (2 * x * centeredLogEig e ψ k)
      ≤ ∑ k, eig e ψ k * Real.exp (2 * (K * x)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : eig e ψ k = 0
        · rw [hk, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (eig_nonneg e ψ k)
          have h1 := (abs_le.mp (abs_centeredLogEig_le e hψ hK hk)).2
          have h2 := mul_le_mul_of_nonneg_left h1 hx
          linarith
    _ = Real.exp (2 * (K * x)) := by rw [← Finset.sum_mul, sum_eig e hψ, one_mul]

theorem sum_eig_exp_le_quad (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℝ}
    (hK : LogRatioLE (eig e ψ) K) {x : ℝ} (hx : 2 * |x| * K ≤ 1) :
    ∑ k, eig e ψ k * Real.exp (2 * x * centeredLogEig e ψ k) ≤ Real.exp (2 * (K ^ 2 * x ^ 2)) := by
  have hterm : ∀ k, eig e ψ k * Real.exp (2 * x * centeredLogEig e ψ k) ≤
      eig e ψ k * (1 + 2 * x * centeredLogEig e ψ k + 4 * x ^ 2 * centeredLogEig e ψ k ^ 2) := by
    intro k
    by_cases hk : eig e ψ k = 0
    · rw [hk, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (eig_nonneg e ψ k)
      have hl := abs_centeredLogEig_le e hψ hK hk
      have hu : |2 * x * centeredLogEig e ψ k| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_two]
        calc 2 * |x| * |centeredLogEig e ψ k| ≤ 2 * |x| * K :=
              mul_le_mul_of_nonneg_left hl (by positivity)
          _ ≤ 1 := hx
      have h := Real.abs_exp_sub_one_sub_id_le hu
      have h2 := (abs_le.mp h).2
      linarith
  calc ∑ k, eig e ψ k * Real.exp (2 * x * centeredLogEig e ψ k)
      ≤ ∑ k, eig e ψ k *
          (1 + 2 * x * centeredLogEig e ψ k + 4 * x ^ 2 * centeredLogEig e ψ k ^ 2) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ∑ k, eig e ψ k + 2 * x * ∑ k, eig e ψ k * centeredLogEig e ψ k +
          4 * x ^ 2 * ∑ k, eig e ψ k * centeredLogEig e ψ k ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 1 + 2 * x * 0 + 4 * x ^ 2 * (K ^ 2 / 2) := by
        rw [sum_eig e hψ, sum_eig_centeredLogEig e hψ]
        have h4 := mul_le_mul_of_nonneg_left (sum_eig_centeredLogEig_sq e hψ hK)
          (by positivity : (0 : ℝ) ≤ 4 * x ^ 2)
        linarith
    _ ≤ Real.exp (2 * (K ^ 2 * x ^ 2)) := by
        have := Real.add_one_le_exp (2 * (K ^ 2 * x ^ 2))
        linarith

theorem sqNorm_complexModularFlow_I_sub (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℝ}
    (hK : LogRatioLE (eig e ψ) K) (t t' : ℝ) :
    sqNorm (complexModularFlow e ψ (t * I) - complexModularFlow e ψ (t' * I)) ≤
      K ^ 2 * (t - t') ^ 2 := by
  rw [← sum_sqNorm_coef (isONB_eigv e ψ) e]
  have hterm : ∀ k,
      sqNorm (coef e (eigv e ψ)
          (complexModularFlow e ψ (t * I) - complexModularFlow e ψ (t' * I)) k) ≤
        eig e ψ k * (K ^ 2 * (t - t') ^ 2) := by
    intro k
    rw [coef_sub, coef_complexModularFlow, coef_complexModularFlow, ← sub_smul, sqNorm_smul,
      ← eig_eq_sqNorm]
    by_cases hk : eig e ψ k = 0
    · rw [hk, mul_zero, zero_mul]
    have hl := abs_centeredLogEig_le e hψ hK hk
    have hfac : cexp (↑t * I * ↑(centeredLogEig e ψ k)) - cexp (↑t' * I * ↑(centeredLogEig e ψ k)) =
        cexp (↑t' * I * ↑(centeredLogEig e ψ k)) *
          (cexp (I * ↑((t - t') * centeredLogEig e ψ k)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hn1 : ‖cexp (↑t' * I * ↑(centeredLogEig e ψ k))‖ = 1 := by
      rw [show (t' : ℂ) * I * (centeredLogEig e ψ k : ℂ) =
        (t' : ℂ) * (centeredLogEig e ψ k : ℂ) * I by ring]
      exact norm_cexp_mul_I t' (centeredLogEig e ψ k)
    have hn2 : ‖cexp (I * ↑((t - t') * centeredLogEig e ψ k)) - 1‖ ≤ |t - t'| * K := by
      have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (t - t') * centeredLogEig e ψ k)
      rw [Real.norm_eq_abs, abs_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
    have hn :
        ‖cexp (↑t * I * ↑(centeredLogEig e ψ k)) - cexp (↑t' * I * ↑(centeredLogEig e ψ k))‖ ^ 2 ≤
          K ^ 2 * (t - t') ^ 2 := by
      rw [hfac, norm_mul, hn1, one_mul]
      calc ‖cexp (I * ↑((t - t') * centeredLogEig e ψ k)) - 1‖ ^ 2 ≤ (|t - t'| * K) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn2 2
        _ = K ^ 2 * (t - t') ^ 2 := by rw [mul_pow, sq_abs]; ring
    calc ‖cexp (↑t * I * ↑(centeredLogEig e ψ k)) - cexp (↑t' * I * ↑(centeredLogEig e ψ k))‖ ^ 2 *
          eig e ψ k
        ≤ K ^ 2 * (t - t') ^ 2 * eig e ψ k :=
          mul_le_mul_of_nonneg_right hn (eig_nonneg e ψ k)
      _ = eig e ψ k * (K ^ 2 * (t - t') ^ 2) := mul_comm _ _
  calc ∑ k, sqNorm (coef e (eigv e ψ)
          (complexModularFlow e ψ (t * I) - complexModularFlow e ψ (t' * I)) k)
      ≤ ∑ k, eig e ψ k * (K ^ 2 * (t - t') ^ 2) := Finset.sum_le_sum fun k _ => hterm k
    _ = K ^ 2 * (t - t') ^ 2 := by rw [← Finset.sum_mul, sum_eig e hψ, one_mul]

theorem sqNorm_complexModularFlow_I_sub_self (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {K : ℝ} (hK : LogRatioLE (eig e ψ) K) (t : ℝ) :
    sqNorm (complexModularFlow e ψ (t * I) - ψ) ≤ K ^ 2 * t ^ 2 / 2 := by
  rw [← sum_sqNorm_coef (isONB_eigv e ψ) e]
  have hterm : ∀ k, sqNorm (coef e (eigv e ψ) (complexModularFlow e ψ (t * I) - ψ) k) ≤
      t ^ 2 * (eig e ψ k * centeredLogEig e ψ k ^ 2) := by
    intro k
    have hc : coef e (eigv e ψ) (complexModularFlow e ψ (t * I) - ψ) k =
        (cexp (↑t * I * ↑(centeredLogEig e ψ k)) - 1) • coef e (eigv e ψ) ψ k := by
      rw [coef_sub, coef_complexModularFlow, sub_smul, one_smul]
    rw [hc, sqNorm_smul, ← eig_eq_sqNorm]
    have hn : ‖cexp (↑t * I * ↑(centeredLogEig e ψ k)) - 1‖ ≤ |t * centeredLogEig e ψ k| := by
      have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * centeredLogEig e ψ k)
      rw [Real.norm_eq_abs] at h1
      rwa [show I * ((t * centeredLogEig e ψ k : ℝ) : ℂ) = ↑t * I * ↑(centeredLogEig e ψ k) by
        push_cast; ring] at h1
    have hn2 :
        ‖cexp (↑t * I * ↑(centeredLogEig e ψ k)) - 1‖ ^ 2 ≤ t ^ 2 * centeredLogEig e ψ k ^ 2 := by
      calc ‖cexp (↑t * I * ↑(centeredLogEig e ψ k)) - 1‖ ^ 2 ≤ |t * centeredLogEig e ψ k| ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = t ^ 2 * centeredLogEig e ψ k ^ 2 := by rw [sq_abs, mul_pow]
    calc ‖cexp (↑t * I * ↑(centeredLogEig e ψ k)) - 1‖ ^ 2 * eig e ψ k
        ≤ t ^ 2 * centeredLogEig e ψ k ^ 2 * eig e ψ k :=
          mul_le_mul_of_nonneg_right hn2 (eig_nonneg e ψ k)
      _ = t ^ 2 * (eig e ψ k * centeredLogEig e ψ k ^ 2) := by ring
  calc ∑ k, sqNorm (coef e (eigv e ψ) (complexModularFlow e ψ (t * I) - ψ) k)
      ≤ ∑ k, t ^ 2 * (eig e ψ k * centeredLogEig e ψ k ^ 2) := Finset.sum_le_sum fun k _ => hterm k
    _ = t ^ 2 * ∑ k, eig e ψ k * centeredLogEig e ψ k ^ 2 := by rw [Finset.mul_sum]
    _ ≤ t ^ 2 * (K ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (sum_eig_centeredLogEig_sq e hψ hK) (sq_nonneg t)
    _ = K ^ 2 * t ^ 2 / 2 := by ring

theorem sqNorm_complexModularFlow_I (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (t : ℝ) :
    sqNorm (complexModularFlow e ψ (t * I)) = 1 := by
  have h0 : ((t : ℂ) * I).re = 0 := by simp
  rw [sqNorm_complexModularFlow, h0]
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  exact sum_eig e hψ

end

end B0042
