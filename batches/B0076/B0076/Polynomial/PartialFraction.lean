module

public import B0076.Polynomial.ProperPosition

@[expose] public section

namespace B0076

open Polynomial

theorem ratio_eq_of_representation {a b : ℂ[X]} {κ α : ℝ} {c : ℂ → ℝ}
    (hroots : ∀ w, b.IsRoot w → w.im = 0)
    (hrep : a = C (κ : ℂ) * b - C (α : ℂ) * X * b +
      ∑ ν ∈ b.roots.toFinset, C (c ν : ℂ) * (b /ₘ (X - C ν)))
    {s : ℝ} (hs : ∀ w, b.IsRoot w → w.re < s) :
    a.eval (s : ℂ) / b.eval (s : ℂ) =
        ((κ - α * s + ∑ ν ∈ b.roots.toFinset, c ν / (s - ν.re) : ℝ) : ℂ) ∧
      ((derivative a).eval (s : ℂ) * b.eval (s : ℂ) - a.eval (s : ℂ) * (derivative b).eval (s : ℂ))
        / b.eval (s : ℂ) ^ 2 = ((-α - ∑ ν ∈ b.roots.toFinset, c ν / (s - ν.re) ^ 2 : ℝ) : ℂ) := by
  have hS : ∀ ν ∈ b.roots.toFinset, b.IsRoot ν :=
    fun ν h => isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
  have hbs : b.eval (s : ℂ) ≠ 0 := fun h => lt_irrefl s (by simpa using hs _ h)
  have hνeq : ∀ ν ∈ b.roots.toFinset, (s : ℂ) - ν = ((s - ν.re : ℝ) : ℂ) := fun ν hν =>
    Complex.ext (by simp) (by simp [hroots ν (hS ν hν)])
  have hν0 : ∀ ν ∈ b.roots.toFinset, (s : ℂ) - ν ≠ 0 := fun ν hν => by
    rw [hνeq ν hν, Complex.ofReal_ne_zero, sub_ne_zero]
    exact (hs ν (hS ν hν)).ne'
  have hq : ∀ ν ∈ b.roots.toFinset,
      (b /ₘ (X - C ν)).eval (s : ℂ) = b.eval (s : ℂ) / ((s : ℂ) - ν) :=
    fun ν hν => (eq_div_iff (hν0 ν hν)).mpr (eval_divByMonic_mul_sub (hS ν hν) _)
  have ha_s : a.eval (s : ℂ) = κ * b.eval (s : ℂ) - α * s * b.eval (s : ℂ) +
      ∑ ν ∈ b.roots.toFinset, (c ν : ℂ) * (b /ₘ (X - C ν)).eval (s : ℂ) := by
    conv_lhs => rw [hrep]
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_finsetSum]
  have hda_s : (derivative a).eval (s : ℂ) = κ * (derivative b).eval (s : ℂ) -
      α * (b.eval (s : ℂ) + s * (derivative b).eval (s : ℂ)) +
      ∑ ν ∈ b.roots.toFinset, (c ν : ℂ) * (derivative (b /ₘ (X - C ν))).eval (s : ℂ) := by
    conv_lhs => rw [hrep]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_sum, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_finsetSum, zero_mul,
      zero_add, mul_one]
    ring
  have hsum1 : ∑ ν ∈ b.roots.toFinset, (c ν : ℂ) * (b /ₘ (X - C ν)).eval (s : ℂ) =
      b.eval (s : ℂ) * ((∑ ν ∈ b.roots.toFinset, c ν / (s - ν.re) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [hq ν hν, Complex.ofReal_div, ← hνeq ν hν, mul_div_left_comm]
  have hsum2 : (∑ ν ∈ b.roots.toFinset, (c ν : ℂ) * (derivative (b /ₘ (X - C ν))).eval (s : ℂ)) *
        b.eval (s : ℂ) -
      (∑ ν ∈ b.roots.toFinset, (c ν : ℂ) * (b /ₘ (X - C ν)).eval (s : ℂ)) *
        (derivative b).eval (s : ℂ) =
      -(b.eval (s : ℂ) ^ 2 * ((∑ ν ∈ b.roots.toFinset, c ν / (s - ν.re) ^ 2 : ℝ) : ℂ)) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Complex.ofReal_sum,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have h := eval_derivative_divByMonic (hS ν hν) (s : ℂ)
    rw [Complex.ofReal_div, Complex.ofReal_pow, ← hνeq ν hν,
      show (c ν : ℂ) * (derivative (b /ₘ (X - C ν))).eval (s : ℂ) * b.eval (s : ℂ) -
        (c ν : ℂ) * (b /ₘ (X - C ν)).eval (s : ℂ) * (derivative b).eval (s : ℂ) =
        (c ν : ℂ) * ((derivative (b /ₘ (X - C ν))).eval (s : ℂ) * b.eval (s : ℂ) -
          (b /ₘ (X - C ν)).eval (s : ℂ) * (derivative b).eval (s : ℂ)) by ring,
      h, hq ν hν, div_pow]
    ring
  constructor
  · rw [ha_s, hsum1, div_eq_iff hbs, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul]
    ring
  · rw [div_eq_iff (pow_ne_zero 2 hbs), hda_s, ha_s, Complex.ofReal_sub, Complex.ofReal_neg]
    linear_combination hsum2

theorem IsProperPosition.ratio_sub_ratio {a b : ℂ[X]} (hratio : IsProperPosition a b) (hb : b ≠ 0)
    (har : IsRealPolynomial a) (hbr : IsRealPolynomial b) (hroots : ∀ w, b.IsRoot w → w.im = 0)
    {s₀ s₁ : ℝ} (h0 : ∀ w, b.IsRoot w → w.re < s₀) (h01 : s₀ ≤ s₁) :
    (((derivative a).eval (s₁ : ℂ) * b.eval (s₁ : ℂ) - a.eval (s₁ : ℂ) *
        (derivative b).eval (s₁ : ℂ)) / b.eval (s₁ : ℂ) ^ 2).re ≤ 0 ∧
      (s₁ - s₀) * -(((derivative a).eval (s₁ : ℂ) * b.eval (s₁ : ℂ) - a.eval (s₁ : ℂ) *
        (derivative b).eval (s₁ : ℂ)) / b.eval (s₁ : ℂ) ^ 2).re ≤
        (a.eval (s₀ : ℂ) / b.eval (s₀ : ℂ)).re - (a.eval (s₁ : ℂ) / b.eval (s₁ : ℂ)).re := by
  obtain ⟨κ, α, c, hα, hc, hrep⟩ := hratio.representation hb har hbr hroots
  have h1 : ∀ w, b.IsRoot w → w.re < s₁ := fun w hw => (h0 w hw).trans_le h01
  obtain ⟨e₀, -⟩ := ratio_eq_of_representation hroots hrep h0
  obtain ⟨e₁, d₁⟩ := ratio_eq_of_representation hroots hrep h1
  rw [e₀, e₁, d₁, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
  have hS : ∀ ν ∈ b.roots.toFinset, ν.re < s₀ :=
    fun ν hν => h0 ν (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hν))
  have hpos : 0 ≤ ∑ ν ∈ b.roots.toFinset, c ν / (s₁ - ν.re) ^ 2 :=
    Finset.sum_nonneg fun ν hν => div_nonneg (hc ν hν) (sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  have key : ∀ ν ∈ b.roots.toFinset, (s₁ - s₀) * (c ν / (s₁ - ν.re) ^ 2) ≤
      c ν / (s₀ - ν.re) - c ν / (s₁ - ν.re) := by
    intro ν hν
    have hx : 0 < s₀ - ν.re := sub_pos.mpr (hS ν hν)
    have hy : 0 < s₁ - ν.re := by linarith [hS ν hν]
    have e : c ν / (s₀ - ν.re) - c ν / (s₁ - ν.re) - (s₁ - s₀) * (c ν / (s₁ - ν.re) ^ 2) =
        c ν * (s₁ - s₀) ^ 2 / ((s₀ - ν.re) * (s₁ - ν.re) ^ 2) := by
      field_simp
      ring
    have hc0 := hc ν hν
    have : 0 ≤ c ν * (s₁ - s₀) ^ 2 / ((s₀ - ν.re) * (s₁ - ν.re) ^ 2) := by positivity
    linarith
  have hsum := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have e : (s₁ - s₀) * -(-α - ∑ ν ∈ b.roots.toFinset, c ν / (s₁ - ν.re) ^ 2) =
      α * (s₁ - s₀) + (s₁ - s₀) * ∑ ν ∈ b.roots.toFinset, c ν / (s₁ - ν.re) ^ 2 := by ring
  rw [e]
  linarith

theorem IsProperPosition.ratio_nonneg {a b : ℂ[X]} (hratio : IsProperPosition a b) (hb : b ≠ 0)
    (har : IsRealPolynomial a) (hbr : IsRealPolynomial b) (hroots : ∀ w, b.IsRoot w → w.im = 0)
    (hdeg : a.natDegree < b.natDegree) {s : ℝ} (hs : ∀ w, b.IsRoot w → w.re < s) :
    0 ≤ (a.eval (s : ℂ) / b.eval (s : ℂ)).re := by
  obtain ⟨κ, α, c, hα, hc, hrep⟩ := hratio.representation hb har hbr hroots
  have hS : ∀ ν ∈ b.roots.toFinset, b.IsRoot ν :=
    fun ν h => isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
  have hqdeg : ∀ ν ∈ b.roots.toFinset, ∀ k, b.natDegree ≤ k → (b /ₘ (X - C ν)).coeff k = 0 :=
    fun ν _ k hk => coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_divByMonic _ (monic_X_sub_C ν), natDegree_X_sub_C]
      omega)
  have hca : ∀ k, b.natDegree ≤ k → a.coeff k = 0 :=
    fun k hk => coeff_eq_zero_of_natDegree_lt (by omega)
  have hlc : b.coeff b.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hb
  have hα0 : α = 0 := by
    have e := congrArg (fun p => p.coeff (b.natDegree + 1)) hrep
    simp only [coeff_add, coeff_sub, coeff_C_mul, mul_assoc, coeff_X_mul, finsetSum_coeff] at e
    rw [hca _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < b.natDegree + 1),
      Finset.sum_eq_zero fun ν hν => by rw [hqdeg ν hν _ (by omega), mul_zero]] at e
    have h2 : (α : ℂ) * b.coeff b.natDegree = 0 := by linear_combination e
    exact_mod_cast (mul_eq_zero.mp h2).resolve_right hlc
  have hκ0 : κ = 0 := by
    have hrep' := hrep
    rw [hα0] at hrep'
    have e := congrArg (fun p => p.coeff b.natDegree) hrep'
    simp only [coeff_add, coeff_C_mul, Complex.ofReal_zero, map_zero, zero_mul, sub_zero,
      finsetSum_coeff] at e
    rw [hca _ le_rfl, Finset.sum_eq_zero fun ν hν => by rw [hqdeg ν hν _ le_rfl, mul_zero],
      add_zero] at e
    exact_mod_cast (mul_eq_zero.mp e.symm).resolve_right hlc
  obtain ⟨e, -⟩ := ratio_eq_of_representation hroots hrep hs
  rw [e, Complex.ofReal_re, hκ0, hα0, zero_mul, sub_zero, zero_add]
  exact Finset.sum_nonneg fun ν hν => div_nonneg (hc ν hν) (sub_nonneg.mpr (hs ν (hS ν hν)).le)

end B0076
