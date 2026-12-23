module

public import B0072.Orders
public import SelbergOrthogonality.Reflection

@[expose] public section

noncomputable section

namespace B0072

open Complex Finset
open scoped ComplexConjugate

theorem eq_zero_iff_of_re_neg {a : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ}
    {g : ℂ → ℂ} (ha : SelbergClass a) (h : HasFunctionalEquation a G m g) {s : ℂ}
    (hs : s.re < 0) :
    g s = 0 ↔ ∃ j, ∃ n : ℕ, (G.lambda j : ℂ) * s + G.mu j = -n := by
  have hC := (hasFunctionalEquation_iff a G m g).mp h
  have he := hC.left_equation hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_re_ne (hs.trans one_pos).ne)
  set w := 1 - conj s with hw
  have hwre : 1 < w.re := by simp [hw]; linarith
  have hval : Selberg.value m g w ≠ 0 := div_sub_one_pow_ne_zero ha h hwre
  have hfac : G.toArchimedean.factor w ≠ 0 := by
    refine mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr G.Q_pos.ne')))
      (prod_ne_zero_iff.mpr fun j _ => Complex.Gamma_ne_zero_of_re_pos ?_)
    change 0 < ((G.lambda j : ℂ) * w + G.mu j).re
    simp only [add_re, re_ofReal_mul]
    nlinarith [G.lambda_pos j, G.mu_re_nonneg j]
  have hroot : G.toArchimedean.root ≠ 0 := by
    intro h0
    have := G.norm_omega
    change G.toArchimedean.root = 0 at h0
    rw [show G.omega = G.toArchimedean.root from rfl, h0, norm_zero] at this
    exact zero_ne_one this
  have hrest : G.toArchimedean.root * conj (G.toArchimedean.factor w * Selberg.value m g w) ≠ 0 :=
    mul_ne_zero hroot ((map_ne_zero _).mpr (mul_ne_zero hfac hval))
  have hQ : (G.Q : ℂ) ^ (-s) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr G.Q_pos.ne'))
  change g s / (s - 1) ^ m = _ at he
  constructor
  · intro h0
    rw [h0, zero_div] at he
    have hr := (mul_eq_zero.mp he.symm).resolve_left hrest
    change (G.Q : ℂ) ^ (-s) * ∏ j, (Complex.Gamma (G.lambda j * s + G.mu j))⁻¹ = 0 at hr
    obtain ⟨j, -, hj⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp hr).resolve_left hQ)
    obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp (inv_eq_zero.mp hj)
    exact ⟨j, n, hn⟩
  · rintro ⟨j, n, hn⟩
    have hr : G.toArchimedean.reciprocal s = 0 := by
      change (G.Q : ℂ) ^ (-s) * ∏ j, (Complex.Gamma (G.lambda j * s + G.mu j))⁻¹ = 0
      rw [prod_eq_zero (mem_univ j) (by rw [hn, Complex.Gamma_neg_nat_eq_zero, inv_zero]),
        mul_zero]
    rw [hr, mul_zero] at he
    exact (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ hs1)

end B0072
