module

public import B0072.Basic

@[expose] public section

noncomputable section

namespace B0072

open Complex Finset

theorem div_sub_one_pow_ne_zero {a : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ}
    {g : ℂ → ℂ} (ha : SelbergClass a) (h : HasFunctionalEquation a G m g) {s : ℂ}
    (hs : 1 < s.re) : g s / (s - 1) ^ m ≠ 0 := by
  obtain ⟨θ, C, b, -, -, he⟩ := ha.2.2.1
  have h₁ := (he s hs).2
  rw [(h.2.2.1 s hs).LSeries_eq] at h₁
  rw [h₁]
  exact Complex.exp_ne_zero _

theorem analyticOrderAt_ne_top {a : ArithmeticFunction ℂ} {G : GammaFactor} {m : ℕ}
    {g : ℂ → ℂ} (ha : SelbergClass a) (h : HasFunctionalEquation a G m g) (z : ℂ) :
    analyticOrderAt g z ≠ ⊤ := by
  rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z fun w => h.1.analyticAt w]
  intro h0
  exact div_sub_one_pow_ne_zero ha h (s := 2) (by norm_num) (by simp [h0])

theorem lSeriesHasSum_finset_prod {ι : Type*} (s : Finset ι) {P : ι → ArithmeticFunction ℂ}
    {m : ι → ℕ} {g : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, ∀ z : ℂ, 1 < z.re → LSeriesHasSum (fun n => P i n) z (g i z / (z - 1) ^ m i))
    {z : ℂ} (hz : 1 < z.re) :
    LSeriesHasSum (fun n => (∏ i ∈ s, P i) n) z
      ((∏ i ∈ s, g i z) / (z - 1) ^ (∑ i ∈ s, m i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Selberg.unit_series z
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, pow_add, ← div_mul_div_comm]
    exact ArithmeticFunction.LSeriesHasSum_mul (h i (mem_insert_self i s) z hz)
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem analyticOrderAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) (z : ℂ) :
    analyticOrderAt (fun w => ∏ i ∈ s, f i w) z = ∑ i ∈ s, analyticOrderAt (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    exact analyticOrderAt_eq_zero.mpr (Or.inr one_ne_zero)
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, Differentiable ℂ (f j) := fun j hj => hf j (mem_insert_of_mem hj)
    simp only [prod_insert hi, sum_insert hi]
    rw [analyticOrderAt_fun_mul ((hf i (mem_insert_self i s)).analyticAt z)
      ((Differentiable.fun_finsetProd hs).analyticAt z), ih hs]

theorem analyticOrderAt_mul_sub_one_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ}
    (hz : z ≠ 1) (k : ℕ) :
    analyticOrderAt (fun w => f w * (w - 1) ^ k) z = analyticOrderAt f z := by
  have hp : analyticOrderAt (fun w : ℂ => (w - 1) ^ k) z = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (pow_ne_zero _ (sub_ne_zero.mpr hz)))
  rw [analyticOrderAt_fun_mul (hf.analyticAt z) (by fun_prop), hp, add_zero]

theorem analyticOrderAt_eq_sum {ι : Type*} (s : Finset ι) {P : ι → ArithmeticFunction ℂ}
    {G : ι → GammaFactor} {m : ι → ℕ} {g : ι → ℂ → ℂ}
    (hP : ∀ i ∈ s, HasFunctionalEquation (P i) (G i) (m i) (g i)) {k : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (hfs : ∀ z : ℂ, 1 < z.re → LSeriesHasSum (fun n => (∏ i ∈ s, P i) n) z (f z / (z - 1) ^ k))
    {z : ℂ} (hz : z ≠ 1) : analyticOrderAt f z = ∑ i ∈ s, analyticOrderAt (g i) z := by
  have hg : ∀ i ∈ s, Differentiable ℂ (g i) := fun i hi => (hP i hi).1
  have he := eq_mul_pow_of_lSeriesHasSum hf (Differentiable.fun_finsetProd hg) hfs
    (fun z hz => lSeriesHasSum_finset_prod s (fun i hi => (hP i hi).2.2.1) hz)
  beta_reduce at he
  rw [← analyticOrderAt_mul_sub_one_pow hf hz (∑ i ∈ s, m i), he,
    analyticOrderAt_mul_sub_one_pow (Differentiable.fun_finsetProd hg) hz,
    analyticOrderAt_finset_prod s hg]

theorem eq_zero_of_finset_prod {ι : Type*} (s : Finset ι) {P : ι → ArithmeticFunction ℂ}
    {G : ι → GammaFactor} {m : ι → ℕ} {g : ι → ℂ → ℂ}
    (hP : ∀ i ∈ s, HasFunctionalEquation (P i) (G i) (m i) (g i)) {k : ℕ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (hfs : ∀ z : ℂ, 1 < z.re → LSeriesHasSum (fun n => (∏ i ∈ s, P i) n) z (f z / (z - 1) ^ k))
    {z : ℂ} (hz : z ≠ 1) {i : ι} (hi : i ∈ s) (h0 : g i z = 0) : f z = 0 := by
  have hg : ∀ i ∈ s, Differentiable ℂ (g i) := fun i hi => (hP i hi).1
  have he := congrFun (eq_mul_pow_of_lSeriesHasSum hf (Differentiable.fun_finsetProd hg) hfs
    (fun z hz => lSeriesHasSum_finset_prod s (fun i hi => (hP i hi).2.2.1) hz)) z
  rw [prod_eq_zero hi h0, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr hz))

end B0072
