module

public import B0016.Defs.Distr
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0016

open B0016.Statements Real

variable {α β : Type} [Fintype α] [Fintype β]

def piDistr {k : ℕ} (p : Fin k → α → ℝ) : (Fin k → α) → ℝ := fun x => ∏ i, p i (x i)

noncomputable def condEnt (p : α × β → ℝ) : ℝ := entropy p - entropy (marg₂ p)

theorem log_two_pos' : 0 < log 2 := Real.log_pos one_lt_two

theorem entropy_eq_sum_div (p : α → ℝ) : entropy p = (∑ a, negMulLog (p a)) / log 2 := by
  unfold entropy
  rw [Finset.sum_div]

theorem entropy_le_of_sum_le {p : α → ℝ} {q : β → ℝ}
    (h : ∑ a, negMulLog (p a) ≤ ∑ b, negMulLog (q b)) : entropy p ≤ entropy q := by
  rw [entropy_eq_sum_div, entropy_eq_sum_div]
  exact div_le_div_of_nonneg_right h log_two_pos'.le

theorem IsDistr.le_one {p : α → ℝ} (h : IsDistr p) (a : α) : p a ≤ 1 := by
  rw [← h.2]
  exact Finset.single_le_sum (fun b _ => h.1 b) (Finset.mem_univ a)

theorem IsDistr.nonempty {p : α → ℝ} (h : IsDistr p) : Nonempty α := by
  by_contra hc
  rw [not_nonempty_iff] at hc
  have h2 := h.2
  simp at h2

theorem IsDistr.prodDistr {p : α → ℝ} {q : β → ℝ} (hp : IsDistr p) (hq : IsDistr q) :
    IsDistr (prodDistr p q) := by
  refine ⟨fun x => mul_nonneg (hp.1 x.1) (hq.1 x.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [B0016.prodDistr, ← Finset.mul_sum, hq.2, mul_one, hp.2]

theorem IsDistr.marg₁ {p : α × β → ℝ} (h : IsDistr p) : IsDistr (marg₁ p) := by
  refine ⟨fun a => Finset.sum_nonneg fun b _ => h.1 (a, b), ?_⟩
  rw [← h.2, Fintype.sum_prod_type]
  rfl

theorem IsDistr.marg₂ {p : α × β → ℝ} (h : IsDistr p) : IsDistr (marg₂ p) := by
  refine ⟨fun b => Finset.sum_nonneg fun a _ => h.1 (a, b), ?_⟩
  rw [← h.2, Fintype.sum_prod_type_right]
  rfl

theorem isDistr_uniform [Nonempty α] : IsDistr (uniform α) := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => (one_div_pos.mpr hc).le, ?_⟩
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem IsDistr.piDistr {k : ℕ} {p : Fin k → α → ℝ} (h : ∀ i,
    IsDistr (p i)) : IsDistr (piDistr p) := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => (h i).1 (x i), ?_⟩
  unfold B0016.piDistr
  rw [← Fintype.prod_sum (fun i a => p i a)]
  simp [(h _).2]

theorem negMulLog_le_cross {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ 0 → y ≠ 0) :
    negMulLog x ≤ -(x * log y) + y - x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp [hy]
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm (hxy h.ne'))
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy' h)
    rw [Real.log_div hy'.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : x * (y / x - 1) = y - x := by field_simp
    simp only [Real.negMulLog_def]
    linarith

theorem sum_negMulLog_le_cross {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hpq : ∀ a, p a ≠ 0 → q a ≠ 0) :
    ∑ a, negMulLog (p a) ≤ -∑ a, p a * log (q a) + ∑ a, q a - ∑ a, p a := by
  have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    negMulLog_le_cross (hp a) (hq a) (hpq a)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
  exact h

theorem negMulLog_sum_le {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    negMulLog (∑ i ∈ s, f i) ≤ ∑ i ∈ s, negMulLog (f i) := by
  have e : negMulLog (∑ i ∈ s, f i) = ∑ i ∈ s, -f i * log (∑ j ∈ s, f j) := by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    simp only [Real.negMulLog_def]
  rw [e]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [Real.negMulLog_def]
  rcases (hf i hi).eq_or_lt with h | h
  · rw [← h]
    simp
  · have h1 := mul_le_mul_of_nonneg_left
      (Real.log_le_log h (Finset.single_le_sum hf hi)) h.le
    linarith

theorem entropy_le_logb_card {p : α → ℝ} (h : IsDistr p) :
    entropy p ≤ Real.logb 2 (Fintype.card α) := by
  have := h.nonempty
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hu := (isDistr_uniform (α := α)).1
  have key := sum_negMulLog_le_cross (p := p) (q := uniform α) h.1 hu
    (fun _ _ => (one_div_pos.mpr hc).ne')
  have hs : ∑ a, p a * log (uniform α a) = -log (Fintype.card α) := by
    simp only [uniform, ← Finset.sum_mul, h.2, one_mul, one_div, Real.log_inv]
  rw [hs, (isDistr_uniform (α := α)).2, h.2] at key
  rw [entropy_eq_sum_div, Real.logb]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos'.le

theorem entropy_uniform : entropy (uniform α) = Real.logb 2 (Fintype.card α) := by
  rw [entropy_eq_sum_div, Real.logb]
  congr 1
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (Fintype.card α) : (0 : ℝ) ≤ Fintype.card α).eq_or_lt with h | h
  · rw [← h]
    simp
  · have h1 : (Fintype.card α : ℝ) * (Fintype.card α : ℝ)⁻¹ = 1 := mul_inv_cancel₀ h.ne'
    simp only [Real.negMulLog_def, one_div, Real.log_inv]
    linear_combination (log (Fintype.card α : ℝ)) * h1

omit [Fintype α] in
theorem piDistr_cons {k : ℕ} (p : Fin (k + 1) → α → ℝ) (a : α) (x : Fin k → α) :
    piDistr p (Fin.cons a x) = p 0 a * piDistr (fun i => p i.succ) x := by
  simp only [B0016.piDistr, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem entropy_marg₁_le {p : α × β → ℝ} (h : ∀ x, 0 ≤ p x) :
    entropy (marg₁ p) ≤ entropy p := by
  apply entropy_le_of_sum_le
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun a _ => negMulLog_sum_le _ _ fun b _ => h (a, b)

theorem entropy_marg₂_le {p : α × β → ℝ} (h : ∀ x, 0 ≤ p x) :
    entropy (marg₂ p) ≤ entropy p := by
  apply entropy_le_of_sum_le
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_le_sum fun b _ => negMulLog_sum_le _ _ fun a _ => h (a, b)

theorem sum_mul_log_marg₁ (p : α × β → ℝ) :
    ∑ x : α × β, p x * log (marg₁ p x.1) = -∑ a, negMulLog (marg₁ p a) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Finset.sum_mul]
  simp only [Real.negMulLog_def, marg₁]
  ring

theorem sum_mul_log_marg₂ (p : α × β → ℝ) :
    ∑ x : α × β, p x * log (marg₂ p x.2) = -∑ b, negMulLog (marg₂ p b) := by
  rw [Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [← Finset.sum_mul]
  simp only [Real.negMulLog_def, marg₂]
  ring

theorem entropy_le_add {p : α × β → ℝ} (h : IsDistr p) :
    entropy p ≤ entropy (marg₁ p) + entropy (marg₂ p) := by
  have h1 : ∀ x : α × β, p x ≤ marg₁ p x.1 := fun x =>
    Finset.single_le_sum (f := fun b => p (x.1, b)) (fun b _ => h.1 _) (Finset.mem_univ x.2)
  have h2 : ∀ x : α × β, p x ≤ marg₂ p x.2 := fun x =>
    Finset.single_le_sum (f := fun a => p (a, x.2)) (fun a _ => h.1 _) (Finset.mem_univ x.1)
  have hq := h.marg₁.prodDistr h.marg₂
  have key := sum_negMulLog_le_cross h.1 hq.1 fun x hx => by
    have hpos : 0 < p x := lt_of_le_of_ne (h.1 x) (Ne.symm hx)
    exact (mul_pos (lt_of_lt_of_le hpos (h1 x)) (lt_of_lt_of_le hpos (h2 x))).ne'
  have hlog : ∀ x : α × β, p x * log (prodDistr (marg₁ p) (marg₂ p) x) =
      p x * log (marg₁ p x.1) + p x * log (marg₂ p x.2) := by
    intro x
    rcases (h.1 x).eq_or_lt with hx | hx
    · rw [← hx]
      ring
    · show p x * log (marg₁ p x.1 * marg₂ p x.2) = _
      rw [Real.log_mul (lt_of_lt_of_le hx (h1 x)).ne' (lt_of_lt_of_le hx (h2 x)).ne']
      ring
  rw [Finset.sum_congr rfl fun x _ => hlog x, Finset.sum_add_distrib, sum_mul_log_marg₁,
    sum_mul_log_marg₂, hq.2, h.2] at key
  rw [entropy_eq_sum_div, entropy_eq_sum_div, entropy_eq_sum_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) log_two_pos'.le

theorem condEnt_nonneg {p : α × β → ℝ} (h : ∀ x, 0 ≤ p x) : 0 ≤ condEnt p :=
  sub_nonneg.mpr (entropy_marg₂_le h)

theorem condEnt_le {p : α × β → ℝ} (h : IsDistr p) : condEnt p ≤ entropy (marg₁ p) := by
  unfold condEnt
  linarith [entropy_le_add h]

theorem condEnt_eq_sum {p : α × β → ℝ} (h : ∀ x, 0 ≤ p x) :
    condEnt p = ∑ b, marg₂ p b * entropy (fun a => p (a, b) / marg₂ p b) := by
  unfold condEnt
  simp only [entropy_eq_sum_div, mul_div_assoc', ← Finset.sum_div, ← sub_div]
  congr 1
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => h (a, b)).eq_or_lt with hm | hm
  · have hzr : ∀ a, p (a, b) = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => h (a, b)).mp hm.symm a (Finset.mem_univ a)
    simp [marg₂, hzr]
  · have hm' : marg₂ p b ≠ 0 := hm.ne'
    have hs : ∀ a, marg₂ p b * negMulLog (p (a, b) / marg₂ p b) =
        negMulLog (p (a, b)) + p (a, b) * log (marg₂ p b) := by
      intro a
      rcases (h (a, b)).eq_or_lt with hx | hx
      · rw [← hx]
        simp
      · simp only [Real.negMulLog_def]
        rw [Real.log_div hx.ne' hm']
        field_simp
        ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ => hs a, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    simp only [Real.negMulLog_def, marg₂]
    ring

theorem mi_eq_sub_condEnt (p : α × β → ℝ) : mi p = entropy (marg₁ p) - condEnt p := by
  unfold mi condEnt
  ring

theorem mi_nonneg {p : α × β → ℝ} (h : IsDistr p) : 0 ≤ mi p := by
  rw [mi_eq_sub_condEnt]
  linarith [condEnt_le h]

theorem mi_le_entropy₁ {p : α × β → ℝ} (h : ∀ x, 0 ≤ p x) : mi p ≤ entropy (marg₁ p) := by
  rw [mi_eq_sub_condEnt]
  linarith [condEnt_nonneg h]

theorem mi_le_entropy₂ {p : α × β → ℝ} (h : ∀ x, 0 ≤ p x) : mi p ≤ entropy (marg₂ p) := by
  unfold mi
  linarith [entropy_marg₁_le h]

theorem sum_coins_div (A : Approximator) (N : ℕ) (G : CNF) (g : (Fin N → Bool) → ℝ) :
    (∑ c : Fin (coinLen A N G) → Bool, g (A.out N G (List.ofFn c))) / 2 ^ coinLen A N G =
      ∑ y, outProb A N G y * g y := by
  rw [← Finset.sum_fiberwise' Finset.univ (fun c => A.out N G (List.ofFn c)) g,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, outProb]
  ring

theorem isDistr_outProb (A : Approximator) (N : ℕ) (G : CNF) : IsDistr (outProb A N G) := by
  refine ⟨fun y => div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
  have h := sum_coins_div A N G (fun _ => 1)
  simp only [mul_one] at h
  rw [← h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  exact div_self (by positivity)

end B0016
