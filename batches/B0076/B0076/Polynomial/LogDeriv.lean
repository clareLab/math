module

public import B0076.Polynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

namespace B0076

open Polynomial
open scoped ComplexConjugate

theorem eval_eq_leadingCoeff_mul_prod (h : ℂ[X]) (w : ℂ) :
    h.eval w = h.leadingCoeff * (h.roots.map fun r => w - r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := h)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
  simp

theorem multiset_sum_map_nonpos {m : Multiset ℂ} {f : ℂ → ℝ} (h : ∀ z ∈ m, f z ≤ 0) :
    (m.map f).sum ≤ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact add_nonpos (h a (Multiset.mem_cons_self a s))
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz))

theorem im_derivative_mul_conj_nonpos {h : ℂ[X]} {w : ℂ} (hw : ∀ r, h.IsRoot r → r.im ≤ w.im) :
    ((derivative h).eval w * conj (h.eval w)).im ≤ 0 := by
  by_cases hw0 : h.eval w = 0
  · simp [hw0]
  have hh : h ≠ 0 := fun h0 => hw0 (by simp [h0])
  rw [(IsAlgClosed.splits h).eval_derivative_eq_eval_mul_sum hw0,
    show h.eval w * (h.roots.map fun z => 1 / (w - z)).sum * conj (h.eval w) =
      ((Complex.normSq (h.eval w) : ℝ) : ℂ) * (h.roots.map fun z => 1 / (w - z)).sum by
      rw [← Complex.mul_conj]
      ring,
    Complex.im_ofReal_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) ?_
  have him : ∀ m : Multiset ℂ, m.sum.im = (m.map Complex.im).sum :=
    fun m => map_multiset_sum Complex.imAddGroupHom m
  rw [him, Multiset.map_map]
  refine multiset_sum_map_nonpos fun z hz => ?_
  rw [Function.comp_apply]
  have hzw := hw z ((mem_roots hh).mp hz)
  rw [one_div, Complex.inv_im, Complex.sub_im]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)

theorem multiset_sum_map_neg {m : Multiset ℂ} (hm : m ≠ 0) {f : ℂ → ℝ} (h : ∀ z ∈ m, f z < 0) :
    (m.map f).sum < 0 := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm
  rw [← Multiset.cons_erase ha, Multiset.map_cons, Multiset.sum_cons]
  exact add_neg_of_neg_of_nonpos (h a ha)
    (multiset_sum_map_nonpos fun z hz => (h z (Multiset.mem_of_mem_erase hz)).le)

theorem eval_sub_derivative_ne_zero {h : ℂ[X]} {w : ℂ} (hw : ∀ r, h.IsRoot r → r.im < w.im)
    (hw0 : h.eval w ≠ 0) : (h - derivative h).eval w ≠ 0 := by
  have hh : h ≠ 0 := fun h0 => hw0 (by simp [h0])
  rw [eval_sub, (IsAlgClosed.splits h).eval_derivative_eq_eval_mul_sum hw0, sub_ne_zero]
  intro he
  have hS : (h.roots.map fun z => 1 / (w - z)).sum = 1 := by
    have := mul_left_cancel₀ hw0 (he.symm.trans (mul_one _).symm)
    exact this
  by_cases hr : h.roots = 0
  · rw [hr] at hS
    simp at hS
  have him : ∀ m : Multiset ℂ, m.sum.im = (m.map Complex.im).sum :=
    fun m => map_multiset_sum Complex.imAddGroupHom m
  have hlt : (h.roots.map fun z => 1 / (w - z)).sum.im < 0 := by
    rw [him, Multiset.map_map]
    refine multiset_sum_map_neg hr fun z hz => ?_
    rw [Function.comp_apply, one_div, Complex.inv_im, Complex.sub_im]
    have hzw := hw z ((mem_roots hh).mp hz)
    have hne : w - z ≠ 0 := fun e => by
      rw [sub_eq_zero] at e
      rw [e] at hzw
      exact lt_irrefl _ hzw
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hne)
  rw [hS, Complex.one_im] at hlt
  exact lt_irrefl _ hlt

theorem norm_sub_le_norm_add_I_sub {w r : ℂ} (hr : r.im ≤ w.im) {y : ℝ} (hy : 0 ≤ y) :
    ‖w - r‖ ≤ ‖w + y * Complex.I - r‖ := by
  have h1 : Complex.normSq (w - r) ≤ Complex.normSq (w + y * Complex.I - r) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith
  rw [← Complex.sq_norm, ← Complex.sq_norm] at h1
  nlinarith [norm_nonneg (w - r), norm_nonneg (w + y * Complex.I - r)]

theorem norm_eval_le_norm_eval_add_I {h : ℂ[X]} {w : ℂ} (hw : ∀ r, h.IsRoot r → r.im ≤ w.im)
    {y : ℝ} (hy : 0 ≤ y) : ‖h.eval w‖ ≤ ‖h.eval (w + y * Complex.I)‖ := by
  by_cases hh : h = 0
  · simp [hh]
  rw [eval_eq_leadingCoeff_mul_prod, eval_eq_leadingCoeff_mul_prod, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hm : ∀ r ∈ h.roots, r.im ≤ w.im := fun r hr => hw r ((mem_roots hh).mp hr)
  clear hw
  generalize h.roots = m at hm ⊢
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (norm_sub_le_norm_add_I_sub (hm a (Multiset.mem_cons_self a s)) hy)
      (ih fun r hr => hm r (Multiset.mem_cons_of_mem hr)) (norm_nonneg _) (norm_nonneg _)

theorem isRoot_im_eq_zero_of_norm_le {h : ℂ[X]} (hh : h ≠ 0) (hr : IsRealPolynomial h)
    (hmono : ∀ s y' y : ℝ, 0 ≤ y' → y' ≤ y →
      ‖h.eval (s + y' * Complex.I)‖ ≤ ‖h.eval (s + y * Complex.I)‖) :
    ∀ w, h.IsRoot w → w.im = 0 := by
  have hpos : ∀ w, h.IsRoot w → ¬ 0 < w.im := by
    intro w hw hpos
    refine hh (eq_zero_of_infinite_isRoot h ?_)
    have hinj : Set.InjOn (fun y : ℝ => (w.re : ℂ) + y * Complex.I) (Set.Icc 0 w.im) := by
      intro y₁ _ y₂ _ e
      have := congrArg Complex.im e
      simpa using this
    refine ((Set.Icc_infinite hpos).image hinj).mono ?_
    rintro _ ⟨y, ⟨hy0, hy⟩, rfl⟩
    have h1 := hmono w.re y w.im hy0 hy
    rw [show (w.re : ℂ) + w.im * Complex.I = w from Complex.re_add_im w, hw.eq_zero,
      norm_zero] at h1
    exact norm_le_zero_iff.mp h1
  intro w hw
  rcases lt_trichotomy w.im 0 with hlt | heq | hgt
  · have hc : h.IsRoot (conj w) := by
      show h.eval (conj w) = 0
      rw [hr.eval_conj, hw.eq_zero, map_zero]
    exact absurd (by rw [Complex.conj_im]; linarith) (hpos _ hc)
  · exact heq
  · exact absurd hgt (hpos w hw)

theorem eval_ofReal_eq_of_roots_lt {q : ℂ[X]} (hq : q ≠ 0) (hr : IsRealPolynomial q)
    (hroots : ∀ w, q.IsRoot w → w.im = 0) {s : ℝ} (hs : ∀ w, q.IsRoot w → w.re < s) :
    ∃ P : ℝ, 0 < P ∧ q.eval (s : ℂ) = ((q.leadingCoeff.re * P : ℝ) : ℂ) := by
  refine ⟨(q.roots.map fun r => s - r.re).prod,
    Multiset.prod_pos fun x hx => ?_, ?_⟩
  · obtain ⟨r, hr', rfl⟩ := Multiset.mem_map.mp hx
    exact sub_pos.mpr (hs r ((mem_roots hq).mp hr'))
  · rw [eval_eq_leadingCoeff_mul_prod, hr.leadingCoeff_eq, Complex.ofReal_mul,
      Complex.ofReal_re]
    congr 1
    rw [show (((q.roots.map fun r => s - r.re).prod : ℝ) : ℂ) =
      Complex.ofRealHom (q.roots.map fun r => s - r.re).prod from rfl, map_multiset_prod,
      Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr' => ?_)
    have him := hroots r ((mem_roots hq).mp hr')
    apply Complex.ext <;> simp [him]

end B0076
