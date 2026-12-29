module

public import B0184.Ratios.Shifts

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios



def uniformTable (A : Type) [Fintype A] : Table A A :=
  fun _ => 1 / ((Fintype.card A : ℝ) * Fintype.card A)

variable [Nonempty A] {D : A → A → ℝ} {d : ℝ}

theorem uniform_hypercontractive (A : Type) [Fintype A] [Nonempty A] :
    Hypercontractive (uniformTable A) := by
  intro f g hf hg hs ht
  have hh := (mean_bounds hf hs).2
  have hk := (mean_bounds hg ht).2
  have h0 := (mean_bounds hg ht).1
  have he : (∑ z, uniformTable A z * (f z.1 * g z.2)) = mean f * mean g := by
    rw [Fintype.sum_prod_type]
    simp only [uniformTable, ← mul_sum, ← sum_mul, mean]
    ring
  exact he.trans_le ((mul_le_of_le_one_left h0 hh).trans hk)

theorem regular_rows (hd : 0 < d) (hr : ∀ i, ∑ j, D i j = d) (i : A) :
    ∑ j, regularLaw D d (i, j) = 1 / Fintype.card A := by
  simp only [regularLaw, ← sum_div, hr]
  field_simp

theorem regular_columns (hd : 0 < d) (hc : ∀ j, ∑ i, D i j = d) (j : A) :
    ∑ i, regularLaw D d (i, j) = 1 / Fintype.card A := by
  simp only [regularLaw, ← sum_div, hc]
  field_simp

omit [Nonempty A] in
theorem entropy_uniform_marginals {Q : Table A A} (hQ : IsLaw Q)
    (hr : ∀ i, ∑ j, Q (i, j) = 1 / Fintype.card A)
    (hc : ∀ j, ∑ i, Q (i, j) = 1 / Fintype.card A) :
    hX Q = log (Fintype.card A) ∧ hY Q = log (Fintype.card A) := by
  have e1 : ∀ i, law Q Prod.fst i = 1 / Fintype.card A := by
    intro i
    rw [law_eq_sum_pair Q Prod.fst Prod.snd, law_pair_self, hr]
  have e2 : ∀ j, law Q Prod.snd j = 1 / Fintype.card A := by
    intro j
    rw [law_eq_sum_pair' Q Prod.fst Prod.snd, law_pair_self, hc]
  simp only [hX, hY, entropy_eq hQ.1, e1, e2, one_div, Real.log_inv, neg_neg, ← sum_mul, hQ.2,
    one_mul, and_self]

theorem law_of_rows {Q : Table A A} (hq : ∀ z, 0 ≤ Q z)
    (hr : ∀ i, ∑ j, Q (i, j) = 1 / Fintype.card A) : IsLaw Q := by
  refine ⟨hq, ?_⟩
  have hn : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  simp [hr, hn]

theorem entropy_const_support {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ)
    (c : ℝ) (h : ∀ z, μ z = 0 ∨ μ z = 1 / c) : entropy μ id = log c := by
  rw [← neg_neg (entropy μ id), ← sum_log_mass hμ]
  have e : ∀ i, μ i * log (μ i) = μ i * -log c := by
    intro i
    rcases h i with h | h <;> simp [h]
  simp [e, ← sum_mul, hμ.2]

theorem attainable_regular (hd : 0 < d) (hr : ∀ i, ∑ j, D i j = d)
    (hc : ∀ j, ∑ i, D i j = d) (hD : ∀ i j, D i j = 0 ∨ D i j = 1)
    (hh : Hypercontractive (regularLaw D d)) {t : ℝ} (ht : 0 ≤ t)
    (hu : t ≤ log (Fintype.card A) - log d) :
    Attainable (log (Fintype.card A)) (log (Fintype.card A)) t t := by
  let n : ℝ := Fintype.card A
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  let Q := regularLaw D d
  let U := uniformTable A
  have urow : ∀ i, ∑ j, U (i, j) = 1 / n := by
    intro i
    unfold U uniformTable
    rw [sum_const, card_univ, nsmul_eq_mul]
    change n * (1 / (n * n)) = _
    field_simp
  have ucol : ∀ j, ∑ i, U (i, j) = 1 / n := urow
  have hv : ∀ z, 0 ≤ U z := fun _ => by unfold U uniformTable; positivity
  have hw : ∀ z, 0 ≤ Q z := by
    intro z
    unfold Q regularLaw
    rcases hD z.1 z.2 with h | h <;> rw [h] <;> positivity
  let R := fun a : ℝ => fun z => a * Q z + (1 - a) * U z
  have hrow : ∀ a i, ∑ j, R a (i, j) = 1 / n := by
    intro a i
    unfold R Q
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, regular_rows hd hr, urow]
    unfold n
    ring
  have hcol : ∀ a j, ∑ i, R a (i, j) = 1 / n := by
    intro a j
    unfold R Q
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, regular_columns hd hc, ucol]
    unfold n
    ring
  have hlaw : ∀ a ∈ Set.Icc (0 : ℝ) 1, IsLaw (R a) := fun a ha =>
    law_of_rows (fun z => add_nonneg (mul_nonneg ha.1 (hw z))
      (mul_nonneg (sub_nonneg.mpr ha.2) (hv z))) (hrow a)
  have he : Continuous (fun a => entropy (R a) id) :=
    (Posterior.continuous_entropy id).comp (show Continuous R by unfold R; fun_prop)
  have e0 : entropy (R 0) id = log (n * n) := by
    apply entropy_const_support (hlaw 0 (by simp))
    exact fun z => Or.inr (by simp [R, U, uniformTable, n])
  have e1 : entropy (R 1) id = log (n * d) := by
    apply entropy_const_support (hlaw 1 (by simp))
    intro z
    rcases hD z.1 z.2 with h | h <;> simp [R, Q, regularLaw, h, n]
  have hmem : 2 * log n - t ∈ Set.Icc (entropy (R 1) id) (entropy (R 0) id) := by
    rw [e0, e1, Real.log_mul hn.ne' hn.ne', Real.log_mul hn.ne' hd.ne']
    change t ≤ log n - log d at hu
    exact ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, h⟩ := intermediate_value_Icc' zero_le_one he.continuousOn hmem
  have hP := hlaw a ha
  obtain ⟨hx, hy⟩ := entropy_uniform_marginals hP (hrow a) (hcol a)
  have hm : M (R a) = t := by
    change hX (R a) + hY (R a) - entropy (R a) id = _
    change entropy (R a) id = 2 * log n - t at h
    rw [hx, hy, h]
    unfold n
    ring
  have hE := E_eq_of_hypercontractive hP
    (hypercontractive_mix hh (uniform_hypercontractive A) ha)
  have := attainable_of_law hP
  rwa [hx, hy, hE, hm] at this

end Ratios

end B0184
