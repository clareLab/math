module

public import B0185.Arrays.Extension

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real

def indic (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem indic_of {p : Prop} (h : p) : indic p = 1 := by
  classical
  unfold indic
  exact ite_eq_left h

theorem indic_of_not {p : Prop} (h : ¬ p) : indic p = 0 := by
  classical
  unfold indic
  exact ite_eq_right h

theorem indic_nonneg (p : Prop) : 0 ≤ indic p := by
  classical
  by_cases h : p
  · rw [indic_of h]
    exact zero_le_one
  · rw [indic_of_not h]

theorem indic_le_one (p : Prop) : indic p ≤ 1 := by
  classical
  by_cases h : p
  · rw [indic_of h]
  · rw [indic_of_not h]
    exact zero_le_one

theorem indic_and (p q : Prop) : indic p * indic q = indic (p ∧ q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;>
    simp [indic_of, indic_of_not, hp, hq]

theorem prob_eq_sum_indic {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (s : Ω → Prop) :
    prob μ s = ∑ i, μ i * indic (s i) := by
  classical
  rw [prob_eq_sum_ite]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : s i
  · rw [indic_of h, ite_eq_left h]
  · rw [indic_of_not h, ite_eq_right h]

theorem sum_indic_eq {α : Type} [Fintype α] (a : α) : ∑ b, indic (a = b) = 1 := by
  classical
  rw [Fintype.sum_eq_single a fun b hb => indic_of_not (Ne.symm hb), indic_of rfl]

theorem sum_indic_eq' {α : Type} [Fintype α] (b : α) : ∑ a, indic (a = b) = 1 := by
  classical
  rw [Fintype.sum_eq_single b fun a ha => indic_of_not ha, indic_of rfl]

theorem empirical_eq_sum {Ω S : Type} [Fintype Ω] (f : Ω → S) (s : S) :
    empirical f s = (∑ ω, indic (f ω = s)) / Fintype.card Ω := by
  have e := prob_eq_sum_indic (fun _ : Ω => (1 : ℝ)) (fun ω => f ω = s)
  simp only [one_mul] at e
  rw [← e]
  unfold empirical prob
  simp

theorem swap_three {G Z Q : Type} [Fintype G] [Fintype Z] [Fintype Q] (w : G → ℝ)
    (F : G → Z → Q → ℝ) :
    ∑ g, w g * ∑ z, ∑ q, F g z q = ∑ q, ∑ z, ∑ g, w g * F g z q :=
  calc ∑ g, w g * ∑ z, ∑ q, F g z q = ∑ g, ∑ z, ∑ q, w g * F g z q := by simp only [mul_sum]
    _ = ∑ z, ∑ g, ∑ q, w g * F g z q := Finset.sum_comm
    _ = ∑ z, ∑ q, ∑ g, w g * F g z q := sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q, ∑ z, ∑ g, w g * F g z q := Finset.sum_comm

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B} {k : ℕ}

omit [Fintype A] in
theorem sum_pair_indic (v : A × B) (x : A) :
    ∑ y, indic (v = (x, y)) = indic (v.1 = x) := by
  by_cases h : v.1 = x
  · rw [indic_of h, Fintype.sum_eq_single v.2 fun y hy => indic_of_not fun e => hy
      (by rw [e]), indic_of (by rw [← h])]
  · rw [indic_of_not h]
    exact sum_eq_zero fun y _ => indic_of_not fun e => h (by rw [e])

omit [Fintype B] in
theorem sum_pair_indic' (v : A × B) (y : B) :
    ∑ x, indic (v = (x, y)) = indic (v.2 = y) := by
  by_cases h : v.2 = y
  · rw [indic_of h, Fintype.sum_eq_single v.1 fun x hx => indic_of_not fun e => hx
      (by rw [e]), indic_of (by rw [← h])]
  · rw [indic_of_not h]
    exact sum_eq_zero fun x _ => indic_of_not fun e => h (by rw [e])

def lineTerm (v : Fin k → A × B) (z : A × B) (a b c d : Fin k) : ℝ :=
  indic (v a = z) * indic (v b = z) -
    2 * (indic (v a = z) * indic ((v b).1 = z.1) * indic ((v c).2 = z.2)) +
    indic ((v a).1 = z.1) * indic ((v b).1 = z.1) * indic ((v c).2 = z.2) *
      indic ((v d).2 = z.2)

theorem four_sum (F G H : Fin k → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (F a * F b - 2 * (F a * G b * H c) + G a * G b * H c * H d) =
      ((k : ℝ) * ∑ a, F a - (∑ b, G b) * ∑ c, H c) ^ 2 := by
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

theorem sum_quadruple (f : Fin k × Fin k × Fin k × Fin k → ℝ) :
    ∑ q, f q = ∑ a, ∑ b, ∑ c, ∑ d, f (a, b, c, d) := by
  simp only [Fintype.sum_prod_type]

theorem productDefect_expand (hk : 0 < k) (v : Fin k → A × B) :
    productDefect (empirical v) =
      (∑ z, ∑ a, ∑ b, ∑ c, ∑ d, lineTerm v z a b c d) / (k : ℝ) ^ 4 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  unfold productDefect
  rw [sum_div]
  refine sum_congr rfl fun z _ => ?_
  have ex : law (empirical v) Prod.fst z.1 = (∑ b, indic ((v b).1 = z.1)) / k := by
    rw [law_fst_prod]
    simp only [empirical_eq_sum, Fintype.card_fin, ← sum_div]
    rw [sum_comm]
    simp only [sum_pair_indic]
  have ey : law (empirical v) Prod.snd z.2 = (∑ c, indic ((v c).2 = z.2)) / k := by
    rw [law_snd_prod]
    simp only [empirical_eq_sum, Fintype.card_fin, ← sum_div]
    rw [sum_comm]
    simp only [sum_pair_indic']
  rw [ex, ey, empirical_eq_sum, Fintype.card_fin]
  unfold lineTerm
  rw [four_sum (fun a => indic (v a = z)) (fun b => indic ((v b).1 = z.1))
    (fun c => indic ((v c).2 = z.2))]
  field_simp

theorem sum_lineTerm_le (v : Fin k → A × B) (a b c d : Fin k) :
    ∑ z, lineTerm v z a b c d ≤ 2 := by
  have h1 : ∑ z : A × B, indic (v a = z) * indic (v b = z) ≤ 1 := by
    calc _ ≤ ∑ z : A × B, indic (v a = z) :=
          sum_le_sum fun z _ => mul_le_of_le_one_right (indic_nonneg _) (indic_le_one _)
      _ = 1 := sum_indic_eq _
  have h2 : 0 ≤ ∑ z : A × B, indic (v a = z) * indic ((v b).1 = z.1) *
      indic ((v c).2 = z.2) :=
    sum_nonneg fun z _ => mul_nonneg (mul_nonneg (indic_nonneg _) (indic_nonneg _))
      (indic_nonneg _)
  have h3 : ∑ z : A × B, indic ((v a).1 = z.1) * indic ((v b).1 = z.1) *
      indic ((v c).2 = z.2) * indic ((v d).2 = z.2) ≤ 1 := by
    calc _ ≤ ∑ z : A × B, indic ((v a).1 = z.1) * indic ((v c).2 = z.2) := by
          refine sum_le_sum fun z _ => ?_
          have h4 : indic ((v b).1 = z.1) * indic ((v d).2 = z.2) ≤ 1 :=
            (mul_le_mul_of_nonneg_left (indic_le_one _) (indic_nonneg _)).trans
              (by rw [mul_one]; exact indic_le_one _)
          calc indic ((v a).1 = z.1) * indic ((v b).1 = z.1) * indic ((v c).2 = z.2) *
                indic ((v d).2 = z.2) =
                (indic ((v a).1 = z.1) * indic ((v c).2 = z.2)) *
                  (indic ((v b).1 = z.1) * indic ((v d).2 = z.2)) := by ring
            _ ≤ indic ((v a).1 = z.1) * indic ((v c).2 = z.2) :=
                mul_le_of_le_one_right (mul_nonneg (indic_nonneg _) (indic_nonneg _)) h4
      _ = 1 := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, sum_indic_eq, mul_one]
  unfold lineTerm
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith

theorem line_term_zero {w : Grid A B k → ℝ} {line : Grid A B k → Fin k → A × B}
    (ht : LineTest w line) {a b c d : Fin k} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ z, ∑ g, w g * lineTerm (line g) z a b c d = 0 := by
  refine sum_eq_zero fun z _ => ?_
  have h := ht z.1 z.2 a b c d hab hac had hbc hbd hcd
  rw [prob_eq_sum_indic, prob_eq_sum_indic, prob_eq_sum_indic, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib] at h
  rw [← h]
  refine sum_congr rfl fun g _ => ?_
  unfold lineTerm
  simp only [indic_and, Prod.mk.eta, and_assoc]
  ring

def coincidences (a b c d : Fin k) : ℝ :=
  indic (a = b) + indic (a = c) + indic (a = d) + indic (b = c) + indic (b = d) +
    indic (c = d)

theorem sum_coincidences (k : ℕ) :
    ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k, coincidences a b c d =
      6 * (k : ℝ) ^ 3 := by
  unfold coincidences
  simp only [sum_add_distrib]
  have h1 : ∑ a : Fin k, ∑ b : Fin k, ∑ _c : Fin k, ∑ _d : Fin k, indic (a = b) =
      (k : ℝ) ^ 3 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      sum_indic_eq]
    ring
  have h2 : ∑ a : Fin k, ∑ _b : Fin k, ∑ c : Fin k, ∑ _d : Fin k, indic (a = c) =
      (k : ℝ) ^ 3 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      sum_indic_eq]
    ring
  have h3 : ∑ a : Fin k, ∑ _b : Fin k, ∑ _c : Fin k, ∑ d : Fin k, indic (a = d) =
      (k : ℝ) ^ 3 := by
    simp only [sum_indic_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h4 : ∑ _a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ _d : Fin k, indic (b = c) =
      (k : ℝ) ^ 3 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      sum_indic_eq]
    ring
  have h5 : ∑ _a : Fin k, ∑ b : Fin k, ∑ _c : Fin k, ∑ d : Fin k, indic (b = d) =
      (k : ℝ) ^ 3 := by
    simp only [sum_indic_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h6 : ∑ _a : Fin k, ∑ _b : Fin k, ∑ c : Fin k, ∑ d : Fin k, indic (c = d) =
      (k : ℝ) ^ 3 := by
    simp only [sum_indic_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1, h2, h3, h4, h5, h6]
  ring

theorem coincidences_nonneg (a b c d : Fin k) : 0 ≤ coincidences a b c d := by
  unfold coincidences
  have := indic_nonneg (a = b)
  have := indic_nonneg (a = c)
  have := indic_nonneg (a = d)
  have := indic_nonneg (b = c)
  have := indic_nonneg (b = d)
  have := indic_nonneg (c = d)
  linarith

theorem line_bound (hk : 0 < k) {w : Grid A B k → ℝ} (hw : IsLaw w)
    {line : Grid A B k → Fin k → A × B} (ht : LineTest w line) :
    ∑ g, w g * productDefect (empirical (line g)) ≤ 12 / k := by
  have hk' : (0 : ℝ) < k := by positivity
  have hT : ∀ a b c d : Fin k, ∑ z : A × B, ∑ g, w g * lineTerm (line g) z a b c d ≤
      2 * coincidences a b c d := by
    intro a b c d
    by_cases hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
    · obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hd
      rw [line_term_zero ht hab hac had hbc hbd hcd]
      exact mul_nonneg two_pos.le (coincidences_nonneg _ _ _ _)
    · have h1 : 1 ≤ coincidences a b c d := by
        unfold coincidences
        have := indic_nonneg (a = b)
        have := indic_nonneg (a = c)
        have := indic_nonneg (a = d)
        have := indic_nonneg (b = c)
        have := indic_nonneg (b = d)
        have := indic_nonneg (c = d)
        simp only [not_and_or, not_not] at hd
        rcases hd with h | h | h | h | h | h <;> linarith [indic_of h]
      have h2 : ∑ z : A × B, ∑ g, w g * lineTerm (line g) z a b c d ≤ 2 := by
        rw [sum_comm]
        simp only [← mul_sum]
        calc ∑ g, w g * ∑ z, lineTerm (line g) z a b c d ≤ ∑ g, w g * 2 :=
              sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (sum_lineTerm_le _ _ _ _ _)
                (hw.1 g)
          _ = 2 := by rw [← sum_mul, hw.2, one_mul]
      linarith
  have e : ∑ g, w g * productDefect (empirical (line g)) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ z : A × B, ∑ g, w g * lineTerm (line g) z a b c d) /
        (k : ℝ) ^ 4 := by
    simp only [productDefect_expand hk, mul_div_assoc', ← sum_div]
    congr 1
    have h := swap_three w (fun g z (q : Fin k × Fin k × Fin k × Fin k) =>
      lineTerm (line g) z q.1 q.2.1 q.2.2.1 q.2.2.2)
    simp only [sum_quadruple] at h
    exact h
  rw [e, div_le_div_iff₀ (by positivity) hk']
  have hs : ∑ a, ∑ b, ∑ c, ∑ d, ∑ z : A × B, ∑ g, w g * lineTerm (line g) z a b c d ≤
      ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k, 2 * coincidences a b c d :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ =>
      sum_le_sum fun d _ => hT a b c d
  simp only [← mul_sum, sum_coincidences] at hs
  nlinarith

def cellDeviation (P : Table A B) (g : Grid A B k) (z : A × B) (p : Fin k × Fin k) : ℝ :=
  indic (g p.1 p.2 = z) - P z

theorem cell_square (hk : 0 < k) (g : Grid A B k) :
    ∑ z, (empirical (fun ij : Fin k × Fin k => g ij.1 ij.2) z - P z) ^ 2 =
      (∑ z, ∑ p : Fin k × Fin k, ∑ p' : Fin k × Fin k,
        cellDeviation P g z p * cellDeviation P g z p') / (k : ℝ) ^ 4 := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [sum_div]
  refine sum_congr rfl fun z _ => ?_
  have e : empirical (fun ij : Fin k × Fin k => g ij.1 ij.2) z - P z =
      (∑ p : Fin k × Fin k, cellDeviation P g z p) / (k : ℝ) ^ 2 := by
    rw [empirical_eq_sum, Fintype.card_prod, Fintype.card_fin]
    unfold cellDeviation
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  rw [e, div_pow, ← pow_mul, sq, sum_mul_sum]

theorem cell_pair_le {w : Grid A B k → ℝ} (hw : IsLaw w) (hP : IsLaw P)
    (hentry : ∀ i j z, prob w (fun g => g i j = z) = P z)
    (hpair : ∀ i j i' j' z z', i ≠ i' → j ≠ j' →
      prob w (fun g => g i j = z ∧ g i' j' = z') = P z * P z')
    (p p' : Fin k × Fin k) :
    ∑ z, ∑ g, w g * (cellDeviation P g z p * cellDeviation P g z p') ≤
      indic (p.1 = p'.1) + indic (p.2 = p'.2) := by
  have hone : ∀ z, ∑ g, w g * (cellDeviation P g z p * cellDeviation P g z p') =
      prob w (fun g => g p.1 p.2 = z ∧ g p'.1 p'.2 = z) - P z * P z := by
    intro z
    have h1 := hentry p.1 p.2 z
    have h2 := hentry p'.1 p'.2 z
    rw [prob_eq_sum_indic] at h1 h2
    rw [prob_eq_sum_indic]
    unfold cellDeviation
    have e : ∀ g, w g * ((indic (g p.1 p.2 = z) - P z) * (indic (g p'.1 p'.2 = z) - P z)) =
        w g * indic (g p.1 p.2 = z ∧ g p'.1 p'.2 = z) -
          P z * (w g * indic (g p'.1 p'.2 = z)) -
            P z * (w g * indic (g p.1 p.2 = z)) + P z * P z * w g := by
      intro g
      rw [← indic_and]
      ring
    rw [sum_congr rfl fun g _ => e g, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, hw.2, h1, h2]
    ring
  simp only [hone]
  have i1 := indic_nonneg (p.1 = p'.1)
  have i2 := indic_nonneg (p.2 = p'.2)
  by_cases hd : p.1 ≠ p'.1 ∧ p.2 ≠ p'.2
  · rw [sum_eq_zero fun z _ => by rw [hpair _ _ _ _ z z hd.1 hd.2, sub_self]]
    linarith
  · have hle : ∀ z, prob w (fun g => g p.1 p.2 = z ∧ g p'.1 p'.2 = z) - P z * P z ≤ P z := by
      intro z
      have h1 : prob w (fun g => g p.1 p.2 = z ∧ g p'.1 p'.2 = z) ≤
          prob w (fun g => g p.1 p.2 = z) := by
        rw [prob_eq_sum_indic, prob_eq_sum_indic]
        exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (by
          rw [← indic_and]
          exact mul_le_of_le_one_right (indic_nonneg _) (indic_le_one _)) (hw.1 g)
      rw [hentry] at h1
      nlinarith [hP.1 z]
    have hs := sum_le_sum fun z (_ : z ∈ univ) => hle z
    rw [hP.2] at hs
    simp only [not_and_or, not_not] at hd
    rcases hd with h | h <;> linarith [indic_of h]

theorem cell_bound (hk : 0 < k) (hP : IsLaw P) {w : Grid A B k → ℝ} (hw : IsLaw w)
    (hentry : ∀ i j z, prob w (fun g => g i j = z) = P z)
    (hpair : ∀ i j i' j' z z', i ≠ i' → j ≠ j' →
      prob w (fun g => g i j = z ∧ g i' j' = z') = P z * P z') :
    ∑ g, w g * ∑ z, (empirical (fun ij : Fin k × Fin k => g ij.1 ij.2) z - P z) ^ 2 ≤ 2 / k := by
  have hk' : (0 : ℝ) < k := by positivity
  have e : ∑ g, w g * ∑ z, (empirical (fun ij : Fin k × Fin k => g ij.1 ij.2) z - P z) ^ 2 =
      (∑ q : (Fin k × Fin k) × (Fin k × Fin k), ∑ z : A × B, ∑ g,
        w g * (cellDeviation P g z q.1 * cellDeviation P g z q.2)) / (k : ℝ) ^ 4 := by
    simp only [cell_square hk, mul_div_assoc', ← sum_div]
    congr 1
    have h := swap_three w (fun g z (q : (Fin k × Fin k) × (Fin k × Fin k)) =>
      cellDeviation P g z q.1 * cellDeviation P g z q.2)
    rw [← h]
    refine sum_congr rfl fun g _ => congrArg (w g * ·) (sum_congr rfl fun z _ => ?_)
    exact (Fintype.sum_prod_type (fun q : (Fin k × Fin k) × (Fin k × Fin k) =>
      cellDeviation P g z q.1 * cellDeviation P g z q.2)).symm
  rw [e, div_le_div_iff₀ (by positivity) hk']
  have hs := sum_le_sum fun (q : (Fin k × Fin k) × (Fin k × Fin k)) (_ : q ∈ univ) =>
    cell_pair_le hw hP hentry hpair q.1 q.2
  have hc : ∑ q : (Fin k × Fin k) × (Fin k × Fin k),
      (indic (q.1.1 = q.2.1) + indic (q.1.2 = q.2.2)) = 2 * (k : ℝ) ^ 3 := by
    simp only [Fintype.sum_prod_type, sum_add_distrib]
    simp only [sum_indic_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    ring
  rw [hc] at hs
  nlinarith

theorem linear_array (hP : IsLaw P) (hk : 0 < k) (h : LinearTestsFeasible P k) :
    ∃ a : Grid A B k, Supported P a ∧ arrayDistance P a ≤ 26 / k := by
  obtain ⟨w, hw, hsupp, hentry, hpair, hrow, hcol⟩ := h
  have hk' : (0 : ℝ) < k := by positivity
  have h1 := cell_bound hk hP hw hentry hpair
  have h2 : ∀ i, ∑ g, w g * productDefect (empirical (g i)) ≤ 12 / k := fun i =>
    line_bound hk hw (hrow i)
  have h3 : ∀ j, ∑ g, w g * productDefect (empirical fun i => g i j) ≤ 12 / k := fun j =>
    line_bound hk hw (hcol j)
  have hmean : ∑ g, w g * arrayDistance P g ≤ 26 / k := by
    have s2 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
    have s3 := sum_le_sum fun j (_ : j ∈ univ) => h3 j
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s2 s3
    have e2 : ∑ g, w g * ((∑ i, productDefect (empirical (g i))) / k) =
        (∑ i, ∑ g, w g * productDefect (empirical (g i))) / k := by
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun g _ => by rw [mul_div_assoc', mul_sum, sum_div]
    have e3 : ∑ g, w g * ((∑ j, productDefect (empirical fun i => g i j)) / k) =
        (∑ j, ∑ g, w g * productDefect (empirical fun i => g i j)) / k := by
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun g _ => by rw [mul_div_assoc', mul_sum, sum_div]
    unfold arrayDistance
    simp only [mul_add, sum_add_distrib]
    rw [e2, e3]
    have q2 : (∑ i, ∑ g, w g * productDefect (empirical (g i))) / k ≤ 12 / k := by
      rw [div_le_div_iff₀ hk' hk']
      have : (k : ℝ) * (12 / k) = 12 := by field_simp
      nlinarith
    have q3 : (∑ j, ∑ g, w g * productDefect (empirical fun i => g i j)) / k ≤ 12 / k := by
      rw [div_le_div_iff₀ hk' hk']
      have : (k : ℝ) * (12 / k) = 12 := by field_simp
      nlinarith
    have : (2 : ℝ) / k + 12 / k + 12 / k = 26 / k := by ring
    linarith
  by_contra hc
  simp only [not_exists, not_and, not_le] at hc
  have hlt : ∀ g, w g * (26 / k) ≤ w g * arrayDistance P g := fun g => by
    rcases (hw.1 g).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hc g (hsupp g h0)).le h0.le
  obtain ⟨g0, hg0⟩ := exists_pos_of_isLaw hw
  have hstrict : w g0 * (26 / k) < w g0 * arrayDistance P g0 :=
    mul_lt_mul_of_pos_left (hc g0 (hsupp g0 hg0)) hg0
  have := sum_lt_sum (fun g _ => hlt g) ⟨g0, mem_univ _, hstrict⟩
  rw [← sum_mul, hw.2, one_mul] at this
  linarith

end B0185
