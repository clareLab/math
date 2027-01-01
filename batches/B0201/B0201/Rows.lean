module

public import B0201.Components

@[expose] public section

noncomputable section

namespace B0201

open B0184 Finset Real Classical

section Elementary

theorem mul_le_quarter {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    p * q ≤ 1 / 4 := by
  nlinarith [sq_nonneg (p - q)]

theorem log_two_rows_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    p * log (1 - q) + q * log (1 - p) ≤ log (1 - 2 * p * q) := by
  let w : Fin 3 → ℝ := ![p, q, 1 - p - q]
  let F : Fin 3 → ℝ := ![1 - q, 1 - p, 1]
  have hw : IsLaw w := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact hp
      · exact hq
      · show 0 ≤ 1 - p - q
        linarith
    · rw [Fin.sum_univ_three]
      show p + q + (1 - p - q) = 1
      ring
  have hF : ∀ i, 0 < w i → 0 < F i := by
    intro i hi
    fin_cases i
    · have h : 0 < p := hi
      show 0 < 1 - q
      linarith
    · have h : 0 < q := hi
      show 0 < 1 - p
      linarith
    · show (0 : ℝ) < 1
      norm_num
  have h := sum_mul_log_le_log hw F hF
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  have h' : p * log (1 - q) + q * log (1 - p) + (1 - p - q) * log 1 ≤
      log (p * (1 - q) + q * (1 - p) + (1 - p - q) * 1) := h
  have e : p * (1 - q) + q * (1 - p) + (1 - p - q) * 1 = 1 - 2 * p * q := by ring
  rw [Real.log_one, mul_zero, add_zero, e] at h'
  exact h'

theorem half_of_log_two_rows_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q ≤ 1)
    (h : p * log (1 - q) + q * log (1 - p) = log (1 - 2 * p * q)) : p = 1 / 2 ∧ q = 1 / 2 := by
  have hm := mul_le_quarter hp.le hq.le hpq
  set S := 1 - 2 * p * q with hSdef
  have hS : 0 < S := by rw [hSdef]; linarith
  have h1q : 0 < 1 - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hr : p * ((1 - q) / S - 1) + q * ((1 - p) / S - 1) + (1 - p - q) * (1 / S - 1) = 0 := by
    field_simp
    rw [hSdef]
    ring
  have t2 : q * log ((1 - p) / S) ≤ q * ((1 - p) / S - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hq.le
  have t1 : p * log ((1 - q) / S) ≤ p * ((1 - q) / S - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hp.le
  have t3 : (1 - p - q) * log (1 / S) ≤ (1 - p - q) * (1 / S - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
  rw [Real.log_div h1q.ne' hS.ne'] at t1
  rw [Real.log_div h1p.ne' hS.ne'] at t2
  rw [Real.log_div one_ne_zero hS.ne', Real.log_one] at t3
  have ha : (1 - q) / S = 1 := by
    by_contra hne
    have s1 : p * log ((1 - q) / S) < p * ((1 - q) / S - 1) :=
      mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (by positivity) hne) hp
    rw [Real.log_div h1q.ne' hS.ne'] at s1
    linarith
  have hb : (1 - p) / S = 1 := by
    by_contra hne
    have s2 : q * log ((1 - p) / S) < q * ((1 - p) / S - 1) :=
      mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (by positivity) hne) hq
    rw [Real.log_div h1p.ne' hS.ne'] at s2
    linarith
  rw [div_eq_one_iff_eq hS.ne', hSdef] at ha hb
  constructor
  · have : q * (2 * p - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  · have : p * (2 * q - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith

theorem two_mul_le_neg_log {c : ℝ} (hc : c < 1) : c ≤ -log (1 - c) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - c by linarith)
  linarith

end Elementary

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem meetBound_term_nonneg (hP : IsLaw P) (w : A) :
    0 ≤ rowMass P w * -log (meetMass P w) := by
  rcases (rowMass_nonneg hP w).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · exact mul_nonneg h.le (neg_nonneg.2 (Real.log_nonpos (meetMass_pos hP h).le
      (meetMass_le_one hP w)))

theorem meetBound_nonneg (hP : IsLaw P) : 0 ≤ meetBound P :=
  sum_nonneg fun w _ => meetBound_term_nonneg hP w

theorem meetMass_le_of_not_meet (hP : IsLaw P) {x x' : A} (h : ¬ RowsMeet P x x') :
    meetMass P x ≤ 1 - rowMass P x' := by
  rw [← (isLaw_rowMass hP).2, ← sum_erase_eq_sub (mem_univ x')]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => rowMass_nonneg hP _
  intro w hw
  rw [mem_erase]
  refine ⟨fun e => h ?_, mem_univ w⟩
  rw [← e]
  exact (mem_filter.1 hw).2

theorem neg_mul_log_le_term (hP : IsLaw P) {x x' : A} (h : ¬ RowsMeet P x x') :
    -(rowMass P x * log (1 - rowMass P x')) ≤ rowMass P x * -log (meetMass P x) := by
  rcases (rowMass_nonneg hP x).eq_or_lt with hx | hx
  · rw [← hx]
    simp
  · rw [← neg_mul_eq_mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (meetMass_pos hP hx)
      (meetMass_le_of_not_meet hP h)) hx.le

theorem rowMass_add_le (hP : IsLaw P) {x x' : A} (hne : x ≠ x') :
    rowMass P x + rowMass P x' ≤ 1 := by
  rw [← (isLaw_rowMass hP).2, ← sum_pair hne]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => rowMass_nonneg hP _

theorem rowMass_eq_zero_of_self (hP : IsLaw P) {x : A}
    (hd : ∀ y, ¬ (0 < P (x, y) ∧ 0 < P (x, y))) : rowMass P x = 0 := by
  refine sum_eq_zero fun y _ => le_antisymm ?_ (hP.1 _)
  by_contra h
  exact hd y ⟨lt_of_not_ge h, lt_of_not_ge h⟩

theorem two_rows_le_meetBound (hP : IsLaw P) {x x' : A}
    (hd : ∀ y, ¬ (0 < P (x, y) ∧ 0 < P (x', y))) :
    -(rowMass P x * log (1 - rowMass P x')) - rowMass P x' * log (1 - rowMass P x) ≤
      meetBound P := by
  by_cases hne : x = x'
  · subst hne
    rw [rowMass_eq_zero_of_self hP hd]
    simpa using meetBound_nonneg hP
  have h1 : ¬ RowsMeet P x x' := fun ⟨y, hy⟩ => hd y hy
  have h2 : ¬ RowsMeet P x' x := fun ⟨y, hy⟩ => hd y ⟨hy.2, hy.1⟩
  have hs : rowMass P x * -log (meetMass P x) + rowMass P x' * -log (meetMass P x') ≤
      meetBound P := by
    rw [← sum_pair (f := fun w => rowMass P w * -log (meetMass P w)) hne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => meetBound_term_nonneg hP w
  have := neg_mul_log_le_term hP h1
  have := neg_mul_log_le_term hP h2
  linarith

theorem disjoint_rows_bound (hP : IsLaw P) {x x' : A}
    (hd : ∀ y, ¬ (0 < P (x, y) ∧ 0 < P (x', y))) :
    -(rowMass P x * log (1 - rowMass P x')) - rowMass P x' * log (1 - rowMass P x) ≤
      rowCopyBound P :=
  (two_rows_le_meetBound hP hd).trans (meetBound_le_rowCopyBound hP)

theorem rowMass_add_le' (hP : IsLaw P) {x x' : A}
    (hd : ∀ y, ¬ (0 < P (x, y) ∧ 0 < P (x', y))) : rowMass P x + rowMass P x' ≤ 1 := by
  by_cases hne : x = x'
  · subst hne
    rw [rowMass_eq_zero_of_self hP hd]
    norm_num
  · exact rowMass_add_le hP hne

section TwoRows

variable {x x' : A}

theorem entropy_eq_sum_univ {Ω α : Type} [Fintype Ω] [Fintype α] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → α) : entropy μ f = ∑ a, negMulLog (law μ f a) := by
  rw [entropy_eq_sum_support hμ]
  refine sum_subset (subset_univ _) fun a _ ha => ?_
  rw [law_eq_zero_of_notMem hμ ha, negMulLog_zero]

theorem rows_of_sum_eq_one (hP : IsLaw P) (hne : x ≠ x')
    (hsum : rowMass P x + rowMass P x' = 1) {z : A × B} (hz : 0 < P z) :
    z.1 = x ∨ z.1 = x' := by
  by_contra h
  simp only [not_or] at h
  have hrest : ∑ w ∈ (univ.erase x).erase x', rowMass P w = 0 := by
    have e1 := add_sum_erase univ (rowMass P) (mem_univ x)
    have e2 := add_sum_erase (univ.erase x) (rowMass P) (mem_erase.2 ⟨Ne.symm hne, mem_univ x'⟩)
    have := (isLaw_rowMass hP).2
    linarith
  have hz1 : z.1 ∈ (univ.erase x).erase x' := mem_erase.2 ⟨h.2, mem_erase.2 ⟨h.1, mem_univ _⟩⟩
  have h0 := (sum_eq_zero_iff_of_nonneg fun w _ => rowMass_nonneg hP w).1 hrest z.1 hz1
  have : P (z.1, z.2) ≤ rowMass P z.1 :=
    single_le_sum (f := fun y => P (z.1, y)) (fun y _ => hP.1 _) (mem_univ z.2)
  have : P z ≤ 0 := by rw [← h0]; exact this
  linarith

theorem T_le_two_rows (hP : IsLaw P) (hne : x ≠ x') (hsum : rowMass P x + rowMass P x' = 1) :
    T P ≤ -(rowMass P x * log (1 - rowMass P x')) - rowMass P x' * log (1 - rowMass P x) := by
  let C : A × B → Bool := fun z => decide (z.1 = x)
  let r := Extension.ofRecords P P hP Prod.fst Prod.snd C C (law_pair_self P)
  have hfn : ∀ z z' : A × B, 0 < P z → 0 < P z' → C z = C z' → z.1 = z'.1 := by
    intro z z' hz hz' e
    rcases rows_of_sum_eq_one hP hne hsum hz with h | h <;>
      rcases rows_of_sum_eq_one hP hne hsum hz' with h' | h'
    · rw [h, h']
    · simp only [C, h, h', decide_true, Ne.symm hne, decide_false] at e
      exact absurd e (by decide)
    · simp only [C, h, h', decide_true, hne.symm, decide_false] at e
      exact absurd e (by decide)
    · rw [h, h']
  have hc : condMutualInfo P Prod.fst Prod.snd C = 0 := by
    unfold condMutualInfo
    have e1 : entropy P (fun z => (z.1, C z)) = entropy P C :=
      entropy_congr hP.1 fun z z' hz hz' => by
        simp only [Prod.mk.injEq]
        exact ⟨fun e => e.2, fun e => ⟨hfn z z' hz hz' e, e⟩⟩
    have e2 : entropy P (fun z => (z.1, z.2, C z)) = entropy P (fun z => (z.2, C z)) :=
      entropy_congr hP.1 fun z z' hz hz' => by
        simp only [Prod.mk.injEq]
        exact ⟨fun e => ⟨e.2.1, e.2.2⟩, fun e => ⟨hfn z z' hz hz' e.2, e⟩⟩
    rw [e1, e2]
    ring
  have hm : mutualInfo P C C = entropy P C := by
    unfold mutualInfo
    rw [entropy_congr hP.1 (f := fun z => (C z, C z)) (g := C) fun _ _ _ _ => by simp]
    ring
  have ht : law P C true = rowMass P x := by
    rw [rowMass_eq_law]
    exact law_eq_of_iff P fun z => by simp [C]
  have hf : law P C false = rowMass P x' := by
    have h := law_sum P C
    rw [Fintype.sum_bool, ht, hP.2] at h
    linarith
  have hH : entropy P C = -(rowMass P x * log (1 - rowMass P x')) -
      rowMass P x' * log (1 - rowMass P x) := by
    rw [entropy_eq_sum_univ hP.1, Fintype.sum_bool, ht, hf, negMulLog, negMulLog,
      show 1 - rowMass P x' = rowMass P x by linarith,
      show 1 - rowMass P x = rowMass P x' by linarith]
    ring
  calc T P ≤ r.costT := T_le r
    _ = costTOf P Prod.fst Prod.snd C C := Extension.ofRecords_costT
    _ = _ := by
      unfold costTOf
      rw [hc, hm, hH]
      ring

end TwoRows

theorem disjointRowBound (hP : IsLaw P) : B0185.DisjointRowBound P := by
  intro x x' hd
  have hpq := rowMass_add_le' hP hd
  have hp := rowMass_nonneg hP x
  have hq := rowMass_nonneg hP x'
  have hm := mul_le_quarter hp hq hpq
  have hf := disjoint_rows_bound hP hd
  have hl := log_two_rows_le hp hq hpq
  have key : ∀ s : ℝ, rowCopyBound P ≤ s →
      rowMass P x * rowMass P x' ≤ s / 2 := by
    intro s hs
    have := two_mul_le_neg_log (c := 2 * rowMass P x * rowMass P x') (by linarith)
    linarith
  have hsq : ∀ s : ℝ, 0 ≤ s → rowCopyBound P ≤ s →
      rowMass P x * rowMass P x' ≤ √(2 * s) := by
    intro s hs0 hs
    have h1 := key s hs
    by_cases h8 : s ≤ 8
    · refine h1.trans (Real.le_sqrt_of_sq_le ?_)
      nlinarith
    · have : (4 : ℝ) ≤ √(2 * s) := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
  show (rowMass P x * rowMass P x') ^ 2 / 6 ≤ T P ∧ ∀ r : Extension P,
    rowMass P x * rowMass P x' ≤ 2 * √(condMutualInfo r.μ r.X r.Y r.C / 2) +
      2 * √(condMutualInfo r.μ r.X r.Y r.D / 2) + 2 * √(mutualInfo r.μ r.C r.D / 2)
  refine ⟨?_, fun r => ?_⟩
  · have hT := rowCopyBound_le_T hP
    have h1 := key (T P) hT
    have hp0 : 0 ≤ rowMass P x * rowMass P x' := mul_nonneg hp hq
    have : (rowMass P x * rowMass P x') ^ 2 / 6 ≤ rowMass P x * rowMass P x' / 2 := by
      nlinarith
    linarith
  · obtain ⟨Q, hQ, hle⟩ := exists_copyCoupling_le r
    have ha := condMutualInfo_nonneg r.isLaw r.X r.Y r.C
    have hb := condMutualInfo_nonneg r.isLaw r.X r.Y r.D
    have hc := mutualInfo_nonneg r.isLaw r.C r.D
    set a := condMutualInfo r.μ r.X r.Y r.C
    set b := condMutualInfo r.μ r.X r.Y r.D
    set c := mutualInfo r.μ r.C r.D
    have hs : rowCopyBound P ≤ a + b + c := (rowCopyBound_le hQ).trans hle
    have h1 := hsq (a + b + c) (by linarith) hs
    have e : ∀ t : ℝ, 0 ≤ t → 2 * √(t / 2) = √(2 * t) := by
      intro t ht
      rw [show 2 * t = 2 ^ 2 * (t / 2) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [e a ha, e b hb, e c hc]
    refine h1.trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    have sa := Real.sq_sqrt (show 0 ≤ 2 * a by linarith)
    have sb := Real.sq_sqrt (show 0 ≤ 2 * b by linarith)
    have sc := Real.sq_sqrt (show 0 ≤ 2 * c by linarith)
    have := Real.sqrt_nonneg (2 * a)
    have := Real.sqrt_nonneg (2 * b)
    have := Real.sqrt_nonneg (2 * c)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * a)) (Real.sqrt_nonneg (2 * b)),
      mul_nonneg (Real.sqrt_nonneg (2 * a)) (Real.sqrt_nonneg (2 * c)),
      mul_nonneg (Real.sqrt_nonneg (2 * b)) (Real.sqrt_nonneg (2 * c))]

theorem disjoint_rows_linear :
  ∀ {A B : Type} [Fintype A] [Fintype B] (P : Table A B), IsLaw P →
    (∀ x x' : A, (∀ y, ¬ (0 < P (x, y) ∧ 0 < P (x', y))) →
      let p := rowMass P x
      let q := rowMass P x'
      let f := -(p * log (1 - q)) - q * log (1 - p)
      f ≤ rowCopyBound P ∧ rowCopyBound P ≤ Tinf P ∧ Tinf P ≤ T P ∧
      (∀ n : ℕ, 0 < n → ∀ r : Extension (power P n), (n : ℝ) * f ≤ r.costT) ∧
      -log (1 - 2 * p * q) ≤ f ∧ 2 * p * q ≤ -log (1 - 2 * p * q) ∧
      (0 < p → 0 < q → (Tinf P = -log (1 - 2 * p * q) ↔ p = 1 / 2 ∧ q = 1 / 2)) ∧
      (p + q = 1 → T P = f ∧ Tinf P = f ∧ rowCopyBound P = f)) ∧
    B0185.DisjointRowBound P ∧ B0185.DisjointRowBound (transpose P) := by
  intro A B _ _ P hP
  refine ⟨fun x x' hd => ?_, disjointRowBound hP, disjointRowBound (isLaw_transpose' hP)⟩
  intro p q f
  have hpq : p + q ≤ 1 := rowMass_add_le' hP hd
  have hp : 0 ≤ p := rowMass_nonneg hP x
  have hq : 0 ≤ q := rowMass_nonneg hP x'
  have hm := mul_le_quarter hp hq hpq
  have hfJ : f ≤ rowCopyBound P := disjoint_rows_bound hP hd
  have hJT : rowCopyBound P ≤ Tinf P :=
    (le_max_left _ _).trans ((stabilized_copy_bound P hP).2.1)
  have hTT : Tinf P ≤ T P := Tinf_le_T P
  have hl : -log (1 - 2 * p * q) ≤ f := by
    have := log_two_rows_le hp hq hpq
    show -log (1 - 2 * p * q) ≤ -(p * log (1 - q)) - q * log (1 - p)
    linarith
  have hl2 : 2 * p * q ≤ -log (1 - 2 * p * q) := two_mul_le_neg_log (by linarith)
  have hsum : p + q = 1 → T P = f ∧ Tinf P = f ∧ rowCopyBound P = f := by
    intro h1
    have hne : x ≠ x' := by
      rintro rfl
      have := rowMass_eq_zero_of_self hP hd
      have hp0 : p = 0 := this
      have hq0 : q = 0 := this
      linarith
    have hT : T P ≤ f := T_le_two_rows hP hne h1
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  refine ⟨hfJ, hJT, hTT, fun n _ r => ?_, hl, hl2, fun hp0 hq0 => ⟨fun h => ?_, fun h => ?_⟩,
    hsum⟩
  · exact (mul_le_mul_of_nonneg_left hfJ (Nat.cast_nonneg n)).trans (row_le_costT hP n r)
  · have h1 : f = -log (1 - 2 * p * q) := le_antisymm (by linarith) hl
    have h1' : -(p * log (1 - q)) - q * log (1 - p) = -log (1 - 2 * p * q) := h1
    have he : p * log (1 - q) + q * log (1 - p) = log (1 - 2 * p * q) := by linarith
    exact half_of_log_two_rows_eq hp0 hq0 hpq he
  · obtain ⟨h1, h2⟩ := h
    have hT := (hsum (by rw [h1, h2]; norm_num)).2.1
    rw [hT]
    show -(p * log (1 - q)) - q * log (1 - p) = -log (1 - 2 * p * q)
    have e1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have e2 : (1 : ℝ) - 2 * (1 / 2) * (1 / 2) = 1 / 2 := by norm_num
    rw [h1, h2, e1, e2]
    ring

end B0201
