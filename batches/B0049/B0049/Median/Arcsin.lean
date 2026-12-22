module

public import B0049.Statements.Main
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace B0049

open Real Set

theorem convexOn_arcsin : ConvexOn ℝ (Icc 0 1) arcsin := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) continuous_arcsin.continuousOn ?_ ?_
  · rw [interior_Icc]
    intro x hx
    exact (differentiableAt_arcsin.2 ⟨(show (-1 : ℝ) < x by linarith [hx.1]).ne',
      hx.2.ne⟩).differentiableWithinAt
  · rw [interior_Icc, deriv_arcsin]
    intro x hx y hy hxy
    have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 h1)
      (Real.sqrt_le_sqrt (by nlinarith [hx.1]))

theorem arcsin_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    arcsin x + arcsin y ≤ arcsin (x + y) := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  have ht := h.ne'
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmemt : x + y ∈ Icc (0 : ℝ) 1 := ⟨h.le, hxy⟩
  have key : ∀ z, 0 ≤ z → z ≤ x + y → arcsin z ≤ z / (x + y) * arcsin (x + y) := by
    intro z hz0 hzt
    have h2 := convexOn_arcsin.2 hmemt hmem0 (div_nonneg hz0 h.le)
      (div_nonneg (sub_nonneg.2 hzt) h.le) (by field_simp; ring)
    simp only [smul_eq_mul, mul_zero, add_zero, arcsin_zero] at h2
    rwa [div_mul_cancel₀ z ht] at h2
  have h1 := key x hx (by linarith)
  have h2 := key y hy (by linarith)
  have h3 : x / (x + y) * arcsin (x + y) + y / (x + y) * arcsin (x + y) = arcsin (x + y) := by
    rw [← add_mul, ← add_div, div_self ht, one_mul]
  linarith

theorem sum_arcsin_le {ι : Type*} (S : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i)
    (hS : ∑ i ∈ S, g i ≤ 1) : ∑ i ∈ S, arcsin (g i) ≤ arcsin (∑ i ∈ S, g i) := by
  classical
  revert hg hS
  refine Finset.induction_on S (by simp) ?_
  intro a S ha ih hg hS
  have hg' : ∀ i ∈ S, 0 ≤ g i := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
  have hS0 : 0 ≤ ∑ i ∈ S, g i := Finset.sum_nonneg hg'
  have ha0 := hg a (Finset.mem_insert_self a S)
  rw [Finset.sum_insert ha] at hS ⊢
  rw [Finset.sum_insert ha]
  have h1 := ih hg' (by linarith)
  have h2 := arcsin_add_le ha0 hS0 hS
  linarith

theorem arcsin_add_le_pi_div_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 + y ^ 2 ≤ 1) :
    arcsin x + arcsin y ≤ π / 2 := by
  have hy' : y ≤ √(1 - x ^ 2) := by
    rw [show y = √(y ^ 2) from (Real.sqrt_sq hy).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : arcsin y ≤ arcsin (√(1 - x ^ 2)) := arcsin_le_arcsin hy'
  rw [← arccos_eq_arcsin hx, arccos_eq_pi_div_two_sub_arcsin] at h2
  linarith

theorem sin_arccos_cosine {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a ^ 2 < b ^ 2 + c ^ 2) (h2 : b ^ 2 < a ^ 2 + c ^ 2) (h3 : c ^ 2 < a ^ 2 + b ^ 2) :
    0 < (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) ∧ (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) < 1 ∧
      sin (arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c))) =
        √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) / (2 * b * c) := by
  have hbc : 0 < 2 * b * c := by positivity
  have hab : a < b + c := by nlinarith
  have hba : b < a + c := by nlinarith
  have hca : c < a + b := by nlinarith
  have hP : 0 < (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
    have := mul_pos (mul_pos (mul_pos (by linarith : 0 < a + b + c) (by linarith : 0 < -a + b + c))
      (by linarith : 0 < a - b + c)) (by linarith : 0 < a + b - c)
    exact this
  refine ⟨div_pos (by linarith) hbc, (div_lt_one hbc).2 (by nlinarith), ?_⟩
  rw [sin_arccos]
  have e : 1 - ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) ^ 2 =
      (√((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) / (2 * b * c)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hP.le]
    field_simp
    ring
  rw [e, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hbc.le)]

theorem acute_arcsin {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a ^ 2 < b ^ 2 + c ^ 2) (h2 : b ^ 2 < a ^ 2 + c ^ 2) (h3 : c ^ 2 < a ^ 2 + b ^ 2) :
    let D := 2 * a * b * c / √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c))
    a < D ∧ b < D ∧ c < D ∧ arcsin (a / D) + arcsin (b / D) + arcsin (c / D) = π := by
  intro D
  have hP : 0 < (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
    have := mul_pos (mul_pos (mul_pos (by nlinarith : 0 < a + b + c)
      (by nlinarith : 0 < -a + b + c)) (by nlinarith : 0 < a - b + c))
      (by nlinarith : 0 < a + b - c)
    exact this
  obtain ⟨r, hr⟩ : ∃ r, r = √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) :=
    ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.2 hP
  have hr2 : r ^ 2 = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
    rw [hr]
    exact Real.sq_sqrt hP.le
  have hD : D = 2 * a * b * c / r := by
    simp only [D]
    rw [← hr]
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  obtain ⟨uA0, uA1, sA⟩ := sin_arccos_cosine ha hb hc h1 h2 h3
  obtain ⟨uB0, uB1, sB⟩ := sin_arccos_cosine hb ha hc h2 h1 (by linarith)
  obtain ⟨uC0, uC1, sC⟩ := sin_arccos_cosine hc ha hb (by linarith) (by linarith) (by linarith)
  rw [← hr] at sA
  rw [show (b + a + c) * (-b + a + c) * (b - a + c) * (b + a - c) =
    (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) by ring, ← hr] at sB
  rw [show (c + a + b) * (-c + a + b) * (c - a + b) * (c + a - b) =
    (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) by ring, ← hr] at sC
  have eA : r / (2 * b * c) = a / D := by
    rw [hD]
    field_simp
  have eB : r / (2 * a * c) = b / D := by
    rw [hD]
    field_simp
  have eC : r / (2 * a * b) = c / D := by
    rw [hD]
    field_simp
  set A := arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c))
  set B := arccos ((a ^ 2 + c ^ 2 - b ^ 2) / (2 * a * c))
  set C := arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))
  have hA0 : 0 < A := arccos_pos.2 uA1
  have hB0 : 0 < B := arccos_pos.2 uB1
  have hC0 : 0 < C := arccos_pos.2 uC1
  have hA1 : A < π / 2 := arccos_lt_pi_div_two.2 uA0
  have hB1 : B < π / 2 := arccos_lt_pi_div_two.2 uB0
  have hC1 : C < π / 2 := arccos_lt_pi_div_two.2 uC0
  have hsinlt : ∀ θ : ℝ, 0 < θ → θ < π / 2 → sin θ < 1 := by
    intro θ h0 h1
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h1
    rwa [sin_pi_div_two] at this
  have hlt : ∀ s : ℝ, s / D < 1 → s < D := fun s h ↦ (div_lt_one hD0).1 h
  refine ⟨hlt a (eA ▸ sA ▸ hsinlt A hA0 hA1), hlt b (eB ▸ sB ▸ hsinlt B hB0 hB1),
    hlt c (eC ▸ sC ▸ hsinlt C hC0 hC1), ?_⟩
  rw [← eA, ← eB, ← eC, ← sA, ← sB, ← sC, arcsin_sin (by linarith) hA1.le,
    arcsin_sin (by linarith) hB1.le, arcsin_sin (by linarith) hC1.le]
  have hcA : cos A = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) :=
    cos_arccos (by linarith) uA1.le
  have hcB : cos B = (a ^ 2 + c ^ 2 - b ^ 2) / (2 * a * c) :=
    cos_arccos (by linarith) uB1.le
  have hcC : cos C = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) :=
    cos_arccos (by linarith) uC1.le
  have hprod : r / (2 * b * c) * (r / (2 * a * c)) =
      (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) / (4 * a * b * c ^ 2) := by
    rw [← hr2]
    field_simp
    ring
  have hcos : cos (A + B) = cos (π - C) := by
    rw [cos_add, cos_pi_sub, hcA, hcB, hcC, sA, sB, hprod]
    field_simp
    ring
  have hAB := injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos
  linarith

theorem one_le_orderedBlockValue {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hc0 : 0 ≤ c)
    (ha1 : a < 1) (hsum : π ≤ arcsin a + arcsin b + arcsin c) : 1 ≤ orderedBlockValue a b c := by
  unfold orderedBlockValue
  split_ifs with h
  · exfalso
    have h1 := arcsin_add_le_pi_div_two (x := b) (y := c) (by linarith) hc0 (by nlinarith)
    have h2 : arcsin a < π / 2 := arcsin_lt_pi_div_two.2 ha1
    linarith
  · push Not at h
    have hc : 0 < c := by
      rcases hc0.eq_or_lt with hc | hc
      · rw [← hc] at h
        nlinarith
      · exact hc
    have hb : 0 < b := lt_of_lt_of_le hc hbc
    have ha : 0 < a := lt_of_lt_of_le hb hab
    obtain ⟨hDa, hDb, hDc, hπ⟩ := acute_arcsin ha hb hc h (by nlinarith) (by nlinarith)
    by_contra hD
    push Not at hD
    have hD0 : 0 < 2 * a * b * c / √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) :=
      lt_trans ha hDa
    have key : ∀ s, 0 < s → s < 2 * a * b * c /
        √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) →
        arcsin s < arcsin (s / (2 * a * b * c /
          √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)))) := by
      intro s hs hsD
      refine arcsin_lt_arcsin (by linarith) ?_ ((div_lt_one hD0).2 hsD).le
      rw [lt_div_iff₀ hD0]
      nlinarith
    linarith [key a ha hDa, key b hb hDb, key c hc hDc]

theorem orderedBlockValue_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ orderedBlockValue a b c := by
  unfold orderedBlockValue
  split_ifs
  · exact le_min ha (add_nonneg hb hc)
  · positivity

theorem orderedBlockValue_zero {a b : ℝ} (hab : b ≤ a) (hb : 0 ≤ b) :
    orderedBlockValue a b 0 = b := by
  unfold orderedBlockValue
  rw [ite_eq_left (by nlinarith), add_zero, min_eq_right hab]

theorem orderedBlockValue_mul {a b c t : ℝ} (ht : 0 < t) :
    orderedBlockValue (t * a) (t * b) (t * c) = t * orderedBlockValue a b c := by
  unfold orderedBlockValue
  have hcond : (t * b) ^ 2 + (t * c) ^ 2 ≤ (t * a) ^ 2 ↔ b ^ 2 + c ^ 2 ≤ a ^ 2 := by
    have ht2 : 0 < t ^ 2 := by positivity
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  by_cases h : b ^ 2 + c ^ 2 ≤ a ^ 2
  · rw [ite_eq_left (hcond.2 h), ite_eq_left h, ← mul_add, mul_min_of_nonneg _ _ ht.le]
  · rw [ite_eq_right (mt hcond.1 h), ite_eq_right h]
    have hP : (t * a + t * b + t * c) * (-(t * a) + t * b + t * c) * (t * a - t * b + t * c) *
        (t * a + t * b - t * c) =
        (t ^ 2) ^ 2 * ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) := by ring
    rw [hP, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rcases eq_or_ne (√((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c))) 0 with hP | hP
    · simp [hP]
    · have := ht.ne'
      field_simp

theorem sum_perm_three {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → M) :
    f (σ 0) + f (σ 1) + f (σ 2) = f 0 + f 1 + f 2 := by
  have := Equiv.sum_comp σ f
  simpa [Fin.sum_univ_three] using this

theorem exists_sorted (s : Fin 3 → ℝ) : ∃ σ : Equiv.Perm (Fin 3),
    max (s 0) (max (s 1) (s 2)) = s (σ 2) ∧ min (s 0) (min (s 1) (s 2)) = s (σ 0) ∧
    s 0 + s 1 + s 2 - max (s 0) (max (s 1) (s 2)) - min (s 0) (min (s 1) (s 2)) = s (σ 1) ∧
    s (σ 0) ≤ s (σ 1) ∧ s (σ 1) ≤ s (σ 2) := by
  refine ⟨Tuple.sort s, ?_⟩
  have hm := Tuple.monotone_sort s
  have h01 : s (Tuple.sort s 0) ≤ s (Tuple.sort s 1) := hm (show (0 : Fin 3) ≤ 1 by decide)
  have h12 : s (Tuple.sort s 1) ≤ s (Tuple.sort s 2) := hm (show (1 : Fin 3) ≤ 2 by decide)
  have hle : ∀ i, s (Tuple.sort s 0) ≤ s i ∧ s i ≤ s (Tuple.sort s 2) := by
    intro i
    obtain ⟨j, rfl⟩ := (Tuple.sort s).surjective i
    have h1 : s (Tuple.sort s 0) ≤ s (Tuple.sort s j) := hm (Fin.zero_le j)
    have h2 : s (Tuple.sort s j) ≤ s (Tuple.sort s 2) := hm (Fin.le_last j)
    exact ⟨h1, h2⟩
  have hsum := sum_perm_three (Tuple.sort s) s
  have hmax : max (s 0) (max (s 1) (s 2)) = s (Tuple.sort s 2) := by
    refine le_antisymm (max_le (hle 0).2 (max_le (hle 1).2 (hle 2).2)) ?_
    have : ∀ t : Fin 3, s t ≤ max (s 0) (max (s 1) (s 2)) := by
      intro t
      fin_cases t <;> simp
    exact this _
  have hmin : min (s 0) (min (s 1) (s 2)) = s (Tuple.sort s 0) := by
    refine le_antisymm ?_ (le_min (hle 0).1 (le_min (hle 1).1 (hle 2).1))
    have : ∀ t : Fin 3, min (s 0) (min (s 1) (s 2)) ≤ s t := by
      intro t
      fin_cases t <;> simp
    exact this _
  refine ⟨hmax, hmin, ?_, h01, h12⟩
  rw [hmax, hmin]
  linarith

noncomputable def blockSum {k : ℕ} (w : Fin k → ℝ) (β : Fin k → Fin 3) (j : Fin 3) : ℝ :=
  ∑ i with β i = j, w i

theorem blockValue_def {k : ℕ} (w : Fin k → ℝ) (β : Fin k → Fin 3) :
    blockValue w β =
      orderedBlockValue (max (blockSum w β 0) (max (blockSum w β 1) (blockSum w β 2)))
      (blockSum w β 0 + blockSum w β 1 + blockSum w β 2 -
        max (blockSum w β 0) (max (blockSum w β 1) (blockSum w β 2)) -
        min (blockSum w β 0) (min (blockSum w β 1) (blockSum w β 2)))
      (min (blockSum w β 0) (min (blockSum w β 1) (blockSum w β 2))) :=
  rfl

theorem blockValue_eq {k : ℕ} (w : Fin k → ℝ) (β : Fin k → Fin 3) :
    ∃ σ : Equiv.Perm (Fin 3), blockValue w β = orderedBlockValue (blockSum w β (σ 2))
      (blockSum w β (σ 1)) (blockSum w β (σ 0)) ∧
      blockSum w β (σ 0) ≤ blockSum w β (σ 1) ∧ blockSum w β (σ 1) ≤ blockSum w β (σ 2) := by
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := exists_sorted (blockSum w β)
  refine ⟨σ, ?_, h4, h5⟩
  rw [blockValue_def]
  rw [h3, h1, h2]

end B0049
