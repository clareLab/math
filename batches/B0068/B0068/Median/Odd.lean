module

public import B0068.Median.Necessity
public import B0068.Median.Sufficiency
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

namespace B0068

open MeasureTheory ProbabilityTheory Real Set B0049 EuclideanGeometry
open scoped RealInnerProductSpace

theorem strictConvexOn_arcsin : StrictConvexOn ℝ (Icc 0 1) arcsin := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) continuous_arcsin.continuousOn ?_
  rw [interior_Icc, deriv_arcsin]
  intro a ha b hb hab
  have h1 : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.2 h1)
    (Real.sqrt_lt_sqrt h1.le (by nlinarith [ha.1]))

theorem two_arcsin_add_arcsin_eq_pi {m : ℝ} (hm : 1 ≤ m) :
    2 * arcsin (m / (m ^ 2 / √(m ^ 2 - 1 / 4))) + arcsin (1 / (m ^ 2 / √(m ^ 2 - 1 / 4))) = π := by
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < √(m ^ 2 - 1 / 4) := sqrt_pos.2 (by nlinarith)
  have hr2 : √(m ^ 2 - 1 / 4) ^ 2 = m ^ 2 - 1 / 4 := sq_sqrt (by nlinarith)
  obtain ⟨r, hr⟩ : ∃ r, √(m ^ 2 - 1 / 4) = r := ⟨_, rfl⟩
  rw [hr] at hr0 hr2 ⊢
  have hrm : r < m := by nlinarith
  have hm1 : m ≠ 0 := hm0.ne'
  have hr1 : r ≠ 0 := hr0.ne'
  have e1 : m / (m ^ 2 / r) = r / m := by field_simp
  rw [e1, one_div_div]
  have hσ0 : 0 ≤ r / m := div_nonneg hr0.le hm0.le
  have hσ1 : r / m < 1 := (div_lt_one hm0).2 hrm
  have hs : sin (arcsin (r / m)) = r / m := sin_arcsin (by linarith) hσ1.le
  have hc : cos (arcsin (r / m)) = 1 / (2 * m) := by
    rw [cos_arcsin, show 1 - (r / m) ^ 2 = (1 / (2 * m)) ^ 2 by
      rw [div_pow r m 2, hr2]
      field_simp; ring]
    exact sqrt_sq (div_nonneg zero_le_one (by linarith))
  have hϑ0 : 0 ≤ arcsin (r / m) := arcsin_nonneg.2 hσ0
  have hϑ1 : arcsin (r / m) ≤ π / 2 := arcsin_le_pi_div_two _
  have hϑ2 : π / 4 ≤ arcsin (r / m) := by
    by_contra hlt
    push Not at hlt
    have h := cos_lt_cos_of_nonneg_of_le_pi hϑ0 (by linarith [pi_pos]) hlt
    rw [hc, cos_pi_div_four] at h
    have h2 : (1 : ℝ) < √2 := by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
    have h3 : 1 / (2 * m) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hsin2 : sin (π - 2 * arcsin (r / m)) = r / m ^ 2 := by
    rw [sin_pi_sub, sin_two_mul, hs, hc]
    field_simp
  have h := arcsin_sin (x := π - 2 * arcsin (r / m)) (by linarith) (by linarith)
  rw [hsin2] at h
  linarith

theorem eq_one_and_eq_of_sum_arcsin {m : ℕ} (hm : 1 ≤ m) (n : Fin 3 → ℕ) (hn : ∀ j, 1 ≤ n j)
    (hsum : n 0 + n 1 + n 2 = 2 * m + 1)
    (harc : ∑ j, arcsin ((n j : ℝ) / ((m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4))) = π) :
    ∃ j₀, n j₀ = 1 ∧ ∀ j, j ≠ j₀ → n j = m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hDm := lt_sq_div_sqrt hmR
  have hid := two_arcsin_add_arcsin_eq_pi hmR
  obtain ⟨D, hD⟩ : ∃ D, (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) = D := ⟨_, rfl⟩
  rw [hD] at hDm hid harc
  have hD0 : 0 < D := by linarith
  have hrot : ∀ j : Fin 3, ∑ l, arcsin ((n l : ℝ) / D) = arcsin ((n j : ℝ) / D) +
      arcsin ((n (j + 1) : ℝ) / D) + arcsin ((n (j + 2) : ℝ) / D) := by
    intro j
    rw [Fin.sum_univ_three]
    rcases fin_three_cases j with rfl | rfl | rfl <;> simp only [Fin.reduceAdd] <;> ring
  have hrotN : ∀ j : Fin 3, n j + n (j + 1) + n (j + 2) = 2 * m + 1 := by
    intro j
    rcases fin_three_cases j with rfl | rfl | rfl <;> simp only [Fin.reduceAdd] <;> omega
  have hmD : (m : ℝ) / D < 1 := (div_lt_one hD0).2 hDm
  have hle : ∀ j, n j ≤ m := by
    intro j
    by_contra hc
    push Not at hc
    have h2 := hrotN j
    have hab : n (j + 1) + n (j + 2) ≤ m := by omega
    have hab' : ((n (j + 1) : ℝ) + n (j + 2)) ≤ m := by exact_mod_cast hab
    have hx : (0 : ℝ) ≤ n (j + 1) / D := div_nonneg (Nat.cast_nonneg _) hD0.le
    have hy : (0 : ℝ) ≤ n (j + 2) / D := div_nonneg (Nat.cast_nonneg _) hD0.le
    have hxy : (n (j + 1) : ℝ) / D + n (j + 2) / D ≤ m / D := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hab' hD0.le
    have h3 := arcsin_add_le hx hy (hxy.trans hmD.le)
    have h4 := arcsin_le_arcsin hxy
    have h5 : arcsin ((m : ℝ) / D) < π / 2 := arcsin_lt_pi_div_two.2 hmD
    have h6 := arcsin_le_pi_div_two ((n j : ℝ) / D)
    rw [hrot j] at harc
    linarith
  rcases (show m = 1 ∨ 2 ≤ m by omega) with hm1 | hm2
  · refine ⟨0, ?_, fun j _ ↦ ?_⟩
    · have := hn 0
      have := hle 0
      omega
    · have := hn j
      have := hle j
      omega
  have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmpos : (0 : ℝ) < m - 1 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := hmpos.ne'
  have hx1 : 1 / D ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one hD0.le, (div_le_one hD0).2 (by linarith)⟩
  have hxm : (m : ℝ) / D ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hD0.le, hmD.le⟩
  have hne : 1 / D ≠ (m : ℝ) / D := by
    intro h
    rw [div_left_inj₀ hD0.ne'] at h
    linarith
  have hcomb : ∀ t : ℝ, (m - t) / (m - 1) * (1 / D) + (t - 1) / (m - 1) * (m / D) = t / D := by
    intro t
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
      div_eq_div_iff (mul_ne_zero hm1 hD0.ne') hD0.ne']
    ring
  have hab : ∀ t : ℝ, (m - t) / (m - 1) + (t - 1) / (m - 1) = 1 := by
    intro t
    rw [← add_div, div_eq_one_iff_eq hm1]
    ring
  have hchord : ∀ j, arcsin ((n j : ℝ) / D) ≤
      (m - n j) / (m - 1) * arcsin (1 / D) + (n j - 1) / (m - 1) * arcsin (m / D) := by
    intro j
    have ht1 : (1 : ℝ) ≤ n j := by exact_mod_cast hn j
    have htm : (n j : ℝ) ≤ m := by exact_mod_cast hle j
    have h := convexOn_arcsin.2 hx1 hxm
      (div_nonneg (by linarith) hmpos.le : 0 ≤ ((m : ℝ) - n j) / (m - 1))
      (div_nonneg (by linarith) hmpos.le : 0 ≤ ((n j : ℝ) - 1) / (m - 1)) (hab _)
    simp only [smul_eq_mul] at h
    rw [hcomb] at h
    exact h
  have hstrict : ∀ j, 1 < n j → n j < m → arcsin ((n j : ℝ) / D) <
      (m - n j) / (m - 1) * arcsin (1 / D) + (n j - 1) / (m - 1) * arcsin (m / D) := by
    intro j ht1 htm
    have ht1' : (1 : ℝ) < n j := by exact_mod_cast ht1
    have htm' : (n j : ℝ) < m := by exact_mod_cast htm
    have h := strictConvexOn_arcsin.2 hx1 hxm hne
      (div_pos (by linarith) hmpos : 0 < ((m : ℝ) - n j) / (m - 1))
      (div_pos (by linarith) hmpos : 0 < ((n j : ℝ) - 1) / (m - 1)) (hab _)
    simp only [smul_eq_mul] at h
    rw [hcomb] at h
    exact h
  have hS : ∑ j, ((m - n j) / (m - 1) * arcsin (1 / D) + (n j - 1) / (m - 1) * arcsin (m / D)) =
      π := by
    rw [Fin.sum_univ_three]
    have hsR : (n 0 : ℝ) + n 1 + n 2 = 2 * m + 1 := by exact_mod_cast hsum
    have ha : ((m : ℝ) - n 0) / (m - 1) + (m - n 1) / (m - 1) + (m - n 2) / (m - 1) = 1 := by
      rw [← add_div, ← add_div, div_eq_one_iff_eq hm1]
      linarith
    have hb : ((n 0 : ℝ) - 1) / (m - 1) + (n 1 - 1) / (m - 1) + (n 2 - 1) / (m - 1) = 2 := by
      rw [← add_div, ← add_div, div_eq_iff hm1]
      linarith
    linear_combination arcsin (1 / D) * ha + arcsin ((m : ℝ) / D) * hb + hid
  have hall : ∀ j, n j = 1 ∨ n j = m := by
    by_contra hc
    push Not at hc
    obtain ⟨j, hj1, hjm⟩ := hc
    have hlt := Finset.sum_lt_sum (fun l _ ↦ hchord l)
      ⟨j, Finset.mem_univ _, hstrict j (by have := hn j; omega) (by have := hle j; omega)⟩
    rw [hS] at hlt
    linarith
  rcases hall 0 with h0 | h0 <;> rcases hall 1 with h1 | h1 <;> rcases hall 2 with h2 | h2
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · refine ⟨0, h0, fun j hj ↦ ?_⟩
    rcases fin_three_cases j with rfl | rfl | rfl
    exacts [absurd rfl hj, h1, h2]
  · exfalso
    omega
  · refine ⟨1, h1, fun j hj ↦ ?_⟩
    rcases fin_three_cases j with rfl | rfl | rfl
    exacts [h0, absurd rfl hj, h2]
  · refine ⟨2, h2, fun j hj ↦ ?_⟩
    rcases fin_three_cases j with rfl | rfl | rfl
    exacts [h0, h1, absurd rfl hj]
  · exfalso
    omega

theorem cos_half_of_sin {m α : ℝ} (hm : 1 ≤ m) (hα0 : 0 ≤ α) (hα1 : α ≤ π)
    (h : sin (α / 2) = 1 / (2 * m)) :
    cos (α / 2) = √(m ^ 2 - 1 / 4) / m ∧ m ^ 2 / √(m ^ 2 - 1 / 4) * cos (α / 2) = m := by
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < √(m ^ 2 - 1 / 4) := sqrt_pos.2 (by nlinarith)
  have hr2 : √(m ^ 2 - 1 / 4) ^ 2 = m ^ 2 - 1 / 4 := sq_sqrt (by nlinarith)
  have hc : 0 ≤ cos (α / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hm1 : m ≠ 0 := hm0.ne'
  have hcos : cos (α / 2) = √(m ^ 2 - 1 / 4) / m := by
    refine (pow_left_inj₀ hc (div_nonneg hr0.le hm0.le) two_ne_zero).1 ?_
    rw [cos_sq', h, div_pow (√(m ^ 2 - 1 / 4)) m 2, hr2]
    field_simp
    ring
  refine ⟨hcos, ?_⟩
  rw [hcos, div_mul_div_comm, mul_comm (m ^ 2), mul_div_mul_left _ _ hr0.ne', sq,
    mul_self_div_self]

theorem sin_half_of_mul_cos {m α : ℝ} (hm : 1 ≤ m) (hα0 : 0 ≤ α) (hα1 : α ≤ π)
    (h : m ^ 2 / √(m ^ 2 - 1 / 4) * cos (α / 2) = m) : sin (α / 2) = 1 / (2 * m) := by
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < √(m ^ 2 - 1 / 4) := sqrt_pos.2 (by nlinarith)
  have hr2 : √(m ^ 2 - 1 / 4) ^ 2 = m ^ 2 - 1 / 4 := sq_sqrt (by nlinarith)
  have hm1 : m ≠ 0 := hm0.ne'
  have hr1 : √(m ^ 2 - 1 / 4) ≠ 0 := hr0.ne'
  have hD : m ^ 2 / √(m ^ 2 - 1 / 4) ≠ 0 := div_ne_zero (pow_ne_zero 2 hm1) hr1
  have hcos : cos (α / 2) = √(m ^ 2 - 1 / 4) / m := by
    have h' : cos (α / 2) = m / (m ^ 2 / √(m ^ 2 - 1 / 4)) := by
      rw [eq_div_iff hD, mul_comm]
      exact h
    rw [h']
    field_simp
  have hs : 0 ≤ sin (α / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine (pow_left_inj₀ hs (div_nonneg zero_le_one (by linarith)) two_ne_zero).1 ?_
  rw [sin_sq, hcos, div_pow (√(m ^ 2 - 1 / 4)) m 2, hr2]
  field_simp
  ring

theorem mul_cos_half_eq_one {m α₀ α₁ α₂ : ℝ} (hm : 1 ≤ m) (h₀ : 0 ≤ α₀) (h₀' : α₀ ≤ π)
    (h₁ : 0 ≤ α₁) (h₁' : α₁ ≤ π) (hs₀ : sin (α₀ / 2) = 1 / (2 * m))
    (hs₁ : sin (α₁ / 2) = 1 / (2 * m)) (hsum : α₀ + α₁ + α₂ = π) :
    m ^ 2 / √(m ^ 2 - 1 / 4) * cos (α₂ / 2) = 1 := by
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < √(m ^ 2 - 1 / 4) := sqrt_pos.2 (by nlinarith)
  have hm1 : m ≠ 0 := hm0.ne'
  have hr1 : √(m ^ 2 - 1 / 4) ≠ 0 := hr0.ne'
  have e : α₂ / 2 = π / 2 - (α₀ / 2 + α₁ / 2) := by linarith
  rw [e, cos_pi_div_two_sub, sin_add, hs₀, hs₁, (cos_half_of_sin hm h₀ h₀' hs₀).1,
    (cos_half_of_sin hm h₁ h₁' hs₁).1]
  obtain ⟨r, hr⟩ : ∃ r, √(m ^ 2 - 1 / 4) = r := ⟨_, rfl⟩
  rw [hr] at hr1 ⊢
  field_simp
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [DecidableEq E]

theorem odd_median_equality_iff {m : ℕ} (hm : 1 ≤ m) {x : Fin (2 * m + 1) → E}
    (hμ : 0 < firstIntrinsicVolume x) :
    medianValue (fun _ ↦ 1) x = (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * firstIntrinsicVolume x ↔
      ∃ y : Fin 3 → E, AffineIndependent ℝ y ∧
        (Finset.univ.filter fun i ↦ x i = y 0).card = m ∧
        (Finset.univ.filter fun i ↦ x i = y 1).card = m ∧
        (Finset.univ.filter fun i ↦ x i = y 2).card = 1 ∧
        sin (∠ (y 1) (y 0) (y 2) / 2) = 1 / (2 * m) ∧
        sin (∠ (y 0) (y 1) (y 2) / 2) = 1 / (2 * m) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hbest := bestBlockValue_odd_eq m hm
  have hDm := lt_sq_div_sqrt hmR
  have hD0 : 0 < (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) := by linarith
  have hw : ∀ i : Fin (2 * m + 1), (0 : ℝ) ≤ (fun _ ↦ (1 : ℝ)) i := fun _ ↦ zero_le_one
  have hVpos : 0 < bestBlockValue (fun _ : Fin (2 * m + 1) ↦ (1 : ℝ)) := by
    rw [hbest]
    exact hD0
  have hS : {i : Fin (2 * m + 1) | 0 < (fun _ ↦ (1 : ℝ)) i} = univ := by
    ext i
    simp
  have hα : ∀ a b c : E, 0 ≤ ∠ a b c ∧ ∠ a b c ≤ π := fun a b c ↦
    ⟨angle_nonneg a b c, angle_le_pi a b c⟩
  constructor
  · intro h
    rw [← hbest] at h
    obtain ⟨-, hcase⟩ := cases_of_medianValue_eq (w := fun _ ↦ (1 : ℝ)) hw hVpos hμ h
    rw [hbest, hS, image_univ] at hcase
    rcases hcase with ⟨y₁, y₂, hne, hY2, hmin⟩ | ⟨y, hind, hY3, hω⟩
    · exfalso
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hmin
      have hxi : ∀ i, x i = y₁ ∨ x i = y₂ := by
        intro i
        have h := mem_range_self (f := x) i
        rw [hY2] at h
        simpa using h
      have hfil : (Finset.univ.filter fun i ↦ x i = y₂) =
          Finset.univ.filter fun i ↦ ¬x i = y₁ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h e
          exact hne (e.symm.trans h)
        · intro h
          exact (hxi i).resolve_left h
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i ↦ x i = y₁
      rw [← hfil, Finset.card_univ, Fintype.card_fin] at htot
      rcases (show (Finset.univ.filter fun i ↦ x i = y₁).card ≤ m ∨
          (Finset.univ.filter fun i ↦ x i = y₂).card ≤ m by omega) with h | h
      · have h' : ((Finset.univ.filter fun i ↦ x i = y₁).card : ℝ) ≤ m := by exact_mod_cast h
        have := min_le_left ((Finset.univ.filter fun i ↦ x i = y₁).card : ℝ)
          ((Finset.univ.filter fun i ↦ x i = y₂).card : ℝ)
        linarith
      · have h' : ((Finset.univ.filter fun i ↦ x i = y₂).card : ℝ) ≤ m := by exact_mod_cast h
        have := min_le_right ((Finset.univ.filter fun i ↦ x i = y₁).card : ℝ)
          ((Finset.univ.filter fun i ↦ x i = y₂).card : ℝ)
        linarith
    · simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hω
      have hinj := hind.injective
      have hxr : ∀ i, x i ∈ range y := fun i ↦ by
        rw [← hY3]
        exact mem_range_self i
      have hn1 : ∀ j, 1 ≤ (Finset.univ.filter fun i ↦ x i = y j).card := by
        intro j
        obtain ⟨i, hi⟩ : y j ∈ range x := by
          rw [hY3]
          exact mem_range_self j
        exact Finset.card_pos.2 ⟨i, by simp [hi]⟩
      set β : Fin (2 * m + 1) → Fin 3 :=
        fun i ↦ if x i = y 0 then 0 else if x i = y 1 then 1 else 2 with hβ
      have hfil : ∀ j, (Finset.univ.filter fun i ↦ β i = j) =
          Finset.univ.filter fun i ↦ x i = y j := by
        intro j
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          rw [← h]
          exact eq_ite_three hinj (hxr i)
        · intro h
          exact ite_three_eq hinj h
      have hsumN : (Finset.univ.filter fun i ↦ x i = y 0).card +
          (Finset.univ.filter fun i ↦ x i = y 1).card +
          (Finset.univ.filter fun i ↦ x i = y 2).card = 2 * m + 1 := by
        have h := sum_card_filter β
        rw [hfil, hfil, hfil] at h
        exact h
      have harcj : ∀ j, arcsin (((Finset.univ.filter fun i ↦ x i = y j).card : ℝ) /
          ((m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4))) =
          π / 2 - ∠ (y (j + 1)) (y j) (y (j + 2)) / 2 := by
        intro j
        rw [hω j, mul_div_cancel_left₀ _ hD0.ne', ← sin_pi_div_two_sub,
          arcsin_sin (by linarith [(hα (y (j + 1)) (y j) (y (j + 2))).2, pi_pos])
            (by linarith [(hα (y (j + 1)) (y j) (y (j + 2))).1])]
      have hsumα := angle_add_angle_add_angle_eq_pi (p₁ := y 1) (p₂ := y 0) (y 2)
        (hinj.ne (by decide))
      have harc : ∑ j, arcsin (((Finset.univ.filter fun i ↦ x i = y j).card : ℝ) /
          ((m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4))) = π := by
        rw [Fin.sum_univ_three, harcj 0, harcj 1, harcj 2]
        have e : ∠ (y (0 + 1)) (y 0) (y (0 + 2)) + ∠ (y (1 + 1)) (y 1) (y (1 + 2)) +
            ∠ (y (2 + 1)) (y 2) (y (2 + 2)) = π := by
          show ∠ (y 1) (y 0) (y 2) + ∠ (y 2) (y 1) (y 0) + ∠ (y 0) (y 2) (y 1) = π
          linarith
        linarith
      obtain ⟨j₀, hj₀, hothers⟩ := eq_one_and_eq_of_sum_arcsin hm
        (fun j ↦ (Finset.univ.filter fun i ↦ x i = y j).card) hn1 hsumN harc
      have hω0 : ((Finset.univ.filter fun i ↦ x i = y 0).card : ℝ) =
          (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * cos (∠ (y 1) (y 0) (y 2) / 2) := hω 0
      have hω1 : ((Finset.univ.filter fun i ↦ x i = y 1).card : ℝ) =
          (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * cos (∠ (y 2) (y 1) (y 0) / 2) := hω 1
      have hω2 : ((Finset.univ.filter fun i ↦ x i = y 2).card : ℝ) =
          (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * cos (∠ (y 0) (y 2) (y 1) / 2) := hω 2
      have hsin : ∀ a b c : E, ∀ l : Fin 3, (Finset.univ.filter fun i ↦ x i = y l).card = m →
          ((Finset.univ.filter fun i ↦ x i = y l).card : ℝ) =
            (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * cos (∠ a b c / 2) →
          sin (∠ a b c / 2) = 1 / (2 * m) := by
        intro a b c l hl he
        rw [hl] at he
        exact sin_half_of_mul_cos hmR (hα a b c).1 (hα a b c).2 he.symm
      rcases fin_three_cases j₀ with rfl | rfl | rfl
      · have e1 := hothers 1 (by decide)
        have e2 := hothers 2 (by decide)
        refine ⟨fun j ↦ y (j + 1), hind.comp_embedding (Equiv.addRight (1 : Fin 3)).toEmbedding,
          e1, e2, hj₀, hsin _ _ _ 1 e1 hω1, ?_⟩
        rw [angle_comm] at hω2
        exact hsin _ _ _ 2 e2 hω2
      · have e0 := hothers 0 (by decide)
        have e2 := hothers 2 (by decide)
        refine ⟨fun j ↦ y (j + 2), hind.comp_embedding (Equiv.addRight (2 : Fin 3)).toEmbedding,
          e2, e0, hj₀, hsin _ _ _ 2 e2 hω2, ?_⟩
        rw [angle_comm] at hω0
        exact hsin _ _ _ 0 e0 hω0
      · have e0 := hothers 0 (by decide)
        have e1 := hothers 1 (by decide)
        refine ⟨y, hind, e0, e1, hj₀, hsin _ _ _ 0 e0 hω0, ?_⟩
        rw [angle_comm] at hω1
        exact hsin _ _ _ 1 e1 hω1
  · rintro ⟨y, hind, h0, h1, h2, hs0, hs1⟩
    have hinj := hind.injective
    set β : Fin (2 * m + 1) → Fin 3 :=
      fun i ↦ if x i = y 0 then 0 else if x i = y 1 then 1 else 2 with hβ
    have hsub : ∀ j, (Finset.univ.filter fun i ↦ x i = y j) ⊆
        Finset.univ.filter fun i ↦ β i = j := by
      intro j i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ite_three_eq hinj hi
    have htot := sum_card_filter β
    have hc0 := Finset.card_le_card (hsub 0)
    have hc1 := Finset.card_le_card (hsub 1)
    have hc2 := Finset.card_le_card (hsub 2)
    have heq : ∀ j, (Finset.univ.filter fun i ↦ x i = y j) =
        Finset.univ.filter fun i ↦ β i = j := by
      intro j
      refine Finset.eq_of_subset_of_card_le (hsub j) ?_
      rcases fin_three_cases j with rfl | rfl | rfl <;> omega
    have hxr : ∀ i, x i ∈ range y := by
      intro i
      have hi : i ∈ Finset.univ.filter fun l ↦ x l = y (β i) := by
        rw [heq]
        simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨β i, hi.symm⟩
    have hYr : x '' {i | 0 < (fun _ : Fin (2 * m + 1) ↦ (1 : ℝ)) i} = range y := by
      rw [hS, image_univ]
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact hxr i
      · rintro ⟨j, rfl⟩
        have hpos : 0 < (Finset.univ.filter fun i ↦ x i = y j).card := by
          rcases fin_three_cases j with rfl | rfl | rfl <;> omega
        obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨i, hi⟩
    have c0 := (cos_half_of_sin hmR (hα _ _ _).1 (hα _ _ _).2 hs0).2
    have c1 := (cos_half_of_sin hmR (hα _ _ _).1 (hα _ _ _).2 hs1).2
    have hsumα := angle_add_angle_add_angle_eq_pi (p₁ := y 1) (p₂ := y 0) (y 2)
      (hinj.ne (by decide))
    rw [angle_comm (y 2) (y 1) (y 0)] at hsumα
    have c2 := mul_cos_half_eq_one hmR (hα _ _ _).1 (hα _ _ _).2 (hα _ _ _).1 (hα _ _ _).2
      hs0 hs1 (α₂ := ∠ (y 0) (y 2) (y 1)) (by linarith)
    rw [← hbest]
    refine medianValue_eq_of_cases hw (fun i ↦ subset_convexHull ℝ _ ⟨i, by simp, rfl⟩)
      (Or.inr ⟨y, hind, hYr, fun j ↦ ?_⟩)
    rw [hbest]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases fin_three_cases j with rfl | rfl | rfl
    · rw [h0]
      exact c0.symm
    · rw [h1]
      have c1' : (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) * cos (∠ (y 2) (y 1) (y 0) / 2) = m := by
        rw [angle_comm]
        exact c1
      exact c1'.symm
    · rw [h2, Nat.cast_one]
      exact c2.symm

end B0068
