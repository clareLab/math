module

public import B0167.Exclusion.Occupation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ}

theorem card_superset_eq {m : ℕ} {T : Finset (Fin n)} (hTm : T.card ≤ m) :
    ((powersetCard m (univ : Finset (Fin n))).filter fun B => T ⊆ B).card =
      (n - T.card).choose (m - T.card) := by
  have hc : (univ \ T).card = n - T.card := by
    rw [Finset.card_sdiff_of_subset (subset_univ T), Finset.card_univ, Fintype.card_fin]
  rw [← hc, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun B _ => B \ T) (fun C _ => C ∪ T) (fun B hB => ?_) (fun C hC => ?_)
    (fun B hB => ?_) (fun C hC => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hB
    rw [mem_powersetCard] at h1 ⊢
    refine ⟨Finset.sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset h2, h1.2]
  · rw [mem_powersetCard] at hC
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, Finset.subset_union_right⟩
    have hdisj : Disjoint C T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      exact (mem_sdiff.1 (hC.1 hx)).2 hxT
    rw [Finset.card_union_of_disjoint hdisj, hC.2]
    omega
  · obtain ⟨-, h2⟩ := mem_filter.1 hB
    exact Finset.sdiff_union_of_subset h2
  · rw [mem_powersetCard] at hC
    have hdisj : Disjoint C T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      exact (mem_sdiff.1 (hC.1 hx)).2 hxT
    exact Finset.union_sdiff_cancel_right hdisj

theorem prob_superset_le {m : ℕ} (hmn : m ≤ n) (T : Finset (Fin n)) :
    (((powersetCard m (univ : Finset (Fin n))).filter fun B => T ⊆ B).card : ℝ) /
      n.choose m ≤ ((m : ℝ) / n) ^ T.card := by
  have hn : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hmn
  by_cases hTm : T.card ≤ m
  · rw [card_superset_eq hTm]
    have hTn : T.card ≤ n := hTm.trans hmn
    have hid := Nat.choose_mul (n := n) hTm
    have hid' : ((n.choose m : ℕ) : ℝ) * (m.choose T.card : ℕ) =
        (n.choose T.card : ℕ) * ((n - T.card).choose (m - T.card) : ℕ) := by exact_mod_cast hid
    have hnt : (0 : ℝ) < n.choose T.card := by exact_mod_cast Nat.choose_pos hTn
    have e : (((n - T.card).choose (m - T.card) : ℕ) : ℝ) / n.choose m =
        (m.choose T.card : ℝ) / n.choose T.card := by
      rw [div_eq_div_iff hn.ne' hnt.ne']
      linarith
    rw [e]
    exact choose_div_choose_le hmn hTn
  · have : ((powersetCard m (univ : Finset (Fin n))).filter fun B => T ⊆ B) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun B hB hTB => hTm ?_
      exact (Finset.card_le_card hTB).trans (mem_powersetCard.1 hB).2.le
    rw [this, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

theorem exp_mul_le_chord {θ u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    exp (θ * u) - 1 ≤ u * (exp θ - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ θ) (by linarith : 0 ≤ 1 - u) hu0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm] at h
  linarith

theorem avg_exp_sum_le {m : ℕ} (hmn : m ≤ n) (y : Fin n → ℝ) (hy : ∀ x, 0 ≤ y x) :
    (∑ B ∈ powersetCard m (univ : Finset (Fin n)), exp (∑ x ∈ B, y x)) / n.choose m ≤
      exp ((m : ℝ) / n * ∑ x, (exp (y x) - 1)) := by
  have hn : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hmn
  set p : ℝ := (m : ℝ) / n with hp
  have hp0 : 0 ≤ p := by positivity
  have he : ∀ x, 0 ≤ exp (y x) - 1 := fun x => by linarith [Real.add_one_le_exp (y x), hy x]
  have hexp : ∀ B : Finset (Fin n), exp (∑ x ∈ B, y x) =
      ∑ T ∈ (univ : Finset (Fin n)).powerset,
        (if T ⊆ B then ∏ x ∈ T, (exp (y x) - 1) else 0) := by
    intro B
    have h1 : exp (∑ x ∈ B, y x) = ∏ x, (1 + (if x ∈ B then exp (y x) - 1 else 0)) := by
      rw [Real.exp_sum, ← Finset.prod_subset (subset_univ B) fun x _ hx => by simp [hx]]
      refine Finset.prod_congr rfl fun x hx => ?_
      simp [hx]
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hTB : T ⊆ B
    · rw [ite_eq_left hTB]
      exact Finset.prod_congr rfl fun x hx => by simp [hTB hx]
    · rw [ite_eq_right hTB]
      obtain ⟨x, hxT, hxB⟩ := Finset.not_subset.1 hTB
      exact Finset.prod_eq_zero hxT (by simp [hxB])
  calc (∑ B ∈ powersetCard m (univ : Finset (Fin n)), exp (∑ x ∈ B, y x)) / n.choose m
      = ∑ T ∈ (univ : Finset (Fin n)).powerset, (∏ x ∈ T, (exp (y x) - 1)) *
          ((((powersetCard m (univ : Finset (Fin n))).filter fun B => T ⊆ B).card : ℝ) /
            n.choose m) := by
        simp only [hexp]
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ T ∈ (univ : Finset (Fin n)).powerset, (∏ x ∈ T, (exp (y x) - 1)) * p ^ T.card :=
        Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (prob_superset_le hmn T)
          (Finset.prod_nonneg fun x _ => he x)
    _ = ∏ x, (1 + p * (exp (y x) - 1)) := by
        rw [Finset.prod_one_add]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        ring
    _ ≤ ∏ x, exp (p * (exp (y x) - 1)) :=
        Finset.prod_le_prod₀ (fun x _ => by nlinarith [he x]) fun x _ =>
          by linarith [Real.add_one_le_exp (p * (exp (y x) - 1))]
    _ = exp (p * ∑ x, (exp (y x) - 1)) := by
        rw [← Real.exp_sum, Finset.mul_sum]
theorem exp_half_lt : exp (1 / 2) < 1.7 := by
  have h1 : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 : 0 < exp (1 / 2) := exp_pos _
  nlinarith

theorem pos_part_le_exp (y : ℝ) : max y 0 ≤ exp (y - 1) := by
  rcases le_total y 0 with h | h
  · rw [max_eq_right h]
    exact (exp_pos _).le
  · rw [max_eq_left h]
    linarith [Real.add_one_le_exp (y - 1)]

theorem avg_tail_le {m K : ℕ} (hmn : m ≤ n) (hm : 1 ≤ m) (q : Fin n → ℝ) (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) (hqK : ∀ x, (K : ℝ) * q x ≤ 1) (hs : 1 ≤ (m : ℝ) / n * K) :
    (∑ B ∈ powersetCard m (univ : Finset (Fin n)),
      ((if 3 / 2 < (n : ℝ) / m * ∑ x ∈ B, q x then 1 else 0) +
        max ((n : ℝ) / m * ∑ x ∈ B, q x - 2) 0)) / n.choose m ≤
      2 * exp (-((m : ℝ) / n * K) / 20) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hC : (0 : ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hmn
  set s : ℝ := (m : ℝ) / n * K with hsdef
  have hs0 : 0 < s := by linarith
  have hK0 : (0 : ℝ) < K := by
    rcases (Nat.cast_nonneg K : (0 : ℝ) ≤ K).eq_or_lt with h | h
    · rw [hsdef, ← h, mul_zero] at hs
      linarith
    · exact h
  set Z : Finset (Fin n) → ℝ := fun B => K * ∑ x ∈ B, q x with hZ
  have ha : ∀ B, (n : ℝ) / m * ∑ x ∈ B, q x = Z B / s := fun B => by
    simp only [hZ, hsdef]
    field_simp
  set c : ℝ := exp (-(3 / 4) * s) + 2 / (exp 1 * s) * exp (-s) with hc
  have hpt : ∀ B, ((if 3 / 2 < (n : ℝ) / m * ∑ x ∈ B, q x then 1 else 0) +
      max ((n : ℝ) / m * ∑ x ∈ B, q x - 2) 0) ≤ c * exp (1 / 2 * Z B) := fun B => by
    rw [ha B]
    have h1 : (if 3 / 2 < Z B / s then (1 : ℝ) else 0) ≤
        exp (-(3 / 4) * s) * exp (1 / 2 * Z B) := by
      rw [← Real.exp_add]
      split_ifs with h
      · rw [lt_div_iff₀ hs0] at h
        exact Real.one_le_exp (by linarith)
      · exact (exp_pos _).le
    have h2 : max (Z B / s - 2) 0 ≤ 2 / (exp 1 * s) * exp (-s) * exp (1 / 2 * Z B) := by
      have h3 := pos_part_le_exp (1 / 2 * (Z B - 2 * s))
      have e1 : max (Z B / s - 2) 0 = 2 / s * max (1 / 2 * (Z B - 2 * s)) 0 := by
        rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
        congr 1
        field_simp
      rw [e1]
      have e2 : 2 / (exp 1 * s) * exp (-s) * exp (1 / 2 * Z B) =
          2 / s * exp (1 / 2 * (Z B - 2 * s) - 1) := by
        rw [show 1 / 2 * (Z B - 2 * s) - 1 = 1 / 2 * Z B + -s + -1 by ring, Real.exp_add,
          Real.exp_add, Real.exp_neg 1]
        field_simp
      rw [e2]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have : c * exp (1 / 2 * Z B) = exp (-(3 / 4) * s) * exp (1 / 2 * Z B) +
        2 / (exp 1 * s) * exp (-s) * exp (1 / 2 * Z B) := by rw [hc]; ring
    linarith
  have hexp := avg_exp_sum_le hmn (fun x => 1 / 2 * K * q x)
    (fun x => mul_nonneg (by positivity) (hq0 x))
  have hZsum : ∀ B, exp (1 / 2 * Z B) = exp (∑ x ∈ B, 1 / 2 * K * q x) := fun B => by
    congr 1
    simp only [hZ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hchord : ∑ x, (exp (1 / 2 * K * q x) - 1) ≤ K * (exp (1 / 2) - 1) := by
    calc ∑ x, (exp (1 / 2 * K * q x) - 1) ≤ ∑ x, K * q x * (exp (1 / 2) - 1) :=
          Finset.sum_le_sum fun x _ => by
            have := exp_mul_le_chord (θ := 1 / 2) (mul_nonneg hK0.le (hq0 x)) (hqK x)
            rw [show 1 / 2 * K * q x = 1 / 2 * (K * q x) by ring]
            exact this
      _ = K * (exp (1 / 2) - 1) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hq1, mul_one]
  have hc0 : 0 ≤ c := by positivity
  calc (∑ B ∈ powersetCard m (univ : Finset (Fin n)),
        ((if 3 / 2 < (n : ℝ) / m * ∑ x ∈ B, q x then 1 else 0) +
          max ((n : ℝ) / m * ∑ x ∈ B, q x - 2) 0)) / n.choose m
      ≤ (∑ B ∈ powersetCard m (univ : Finset (Fin n)), c * exp (1 / 2 * Z B)) / n.choose m :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun B _ => hpt B) hC.le
    _ = c * ((∑ B ∈ powersetCard m (univ : Finset (Fin n)),
          exp (∑ x ∈ B, 1 / 2 * K * q x)) / n.choose m) := by
        rw [← Finset.mul_sum, mul_div_assoc]
        simp only [hZsum]
    _ ≤ c * exp ((m : ℝ) / n * ∑ x, (exp (1 / 2 * K * q x) - 1)) :=
        mul_le_mul_of_nonneg_left hexp hc0
    _ ≤ c * exp (s * (exp (1 / 2) - 1)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc0
        rw [hsdef, mul_assoc]
        exact mul_le_mul_of_nonneg_left hchord (by positivity)
    _ ≤ 2 * exp (-s / 20) := by
        have he := exp_half_lt
        have he1 : 2 < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hA : exp (-(3 / 4) * s) * exp (s * (exp (1 / 2) - 1)) ≤ exp (-s / 20) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
        have hB : exp (-s) * exp (s * (exp (1 / 2) - 1)) ≤ exp (-s / 20) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
        have hD : 2 / (exp 1 * s) ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        have hBp : 0 ≤ exp (-s) * exp (s * (exp (1 / 2) - 1)) := by positivity
        calc c * exp (s * (exp (1 / 2) - 1))
            = exp (-(3 / 4) * s) * exp (s * (exp (1 / 2) - 1)) +
              2 / (exp 1 * s) * (exp (-s) * exp (s * (exp (1 / 2) - 1))) := by rw [hc]; ring
          _ ≤ exp (-s / 20) + 1 * exp (-s / 20) :=
              add_le_add hA (mul_le_mul hD hB hBp zero_le_one)
          _ = 2 * exp (-s / 20) := by ring

end

end B0167
