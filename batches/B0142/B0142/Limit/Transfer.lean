module

public import B0142.Limit.Coordinates

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem abs_sub_mul_le {S Mi pi : ℝ} (hS : 0 < S) (hi0 : 0 ≤ Mi) (hiS : Mi ≤ S)
    (hp0 : 0 ≤ pi) (hp1 : pi ≤ 1) : |Mi - pi * S| ≤ S := by
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_min_sub_le_two {M p : ℝ} (hM : 0 < M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |min M 2 - p| ≤ 2 := by
  have h1 : 0 ≤ min M 2 := le_min hM.le (by norm_num)
  have h2 : min M 2 ≤ 2 := min_le_right _ _
  rw [abs_le]
  constructor <;> linarith

theorem abs_covariance_sub_le {S Mi Mj pi pj τ ψS : ℝ} (hS : 0 < S) (hi0 : 0 < Mi)
    (hiS : Mi ≤ S) (hj0 : 0 < Mj) (hjS : Mj ≤ S) (hpi0 : 0 ≤ pi) (hpi1 : pi ≤ 1) (hpj0 : 0 ≤ pj)
    (hpj1 : pj ≤ 1) (hτ : 0 < τ) (hψ0 : 0 ≤ ψS) (hψ2 : 2 ≤ S → S / 8 ≤ ψS) :
    |(Mi - pi * S) * (Mj - pj * S) / S / τ ^ 2 -
        (min Mi 2 - pi) / τ * ((min Mj 2 - pj) / τ)| ≤
      τ * (2 * ((min S 2 - 1) / τ ^ 2) ^ 2 + ((min Mi 2 - pi) / τ) ^ 2 +
        ((min Mj 2 - pj) / τ) ^ 2) + 4 * τ ^ 2 * ((min S 2 - 1) / τ ^ 2) ^ 2 +
        24 * ψS / τ ^ 2 := by
  have hτ2 : 0 < τ ^ 2 := by positivity
  set U := (min S 2 - 1) / τ ^ 2 with hU
  set Zi := (min Mi 2 - pi) / τ with hZi
  set Zj := (min Mj 2 - pj) / τ with hZj
  have hnn : 0 ≤ τ * (2 * U ^ 2 + Zi ^ 2 + Zj ^ 2) + 4 * τ ^ 2 * U ^ 2 := by positivity
  have hψτ : 0 ≤ 24 * ψS / τ ^ 2 := by positivity
  have e : (Mi - pi * S) * (Mj - pj * S) / S = S * (Mi / S - pi) * (Mj / S - pj) := by
    field_simp
  rcases le_or_gt S 2 with h | h
  · have hMi : min Mi 2 = Mi := min_eq_left (hiS.trans h)
    have hMj : min Mj 2 = Mj := min_eq_left (hjS.trans h)
    have hSm : min S 2 = S := min_eq_left h
    have key := abs_mul_sub_mul_le hS hi0.le hiS hj0.le hjS hpi0 hpi1 hpj0 hpj1
    have ha : Mi - pi = τ * Zi := by rw [hZi, hMi]; field_simp
    have hb : Mj - pj = τ * Zj := by rw [hZj, hMj]; field_simp
    have hc : S - 1 = τ ^ 2 * U := by rw [hU, hSm]; field_simp
    rw [ha, hb, hc] at key
    rw [← e] at key
    have e2 : (Mi - pi * S) * (Mj - pj * S) / S / τ ^ 2 - Zi * Zj =
        ((Mi - pi * S) * (Mj - pj * S) / S - τ * Zi * (τ * Zj)) / τ ^ 2 := by
      field_simp
    rw [e2, abs_div, abs_of_pos hτ2, div_le_iff₀ hτ2]
    have h1 : |τ ^ 2 * U| * (2 * |τ * Zi| + |τ * Zj|) + 4 * (τ ^ 2 * U) ^ 2 ≤
        (τ * (2 * U ^ 2 + Zi ^ 2 + Zj ^ 2) + 4 * τ ^ 2 * U ^ 2) * τ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hτ2, abs_of_pos hτ]
      have k1 : 2 * |U| * |Zi| ≤ U ^ 2 + Zi ^ 2 := by
        nlinarith [sq_nonneg (|U| - |Zi|), sq_abs U, sq_abs Zi]
      have k2 : 2 * |U| * |Zj| ≤ U ^ 2 + Zj ^ 2 := by
        nlinarith [sq_nonneg (|U| - |Zj|), sq_abs U, sq_abs Zj]
      have k3 : 0 ≤ τ ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left k1 k3, mul_le_mul_of_nonneg_left k2 k3]
    have hc : 0 ≤ 24 * ψS / τ ^ 2 * τ ^ 2 := by positivity
    linarith [key.trans h1, hc]
  · have hψ := hψ2 h.le
    have hX : |(Mi - pi * S) * (Mj - pj * S) / S| ≤ S := by
      rw [abs_div, abs_of_pos hS, abs_mul, div_le_iff₀ hS]
      exact mul_le_mul (abs_sub_mul_le hS hi0.le hiS hpi0 hpi1)
        (abs_sub_mul_le hS hj0.le hjS hpj0 hpj1) (abs_nonneg _) hS.le
    have h1 : |(Mi - pi * S) * (Mj - pj * S) / S / τ ^ 2| ≤ 8 * ψS / τ ^ 2 := by
      rw [abs_div, abs_of_pos hτ2]
      exact div_le_div_of_nonneg_right (hX.trans (by linarith)) hτ2.le
    have bZi : |Zi| ≤ 2 / τ := by
      rw [hZi, abs_div, abs_of_pos hτ]
      exact div_le_div_of_nonneg_right (abs_min_sub_le_two hi0 hpi0 hpi1) hτ.le
    have bZj : |Zj| ≤ 2 / τ := by
      rw [hZj, abs_div, abs_of_pos hτ]
      exact div_le_div_of_nonneg_right (abs_min_sub_le_two hj0 hpj0 hpj1) hτ.le
    have h3 : |Zi * Zj| ≤ 2 / τ * (2 / τ) := by
      rw [abs_mul]
      exact mul_le_mul bZi bZj (abs_nonneg _) (by positivity)
    have h4 : 2 / τ * (2 / τ) ≤ 16 * ψS / τ ^ 2 := by
      rw [show 2 / τ * (2 / τ) = 4 / τ ^ 2 by ring, div_le_div_iff_of_pos_right hτ2]
      linarith
    calc _ ≤ |(Mi - pi * S) * (Mj - pj * S) / S / τ ^ 2| + |Zi * Zj| := abs_sub _ _
      _ ≤ 8 * ψS / τ ^ 2 + 16 * ψS / τ ^ 2 := add_le_add h1 (h3.trans h4)
      _ = 24 * ψS / τ ^ 2 := by ring
      _ ≤ _ := by linarith

theorem cubic_term_le {n : ℕ} {M p : Fin n → ℝ} {τ R ψS : ℝ} (hpos : ∀ i, 0 < M i)
    (hp0 : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hR : 0 ≤ R)
    (hψ0 : 0 ≤ ψS) (hψ2 : 2 ≤ ∑ i, M i → (∑ i, M i) / 8 ≤ ψS) (i : Fin n) :
    (M i - p i * ∑ j, M j) ^ 2 / (∑ j, M j) * min (∑ j, |M j / (∑ k, M k) - p j|) 1 / τ ^ 2 ≤
      4 * max (((min (M i) 2 - p i) / τ) ^ 2 - R) 0 +
        4 * R * τ * (∑ j, (1 + ((min (M j) 2 - p j) / τ) ^ 2) +
          n * (1 + ((min (∑ j, M j) 2 - 1) / τ ^ 2) ^ 2)) +
        4 * τ ^ 2 * ((min (∑ j, M j) 2 - 1) / τ ^ 2) ^ 2 + 8 * ψS / τ ^ 2 := by
  set S := ∑ j, M j with hSdef
  have hS : 0 < S := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp at hsum
    · exact Finset.sum_pos (fun j _ ↦ hpos j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hMS : ∀ j, M j ≤ S := fun j ↦ Finset.single_le_sum (fun k _ ↦ (hpos k).le)
    (Finset.mem_univ j)
  have hp1 : ∀ j, p j ≤ 1 := fun j ↦ by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ ↦ hp0 k) (Finset.mem_univ j)
  have hτ2 : 0 < τ ^ 2 := by positivity
  set U := (min S 2 - 1) / τ ^ 2 with hU
  set Z : Fin n → ℝ := fun j ↦ (min (M j) 2 - p j) / τ with hZ
  set m := min (∑ j, |M j / S - p j|) 1 with hm
  have hm0 : 0 ≤ m := le_min (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) zero_le_one
  have hm1 : m ≤ 1 := min_le_right _ _
  have hA : 0 ≤ 4 * max (Z i ^ 2 - R) 0 := by positivity
  have hB : 0 ≤ 4 * R * τ * (∑ j, (1 + Z j ^ 2) + n * (1 + U ^ 2)) := by positivity
  have hC : 0 ≤ 4 * τ ^ 2 * U ^ 2 := by positivity
  have hD : 0 ≤ 8 * ψS / τ ^ 2 := by positivity
  show (M i - p i * S) ^ 2 / S * m / τ ^ 2 ≤ 4 * max (Z i ^ 2 - R) 0 +
    4 * R * τ * (∑ j, (1 + Z j ^ 2) + n * (1 + U ^ 2)) + 4 * τ ^ 2 * U ^ 2 + 8 * ψS / τ ^ 2
  have hsq : (M i - p i * S) ^ 2 / S ≤ S := by
    rw [div_le_iff₀ hS, ← sq]
    have := abs_sub_mul_le hS (hpos i).le (hMS i) (hp0 i) (hp1 i)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rcases le_or_gt S 2 with h | h
  · have hmin : ∀ j, min (M j) 2 = M j := fun j ↦ min_eq_left ((hMS j).trans h)
    have hZj : ∀ j, M j - p j = τ * Z j := fun j ↦ by
      simp only [hZ, hmin]
      field_simp
    have hUe : S - 1 = τ ^ 2 * U := by
      rw [hU, min_eq_left h]
      field_simp
    have hc : ∀ j, |M j / S - p j| ≤ τ * |Z j| + τ ^ 2 * |U| := by
      intro j
      have hq0 : 0 ≤ M j / S := div_nonneg (hpos j).le hS.le
      have hq1 : M j / S ≤ 1 := (div_le_one hS).2 (hMS j)
      have e : M j / S - p j = τ * Z j - M j / S * (τ ^ 2 * U) := by
        rw [← hZj, ← hUe]
        field_simp
        ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos hτ2, abs_of_nonneg hq0]
      have : M j / S * (τ ^ 2 * |U|) ≤ 1 * (τ ^ 2 * |U|) :=
        mul_le_mul_of_nonneg_right hq1 (by positivity)
      linarith
    have hmle : m ≤ ∑ j, (τ * |Z j| + τ ^ 2 * |U|) :=
      (min_le_left _ _).trans (Finset.sum_le_sum fun j _ ↦ hc j)
    have hsq2 : (M i - p i * S) ^ 2 / S ≤ 2 * (2 * τ ^ 2 * Z i ^ 2 + 2 * τ ^ 4 * U ^ 2) := by
      have e : (M i - p i * S) ^ 2 / S = S * (M i / S - p i) ^ 2 := by
        field_simp
      rw [e]
      have h1 : (M i / S - p i) ^ 2 ≤ (τ * |Z i| + τ ^ 2 * |U|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
      have h2 : (τ * |Z i| + τ ^ 2 * |U|) ^ 2 ≤ 2 * τ ^ 2 * Z i ^ 2 + 2 * τ ^ 4 * U ^ 2 := by
        have ea : (τ * |Z i|) ^ 2 = τ ^ 2 * Z i ^ 2 := by rw [mul_pow, sq_abs]
        have eb : (τ ^ 2 * |U|) ^ 2 = τ ^ 4 * U ^ 2 := by rw [mul_pow, sq_abs]; ring
        rw [add_sq]
        linarith [two_mul_le_add_sq (τ * |Z i|) (τ ^ 2 * |U|)]
      have h3 := mul_le_mul_of_nonneg_right h (sq_nonneg (M i / S - p i))
      linarith
    have hZR : Z i ^ 2 * m ≤ max (Z i ^ 2 - R) 0 + R * m := by
      have : Z i ^ 2 ≤ max (Z i ^ 2 - R) 0 + R := by linarith [le_max_left (Z i ^ 2 - R) 0]
      nlinarith [le_max_right (Z i ^ 2 - R) 0]
    have hsumZ : ∑ j, (τ * |Z j| + τ ^ 2 * |U|) ≤
        τ * (∑ j, (1 + Z j ^ 2) + n * (1 + U ^ 2)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_add]
      have k1 : ∑ j, |Z j| ≤ ∑ j, (1 + Z j ^ 2) := Finset.sum_le_sum fun j _ ↦ by
        nlinarith [sq_abs (Z j), abs_nonneg (Z j)]
      have k2 : τ ^ 2 * |U| ≤ τ * (1 + U ^ 2) := by
        have : |U| ≤ 1 + U ^ 2 := by nlinarith [sq_abs U, abs_nonneg U]
        have : τ ^ 2 ≤ τ := by nlinarith
        nlinarith [abs_nonneg U]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_le_mul_of_nonneg_left k1 hτ.le, mul_le_mul_of_nonneg_left k2 hn0]
    rw [div_le_iff₀ hτ2]
    set W := ∑ j, (1 + Z j ^ 2) + n * (1 + U ^ 2) with hW
    have t1 : (M i - p i * S) ^ 2 / S * m ≤ (4 * τ ^ 2 * Z i ^ 2 + 4 * τ ^ 4 * U ^ 2) * m := by
      have := mul_le_mul_of_nonneg_right hsq2 hm0
      linarith
    have t2 : (4 * τ ^ 2 * Z i ^ 2 + 4 * τ ^ 4 * U ^ 2) * m ≤
        4 * τ ^ 2 * (max (Z i ^ 2 - R) 0 + R * m) + 4 * τ ^ 4 * U ^ 2 := by
      calc (4 * τ ^ 2 * Z i ^ 2 + 4 * τ ^ 4 * U ^ 2) * m =
            4 * τ ^ 2 * (Z i ^ 2 * m) + 4 * τ ^ 4 * U ^ 2 * m := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hZR (by positivity))
            (mul_le_of_le_one_right (by positivity) hm1)
    have t3 : R * m ≤ R * (τ * W) := mul_le_mul_of_nonneg_left (hmle.trans hsumZ) hR
    calc (M i - p i * S) ^ 2 / S * m
        ≤ 4 * τ ^ 2 * (max (Z i ^ 2 - R) 0 + R * m) + 4 * τ ^ 4 * U ^ 2 := t1.trans t2
      _ ≤ 4 * τ ^ 2 * (max (Z i ^ 2 - R) 0 + R * (τ * W)) + 4 * τ ^ 4 * U ^ 2 :=
          add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right t3 _)
            (by positivity)) _
      _ = (4 * max (Z i ^ 2 - R) 0 + 4 * R * τ * W + 4 * τ ^ 2 * U ^ 2) * τ ^ 2 := by ring
      _ ≤ (4 * max (Z i ^ 2 - R) 0 + 4 * R * τ * W + 4 * τ ^ 2 * U ^ 2 +
            8 * ψS / τ ^ 2) * τ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hτ2.le
  · have hψ := hψ2 h.le
    have t : (M i - p i * S) ^ 2 / S * m / τ ^ 2 ≤ 8 * ψS / τ ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ hτ2.le
      have : (M i - p i * S) ^ 2 / S * m ≤ S * 1 :=
        mul_le_mul hsq hm1 hm0 hS.le
      linarith
    linarith

end B0142
