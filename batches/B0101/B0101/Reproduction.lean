module

public import B0101.Statements.Main
public import B0101.Dominance
public import B0101.Spacing
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

namespace B0101

open Complex Finset

noncomputable def gridSum (L a P : ℕ) (β : ℝ) : ℂ :=
  ∑ p ∈ range L ×ˢ range L, expTwoPiI (β * ((a + P * (p.1 + p.2) : ℕ) : ℝ))

theorem expTwoPiI_node (β : ℝ) (a P i j : ℕ) :
    expTwoPiI (β * ((a + P * (i + j) : ℕ) : ℝ)) =
      expTwoPiI (β * a) * (expTwoPiI (P * β) ^ i * expTwoPiI (P * β) ^ j) := by
  have h : β * ((a + P * (i + j) : ℕ) : ℝ) = β * a + (i * (P * β) + j * (P * β)) := by
    push_cast
    ring
  rw [h, expTwoPiI_add, expTwoPiI_add, expTwoPiI_nat_mul i ((P : ℝ) * β),
    expTwoPiI_nat_mul j ((P : ℝ) * β)]

theorem gridSum_eq (L a P : ℕ) (β : ℝ) :
    gridSum L a P β = expTwoPiI (β * a) * (∑ i ∈ range L, expTwoPiI (P * β) ^ i) ^ 2 := by
  rw [gridSum, sum_product, sq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => expTwoPiI_node β a P i j

theorem gridSum_zero (L a P : ℕ) : gridSum L a P 0 = (L : ℂ) ^ 2 := by
  simp [gridSum, expTwoPiI_zero, sq]

theorem norm_gridSum_le {L a P : ℕ} {β : ℝ} (h : P * β - round ((P : ℝ) * β) ≠ 0) :
    ‖gridSum L a P β‖ ≤ 1 / (4 * (P * β - round ((P : ℝ) * β)) ^ 2) := by
  rw [gridSum_eq, norm_mul, norm_expTwoPiI, one_mul, norm_pow]
  have h1 := norm_sum_expTwoPiI_le h L
  have h0 : 0 ≤ ‖∑ i ∈ range L, expTwoPiI (P * β) ^ i‖ := norm_nonneg _
  calc ‖∑ i ∈ range L, expTwoPiI (P * β) ^ i‖ ^ 2
      ≤ (1 / (2 * |P * β - round ((P : ℝ) * β)|)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 1 / (4 * (P * β - round ((P : ℝ) * β)) ^ 2) := by
      rw [div_pow, mul_pow, sq_abs]
      norm_num

theorem farey_separation {B P : ℕ} (hP : ∀ q ∈ Icc 1 B, Nat.Coprime P q) {θ φ : ℚ}
    (hθ : θ ∈ fareyFractions B) (hφ : φ ∈ fareyFractions B) (hne : θ ≠ φ) (z : ℤ) :
    1 ≤ (B : ℝ) ^ 2 * |(P : ℝ) * ((θ : ℝ) - φ) - z| := by
  obtain ⟨q, k, hq1, hqB, hk, rfl⟩ := mem_fareyFractions.1 hθ
  obtain ⟨q', k', hq1', hqB', hk', rfl⟩ := mem_fareyFractions.1 hφ
  have hs := separation (hP q (mem_Icc.2 ⟨hq1, hqB⟩)) (hP q' (mem_Icc.2 ⟨hq1', hqB'⟩))
    hq1 hq1' hk hk' hne
  have hr := round_le ((P : ℝ) * ((k : ℝ) / q - (k' : ℝ) / q')) z
  have hpos : (0 : ℝ) < ((q * q' : ℕ) : ℝ) := by
    have : 0 < q * q' := Nat.mul_pos hq1 hq1'
    exact_mod_cast this
  have hqq : ((q * q' : ℕ) : ℝ) ≤ (B : ℝ) ^ 2 := by
    have : q * q' ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul hqB hqB'
    exact_mod_cast this
  have h1 := (div_le_iff₀ hpos).1 hs
  have hcast : (((k : ℚ) / q : ℚ) : ℝ) - (((k' : ℚ) / q' : ℚ) : ℝ) =
      (k : ℝ) / q - (k' : ℝ) / q' := by
    push_cast
    ring
  rw [hcast]
  have h0 : 0 ≤ |(P : ℝ) * ((k : ℝ) / q - (k' : ℝ) / q') - z| := abs_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hr hpos.le, mul_le_mul_of_nonneg_left hqq h0]

theorem sum_norm_gridSum_le {B L a P : ℕ} (hP : ∀ q ∈ Icc 1 B, Nat.Coprime P q) {φ : ℚ}
    (hφ : φ ∈ fareyFractions B) :
    ∑ θ ∈ (fareyFractions B).erase φ, ‖gridSum L a P ((θ : ℝ) - φ)‖ ≤ (B : ℝ) ^ 4 := by
  set Z := (fareyFractions B).erase φ
  set b : ℚ → ℝ := fun θ => (P : ℝ) * ((θ : ℝ) - φ) - round ((P : ℝ) * ((θ : ℝ) - φ))
  have hmem : ∀ θ ∈ Z, θ ∈ fareyFractions B ∧ θ ≠ φ := fun θ hθ =>
    ⟨(mem_erase.1 hθ).2, (mem_erase.1 hθ).1⟩
  have h1 : ∀ θ ∈ Z, 1 ≤ (B : ℝ) ^ 2 * |b θ| := fun θ hθ =>
    farey_separation hP (hmem θ hθ).1 hφ (hmem θ hθ).2 _
  have h2 : ∀ θ ∈ Z, ∀ θ' ∈ Z, θ ≠ θ' → 1 ≤ (B : ℝ) ^ 2 * |b θ - b θ'| := by
    intro θ hθ θ' hθ' hne
    have e : b θ - b θ' = (P : ℝ) * ((θ : ℝ) - θ') -
        ((round ((P : ℝ) * ((θ : ℝ) - φ)) - round ((P : ℝ) * ((θ' : ℝ) - φ)) : ℤ) : ℝ) := by
      simp only [b]
      push_cast
      ring
    rw [e]
    exact farey_separation hP (hmem θ hθ).1 (hmem θ' hθ').1 hne _
  have hBpos : (0 : ℝ) < B := by
    obtain ⟨q, k, hq1, hqB, _, _⟩ := mem_fareyFractions.1 hφ
    have : 0 < B := by omega
    exact_mod_cast this
  have hB0 : (B : ℝ) ≠ 0 := hBpos.ne'
  have hB : (0 : ℝ) < (B : ℝ) ^ 2 := pow_pos hBpos 2
  have hb0 : ∀ θ ∈ Z, b θ ≠ 0 := by
    intro θ hθ h0
    have := h1 θ hθ
    rw [h0, abs_zero, mul_zero] at this
    linarith
  have hsum := sum_inv_sq_le_four Z b ((B : ℝ) ^ 2) hB h1 h2
  calc ∑ θ ∈ Z, ‖gridSum L a P ((θ : ℝ) - φ)‖ ≤ ∑ θ ∈ Z, 1 / (4 * b θ ^ 2) :=
        sum_le_sum fun θ hθ => norm_gridSum_le (hb0 θ hθ)
    _ = (B : ℝ) ^ 4 / 4 * ∑ θ ∈ Z, (((B : ℝ) ^ 2 * b θ) ^ 2)⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun θ hθ => ?_
        have := hb0 θ hθ
        field_simp
    _ ≤ (B : ℝ) ^ 4 / 4 * 4 := by gcongr
    _ = (B : ℝ) ^ 4 := by ring

theorem norm_sum_Ico_expTwoPiI_le {B : ℕ} {θ : ℚ} (hθ : θ ∈ fareyFractions B) (h0 : θ ≠ 0)
    (n N : ℕ) : ‖∑ x ∈ Ico n (n + N), expTwoPiI ((θ : ℝ) * x)‖ ≤ (B : ℝ) / 2 := by
  obtain ⟨q, k, hq1, hqB, hk, rfl⟩ := mem_fareyFractions.1 hθ
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hcast : (((k : ℚ) / q : ℚ) : ℝ) = (k : ℝ) / q := by push_cast; ring
  have hsep : 1 / (q : ℝ) ≤ |(k : ℝ) / q - round ((k : ℝ) / q)| := by
    refine one_div_le_abs_sub_round hq1 (m := k) ?_ ?_
    · rw [Int.cast_natCast]
      field_simp
    intro m hm
    have hk0 : (0 : ℝ) < k := by
      have : k ≠ 0 := by
        rintro rfl
        exact h0 (by simp)
      exact_mod_cast Nat.pos_of_ne_zero this
    have hkq : (k : ℝ) < q := by exact_mod_cast hk
    have hm1 : (0 : ℝ) < m := by rw [← hm]; positivity
    have hm2 : (m : ℝ) < 1 := by rw [← hm, div_lt_one hqR]; exact hkq
    have a1 : (0 : ℤ) < m := by exact_mod_cast hm1
    have a2 : m < (1 : ℤ) := by exact_mod_cast hm2
    omega
  have hpos : 0 < |(k : ℝ) / q - round ((k : ℝ) / q)| :=
    lt_of_lt_of_le (by positivity) hsep
  rw [hcast, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have e : ∀ i ∈ range N, expTwoPiI ((k : ℝ) / q * ((n + i : ℕ) : ℝ)) =
      expTwoPiI ((k : ℝ) / q * n) * expTwoPiI ((k : ℝ) / q) ^ i := by
    intro i _
    rw [← expTwoPiI_nat_mul, ← expTwoPiI_add]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl e, ← mul_sum, norm_mul, norm_expTwoPiI, one_mul]
  refine (norm_sum_expTwoPiI_le (abs_pos.1 hpos) N).trans ?_
  have hqB' : (q : ℝ) ≤ B := by exact_mod_cast hqB
  rw [div_le_div_iff₀ (mul_pos two_pos hpos) (by norm_num)]
  have := (div_le_iff₀ hqR).1 hsep
  nlinarith [mul_le_mul_of_nonneg_left hqB' (abs_nonneg ((k : ℝ) / q - round ((k : ℝ) / q)))]

theorem sum_expTwoPiI_modEq (q : ℕ) (hq : 0 < q) (x r : ℕ) :
    ∑ k ∈ range q, expTwoPiI ((k : ℝ) / q * x) * expTwoPiI (-((k : ℝ) / q * r)) =
      if x ≡ r [MOD q] then (q : ℂ) else 0 := by
  have h := sum_range_expTwoPiI_div q hq ((x : ℤ) - r)
  have e : ∀ k ∈ range q, expTwoPiI ((k : ℝ) / q * x) * expTwoPiI (-((k : ℝ) / q * r)) =
      expTwoPiI (k * ((((x : ℤ) - r : ℤ) : ℝ) / q)) := by
    intro k _
    rw [← expTwoPiI_add]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl e, h]
  have hiff : (q : ℤ) ∣ (x : ℤ) - r ↔ x ≡ r [MOD q] := by
    rw [Nat.modEq_iff_dvd, dvd_sub_comm]
  by_cases hc : x ≡ r [MOD q] <;> simp [hc, hiff]

theorem sum_ite_modEq_eq_card {ι : Type*} (S : Finset ι) (pt : ι → ℕ) (μ : ι → ℂ)
    (W : Finset ℕ) {q : ℕ} (hq : 0 < q) (r : ℕ)
    (h : ∀ k < q, ∑ i ∈ S, μ i * expTwoPiI ((k : ℝ) / q * pt i) =
      ∑ x ∈ W, expTwoPiI ((k : ℝ) / q * x)) :
    ∑ i ∈ S, (if pt i ≡ r [MOD q] then μ i else 0) = (#{x ∈ W | x ≡ r [MOD q]} : ℂ) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hind : ∀ x : ℕ, (if x ≡ r [MOD q] then (1 : ℂ) else 0) =
      ∑ k ∈ range q, expTwoPiI ((k : ℝ) / q * x) * (expTwoPiI (-((k : ℝ) / q * r)) / q) := by
    intro x
    simp_rw [← mul_div_assoc]
    rw [← sum_div, sum_expTwoPiI_modEq q hq x r]
    split_ifs
    · rw [div_self hqC]
    · rw [zero_div]
  calc ∑ i ∈ S, (if pt i ≡ r [MOD q] then μ i else 0)
      = ∑ i ∈ S, μ i * (if pt i ≡ r [MOD q] then (1 : ℂ) else 0) := by
        refine sum_congr rfl fun i _ => ?_
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]
    _ = ∑ k ∈ range q, (∑ i ∈ S, μ i * expTwoPiI ((k : ℝ) / q * pt i)) *
          (expTwoPiI (-((k : ℝ) / q * r)) / q) := by
        simp_rw [hind, mul_sum, sum_mul]
        rw [sum_comm]
        simp_rw [mul_assoc]
    _ = ∑ k ∈ range q, (∑ x ∈ W, expTwoPiI ((k : ℝ) / q * x)) *
          (expTwoPiI (-((k : ℝ) / q * r)) / q) := by
        refine sum_congr rfl fun k hk => ?_
        rw [h k (mem_range.1 hk)]
    _ = ∑ x ∈ W, (if x ≡ r [MOD q] then (1 : ℂ) else 0) := by
        simp_rw [hind, sum_mul]
        rw [sum_comm]
    _ = _ := by rw [sum_boole]

theorem sum_product_range_add {M : Type*} [AddCommMonoid M] (L : ℕ) (g : ℕ → M) :
    ∑ p ∈ range L ×ˢ range L, g (p.1 + p.2) =
      ∑ k ∈ range (2 * L - 1), #{p ∈ range L ×ˢ range L | p.1 + p.2 = k} • g k := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := range (2 * L - 1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [← sum_const]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
  · intro p hp
    simp only [mem_product, mem_range] at hp ⊢
    omega

theorem card_antidiagonal_le (L k : ℕ) : #{p ∈ range L ×ˢ range L | p.1 + p.2 = k} ≤ L := by
  calc #{p ∈ range L ×ˢ range L | p.1 + p.2 = k} ≤ #(range L) := by
        refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp p' hp' h => ?_)
        · simp only [mem_coe, mem_filter, mem_product, mem_range] at hp ⊢
          exact hp.1.1
        · simp only [mem_coe, mem_filter, mem_product, mem_range] at hp hp'
          exact Prod.ext h (by omega)
    _ = L := card_range L

theorem one_le_card_antidiagonal {L k : ℕ} (hk : k < 2 * L - 1) :
    1 ≤ #{p ∈ range L ×ˢ range L | p.1 + p.2 = k} := by
  refine card_pos.2 ?_
  by_cases h : k < L
  · exact ⟨(k, 0), by simp only [mem_filter, mem_product, mem_range]; omega⟩
  · exact ⟨(L - 1, k - (L - 1)), by simp only [mem_filter, mem_product, mem_range]; omega⟩

theorem sum_erase_subtype {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℝ) (j : s) :
    ∑ i ∈ (univ : Finset s).erase j, g i = ∑ θ ∈ s.erase j, g θ := by
  rw [sum_erase_eq_sub (mem_univ j), sum_erase_eq_sub j.2, sum_coe_sort s g]


theorem progression_reproduction : Statements.ProgressionReproduction := by
  intro B P N n a hB hP hN
  set L : ℕ := 2 * B ^ 2 with hL
  set s := fareyFractions B with hs
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hB0 : (B : ℝ) ≠ 0 := hBpos.ne'
  have hLR : (L : ℝ) = 2 * (B : ℝ) ^ 2 := by rw [hL]; push_cast; ring
  have hLpos : (0 : ℝ) < L := by rw [hLR]; exact mul_pos two_pos (pow_pos hBpos 2)
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  have hNR : 4 * (B : ℝ) ^ 3 ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by
    have := pow_pos hBpos 3
    linarith
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hc : (L : ℂ) ^ 2 * ((L : ℂ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hLC)
  have hn : (N : ℂ) * (N : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hNC
  have hzero : (0 : ℚ) ∈ s := zero_mem_fareyFractions hB
  let A : s → s → ℂ := fun θ φ => gridSum L a P ((θ.1 : ℝ) - φ.1) * ((L : ℂ) ^ 2)⁻¹
  let T : ℚ → ℂ := fun θ => ∑ x ∈ Ico n (n + N), expTwoPiI ((θ : ℝ) * x)
  let D' : ℚ → ℂ := fun θ =>
    T θ * (N : ℂ)⁻¹ - gridSum L a P (θ : ℝ) * ((L : ℂ) ^ 2)⁻¹
  have hdiag : ∀ θ, A θ θ = 1 := by
    intro θ
    simp only [A, sub_self, gridSum_zero]
    exact hc
  have hnormA : ∀ θ φ : s, ‖A θ φ‖ = ‖gridSum L a P ((θ.1 : ℝ) - φ.1)‖ / (L : ℝ) ^ 2 := by
    intro θ φ
    simp only [A, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, div_eq_mul_inv]
  have hBL : (B : ℝ) ^ 4 / (L : ℝ) ^ 2 = 1 / 4 := by
    rw [hLR]
    field_simp; ring
  have hoff : ∀ φ : s, ∑ θ ∈ univ.erase φ, ‖A θ φ‖ ≤ 1 / 4 := by
    intro φ
    simp_rw [hnormA]
    rw [sum_erase_subtype s (fun θ => ‖gridSum L a P ((θ : ℝ) - φ.1)‖ / (L : ℝ) ^ 2) φ,
      ← sum_div, ← hBL]
    exact div_le_div_of_nonneg_right (sum_norm_gridSum_le hP φ.2) (by positivity)
  have hD0 : D' 0 = 0 := by
    simp only [D', T, Rat.cast_zero, zero_mul, expTwoPiI_zero, sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one, gridSum_zero]
    rw [hn, hc, sub_self]
  have hDsum : ∑ θ ∈ s, ‖D' θ‖ ≤ 1 / 2 := by
    rw [← add_sum_erase s _ hzero, hD0, norm_zero, zero_add]
    have hterm : ∀ θ ∈ s.erase 0, ‖D' θ‖ ≤
        (B : ℝ) / (2 * N) + ‖gridSum L a P ((θ : ℝ) - ((0 : ℚ) : ℝ))‖ / (L : ℝ) ^ 2 := by
      intro θ hθ
      obtain ⟨h0, hθs⟩ := mem_erase.1 hθ
      have h1 : ‖T θ‖ ≤ (B : ℝ) / 2 := norm_sum_Ico_expTwoPiI_le hθs h0 n N
      have hT : ‖T θ‖ / N ≤ (B : ℝ) / (2 * N) := by
        rw [div_le_div_iff₀ hNpos (by linarith)]
        have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 2 * N)
        linarith
      simp only [D', Rat.cast_zero, sub_zero]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_natCast,
        Complex.norm_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv]
      linarith
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib]
    have hcard : (#(s.erase 0) : ℝ) ≤ (B : ℝ) ^ 2 := by
      have : #(s.erase 0) ≤ B ^ 2 := (card_erase_le).trans (card_fareyFractions_le B)
      exact_mod_cast this
    have e1 : ∑ θ ∈ s.erase 0, (B : ℝ) / (2 * N) ≤ 1 / 8 := by
      rw [sum_const, nsmul_eq_mul]
      calc (#(s.erase 0) : ℝ) * ((B : ℝ) / (2 * N)) ≤ (B : ℝ) ^ 2 * ((B : ℝ) / (2 * N)) := by
            gcongr
        _ ≤ 1 / 8 := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
            nlinarith
    have e2 : ∑ θ ∈ s.erase 0, ‖gridSum L a P ((θ : ℝ) - ((0 : ℚ) : ℝ))‖ / (L : ℝ) ^ 2 ≤
        1 / 4 := by
      rw [← sum_div, ← hBL]
      exact div_le_div_of_nonneg_right (sum_norm_gridSum_le hP hzero) (by positivity)
    linarith
  obtain ⟨f, hf, hfb⟩ := exists_solution_of_diag_dominant A (c := 1 / 4) (by norm_num) hdiag
    hoff (fun θ => D' θ.1)
  have hfsum : ∑ φ : s, ‖f φ‖ ≤ 2 / 3 := by
    have h2 : ∑ θ : s, ‖D' θ.1‖ ≤ 1 / 2 :=
      (sum_coe_sort s (fun θ => ‖D' θ‖)).trans_le hDsum
    have h3 := hfb.trans h2
    linarith
  let E : ℕ → ℂ := fun x => ∑ φ : s, expTwoPiI (-(φ.1 : ℝ) * x) * f φ
  have hE : ∀ x, ‖E x‖ ≤ 2 / 3 := by
    intro x
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_expTwoPiI, one_mul]
    exact hfsum
  have hid : ∀ θ : s, ∑ p ∈ range L ×ˢ range L,
      (1 + E (a + P * (p.1 + p.2))) * expTwoPiI ((θ.1 : ℝ) * ((a + P * (p.1 + p.2) : ℕ) : ℝ)) =
      (L : ℂ) ^ 2 * (T θ.1 * (N : ℂ)⁻¹) := by
    intro θ
    have e1 : ∀ x : ℕ, (1 + E x) * expTwoPiI ((θ.1 : ℝ) * x) =
        expTwoPiI ((θ.1 : ℝ) * x) + ∑ φ : s, f φ * expTwoPiI (((θ.1 : ℝ) - φ.1) * x) := by
      intro x
      simp only [E, add_mul, one_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun φ _ => ?_
      rw [mul_right_comm, ← expTwoPiI_add, mul_comm _ (f φ)]
      congr 2
      ring
    simp_rw [e1, sum_add_distrib]
    have e2 : ∑ p ∈ range L ×ˢ range L, ∑ φ : s,
        f φ * expTwoPiI (((θ.1 : ℝ) - φ.1) * ((a + P * (p.1 + p.2) : ℕ) : ℝ)) =
        ∑ φ : s, f φ * gridSum L a P ((θ.1 : ℝ) - φ.1) := by
      rw [sum_comm]
      refine sum_congr rfl fun φ _ => ?_
      rw [gridSum, mul_sum]
    have e3 : ∑ φ : s, f φ * gridSum L a P ((θ.1 : ℝ) - φ.1) = (L : ℂ) ^ 2 * D' θ.1 := by
      rw [← hf θ, mul_sum]
      refine sum_congr rfl fun φ _ => ?_
      simp only [A]
      linear_combination (-(f φ * gridSum L a P ((θ.1 : ℝ) - φ.1))) * hc
    have e4 : ∑ p ∈ range L ×ˢ range L,
        expTwoPiI ((θ.1 : ℝ) * ((a + P * (p.1 + p.2) : ℕ) : ℝ)) = gridSum L a P (θ.1 : ℝ) :=
      rfl
    rw [e2, e3, e4]
    simp only [D']
    linear_combination (-gridSum L a P (θ.1 : ℝ)) * hc
  have hcount : ∀ q ∈ Icc 1 B, ∀ r : ℕ,
      ∑ p ∈ range L ×ˢ range L, (if a + P * (p.1 + p.2) ≡ r [MOD q] then
        (((N : ℝ) / (L : ℝ) ^ 2 : ℝ) : ℂ) * (1 + E (a + P * (p.1 + p.2))) else 0) =
        (#{x ∈ Ico n (n + N) | x ≡ r [MOD q]} : ℂ) := by
    intro q hq r
    obtain ⟨hq1, hqB⟩ := mem_Icc.1 hq
    refine sum_ite_modEq_eq_card _ (fun p : ℕ × ℕ => a + P * (p.1 + p.2)) _ _ hq1 r
      fun k hk => ?_
    have hθ : ((k : ℚ) / q) ∈ s := mem_fareyFractions.2 ⟨q, k, hq1, hqB, hk, rfl⟩
    have h := hid ⟨_, hθ⟩
    have hcast : (((k : ℚ) / q : ℚ) : ℝ) = (k : ℝ) / q := by push_cast; ring
    simp only [T, hcast] at h
    calc ∑ p ∈ range L ×ˢ range L, (((N : ℝ) / (L : ℝ) ^ 2 : ℝ) : ℂ) *
          (1 + E (a + P * (p.1 + p.2))) * expTwoPiI ((k : ℝ) / q * ((a + P * (p.1 + p.2) : ℕ) : ℝ))
        = (((N : ℝ) / (L : ℝ) ^ 2 : ℝ) : ℂ) * ∑ p ∈ range L ×ˢ range L,
          (1 + E (a + P * (p.1 + p.2))) *
            expTwoPiI ((k : ℝ) / q * ((a + P * (p.1 + p.2) : ℕ) : ℝ)) := by
          rw [mul_sum]
          exact sum_congr rfl fun p _ => mul_assoc _ _ _
      _ = ∑ x ∈ Ico n (n + N), expTwoPiI ((k : ℝ) / q * x) := by
          rw [h]
          push_cast
          linear_combination ((∑ x ∈ Ico n (n + N), expTwoPiI ((k : ℝ) / q * x)) *
            ((L : ℂ) ^ 2 * ((L : ℂ) ^ 2)⁻¹)) * hn +
            (∑ x ∈ Ico n (n + N), expTwoPiI ((k : ℝ) / q * x)) * hc
  let m : ℕ → ℕ := fun k => #{p ∈ range L ×ˢ range L | p.1 + p.2 = k}
  have hc0 : 0 ≤ (N : ℝ) / (L : ℝ) ^ 2 := by positivity
  refine ⟨fun k => (m k : ℝ) * ((N : ℝ) / (L : ℝ) ^ 2 * (1 + (E (a + P * k)).re)),
    fun k hk => ?_, fun q hq r => ?_⟩
  · have hk' : k < 2 * L - 1 := by rw [hL]; omega
    have hm1 : (1 : ℝ) ≤ m k := by exact_mod_cast one_le_card_antidiagonal hk'
    have hmL : (m k : ℝ) ≤ L := by exact_mod_cast card_antidiagonal_le L k
    have hre := abs_re_le_norm (E (a + P * k))
    have hEk := hE (a + P * k)
    have hlo : 1 / 3 ≤ 1 + (E (a + P * k)).re := by
      have := neg_abs_le (E (a + P * k)).re
      linarith
    have hhi : 1 + (E (a + P * k)).re ≤ 5 / 3 := by
      have := le_abs_self (E (a + P * k)).re
      linarith
    constructor
    · calc (N : ℝ) / (12 * (B : ℝ) ^ 4) = 1 * ((N : ℝ) / (L : ℝ) ^ 2 * (1 / 3)) := by
            rw [hLR]
            ring
        _ ≤ (m k : ℝ) * ((N : ℝ) / (L : ℝ) ^ 2 * (1 + (E (a + P * k)).re)) :=
            mul_le_mul hm1 (mul_le_mul_of_nonneg_left hlo hc0) (by positivity) (by positivity)
    · calc (m k : ℝ) * ((N : ℝ) / (L : ℝ) ^ 2 * (1 + (E (a + P * k)).re))
          ≤ L * ((N : ℝ) / (L : ℝ) ^ 2 * (5 / 3)) :=
            mul_le_mul hmL (mul_le_mul_of_nonneg_left hhi hc0)
              (mul_nonneg hc0 (by linarith)) (by positivity)
        _ = 5 * (N : ℝ) / (6 * (B : ℝ) ^ 2) := by
            rw [hLR]
            field_simp; ring
  · have h := congrArg Complex.re (hcount q hq r)
    rw [Complex.re_sum, Complex.natCast_re] at h
    have e1 : ∀ p ∈ range L ×ˢ range L, (if a + P * (p.1 + p.2) ≡ r [MOD q] then
        (((N : ℝ) / (L : ℝ) ^ 2 : ℝ) : ℂ) * (1 + E (a + P * (p.1 + p.2))) else 0).re =
        (fun k => if a + P * k ≡ r [MOD q] then
          (N : ℝ) / (L : ℝ) ^ 2 * (1 + (E (a + P * k)).re) else 0) (p.1 + p.2) := by
      intro p _
      dsimp only
      split_ifs
      · rw [Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
      · exact Complex.zero_re
    rw [sum_congr rfl e1, sum_product_range_add L (fun k => if a + P * k ≡ r [MOD q] then
      (N : ℝ) / (L : ℝ) ^ 2 * (1 + (E (a + P * k)).re) else 0)] at h
    have hfin : 2 * L - 1 = 4 * B ^ 2 - 1 := by rw [hL]; ring_nf
    rw [hfin] at h
    rw [sum_filter, ← h]
    refine sum_congr rfl fun k _ => ?_
    simp only [m, nsmul_eq_mul]
    split_ifs
    · rfl
    · rw [mul_zero]

end B0101
