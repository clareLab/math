module

public import B0049.Median.Attain

@[expose] public section

namespace B0049

open Real Set

theorem blockSum_one_eq_card {k : ℕ} (β : Fin k → Fin 3) (j : Fin 3) :
    blockSum (fun _ ↦ (1 : ℝ)) β j = ((Finset.univ.filter fun i ↦ β i = j).card : ℝ) := by
  unfold blockSum
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem sum_card_filter {k : ℕ} (β : Fin k → Fin 3) :
    (Finset.univ.filter fun i ↦ β i = 0).card + (Finset.univ.filter fun i ↦ β i = 1).card +
      (Finset.univ.filter fun i ↦ β i = 2).card = k := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := β)
    (fun i _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at h
  exact h.symm

theorem orderedBlockValue_acute_eq {a b c : ℝ} (h : ¬ b ^ 2 + c ^ 2 ≤ a ^ 2) :
    orderedBlockValue a b c =
      2 * a * b * c / √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) := by
  unfold orderedBlockValue
  rw [ite_eq_right h]

theorem orderedBlockValue_odd {m : ℝ} (hm : 1 ≤ m) :
    orderedBlockValue m m 1 = m ^ 2 / √(m ^ 2 - 1 / 4) := by
  have h1 : ¬ (m ^ 2 + 1 ^ 2 ≤ m ^ 2) := by nlinarith
  rw [orderedBlockValue, ite_eq_right_of_eq_false _ _ (eq_false h1)]
  have h2 : (m + m + 1) * (-m + m + 1) * (m - m + 1) * (m + m - 1) = 2 ^ 2 * (m ^ 2 - 1 / 4) := by
    ring
  have h3 : 0 ≤ m ^ 2 - 1 / 4 := by nlinarith
  have h4 : 0 < √(m ^ 2 - 1 / 4) := Real.sqrt_pos.2 (by nlinarith)
  rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  field_simp

theorem lt_sq_div_sqrt {m : ℝ} (hm : 1 ≤ m) : m < m ^ 2 / √(m ^ 2 - 1 / 4) := by
  have h1 : 0 < √(m ^ 2 - 1 / 4) := Real.sqrt_pos.2 (by nlinarith)
  have h2 : √(m ^ 2 - 1 / 4) < m := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  rw [lt_div_iff₀ h1]
  nlinarith

theorem acute_le_odd {A B C m : ℝ} (hm : 1 ≤ m) (hC : 1 ≤ C) (hCB : C ≤ B) (hBA : B ≤ A)
    (hAm : A ≤ m) (hsum : A + B + C = 2 * m + 1) (hac : A ^ 2 < B ^ 2 + C ^ 2) :
    2 * A * B * C / √((A + B + C) * (-A + B + C) * (A - B + C) * (A + B - C)) ≤
      m ^ 2 / √(m ^ 2 - 1 / 4) := by
  obtain ⟨hDa, hDb, hDc, hπ⟩ := acute_arcsin (a := A) (b := B) (c := C) (by linarith)
    (by linarith) (by linarith) hac (by nlinarith) (by nlinarith)
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * A * B * C /
      √((A + B + C) * (-A + B + C) * (A - B + C) * (A + B - C)) := ⟨_, rfl⟩
  rw [← hD] at hDa hDb hDc hπ ⊢
  have hDm := lt_sq_div_sqrt hm
  have hmm : ¬ m ^ 2 + 1 ^ 2 ≤ m ^ 2 := by nlinarith
  have hDmeq : m ^ 2 / √(m ^ 2 - 1 / 4) = 2 * m * m * 1 /
      √((m + m + 1) * (-m + m + 1) * (m - m + 1) * (m + m - 1)) := by
    rw [← orderedBlockValue_odd hm, orderedBlockValue_acute_eq hmm]
  obtain ⟨-, -, -, hπm⟩ := acute_arcsin (a := m) (b := m) (c := 1) (by linarith)
    (by linarith) one_pos (by nlinarith) (by nlinarith) (by nlinarith)
  obtain ⟨Dm, hDmdef⟩ : ∃ Dm, Dm = m ^ 2 / √(m ^ 2 - 1 / 4) := ⟨_, rfl⟩
  rw [← hDmeq, ← hDmdef] at hπm
  rw [← hDmdef] at hDm ⊢
  have hDm0 : 0 < Dm := by linarith
  by_contra hgt
  push Not at hgt
  have hmDm : m / Dm ≤ 1 := by
    rw [div_le_one hDm0]
    exact hDm.le
  have hconv : ∀ t : ℝ, 1 ≤ t → t ≤ m →
      (m - 1) * arcsin (t / Dm) ≤ (m - t) * arcsin (1 / Dm) + (t - 1) * arcsin (m / Dm) := by
    intro t ht1 htm
    rcases hm.eq_or_lt with h1m | h1m
    · have : t = 1 := by linarith
      rw [this, ← h1m]
      simp
    have hmem1 : 1 / Dm ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hDm0]; linarith⟩
    have hmemm : m / Dm ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hDm0.le, hmDm⟩
    have hc := convexOn_arcsin.2 hmem1 hmemm (div_nonneg (by linarith : (0 : ℝ) ≤ m - t)
      (by linarith : (0 : ℝ) ≤ m - 1)) (div_nonneg (by linarith : (0 : ℝ) ≤ t - 1)
        (by linarith : (0 : ℝ) ≤ m - 1)) (by field_simp; ring)
    have e : ((m - t) / (m - 1)) • (1 / Dm) + ((t - 1) / (m - 1)) • (m / Dm) = t / Dm := by
      rw [smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [e, smul_eq_mul, smul_eq_mul] at hc
    have h2 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ m - 1)
    have e2 : (m - 1) * ((m - t) / (m - 1) * arcsin (1 / Dm) +
        (t - 1) / (m - 1) * arcsin (m / Dm)) =
        (m - t) * arcsin (1 / Dm) + (t - 1) * arcsin (m / Dm) := by
      field_simp
    linarith
  have hstrict : ∀ t : ℝ, 0 < t → t < D → t ≤ m → arcsin (t / D) < arcsin (t / Dm) := by
    intro t ht htD htm
    have hD0 : 0 < D := lt_trans ht htD
    refine arcsin_lt_arcsin (by linarith [div_pos ht hD0]) ?_ ?_
    · exact div_lt_div_of_pos_left ht hDm0 hgt
    · rw [div_le_one hDm0]
      linarith
  have hga := hconv A (by linarith) hAm
  have hgb := hconv B (by linarith) (by linarith)
  have hgc := hconv C hC (by linarith)
  have hsa := hstrict A (by linarith) hDa hAm
  have hsb := hstrict B (by linarith) hDb (by linarith)
  have hsc := hstrict C (by linarith) hDc (by linarith)
  rcases hm.eq_or_lt with h1m | h1m
  · subst h1m
    have hA1 : A = 1 := by linarith
    have hB1 : B = 1 := by linarith
    have hC1 : C = 1 := by linarith
    subst hA1 hB1 hC1
    linarith
  · have k1 : (A + B + C) * arcsin (1 / Dm) = (2 * m + 1) * arcsin (1 / Dm) := by rw [hsum]
    have k2 : (A + B + C) * arcsin (m / Dm) = (2 * m + 1) * arcsin (m / Dm) := by rw [hsum]
    have hsum3 : (m - 1) * (arcsin (A / Dm) + arcsin (B / Dm) + arcsin (C / Dm)) ≤
        (m - 1) * (arcsin (1 / Dm) + 2 * arcsin (m / Dm)) := by
      linarith
    have hsum4 : arcsin (A / Dm) + arcsin (B / Dm) + arcsin (C / Dm) ≤
        arcsin (1 / Dm) + 2 * arcsin (m / Dm) :=
      le_of_mul_le_mul_left hsum3 (by linarith)
    linarith

theorem blockValue_le_odd (m : ℕ) (hm : 1 ≤ m) (β : Fin (2 * m + 1) → Fin 3) :
    blockValue (fun _ ↦ (1 : ℝ)) β ≤ (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) := by
  obtain ⟨σ, hv, h01, h12⟩ := blockValue_eq (fun _ ↦ (1 : ℝ)) β
  rw [hv]
  have hcast : ∀ j, blockSum (fun _ ↦ (1 : ℝ)) β j =
      ((Finset.univ.filter fun i ↦ β i = j).card : ℝ) := fun j ↦ blockSum_one_eq_card β j
  simp only [hcast] at h01 h12 ⊢
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℕ, n = fun j ↦ (Finset.univ.filter fun i ↦ β i = j).card :=
    ⟨_, rfl⟩
  have hn' : ∀ j, (Finset.univ.filter fun i ↦ β i = j).card = n j := fun j ↦ by rw [hn]
  simp only [hn'] at h01 h12 ⊢
  have hsumn : n 0 + n 1 + n 2 = 2 * m + 1 := by
    have := sum_card_filter β
    simp only [hn'] at this
    exact this
  have hsumσ : n (σ 0) + n (σ 1) + n (σ 2) = 2 * m + 1 := by
    have := sum_perm_three σ n
    omega
  have hle01 : n (σ 0) ≤ n (σ 1) := by exact_mod_cast h01
  have hle12 : n (σ 1) ≤ n (σ 2) := by exact_mod_cast h12
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hDm := lt_sq_div_sqrt hmR
  by_cases hcase : ((n (σ 1) : ℕ) : ℝ) ^ 2 + ((n (σ 0) : ℕ) : ℝ) ^ 2 ≤ ((n (σ 2) : ℕ) : ℝ) ^ 2
  · unfold orderedBlockValue
    rw [ite_eq_left hcase]
    have hmin : min (n (σ 2)) (n (σ 1) + n (σ 0)) ≤ m := by omega
    have h3 : (min ((n (σ 2) : ℕ) : ℝ) (((n (σ 1) : ℕ) : ℝ) + ((n (σ 0) : ℕ) : ℝ))) ≤ m := by
      exact_mod_cast hmin
    linarith
  · rw [orderedBlockValue_acute_eq hcase]
    push Not at hcase
    have hA : n (σ 2) ≤ m := by
      by_contra hA
      push Not at hA
      have hBC : n (σ 1) + n (σ 0) ≤ m := by omega
      have h1 : ((n (σ 1) : ℕ) : ℝ) + ((n (σ 0) : ℕ) : ℝ) ≤ m := by exact_mod_cast hBC
      have h2 : (m : ℝ) + 1 ≤ ((n (σ 2) : ℕ) : ℝ) := by exact_mod_cast hA
      nlinarith [Nat.cast_nonneg (α := ℝ) (n (σ 1)), Nat.cast_nonneg (α := ℝ) (n (σ 0))]
    have hC : 1 ≤ n (σ 0) := by
      by_contra hC
      push Not at hC
      have hC0 : n (σ 0) = 0 := by omega
      rw [hC0] at hcase
      have : ((n (σ 1) : ℕ) : ℝ) ≤ ((n (σ 2) : ℕ) : ℝ) := by exact_mod_cast hle12
      push_cast at hcase
      nlinarith [Nat.cast_nonneg (α := ℝ) (n (σ 1))]
    have hsumR : ((n (σ 2) : ℕ) : ℝ) + ((n (σ 1) : ℕ) : ℝ) + ((n (σ 0) : ℕ) : ℝ) =
        2 * m + 1 := by
      have : n (σ 2) + n (σ 1) + n (σ 0) = 2 * m + 1 := by omega
      exact_mod_cast this
    exact acute_le_odd hmR (by exact_mod_cast hC) (by exact_mod_cast hle01)
      (by exact_mod_cast hle12) (by exact_mod_cast hA) hsumR hcase

theorem oddSplit_iff (m : ℕ) (i : Fin (2 * m + 1)) :
    (oddSplit m i = 0 ↔ (i : ℕ) < m) ∧ (oddSplit m i = 1 ↔ m ≤ i ∧ (i : ℕ) < 2 * m) ∧
      (oddSplit m i = 2 ↔ 2 * m ≤ i) := by
  unfold oddSplit
  split_ifs with h1 h2 <;> simp <;> omega

theorem blockValue_oddSplit (m : ℕ) (hm : 1 ≤ m) :
    blockValue (fun _ ↦ (1 : ℝ)) (oddSplit m) = (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) := by
  have hcard : ∀ (p : ℕ → Prop) [DecidablePred p],
      ((Finset.univ.filter fun i : Fin (2 * m + 1) ↦ p i).card : ℝ) =
        ((Finset.range (2 * m + 1)).filter p).card := by
    intro p _
    congr 1
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.2, hj⟩
    · rintro ⟨hi, hp⟩
      exact ⟨⟨i, hi⟩, hp, rfl⟩
  have h0 : blockSum (fun _ ↦ (1 : ℝ)) (oddSplit m) 0 = m := by
    rw [blockSum_one_eq_card]
    have e : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ oddSplit m i = 0) =
        Finset.univ.filter fun i : Fin (2 * m + 1) ↦ (i : ℕ) < m := by
      ext i
      simp [(oddSplit_iff m i).1]
    rw [e, hcard (fun i ↦ i < m)]
    have e2 : (Finset.range (2 * m + 1)).filter (fun i ↦ i < m) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e2, Finset.card_range]
  have h1 : blockSum (fun _ ↦ (1 : ℝ)) (oddSplit m) 1 = m := by
    rw [blockSum_one_eq_card]
    have e : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ oddSplit m i = 1) =
        Finset.univ.filter fun i : Fin (2 * m + 1) ↦ m ≤ (i : ℕ) ∧ (i : ℕ) < 2 * m := by
      ext i
      simp [(oddSplit_iff m i).2.1]
    rw [e, hcard (fun i ↦ m ≤ i ∧ i < 2 * m)]
    have e2 : (Finset.range (2 * m + 1)).filter (fun i ↦ m ≤ i ∧ i < 2 * m) =
        Finset.Ico m (2 * m) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [e2, Nat.card_Ico]
    push_cast [show 2 * m - m = m by omega]
    ring
  have h2 : blockSum (fun _ ↦ (1 : ℝ)) (oddSplit m) 2 = 1 := by
    rw [blockSum_one_eq_card]
    have e : (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ oddSplit m i = 2) =
        Finset.univ.filter fun i : Fin (2 * m + 1) ↦ 2 * m ≤ (i : ℕ) := by
      ext i
      simp [(oddSplit_iff m i).2.2]
    rw [e, hcard (fun i ↦ 2 * m ≤ i)]
    have e2 : (Finset.range (2 * m + 1)).filter (fun i ↦ 2 * m ≤ i) = {2 * m} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [e2, Finset.card_singleton, Nat.cast_one]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [blockValue_def]
  rw [h0, h1, h2, max_eq_left hmR, max_self, min_eq_right hmR, min_eq_right hmR,
    show (m : ℝ) + m + 1 - m - 1 = m by ring]
  exact orderedBlockValue_odd hmR

theorem bestBlockValue_odd_eq (m : ℕ) (hm : 1 ≤ m) :
    bestBlockValue (fun _ : Fin (2 * m + 1) ↦ (1 : ℝ)) =
      (m : ℝ) ^ 2 / √((m : ℝ) ^ 2 - 1 / 4) := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun β _ ↦ blockValue_le_odd m hm β
  · rw [← blockValue_oddSplit m hm]
    exact Finset.le_sup' _ (Finset.mem_univ _)

end B0049
