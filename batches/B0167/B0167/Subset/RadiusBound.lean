module

public import B0167.Subset.LocalAverage

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ} {v : Fin n → Pt n}

theorem card_not_first_le {S S' : Finset (Fin n)} (hS' : S' ⊆ S) (hne : S'.Nonempty) :
    ((univ.filter fun ρ : Equiv.Perm (Fin n) => ¬ ∃ y ∈ S', IsFirst ρ S y).card : ℝ) ≤
      Fintype.card (Equiv.Perm (Fin n)) * (log S.card - log S'.card) := by
  have hSne : S.Nonempty := hne.mono hS'
  have hc := card_exists_isFirst_mem hS' hSne
  have hsum := Finset.card_filter_add_card_filter_not (s := univ)
    (fun ρ : Equiv.Perm (Fin n) => ∃ y ∈ S', IsFirst ρ S y)
  rw [Finset.card_univ] at hsum
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hS'0 : (0 : ℝ) < S'.card := by exact_mod_cast hne.card_pos
  set N := ((Fintype.card (Equiv.Perm (Fin n))) : ℝ) with hN
  have hsum' : ((univ.filter fun ρ : Equiv.Perm (Fin n) => ∃ y ∈ S', IsFirst ρ S y).card : ℝ) +
      ((univ.filter fun ρ : Equiv.Perm (Fin n) => ¬ ∃ y ∈ S', IsFirst ρ S y).card : ℝ) = N := by
    rw [hN]
    exact_mod_cast hsum
  have hP : ((univ.filter fun ρ : Equiv.Perm (Fin n) => ∃ y ∈ S', IsFirst ρ S y).card : ℝ) =
      S'.card * N / S.card := by
    rw [eq_div_iff hS0.ne', mul_comm]
    exact hc
  have hlog : 1 - (S'.card : ℝ) / S.card ≤ log S.card - log S'.card := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hS0 hS'0)
    rw [inv_div, Real.log_div hS0.ne' hS'0.ne'] at h
    exact h
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have e : ((univ.filter fun ρ : Equiv.Perm (Fin n) => ¬ ∃ y ∈ S', IsFirst ρ S y).card : ℝ) =
      N * (1 - (S'.card : ℝ) / S.card) := by
    rw [mul_sub, mul_one, mul_div_assoc', mul_comm N]
    linarith
  rw [e]
  exact mul_le_mul_of_nonneg_left hlog hN0

theorem sum_card_not_padded_le {K : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ n) (hn : 0 < n) {x : Fin n}
    (hx : 0 < radius v K x) {a : ℝ} (ha : 0 < a) (G : ℕ) (hG : 4 * a * G ≤ 1 / 8) :
    ∑ i ∈ range G, ((univ.filter fun ρ : Equiv.Perm (Fin n) =>
        ¬ ∃ y ∈ nearCentres v K x (1 / 8 + 4 * a * i),
          IsFirst ρ (nearCentres v K x (1 / 8 + 4 * a * (i + 1 : ℕ))) y).card : ℝ) ≤
      Fintype.card (Equiv.Perm (Fin n)) * log K := by
  set f : ℕ → ℝ := fun i => log (nearCentres v K x (1 / 8 + 4 * a * i)).card with hf
  have hne : ∀ i : ℕ, (nearCentres v K x (1 / 8 + 4 * a * i)).Nonempty := fun i =>
    ⟨x, self_mem_nearCentres hx (by positivity)⟩
  have hstep : ∀ i ∈ range G, ((univ.filter fun ρ : Equiv.Perm (Fin n) =>
      ¬ ∃ y ∈ nearCentres v K x (1 / 8 + 4 * a * i),
        IsFirst ρ (nearCentres v K x (1 / 8 + 4 * a * (i + 1 : ℕ))) y).card : ℝ) ≤
      Fintype.card (Equiv.Perm (Fin n)) * (f (i + 1) - f i) := fun i _ => by
    refine card_not_first_le (nearCentres_mono ?_) (hne i)
    push_cast
    nlinarith
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub f G]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h0 : 0 ≤ f 0 := by
    simp only [hf]
    exact Real.log_nonneg (by exact_mod_cast (hne 0).card_pos)
  have hG' : f G ≤ log K := by
    simp only [hf]
    have hcard := card_nearCentres_le (v := v) hK1 hK hn x (s := 1 / 8 + 4 * a * G)
      (by positivity) (by linarith)
    refine Real.log_le_log (by exact_mod_cast (hne G).card_pos) ?_
    have : ((nearCentres v K x (1 / 8 + 4 * a * G)).card : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rw [Nat.cast_sub hK1] at this
    push_cast at this
    linarith
  linarith

theorem sum_sq_cellDist_ge {K : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ n) (hn : 0 < n) {z : Fin n}
    (hz : 0 < radius v K z) {a : ℝ} (ha : 0 < a) {i : ℕ} (hi : 4 * a * (i + 1 : ℕ) ≤ 1 / 8)
    {ρ : Equiv.Perm (Fin n)}
    (hP : ∃ y ∈ nearCentres v K z (1 / 8 + 4 * a * i),
      IsFirst ρ (nearCentres v K z (1 / 8 + 4 * a * (i + 1 : ℕ))) y) :
    (a * radius v K z) ^ 2 ≤
      ∑ y, cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y) z ^ 2 := by
  obtain ⟨y, hy, hfirst⟩ := hP
  have hi' : 4 * a * (i : ℝ) + 4 * a ≤ 1 / 8 := by push_cast at hi; linarith
  have hai : 0 ≤ 4 * a * (i : ℝ) := by positivity
  have hβ0 : 2 * a ≤ 1 / 8 + 2 * a + 4 * a * i := by linarith
  have hβ : 1 / 8 + 2 * a + 4 * a * i + 2 * a ≤ 1 / 4 := by linarith
  have hy' : y ∈ nearCentres v K z (1 / 8 + 2 * a + 4 * a * i - 2 * a) := by
    convert hy using 2
    ring
  have hfirst' : IsFirst ρ (nearCentres v K z (1 / 8 + 2 * a + 4 * a * i + 2 * a)) y := by
    convert hfirst using 2
    push_cast
    ring
  have hpad := padded_of_isFirst (v := v) hK1 hK hn hz ha hβ0 hβ hy' hfirst'
  have hge := cellDist_ge_of_padded (v := v) hK1 (by omega) (by linarith) hpad
  have h0 : 0 ≤ a * radius v K z := mul_nonneg ha.le (radius_nonneg K z)
  calc (a * radius v K z) ^ 2 ≤ cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y) z ^ 2 :=
        pow_le_pow_left₀ h0 hge 2
    _ ≤ ∑ y, cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y) z ^ 2 :=
        Finset.single_le_sum (f := fun y => cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y)
          z ^ 2) (fun _ _ => sq_nonneg _) (mem_univ y)

theorem radius_sq_bound {K : ℕ} (hK2 : 2 ≤ K) (hKn : 2 * K ≤ n) {M H : ℝ} (hM1 : 1 ≤ M)
    (hMn : M ≤ n) (hH : IsTruncatedBound M v H) :
    (1 + log M) * ((n : ℝ)⁻¹ * ∑ x, radius v K x ^ 2) ≤
      1638400 * log (2 * K) ^ 2 * H := by
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK1 : 1 ≤ K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  set L := log (2 * (K : ℝ)) with hLdef
  have hl2 := Real.log_two_gt_d9
  have hlK : log 2 ≤ log (K : ℝ) := Real.log_le_log two_pos hKr
  have hL : L = log 2 + log K := by
    rw [hLdef, Real.log_mul two_ne_zero (by positivity)]
  have hL1 : 1.38 < L := by linarith
  have hH41 := sum_sq_sub_le_of_isTruncatedBound (v := v) hM1 hn hH
  have hH0 : 0 ≤ H := le_trans (div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) hH41
  have hS0 : 0 ≤ ∑ x, radius v K x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlM : 0 ≤ log M := Real.log_nonneg hM1
  by_cases hsq : K ^ 2 ≤ n
  · classical
    have hLpos : 0 < L := by linarith
    set a : ℝ := 1 / (64 * L) with ha
    have ha0 : 0 < a := div_pos one_pos (by linarith)
    set G : ℕ := ⌊2 * L⌋₊ with hGdef
    have hGle : (G : ℝ) ≤ 2 * L := Nat.floor_le (by linarith)
    have hGgt : 2 * L < G + 1 := Nat.lt_floor_add_one (2 * L)
    have haL : a * L = 1 / 64 := by
      rw [ha]
      field_simp
    have h4aG : 4 * a * G ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hGle (by linarith : (0 : ℝ) ≤ 4 * a)
      nlinarith
    have hGpos : (0 : ℝ) < G := by linarith
    have hGlog : log K ≤ (G : ℝ) / 2 := by linarith
    set N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) with hN
    have hN0 : 0 < N := by
      rw [hN]
      exact_mod_cast Fintype.card_pos
    have hiG : ∀ i ∈ range G, 4 * a * (i + 1 : ℕ) ≤ 1 / 8 := fun i hi => by
      have : ((i + 1 : ℕ) : ℝ) ≤ G := by exact_mod_cast (Finset.mem_range.1 hi)
      nlinarith
    have hβ1 : ∀ i ∈ range G, 1 / 8 + 2 * a + 4 * a * i ≤ 1 := fun i hi => by
      have h := hiG i hi
      push_cast at h
      nlinarith
    have hreal : ∀ i ∈ range G, ∀ ρ : Equiv.Perm (Fin n),
        (1 + log M) / 200 * ((n : ℝ)⁻¹ *
          ∑ y, ∑ z, cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y) z ^ 2) ≤ H :=
      fun i hi ρ => truncatedBound_cells hK2 hKn hsq hM1 hMn hH (hβ1 i hi) ρ
    have hup : ∑ i ∈ range G, ∑ ρ : Equiv.Perm (Fin n), (1 + log M) / 200 * ((n : ℝ)⁻¹ *
        ∑ y, ∑ z, cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y) z ^ 2) ≤ G * N * H := by
      calc _ ≤ ∑ i ∈ range G, ∑ ρ : Equiv.Perm (Fin n), H :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun ρ _ => hreal i hi ρ
        _ = G * N * H := by
            rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, hN]
            simp only [nsmul_eq_mul]
            ring
    have key : ∀ z, (a * radius v K z) ^ 2 * ((G : ℝ) * N / 2) ≤
        ∑ i ∈ range G, ∑ ρ : Equiv.Perm (Fin n),
          ∑ y, cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y) z ^ 2 := by
      intro z
      rcases (radius_nonneg (v := v) K z).eq_or_lt with h0 | hz
      · rw [← h0, mul_zero, zero_pow two_ne_zero, zero_mul]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _
      set P : ℕ → Equiv.Perm (Fin n) → Prop := fun i ρ =>
        ∃ y ∈ nearCentres v K z (1 / 8 + 4 * a * i),
          IsFirst ρ (nearCentres v K z (1 / 8 + 4 * a * (i + 1 : ℕ))) y with hPdef
      set c := (a * radius v K z) ^ 2 with hc
      have hc0 : 0 ≤ c := sq_nonneg _
      have hpt : ∀ i ∈ range G, ∀ ρ : Equiv.Perm (Fin n), (if P i ρ then c else 0) ≤
          ∑ y, cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y) z ^ 2 := fun i hi ρ => by
        split_ifs with hP
        · exact sum_sq_cellDist_ge hK1 (by omega) hn hz ha0 (hiG i hi) hP
        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine le_trans ?_ (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun ρ (_ : ρ ∈ univ) =>
        hpt i hi ρ)
      have e : ∀ i, ∑ ρ : Equiv.Perm (Fin n), (if P i ρ then c else 0) =
          (N - ((univ.filter fun ρ => ¬ P i ρ).card : ℝ)) * c := fun i => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hsplit := Finset.card_filter_add_card_filter_not (s := univ) (P i)
        rw [Finset.card_univ] at hsplit
        have : ((univ.filter fun ρ => P i ρ).card : ℝ) + (univ.filter fun ρ => ¬ P i ρ).card =
            N := by
          rw [hN]
          exact_mod_cast hsplit
        congr 1
        linarith
      rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnp := sum_card_not_padded_le (v := v) hK1 (by omega) hn hz ha0 G h4aG
      rw [← hN] at hnp
      have h1 : (G : ℝ) * N / 2 ≤ G * N - ∑ i ∈ range G,
          ((univ.filter fun ρ => ¬ P i ρ).card : ℝ) := by
        have h2 : N * log K ≤ N * ((G : ℝ) / 2) := mul_le_mul_of_nonneg_left hGlog hN0.le
        linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h1 hc0
    have hlow := Finset.sum_le_sum fun z (_ : z ∈ univ) => key z
    have hswap : ∑ z, ∑ i ∈ range G, ∑ ρ : Equiv.Perm (Fin n),
        ∑ y, cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y) z ^ 2 =
        ∑ i ∈ range G, ∑ ρ : Equiv.Perm (Fin n),
          ∑ y, ∑ z, cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y) z ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
    rw [hswap] at hlow
    have e2 : ∑ i ∈ range G, ∑ ρ : Equiv.Perm (Fin n), (1 + log M) / 200 * ((n : ℝ)⁻¹ *
        ∑ y, ∑ z, cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y) z ^ 2) =
        (1 + log M) / 200 * (n : ℝ)⁻¹ * ∑ i ∈ range G, ∑ ρ : Equiv.Perm (Fin n),
          ∑ y, ∑ z, cellDist v (cell v K (1 / 8 + 2 * a + 4 * a * i) ρ y) z ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      ring
    rw [e2] at hup
    have hc1 : 0 ≤ (1 + log M) / 200 * (n : ℝ)⁻¹ := by positivity
    have h3 := mul_le_mul_of_nonneg_left hlow hc1
    have e3 : ∑ z, (a * radius v K z) ^ 2 * ((G : ℝ) * N / 2) =
        a ^ 2 * ((G : ℝ) * N / 2) * ∑ z, radius v K z ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e3] at h3
    have h4 := h3.trans hup
    have ha2 : a ^ 2 * (4096 * L ^ 2) = 1 := by
      have : a ^ 2 * (4096 * L ^ 2) = 4096 * (a * L) ^ 2 := by ring
      rw [this, haL]
      norm_num
    have hGN : 0 < (G : ℝ) * N := mul_pos hGpos hN0
    have h5 : (1 + log M) * ((n : ℝ)⁻¹ * ∑ x, radius v K x ^ 2) * ((G : ℝ) * N) ≤
        1638400 * L ^ 2 * H * ((G : ℝ) * N) := by
      have e4 : (1 + log M) * ((n : ℝ)⁻¹ * ∑ x, radius v K x ^ 2) * ((G : ℝ) * N) =
          400 * (4096 * L ^ 2) * ((1 + log M) / 200 * (n : ℝ)⁻¹ *
            (a ^ 2 * ((G : ℝ) * N / 2) * ∑ z, radius v K z ^ 2)) := by
        have : a ^ 2 = 1 / (4096 * L ^ 2) := by
          field_simp
          linarith [ha2]
        rw [this]
        field_simp
        ring
      rw [e4]
      have h6 : 0 ≤ 400 * (4096 * L ^ 2) := by positivity
      calc 400 * (4096 * L ^ 2) * ((1 + log M) / 200 * (n : ℝ)⁻¹ *
            (a ^ 2 * ((G : ℝ) * N / 2) * ∑ z, radius v K z ^ 2))
          ≤ 400 * (4096 * L ^ 2) * (G * N * H) := mul_le_mul_of_nonneg_left h4 h6
        _ = 1638400 * L ^ 2 * H * ((G : ℝ) * N) := by ring
    exact le_of_mul_le_mul_right h5 hGN
  · push Not at hsq
    have hrow : ∀ x, (n : ℝ) / 2 * radius v K x ^ 2 ≤ ∑ y, ‖v x - v y‖ ^ 2 := fun x => by
      have hlt := card_lt_radius_le (v := v) hK1 x
      set T := univ.filter fun y => radius v K x ≤ ‖v x - v y‖ with hT
      have hsplit := Finset.card_filter_add_card_filter_not (s := univ)
        (fun y => ‖v x - v y‖ < radius v K x)
      rw [Finset.card_univ, Fintype.card_fin] at hsplit
      have hTc : (univ.filter fun y => ¬ ‖v x - v y‖ < radius v K x) = T := by
        ext y
        simp [hT]
      rw [hTc] at hsplit
      have hTn : (n : ℝ) / 2 ≤ T.card := by
        have h1 : n ≤ 2 * T.card := by omega
        have h2 : (n : ℝ) ≤ 2 * T.card := by exact_mod_cast h1
        linarith
      calc (n : ℝ) / 2 * radius v K x ^ 2 ≤ T.card * radius v K x ^ 2 :=
            mul_le_mul_of_nonneg_right hTn (sq_nonneg _)
        _ = ∑ y ∈ T, radius v K x ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ T, ‖v x - v y‖ ^ 2 := Finset.sum_le_sum fun y hy =>
            pow_le_pow_left₀ (radius_nonneg K x) (mem_filter.1 hy).2 2
        _ ≤ ∑ y, ‖v x - v y‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ univ) => hrow x
    rw [← Finset.mul_sum] at hsum
    have hr4 : (n : ℝ)⁻¹ * ∑ x, radius v K x ^ 2 ≤ 4 * H := by
      rw [div_le_iff₀ (by positivity)] at hH41
      have : (n : ℝ) / 2 * ∑ x, radius v K x ^ 2 ≤ H * (2 * (n : ℝ) ^ 2) := hsum.trans hH41
      rw [inv_mul_le_iff₀ hn0]
      nlinarith
    have hlogn : log M ≤ 2 * log K := by
      have h1 : M ≤ (K : ℝ) ^ 2 := hMn.trans (by exact_mod_cast hsq.le)
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith
    have hL2 : 1 + log M ≤ 2 * L ^ 2 := by nlinarith
    have hX0 : 0 ≤ (n : ℝ)⁻¹ * ∑ x, radius v K x ^ 2 := mul_nonneg (inv_nonneg.2 hn0.le) hS0
    calc (1 + log M) * ((n : ℝ)⁻¹ * ∑ x, radius v K x ^ 2)
        ≤ 2 * L ^ 2 * (4 * H) := mul_le_mul hL2 hr4 hX0 (by positivity)
      _ ≤ 1638400 * L ^ 2 * H := by nlinarith [sq_nonneg L]

end

end B0167
