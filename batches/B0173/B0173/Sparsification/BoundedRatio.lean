module

public import B0173.Sparsification.WeightSum
public import B0173.Graph.ExpanderDecomposition

@[expose] public section

namespace B0173

open Finset Matrix

noncomputable section

variable {n : ℕ}

def levelBase (K : ℝ) (n : ℕ) : ℕ := ⌈65536 * K ^ 2⌉₊ * (2 * n) ^ 4

def blockLevel (K : ℝ) (m n : ℕ) : ℕ :=
  2 * (Nat.log 2 (levelBase K n) + 1 + (Nat.log 2 (2 * m) + 2))

theorem succ_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    omega

theorem natLog_le_log_div {N : ℕ} (hN : N ≠ 0) :
    (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN
  have h2 : ((2 : ℝ)) ^ Nat.log 2 N ≤ N := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  rw [le_div_iff₀ hl2]
  exact h3

theorem one_le_log_two_mul (hn : 2 ≤ n) : 1 ≤ Real.log (2 * n) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  linarith

theorem blockLevel_spec {K : ℝ} (hK : 1 ≤ K) (m : ℕ) (hn : 2 ≤ n) :
    1 ≤ blockLevel K m n ∧ n + 1 ≤ 2 ^ blockLevel K m n ∧
      2 * m * blockLevel K m n ≤ 2 ^ blockLevel K m n ∧
      65536 * K ^ 2 * n * Real.log (2 * n) ^ 3 < 2 ^ blockLevel K m n ∧
      (blockLevel K m n : ℝ) ≤ levelConstant K m * Real.log (2 * n) := by
  set A := ⌈65536 * K ^ 2⌉₊ with hA
  have hA1 : 1 ≤ A := Nat.one_le_ceil_iff.2 (by positivity)
  set N₀ := levelBase K n with hN₀
  set p := Nat.log 2 N₀ + 1 with hp
  set q := Nat.log 2 (2 * m) + 2 with hq
  have hΛ : blockLevel K m n = 2 * (p + q) := rfl
  have hN₀p : N₀ < 2 ^ p := Nat.lt_pow_succ_log_self (by norm_num) N₀
  have h2P : 2 ^ (2 * (p + q)) = 2 ^ (p + q) * 2 ^ (p + q) := by rw [two_mul, pow_add]
  have hpP : 2 ^ p ≤ 2 ^ (p + q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP1 : 1 ≤ 2 ^ (p + q) := Nat.one_le_two_pow
  have hn4 : n + 1 ≤ N₀ := by
    have : 2 * n ≤ (2 * n) ^ 4 := Nat.le_self_pow (by norm_num) _
    have : (2 * n) ^ 4 ≤ N₀ := by
      rw [hN₀, levelBase]
      exact Nat.le_mul_of_pos_left _ hA1
    omega
  have hL := log_two_mul_pos hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [hΛ, h2P]
    calc n + 1 ≤ N₀ := hn4
      _ ≤ 2 ^ p := hN₀p.le
      _ ≤ 2 ^ (p + q) := hpP
      _ ≤ 2 ^ (p + q) * 2 ^ (p + q) := Nat.le_mul_of_pos_right _ hP1
  · rw [hΛ, h2P]
    have h1 : 2 * m < 2 ^ (Nat.log 2 (2 * m) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 2 ^ (Nat.log 2 (2 * m) + 1) ≤ 2 ^ (p + q) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 * (p + q) ≤ 2 ^ (p + q) := by
      have := succ_le_two_pow (p + q - 1)
      have e : 2 ^ (p + q) = 2 * 2 ^ (p + q - 1) := by
        rw [← pow_succ']
        congr 1
      omega
    calc 2 * m * (2 * (p + q)) ≤ 2 ^ (p + q) * 2 ^ (p + q) :=
          Nat.mul_le_mul (by omega) h3
      _ = _ := rfl
  · have hLe : Real.log (2 * n) ≤ 2 * n := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * n by positivity)
      linarith
    have hAR : 65536 * K ^ 2 ≤ (A : ℝ) := Nat.le_ceil _
    have h1 : 65536 * K ^ 2 * n * Real.log (2 * n) ^ 3 ≤ (A : ℝ) * n * (2 * n) ^ 3 := by
      have h3 : Real.log (2 * n) ^ 3 ≤ (2 * n) ^ 3 := pow_le_pow_left₀ hL.le hLe 3
      have : 0 ≤ 65536 * K ^ 2 * (n : ℝ) := by positivity
      calc 65536 * K ^ 2 * n * Real.log (2 * n) ^ 3 ≤ 65536 * K ^ 2 * n * (2 * n) ^ 3 :=
            mul_le_mul_of_nonneg_left h3 this
        _ ≤ (A : ℝ) * n * (2 * n) ^ 3 := by gcongr
    have h2 : (A : ℝ) * n * (2 * n) ^ 3 < N₀ := by
      rw [hN₀, levelBase]
      push_cast
      rw [← hA]
      have : (0 : ℝ) < A * (2 * n) ^ 3 := by positivity
      nlinarith
    have h3 : (N₀ : ℝ) < 2 ^ blockLevel K m n := by
      rw [hΛ]
      have : N₀ < 2 ^ (2 * (p + q)) := by
        rw [h2P]
        exact lt_of_lt_of_le hN₀p (hpP.trans (Nat.le_mul_of_pos_right _ hP1))
      exact_mod_cast this
    linarith
  · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL1 := one_le_log_two_mul hn
    have hN₀0 : N₀ ≠ 0 := by omega
    have h1 := natLog_le_log_div hN₀0
    have hlogN : Real.log N₀ = Real.log A + 4 * Real.log (2 * n) := by
      rw [hN₀, levelBase]
      push_cast
      rw [← hA]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
    have hlogA : 0 ≤ Real.log A := Real.log_natCast_nonneg A
    rw [hΛ]
    push_cast
    rw [hlogN] at h1
    unfold levelConstant
    rw [← hA]
    set c₀ := Real.log A / Real.log 2 + 1 + ((Nat.log 2 (2 * m) : ℝ) + 2) with hc₀
    have hc₀0 : 0 ≤ c₀ := by positivity
    have e1 : (Real.log A + 4 * Real.log (2 * n)) / Real.log 2 =
        Real.log A / Real.log 2 + 8 / Real.log 2 * Real.log (2 * n) / 2 := by
      field_simp
      ring
    rw [e1] at h1
    have h4 : 2 * c₀ ≤ 2 * c₀ * Real.log (2 * n) := by nlinarith
    have hq' : ((q : ℕ) : ℝ) = (Nat.log 2 (2 * m) : ℝ) + 2 := by
      rw [hq]
      push_cast
      ring
    rw [hp, hq']
    push_cast
    nlinarith

theorem supportCount_restrictWeight {w : Matrix (Fin n) (Fin n) ℝ} {E : Finset (Fin n × Fin n)}
    (hloop : ∀ e ∈ E, e.1 ≠ e.2) (hE : ∀ e ∈ E, w e.1 e.2 ≠ 0) :
    supportCount (restrictWeight w E) = E.card := by
  unfold supportCount restrictWeight
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩
    by_contra hn
    exact h (ite_eq_right hn)
  · intro h
    exact ⟨hloop e h, by rw [ite_eq_left h]; exact hE e h⟩

theorem sum_ite_restrictWeight {w : Matrix (Fin n) (Fin n) ℝ} {E : Finset (Fin n × Fin n)}
    (hE : ∀ e ∈ E, w e.1 e.2 ≠ 0) (f : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, (if restrictWeight w E i j ≠ 0 then f i j else 0) = ∑ e ∈ E, f e.1 e.2 := by
  have hiff : ∀ e : Fin n × Fin n, restrictWeight w E e.1 e.2 ≠ 0 ↔ e ∈ E := by
    rintro ⟨i, j⟩
    unfold restrictWeight
    by_cases h : (i, j) ∈ E
    · rw [ite_eq_left h]
      exact ⟨fun _ => h, fun _ => hE _ h⟩
    · rw [ite_eq_right h]
      exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
  rw [← Fintype.sum_prod_type' (fun i j => if restrictWeight w E i j ≠ 0 then f i j else 0),
    ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  rw [mem_filter]
  exact ⟨fun h => (hiff e).1 h.2, fun h => ⟨mem_univ _, (hiff e).2 h⟩⟩

theorem hasGapOn_of_expanderBlock (hn : 2 ≤ n) {b : Finset (Fin n) × Finset (Fin n × Fin n)}
    (hb : IsExpanderBlock n b) {w : Matrix (Fin n) (Fin n) ℝ} (hE : ∀ e ∈ b.2, w e.1 e.2 ≠ 0) :
    HasGapOn b.1 (restrictWeight w b.2)
      (b.2.card / (8192 * b.1.card * Real.log (2 * n) ^ 3)) := by
  obtain ⟨hne, hedge, hcond, hdeg⟩ := hb
  have hL := log_two_mul_pos hn
  have hφ : 0 ≤ decompositionConductance n := by
    unfold decompositionConductance
    positivity
  intro g
  rw [sum_ite_restrictWeight hE fun i j => (g i - g j) ^ 2]
  have h := cheeger_inequality (fun e he => (hedge e he).1) (fun e he => (hedge e he).2) hφ
    hcond hdeg (by positivity) g
  have e : decompositionConductance n ^ 2 / 2 *
      (b.2.card / (16 * b.1.card * Real.log (2 * n))) =
      b.2.card / (8192 * b.1.card * Real.log (2 * n) ^ 3) := by
    unfold decompositionConductance
    rcases Nat.eq_zero_or_pos b.1.card with h0 | h0
    · rw [h0]
      simp
    · field_simp
      ring
  rwa [e] at h

theorem block_count_le {K : ℝ} (hK : 1 ≤ K) {m : ℕ} (hn : 2 ≤ n) {Λ : ℕ}
    (hΛ : (Λ : ℝ) ≤ levelConstant K m * Real.log (2 * n)) {eb vb : ℕ} (heb : 1 ≤ eb)
    (hvb : 1 ≤ vb) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    blockConstant K * Λ ^ 2 * eb / (eb / (8192 * vb * Real.log (2 * n) ^ 3) * ε ^ 2) + 1 ≤
      (8192 * blockConstant K * levelConstant K m ^ 2 + 1) * vb * Real.log (2 * n) ^ 5 /
        ε ^ 2 := by
  have hL1 := one_le_log_two_mul hn
  set Lg := Real.log (2 * n)
  have hebR : (1 : ℝ) ≤ eb := by exact_mod_cast heb
  have hvbR : (1 : ℝ) ≤ vb := by exact_mod_cast hvb
  have hbc : 0 ≤ blockConstant K := by
    unfold blockConstant
    have := one_le_comparisonConstant K
    have : (0 : ℝ) ≤ comparisonConstant K := by linarith
    positivity
  have hΛ0 : (0 : ℝ) ≤ Λ := Nat.cast_nonneg _
  have hΛ2 : (Λ : ℝ) ^ 2 ≤ levelConstant K m ^ 2 * Lg ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hΛ0 hΛ 2
  have e : blockConstant K * Λ ^ 2 * eb / (eb / (8192 * vb * Lg ^ 3) * ε ^ 2) =
      8192 * blockConstant K * Λ ^ 2 * vb * Lg ^ 3 / ε ^ 2 := by
    field_simp
  rw [e]
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have h1 : 8192 * blockConstant K * Λ ^ 2 * vb * Lg ^ 3 ≤
      8192 * blockConstant K * levelConstant K m ^ 2 * vb * Lg ^ 5 := by
    have : 0 ≤ 8192 * blockConstant K * vb * Lg ^ 3 := by positivity
    calc 8192 * blockConstant K * Λ ^ 2 * vb * Lg ^ 3 =
          (8192 * blockConstant K * vb * Lg ^ 3) * Λ ^ 2 := by ring
      _ ≤ (8192 * blockConstant K * vb * Lg ^ 3) * (levelConstant K m ^ 2 * Lg ^ 2) :=
          mul_le_mul_of_nonneg_left hΛ2 this
      _ = _ := by ring
  have h2 : ε ^ 2 ≤ vb * Lg ^ 5 := by
    have : 1 ≤ Lg ^ 5 := one_le_pow₀ hL1
    nlinarith
  rw [div_add_one hε2.ne', div_le_div_iff_of_pos_right hε2]
  nlinarith

theorem natLog_card_le (hn : 2 ≤ n) (E : Finset (Fin n × Fin n)) :
    (Nat.log 2 (2 * E.card) : ℝ) ≤ 3 * Real.log (2 * n) := by
  have hl2 := Real.log_two_gt_d9
  have hL := log_two_mul_pos hn
  rcases Nat.eq_zero_or_pos E.card with h0 | h0
  · rw [h0]
    simp
    positivity
  have h1 := natLog_le_log_div (show 2 * E.card ≠ 0 by omega)
  have hE : E.card ≤ n * n := by
    have := card_le_univ E
    rwa [Fintype.card_prod, Fintype.card_fin] at this
  have hER : (2 * E.card : ℝ) ≤ (2 * n) ^ 2 := by
    have : (E.card : ℝ) ≤ n * n := by exact_mod_cast hE
    nlinarith
  have h2 : Real.log ((2 * E.card : ℕ) : ℝ) ≤ 2 * Real.log (2 * n) := by
    have e2 : Real.log ((2 * n) ^ 2) = 2 * Real.log (2 * n) := by
      rw [Real.log_pow]
      norm_num
    rw [← e2]
    push_cast
    exact Real.log_le_log (by positivity) hER
  have h3 : Real.log ((2 * E.card : ℕ) : ℝ) / Real.log 2 ≤ 2 * Real.log (2 * n) / Real.log 2 :=
    div_le_div_of_nonneg_right h2 (by linarith)
  have h4 : 2 * Real.log (2 * n) / Real.log 2 ≤ 3 * Real.log (2 * n) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem restrictWeight_eq_zero {w : Matrix (Fin n) (Fin n) ℝ} {x y : Fin n} (h : w x y = 0)
    (E : Finset (Fin n × Fin n)) : restrictWeight w E x y = 0 := by
  unfold restrictWeight
  split_ifs
  · exact h
  · rfl

set_option maxHeartbeats 1600000 in
theorem exists_bounded_ratio_sparsifier {K : ℝ} (hK : 1 ≤ K) {m : ℕ} (α β : Fin m → ℝ)
    (hαβ : ∀ ν, 1 ≤ α ν ∧ α ν ≤ K ∧ 1 ≤ β ν ∧ β ν ≤ K) (hn : 2 ≤ n) {L : Finset (Fin n)}
    {w : Matrix (Fin n) (Fin n) ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hwL : ∀ i j, w i j ≠ 0 → i ∈ L ∧ j ∉ L) {θ R : ℝ} (hθ : 0 < θ)
    (hw : ∀ i j, w i j ≠ 0 → θ ≤ w i j ∧ w i j ≤ R * θ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ w' : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w' i j) ∧ (∀ i j, w i j = 0 → w' i j = 0) ∧
      (supportCount w' : ℝ) ≤ boundedRatioConstant K m * (vertexSupport w).card *
        Real.log (2 * n) ^ 6 * (Nat.log 2 ⌊R⌋₊ + 1) / ε ^ 2 ∧
      ∀ ν ψ, (1 - ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ ≤
          bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ∧
        bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ≤
          (1 + ε) * bipartiteEnergy (sideField L (α ν) (β ν)) w ψ := by
  classical
  have hL1 := one_le_log_two_mul hn
  set Lg := Real.log (2 * n) with hLgdef
  set U := vertexSupport w with hU
  set I := Nat.log 2 ⌊R⌋₊ with hI
  set E : ℕ → Finset (Fin n × Fin n) := fun i =>
    univ.filter fun e => w e.1 e.2 ≠ 0 ∧ dyadicBand θ (w e.1 e.2) = i with hE
  have hdiag : ∀ i, w i i = 0 := fun i => by
    by_contra h
    exact (hwL i i h).2 (hwL i i h).1
  have hEw : ∀ i, ∀ e ∈ E i, w e.1 e.2 ≠ 0 := fun i e he => (mem_filter.1 he).2.1
  have hEloop : ∀ i, ∀ e ∈ E i, e.1 ≠ e.2 := fun i e he h => by
    have := hEw i e he
    rw [h] at this
    exact this (hdiag _)
  have hEU : ∀ i, ∀ e ∈ E i, e.1 ∈ U ∧ e.2 ∈ U := fun i e he => by
    have h := hEw i e he
    exact ⟨mem_filter.2 ⟨mem_univ _, e.2, Or.inl h⟩, mem_filter.2 ⟨mem_univ _, e.1, Or.inr h⟩⟩
  have hband : ∀ i j, w i j ≠ 0 → dyadicBand θ (w i j) ≤ I := fun i j h => by
    unfold dyadicBand
    refine Nat.log_mono_right (Nat.floor_le_floor ?_)
    rw [div_le_iff₀ hθ]
    exact (hw i j h).2
  have hcov : (range (I + 1)).biUnion E = univ.filter fun e => w e.1 e.2 ≠ 0 := by
    ext e
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and, hE]
    constructor
    · rintro ⟨i, _, h, _⟩
      exact h
    · intro h
      exact ⟨_, Nat.lt_succ_of_le (hband _ _ h), h, rfl⟩
  have hdisE : ∀ i ∈ range (I + 1), ∀ i' ∈ range (I + 1), i ≠ i' →
      Disjoint (E i) (E i') := by
    intro i _ i' _ hii
    rw [disjoint_left]
    intro e he he'
    exact hii ((mem_filter.1 he).2.2.symm.trans (mem_filter.1 he').2.2)
  have hdec : ∀ i, ∃ B : Finset (Finset (Fin n) × Finset (Fin n × Fin n)),
      (∀ b ∈ B, IsExpanderBlock n b ∧ b.1 ⊆ U ∧ b.2 ⊆ E i) ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint b.2 b'.2) ∧ B.biUnion Prod.snd = E i ∧
      ∑ b ∈ B, b.1.card ≤ Nat.log 2 (2 * (E i).card) * U.card := fun i =>
    exists_expander_decomposition hn _ U (E i) rfl (hEloop i) (hEU i)
  choose B hB using hdec
  obtain ⟨hΛ1, hΛv, hΛm, hΛγ, hΛL⟩ := blockLevel_spec hK m hn
  set Λ := blockLevel K m n with hΛdef
  set D := 8192 * blockConstant K * levelConstant K m ^ 2 + 1 with hD
  have hblk : ∀ i, ∀ b ∈ B i, ∃ w' : Matrix (Fin n) (Fin n) ℝ, (∀ x y, 0 ≤ w' x y) ∧
      (∀ x y, restrictWeight w b.2 x y = 0 → w' x y = 0) ∧
      (supportCount w' : ℝ) ≤ D * b.1.card * Lg ^ 5 / ε ^ 2 ∧
      ∀ ν ψ, (1 - ε) * bipartiteEnergy (sideField L (α ν) (β ν)) (restrictWeight w b.2) ψ ≤
          bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ∧
        bipartiteEnergy (sideField L (α ν) (β ν)) w' ψ ≤
          (1 + ε) * bipartiteEnergy (sideField L (α ν) (β ν)) (restrictWeight w b.2) ψ := by
    intro i b hb
    obtain ⟨hbe, hbU, hbE⟩ := (hB i).1 b hb
    have hbw : ∀ e ∈ b.2, w e.1 e.2 ≠ 0 := fun e he => hEw i e (hbE he)
    have heb : 1 ≤ b.2.card := card_pos.2 hbe.1
    have hvb : 1 ≤ b.1.card := by
      obtain ⟨f, hf⟩ := hbe.1
      exact card_pos.2 ⟨f.1, (hbe.2.1 f hf).2.1⟩
    have hvbn : b.1.card ≤ n := by
      have := card_le_univ b.1
      rwa [Fintype.card_fin] at this
    have hgap := hasGapOn_of_expanderBlock hn hbe hbw
    have hsc := supportCount_restrictWeight (fun e he => (hbe.2.1 e he).1) hbw
    have hebR : (1 : ℝ) ≤ b.2.card := by exact_mod_cast heb
    have hvbR : (1 : ℝ) ≤ b.1.card := by exact_mod_cast hvb
    have hvbnR : (b.1.card : ℝ) ≤ n := by exact_mod_cast hvbn
    have hγ : 0 < (b.2.card : ℝ) / (8192 * b.1.card * Lg ^ 3) := by positivity
    have hθ' : 0 < 2 ^ i * θ := by positivity
    have hw0' : ∀ x y, 0 ≤ restrictWeight w b.2 x y := fun x y => by
      unfold restrictWeight
      split_ifs
      · exact hw0 x y
      · exact le_rfl
    have hwL' : ∀ x y, restrictWeight w b.2 x y ≠ 0 → x ∈ L ∧ y ∉ L := fun x y h => by
      refine hwL x y fun h0 => h ?_
      exact restrictWeight_eq_zero h0 _
    have hwV : ∀ x y, restrictWeight w b.2 x y ≠ 0 → x ∈ b.1 ∧ y ∈ b.1 := fun x y h => by
      unfold restrictWeight at h
      by_cases hm : (x, y) ∈ b.2
      · exact ⟨(hbe.2.1 _ hm).2.1, (hbe.2.1 _ hm).2.2⟩
      · rw [ite_eq_right hm] at h
        exact absurd rfl h
    have hwθ : ∀ x y, restrictWeight w b.2 x y = 0 ∨
        2 ^ i * θ ≤ restrictWeight w b.2 x y ∧ restrictWeight w b.2 x y ≤ 2 * (2 ^ i * θ) := by
      intro x y
      unfold restrictWeight
      by_cases hm : (x, y) ∈ b.2
      · rw [ite_eq_left hm]
        right
        obtain ⟨hne, hdb⟩ := (mem_filter.1 (hbE hm)).2
        constructor
        · rcases Nat.eq_zero_or_pos i with h0 | h0
          · rw [h0, pow_zero, one_mul]
            exact (hw x y hne).1
          · exact le_of_le_dyadicBand hθ h0 hdb.symm.le
        · have := lt_of_dyadicBand_eq hθ hdb
          rw [pow_succ] at this
          linarith
      · left
        rw [ite_eq_right hm]
    have hγΛ : 8 * K ^ 2 * (supportCount (restrictWeight w b.2) : ℝ) <
        2 ^ Λ * (b.2.card / (8192 * b.1.card * Lg ^ 3)) := by
      rw [hsc, mul_div_assoc', lt_div_iff₀ (by positivity)]
      have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
      have hL3 : 0 ≤ Lg ^ 3 := by positivity
      have h1 : 8 * K ^ 2 * (8192 * b.1.card * Lg ^ 3) ≤ 65536 * K ^ 2 * n * Lg ^ 3 := by
        have : 0 ≤ 65536 * K ^ 2 * Lg ^ 3 := by positivity
        nlinarith
      have h2 : 8 * K ^ 2 * (8192 * b.1.card * Lg ^ 3) < 2 ^ Λ := lt_of_le_of_lt h1 hΛγ
      nlinarith
    obtain ⟨w', h0, hz, hc, hen⟩ := exists_block_sparsifier_on hK α β hαβ hw0' hwL' hwV hθ' hwθ
      hγ hgap hΛ1 (by omega) hΛm hγΛ hε hε1
    refine ⟨w', h0, hz, hc.trans ?_, hen⟩
    rw [hsc]
    exact block_count_le hK hn hΛL heb hvb hε hε1
  choose! W hW using hblk
  have hsplit : ∀ i, ∑ b ∈ B i, restrictWeight w b.2 = restrictWeight w (E i) := fun i =>
    sum_restrictWeight w (B i) Prod.snd (hB i).2.1 (E i) (hB i).2.2.1
  have hw_eq : w = ∑ i ∈ range (I + 1), ∑ b ∈ B i, restrictWeight w b.2 := by
    simp only [hsplit]
    rw [sum_restrictWeight w _ E hdisE _ hcov, restrictWeight_univ]
  refine ⟨∑ i ∈ range (I + 1), ∑ b ∈ B i, W i b, fun x y => ?_, fun x y h => ?_, ?_,
    fun ν ψ => ?_⟩
  · rw [Matrix.sum_apply]
    refine sum_nonneg fun i _ => ?_
    rw [Matrix.sum_apply]
    exact sum_nonneg fun b hb => (hW i b hb).1 x y
  · rw [Matrix.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [Matrix.sum_apply]
    exact sum_eq_zero fun b hb => (hW i b hb).2.1 x y (restrictWeight_eq_zero h _)
  · have hε2 : 0 < ε ^ 2 := by positivity
    have hc1 : supportCount (∑ i ∈ range (I + 1), ∑ b ∈ B i, W i b) ≤
        ∑ i ∈ range (I + 1), ∑ b ∈ B i, supportCount (W i b) :=
      (supportCount_sum_le_sum _ _).trans (sum_le_sum fun i _ => supportCount_sum_le_sum _ _)
    have hc2 : ∀ i, (∑ b ∈ B i, (supportCount (W i b) : ℝ)) ≤
        3 * D * U.card * Lg ^ 6 / ε ^ 2 := by
      intro i
      have h1 : (∑ b ∈ B i, (supportCount (W i b) : ℝ)) ≤
          ∑ b ∈ B i, D * b.1.card * Lg ^ 5 / ε ^ 2 :=
        sum_le_sum fun b hb => (hW i b hb).2.2.1
      have h2 : ∑ b ∈ B i, D * (b.1.card : ℝ) * Lg ^ 5 / ε ^ 2 =
          D * Lg ^ 5 / ε ^ 2 * ((∑ b ∈ B i, b.1.card : ℕ) : ℝ) := by
        rw [Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        ring
      have h3 : ((∑ b ∈ B i, b.1.card : ℕ) : ℝ) ≤ Nat.log 2 (2 * (E i).card) * U.card := by
        exact_mod_cast (hB i).2.2.2
      have h4 := natLog_card_le hn (E i)
      have hD0 : 0 ≤ D * Lg ^ 5 / ε ^ 2 := by
        rw [hD]
        have : 0 ≤ blockConstant K := by
          unfold blockConstant
          have := one_le_comparisonConstant K
          have : (0 : ℝ) ≤ comparisonConstant K := by linarith
          positivity
        positivity
      have hUc : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
      calc (∑ b ∈ B i, (supportCount (W i b) : ℝ)) ≤ _ := h1
        _ = _ := h2
        _ ≤ D * Lg ^ 5 / ε ^ 2 * (Nat.log 2 (2 * (E i).card) * U.card) :=
            mul_le_mul_of_nonneg_left h3 hD0
        _ ≤ D * Lg ^ 5 / ε ^ 2 * (3 * Lg * U.card) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hUc) hD0
        _ = 3 * D * U.card * Lg ^ 6 / ε ^ 2 := by ring
    have hc3 : (supportCount (∑ i ∈ range (I + 1), ∑ b ∈ B i, W i b) : ℝ) ≤
        ∑ i ∈ range (I + 1), 3 * D * U.card * Lg ^ 6 / ε ^ 2 := by
      refine (Nat.cast_le.2 hc1).trans ?_
      push_cast
      exact sum_le_sum fun i _ => hc2 i
    refine hc3.trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, boundedRatioConstant, ← hD]
    push_cast
    ring
  · set s := sideField L (α ν) (β ν) with hs
    have hin : ∀ i ∈ range (I + 1),
        (1 - ε) * bipartiteEnergy s (∑ b ∈ B i, restrictWeight w b.2) ψ ≤
          bipartiteEnergy s (∑ b ∈ B i, W i b) ψ ∧
        bipartiteEnergy s (∑ b ∈ B i, W i b) ψ ≤
          (1 + ε) * bipartiteEnergy s (∑ b ∈ B i, restrictWeight w b.2) ψ := fun i _ =>
      sum_sparsifier s (B i) (fun b => restrictWeight w b.2) (W i) ψ fun b hb =>
        (hW i b hb).2.2.2 ν ψ
    have hout := sum_sparsifier s (range (I + 1)) (fun i => ∑ b ∈ B i, restrictWeight w b.2)
      (fun i => ∑ b ∈ B i, W i b) ψ hin
    beta_reduce at hout
    rw [← hw_eq] at hout
    exact hout

end

end B0173
