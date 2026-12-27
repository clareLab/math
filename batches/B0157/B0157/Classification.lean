module

public import B0157.Rate
public import B0157.Converse
public import B0157.UpperTriangular

@[expose] public section

namespace B0157

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0061
  B0157.Statements

universe u

theorem rate_le_of_le {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) {m : ℕ}
    (hm : ⌈Real.exp ((C / ε) ^ 2)⌉₊ ≤ m) : C / Real.sqrt (Real.log (2 + m)) ≤ ε := by
  have hexp : Real.exp ((C / ε) ^ 2) ≤ 2 + m := by
    have h1 := Nat.le_ceil (Real.exp ((C / ε) ^ 2))
    have h2 : (⌈Real.exp ((C / ε) ^ 2)⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hlog : (C / ε) ^ 2 ≤ Real.log (2 + m) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hexp
  have hsq : C / ε ≤ Real.sqrt (Real.log (2 + m)) := by
    calc C / ε = Real.sqrt ((C / ε) ^ 2) := (Real.sqrt_sq (div_nonneg hC hε.le)).symm
      _ ≤ Real.sqrt (Real.log (2 + m)) := Real.sqrt_le_sqrt hlog
  rcases hC.eq_or_lt with h0 | hpos
  · rw [← h0, zero_div]
    exact hε.le
  · have hCε : 0 < C / ε := div_pos hpos hε
    calc C / Real.sqrt (Real.log (2 + m)) ≤ C / (C / ε) :=
          div_le_div_of_nonneg_left hC hCε hsq
      _ = ε := by
          rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self hpos.ne', mul_one]

theorem classification_uniform (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] (k : ℕ) (d : Fin k → ℕ)
      (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K),
      (∀ i, 1 ≤ d i ∧ d i ≤ D) → (∀ i, IsUnit (A i)) → m₀ ≤ nonMonomialCount A →
      ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        |bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) / ((∏ i, d i : ℕ) : ℝ) -
          min a b| ≤ ε := by
  refine ⟨⌈Real.exp ((3 * rateConstant D / ε) ^ 2)⌉₊, ?_⟩
  intro K _ k d A hd hA hm a b ha0 ha1 hb0 hb1
  obtain ⟨h1, h2⟩ := rate_bound A hd hA ha0 ha1 hb0 hb1
  have h3 := rate_le_of_le (by linarith [rateConstant_pos D]) hε hm
  rw [abs_sub_comm, abs_of_nonneg h1]
  exact h2.trans h3

theorem tendsto_of_uniform {D : ℕ} {L : ℕ → Type u} [∀ n, Field (L n)] {k : ℕ → ℕ}
    {d : ∀ n, Fin (k n) → ℕ} {A : ∀ n i, Matrix (Fin (d n i)) (Fin (d n i)) (L n)}
    (hd : ∀ n i, 1 ≤ d n i ∧ d n i ≤ D) (hA : ∀ n i, IsUnit (A n i))
    (hM : Tendsto (fun n => nonMonomialCount (A n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      |bernoulliAvg a b (fun I J => (subRank (kronProd (A n)) I J : ℝ)) /
          ((∏ i, d n i : ℕ) : ℝ) - min a b| ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := classification_uniform.{u} D hε
  obtain ⟨n₀, hn₀⟩ := (tendsto_atTop_atTop.mp hM) m₀
  exact ⟨n₀, fun n hn a b ha0 ha1 hb0 hb1 =>
    hm₀ (L n) (k n) (d n) (A n) (hd n) (hA n) (hn₀ n hn) a b ha0 ha1 hb0 hb1⟩

theorem not_tendsto_half {D : ℕ} {L : ℕ → Type u} [∀ n, Field (L n)] {k : ℕ → ℕ}
    {d : ∀ n, Fin (k n) → ℕ} {A : ∀ n i, Matrix (Fin (d n i)) (Fin (d n i)) (L n)}
    (hd : ∀ n i, 1 ≤ d n i ∧ d n i ≤ D)
    (hM : ¬ Tendsto (fun n => nonMonomialCount (A n)) atTop atTop) :
    ¬ Tendsto (fun n => bernoulliAvg (1 / 2) (1 / 2)
      (fun I J => (subRank (kronProd (A n)) I J : ℝ)) / ((∏ i, d n i : ℕ) : ℝ)) atTop
      (𝓝 (1 / 2)) := by
  classical
  intro hT
  rw [tendsto_atTop_atTop] at hM
  push Not at hM
  obtain ⟨m₀, hm₀⟩ := hM
  set δ : ℝ := (1 / 2) ^ (1 + max D 1 ^ m₀) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hT δ hδpos
  obtain ⟨n, hn, hnm⟩ := hm₀ n₀
  have hconv := half_sub_bernoulliAvg_kronProd_ge (D := max D 1) (m₀ := m₀) (le_max_right D 1)
    (A n) (fun i => ⟨(hd n i).1, (hd n i).2.trans (le_max_left D 1)⟩) hnm.le
  have hdist := hn₀ n hn
  rw [Real.dist_eq] at hdist
  have := (abs_lt.mp hdist).1
  linarith

theorem classification_limit (D : ℕ) (L : ℕ → Type u) [∀ n, Field (L n)] (k : ℕ → ℕ)
    (d : ∀ n, Fin (k n) → ℕ) (A : ∀ n i, Matrix (Fin (d n i)) (Fin (d n i)) (L n))
    (hd : ∀ n i, 1 ≤ d n i ∧ d n i ≤ D) (hA : ∀ n i, IsUnit (A n i)) :
    ((∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        |bernoulliAvg a b (fun I J => (subRank (kronProd (A n)) I J : ℝ)) /
            ((∏ i, d n i : ℕ) : ℝ) - min a b| ≤ ε) ↔
      Tendsto (fun n => nonMonomialCount (A n)) atTop atTop) ∧
    ((∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        Tendsto (fun n => bernoulliAvg a b (fun I J => (subRank (kronProd (A n)) I J : ℝ)) /
            ((∏ i, d n i : ℕ) : ℝ)) atTop (𝓝 (min a b))) ↔
      Tendsto (fun n => nonMonomialCount (A n)) atTop atTop) := by
  have hUP : (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b →
      b ≤ 1 → |bernoulliAvg a b (fun I J => (subRank (kronProd (A n)) I J : ℝ)) /
            ((∏ i, d n i : ℕ) : ℝ) - min a b| ≤ ε) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        Tendsto (fun n => bernoulliAvg a b (fun I J => (subRank (kronProd (A n)) I J : ℝ)) /
            ((∏ i, d n i : ℕ) : ℝ)) atTop (𝓝 (min a b)) := by
    intro hU a b ha0 ha1 hb0 hb1
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hU (ε / 2) (by linarith)
    exact ⟨n₀, fun n hn => by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hn₀ n hn a b ha0 ha1 hb0 hb1) (by linarith)⟩
  have hPM : (∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      Tendsto (fun n => bernoulliAvg a b (fun I J => (subRank (kronProd (A n)) I J : ℝ)) /
          ((∏ i, d n i : ℕ) : ℝ)) atTop (𝓝 (min a b))) →
      Tendsto (fun n => nonMonomialCount (A n)) atTop atTop := by
    intro hP
    by_contra hM
    have h := hP (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [min_self] at h
    exact not_tendsto_half hd hM h
  have hMU : Tendsto (fun n => nonMonomialCount (A n)) atTop atTop →
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        |bernoulliAvg a b (fun I J => (subRank (kronProd (A n)) I J : ℝ)) /
            ((∏ i, d n i : ℕ) : ℝ) - min a b| ≤ ε :=
    fun hM ε hε => tendsto_of_uniform hd hA hM hε
  exact ⟨⟨fun hU => hPM (hUP hU), hMU⟩, ⟨hPM, fun hM => hUP (hMU hM)⟩⟩

end B0157
