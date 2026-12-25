module

public import B0114.Flag.MultinomialLimit

@[expose] public section

namespace B0114

open Filter Topology

theorem centeredSumProbability_nonneg (n : ℕ) (J : Finset ℕ) : 0 ≤ centeredSumProbability n J :=
  MeasureTheory.measureReal_nonneg

theorem prod_mul_le_of_forall_pos {p : ℕ} (β : Fin p → ℝ) (hβ : ∀ c, 0 ≤ β c) (s r : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → (∏ c, max (β c - ε) 0) * s ≤ r) :
    (∏ c, β c) * s ≤ r := by
  have hcont : Tendsto (fun ε : ℝ => (∏ c, max (β c - ε) 0) * s) (𝓝[>] 0)
      (𝓝 ((∏ c, max (β c - 0) 0) * s)) := by
    refine (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds
    exact (continuous_finsetProd _ fun c _ =>
      (continuous_const.sub continuous_id).max continuous_const).mul continuous_const
  have hlim := le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun ε hε => h ε hε)
  have hprod : ∏ c, max (β c - 0) 0 = ∏ c, β c :=
    Finset.prod_congr rfl fun c _ => by rw [sub_zero, max_eq_left (hβ c)]
  rwa [hprod] at hlim

theorem flagChainRank :
    ∀ (K : Type) [Field K] (m p : ℕ) (n : Fin p → ℕ) (J : Fin p → Finset ℕ),
      (∀ c, 2 ≤ n c ∧ ∀ a ∈ J c, 1 ≤ a ∧ a < n c) →
      ∀ (fl : Fin m → (c : Fin p) → FlagPair K (n c) (J c)) (b : Fin m → ℕ)
        (M : Matrix (Σ i, Fin (b i)) (Σ i, Fin (b i)) K),
      (∀ i, IsUnit (M.submatrix (Sigma.mk i) (Sigma.mk i))) →
      (∀ i j, i < j → (∃ x y, M ⟨i, x⟩ ⟨j, y⟩ ≠ 0) →
        ∃ c, ∃ a ∈ J c, ∃ a' ∈ J c, (fl j c).P a = (fl i c).Q a') →
      (∏ c, centeredSumProbability (n c) (J c)) * (∑ i, (b i : ℝ)) ≤ M.rank := by
  intro K _ m p n J hJ fl b M hunit hsupp
  classical
  have hJ' : ∀ c, ∀ a ∈ J c, 1 ≤ a ∧ a < n c := fun c => (hJ c).2
  have hn : ∀ c, n c ≠ 0 := fun c => by have := (hJ c).1; omega
  refine prod_mul_le_of_forall_pos _ (fun c => centeredSumProbability_nonneg _ _) _ _
    fun ε hε => ?_
  have hev : ∀ᶠ l in atTop, ∀ c, centeredSumProbability (n c) (J c) - ε <
      ((thresholdWords (n c) l (J c)).card : ℝ) / (n c : ℝ) ^ l :=
    eventually_all.mpr fun c => eventually_lt_card_thresholdWords (hn c) (J c)
      (fun a ha => ((hJ c).2 a ha).2.le) hε
  obtain ⟨l, hl⟩ := hev.exists
  have hnat := sum_mul_prod_card_le hJ' fl M hunit hsupp l
  have hreal : (∑ i, (b i : ℝ)) * ∏ c, ((thresholdWords (n c) l (J c)).card : ℝ) ≤
      (M.rank : ℝ) * ∏ c, (n c : ℝ) ^ l := by exact_mod_cast hnat
  have hpos : 0 < ∏ c, (n c : ℝ) ^ l :=
    Finset.prod_pos fun c _ => pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (hn c)) l
  have hle : ∏ c, max (centeredSumProbability (n c) (J c) - ε) 0 ≤
      ∏ c, ((thresholdWords (n c) l (J c)).card : ℝ) / (n c : ℝ) ^ l :=
    Finset.prod_le_prod₀ (fun c _ => le_max_right _ _) fun c _ =>
      max_le (hl c).le (by positivity)
  rw [Finset.prod_div_distrib] at hle
  calc (∏ c, max (centeredSumProbability (n c) (J c) - ε) 0) * (∑ i, (b i : ℝ)) ≤
        (∏ c, ((thresholdWords (n c) l (J c)).card : ℝ)) / (∏ c, (n c : ℝ) ^ l) *
          (∑ i, (b i : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _)
    _ ≤ M.rank := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
        linarith

end B0114
