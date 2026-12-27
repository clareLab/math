module

public import B0155.Chain.WalkComparison

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {n : ℕ}

theorem independentWalksRates_one (w : Matrix (Fin n) (Fin n) ℝ) (x y : Fin 1 → Fin n) :
    independentWalksRates 1 w x y = w (x 0) (y 0) := by
  unfold independentWalksRates
  rw [Fin.sum_univ_one, ite_eq_left]
  intro μ hμ
  exact absurd (Subsingleton.elim μ 0) hμ

theorem worstCaseDistance_one_walker (w : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    worstCaseDistance (generator (independentWalksRates 1 w)) t =
      worstCaseDistance (generator w) t :=
  (worstCaseDistance_equiv (Equiv.funUnique (Fin 1) (Fin n))
    (fun x y => (independentWalksRates_one w x y).symm) t).symm

theorem mixingTime_one_walker (w : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    mixingTime (generator (independentWalksRates 1 w)) ε = mixingTime (generator w) ε :=
  (mixingTime_equiv (Equiv.funUnique (Fin 1) (Fin n))
    (fun x y => (independentWalksRates_one w x y).symm) ε).symm

theorem single_walk_bounds {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsEdgeRates w) (hn : 2 ≤ n)
    {k : ℕ} (hk : 1 ≤ k) {ε T : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hT0 : 0 ≤ T)
    (hTk : worstCaseDistance (generator (independentWalksRates k w)) T ≤ ε) (a : Fin n) :
    totalVariation (transitionMatrix (generator w) T a) (fun _ => 1 / (n : ℝ)) ≤ ε ∧
      totalVariation (transitionMatrix (generator w) T a) (fun _ => 1 / (n : ℝ)) ^ 2 ≤
        8 * ε / (3 * k) := by
  set μ := transitionMatrix (generator w) T a
  set π : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hμ0 : ∀ b, 0 ≤ μ b := fun b => (transitionMatrix_walk_mem hw T hT0 a b).1
  have hμ1 : ∑ b, μ b = 1 := sum_transitionMatrix_row w T a
  have hπ0 : ∀ b, 0 ≤ π b := fun b => by positivity
  have hπ1 : ∑ b, π b = 1 := by
    simp only [π, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hrow : transitionMatrix (generator (independentWalksRates k w)) T (fun _ => a) =
      fun y => ∏ ν, μ (y ν) := by
    funext y
    exact transitionMatrix_independentWalks_apply hw k T _ y
  have hunif : (fun _ => 1 / (Fintype.card (Fin k → Fin n) : ℝ)) =
      fun y : Fin k → Fin n => ∏ ν, π (y ν) := by
    funext y
    simp only [π, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun]
    push_cast
    rw [_root_.one_div_pow]
  have hTV : totalVariation (fun y : Fin k → Fin n => ∏ ν, μ (y ν))
      (fun y => ∏ ν, π (y ν)) ≤ ε := by
    have := totalVariation_le_worstCaseDistance (generator (independentWalksRates k w)) T
      (fun _ => a)
    rw [hrow, hunif] at this
    exact this.trans hTk
  have hP0 : ∀ y : Fin k → Fin n, 0 ≤ ∏ ν, μ (y ν) := fun y =>
    Finset.prod_nonneg fun ν _ => hμ0 _
  have hQ0 : ∀ y : Fin k → Fin n, 0 ≤ ∏ ν, π (y ν) := fun y =>
    Finset.prod_nonneg fun ν _ => hπ0 (y ν)
  have hP1 : ∑ y : Fin k → Fin n, ∏ ν, μ (y ν) = 1 := by
    rw [sum_prod_apply_fun (fun _ b => μ b)]
    simp [hμ1]
  have hQ1 : ∑ y : Fin k → Fin n, ∏ ν, π (y ν) = 1 := by
    rw [sum_prod_apply_fun (fun _ b => π b)]
    simp [hπ1]
  set A := hellingerAffinity μ π
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun b _ => Real.sqrt_nonneg _
  have hA1 : A ≤ 1 := hellingerAffinity_le_one hμ0 hπ0 hμ1 hπ1
  have hAk : 1 - A ^ k ≤ ε := by
    have h := one_sub_hellingerAffinity_le hP0 hQ0 hP1 hQ1
    rw [hellingerAffinity_prod μ π hμ0 hπ0] at h
    exact h.trans hTV
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (k : ℝ) * (1 - A) ≤ 4 / 3 * ε := by
    set x := (k : ℝ) * (1 - A)
    have hx0 : 0 ≤ x := mul_nonneg (by positivity) (by linarith)
    have h1 : A ≤ Real.exp (A - 1) := by linarith [Real.add_one_le_exp (A - 1)]
    have h2 : A ^ k ≤ Real.exp (A - 1) ^ k := pow_le_pow_left₀ hA0 h1 k
    rw [← Real.exp_nat_mul] at h2
    have h3 : 1 - ε ≤ Real.exp (-x) := by
      have : (k : ℝ) * (A - 1) = -x := by simp only [x]; ring
      rw [this] at h2
      linarith
    have h4 : (1 - ε) * Real.exp x ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos x).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    have h5 := Real.add_one_le_exp x
    nlinarith
  have hTVA : totalVariation μ π ^ 2 ≤ 1 - A ^ 2 := by
    have h := totalVariation_le_sqrt_hellingerAffinity hμ0 hπ0 hμ1 hπ1
    have h0 := totalVariation_nonneg μ π
    have hA2 : 0 ≤ 1 - A ^ 2 := by nlinarith
    calc totalVariation μ π ^ 2 ≤ Real.sqrt (1 - A ^ 2) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = 1 - A ^ 2 := Real.sq_sqrt hA2
  refine ⟨?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h := totalVariation_marginal_le (fun y : Fin (m + 1) → Fin n => ∏ ν, μ (y ν))
      (fun y => ∏ ν, π (y ν))
    have e1 : (fun b => ∑ y' : Fin m → Fin n, ∏ ν, μ ((Fin.cons b y' : Fin (m + 1) → Fin n) ν)) =
        μ := by
      funext b
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
      rw [sum_prod_apply_fun (fun _ c => μ c)]
      simp [hμ1]
    have e2 : (fun b => ∑ y' : Fin m → Fin n, ∏ ν, π ((Fin.cons b y' : Fin (m + 1) → Fin n) ν)) =
        π := by
      funext b
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
      rw [sum_prod_apply_fun (fun _ c => π c)]
      simp [hπ1]
    rw [e1, e2] at h
    exact h.trans hTV
  · have hk0 : (0 : ℝ) < 3 * k := by positivity
    rw [le_div_iff₀ hk0]
    nlinarith

theorem one_walker_versus_many :
    ∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) ℝ), 2 ≤ n → IsEdgeRates w → IsConnectedEdgeRates w →
      ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
        mixingTime (generator (independentWalksRates 1 w)) (ε / k) ≤
          6 * mixingTime (generator (independentWalksRates k w)) ε := by
  intro n w hn hw hc k hk ε hε hε4
  set T := mixingTime (generator (independentWalksRates k w)) ε
  have hT0 : 0 ≤ T := mixingTime_nonneg _ _
  have hrevk := isReversibleRates_independentWalksRates (k := k) hw.1 hw.2.2
  have hTk : worstCaseDistance (generator (independentWalksRates k w)) T ≤ ε :=
    worstCaseDistance_mixingTime_le hrevk hε.le (exists_independentWalks_le hw hc k hε)
  have hb := single_walk_bounds hw hn hk hε hε4 hT0 hTk
  have hrev := isReversibleRates_of_isEdgeRates hw
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set m₁ := worstCaseDistance (generator w) T
  have hm0 : 0 ≤ m₁ := worstCaseDistance_nonneg _ _
  have hn0 : (n : ℝ) = (Fintype.card (Fin n) : ℝ) := by simp
  have hm1 : m₁ ≤ ε := worstCaseDistance_le hε.le fun a => by
    rw [← hn0]
    exact (hb a).1
  have hm2 : m₁ ^ 2 ≤ 8 * ε / (3 * k) := by
    have hs : m₁ ≤ Real.sqrt (8 * ε / (3 * k)) := worstCaseDistance_le (Real.sqrt_nonneg _)
      fun a => by
        rw [← hn0]
        exact Real.le_sqrt_of_sq_le (hb a).2
    calc m₁ ^ 2 ≤ Real.sqrt (8 * ε / (3 * k)) ^ 2 := pow_le_pow_left₀ hm0 hs 2
      _ = 8 * ε / (3 * k) := Real.sq_sqrt (by positivity)
  set D := pairDistance (generator w)
  have hD1 : D T ≤ 2 * m₁ := pairDistance_le_two_mul hrev T
  have hD1' : 0 ≤ D T := pairDistance_nonneg _ _
  have hD2 : D (2 * T) ≤ D T * D T := by
    rw [two_mul]
    exact pairDistance_add hrev hT0 hT0
  have hD2' : 0 ≤ D (2 * T) := pairDistance_nonneg _ _
  have hD4 : D (4 * T) ≤ D (2 * T) * D (2 * T) := by
    rw [show 4 * T = 2 * T + 2 * T by ring]
    exact pairDistance_add hrev (by linarith) (by linarith)
  have hD6 : D (6 * T) ≤ D (2 * T) * D (4 * T) := by
    rw [show 6 * T = 2 * T + 4 * T by ring]
    exact pairDistance_add hrev (by linarith) (by linarith)
  have hsq : D T * D T ≤ 4 * m₁ ^ 2 := by nlinarith
  have hA : D (2 * T) ≤ 32 * ε / (3 * k) := by
    have : 4 * m₁ ^ 2 ≤ 32 * ε / (3 * k) := by
      have := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 4)
      calc 4 * m₁ ^ 2 ≤ 4 * (8 * ε / (3 * k)) := this
        _ = 32 * ε / (3 * k) := by ring
    linarith
  have hB : D (2 * T) ≤ 4 * ε ^ 2 := by nlinarith
  have hD6' : D (6 * T) ≤ D (2 * T) * (D (2 * T) * D (2 * T)) :=
    hD6.trans (mul_le_mul_of_nonneg_left hD4 hD2')
  have hcube : D (2 * T) * (D (2 * T) * D (2 * T)) ≤ 32 * ε / (3 * k) * (4 * ε ^ 2) ^ 2 := by
    have h1 : D (2 * T) * D (2 * T) ≤ (4 * ε ^ 2) ^ 2 := by nlinarith
    exact mul_le_mul hA h1 (mul_nonneg hD2' hD2') (by positivity)
  have hfin : 32 * ε / (3 * k) * (4 * ε ^ 2) ^ 2 ≤ ε / k := by
    have he4 : ε ^ 4 ≤ 1 / 256 := by
      have : ε ^ 4 ≤ (1 / 4) ^ 4 := pow_le_pow_left₀ hε.le hε4 4
      linarith [show ((1 : ℝ) / 4) ^ 4 = 1 / 256 by norm_num]
    have h5 : ε ^ 4 * (ε * k) ≤ 1 / 256 * (ε * k) :=
      mul_le_mul_of_nonneg_right he4 (by positivity)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hk0]
    nlinarith [h5, mul_pos hε hk0]
  have h6 : worstCaseDistance (generator w) (6 * T) ≤ ε / k :=
    (worstCaseDistance_le_pairDistance hrev _).trans (hD6'.trans (hcube.trans hfin))
  rw [mixingTime_one_walker]
  exact mixingTime_le (by linarith) h6

end

end B0155
