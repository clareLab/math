module

public import B0167.Subset.TransportBound

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ}

theorem level_cost_le {v : Fin n → Pt n} (hn : 2 ≤ n) {M H : ℝ} (hM1 : 1 ≤ M) (hMn : M ≤ n)
    (hH : IsTruncatedBound M v H) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {j : ℕ} (hj1 : 1 ≤ j)
    (hjJ : j ≤ topLevel n m hm1 hmn) :
    (1 + log M) * ((n : ℝ)⁻¹ * ∑ y, ∑ z, chainKernel v m hm1 hmn j y z * ‖v y - v z‖ ^ 2) ≤
      58982400 * ((j : ℝ) + log (2 * n / m)) ^ 2 * H := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlM : 0 ≤ log M := Real.log_nonneg hM1
  have hH41 := sum_sq_sub_le_of_isTruncatedBound (v := v) hM1 (by omega) hH
  have hH0 : 0 ≤ H := le_trans (div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) hH41
  have hΛ : log 2 ≤ log (2 * n / m) := by
    refine Real.log_le_log two_pos ?_
    rw [le_div_iff₀ hm0]
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjΛ : 0 ≤ (j : ℝ) + log (2 * n / m) := by linarith
  rcases lt_or_eq_of_le hjJ with hlt | heq
  · have hscale := scale_le_of_lt_topLevel hm1 hmn hj1 hlt
    obtain ⟨-, -, -, -, hsum⟩ := chainKernel_spec v hm1 hmn ⟨hj1, hscale⟩
    have hK1 := one_le_scale (n := n) hm1 hmn j
    have hstep : (1 + log M) * ((n : ℝ)⁻¹ *
        ∑ y, ∑ z, chainKernel v m hm1 hmn j y z * ‖v y - v z‖ ^ 2) ≤
        36 * ((1 + log M) * ((n : ℝ)⁻¹ * ∑ x, radius v (scale n m j) x ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn0.le)
      nlinarith
    refine hstep.trans ?_
    rcases lt_or_eq_of_le hK1 with hK2 | hK1'
    · have hrb := radius_sq_bound (v := v) (K := scale n m j) hK2 (by omega) hM1 hMn hH
      have hlog := log_two_scale_le (n := n) hm1 hmn hj1
      have hlog0 : 0 ≤ log (2 * (scale n m j : ℝ)) :=
        Real.log_nonneg (by
          have h1 : (1 : ℝ) ≤ scale n m j := by exact_mod_cast hK1
          linarith)
      have hsq : log (2 * (scale n m j : ℝ)) ^ 2 ≤ ((j : ℝ) + log (2 * n / m)) ^ 2 :=
        pow_le_pow_left₀ hlog0 (by exact_mod_cast hlog) 2
      have : 1638400 * log (2 * (scale n m j : ℝ)) ^ 2 * H ≤
          1638400 * ((j : ℝ) + log (2 * n / m)) ^ 2 * H := by
        have := mul_le_mul_of_nonneg_right hsq hH0
        nlinarith
      nlinarith
    · have hr : ∀ x, radius v (scale n m j) x = 0 := fun x => by
        rw [← hK1']
        exact radius_one x
      simp only [hr]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero]
      positivity
  · subst heq
    simp only [chainKernel_top]
    have e : (n : ℝ)⁻¹ * ∑ y, ∑ z, (n : ℝ)⁻¹ * ‖v y - v z‖ ^ 2 =
        2 * ((∑ y, ∑ z, ‖v y - v z‖ ^ 2) / (2 * (n : ℝ) ^ 2)) := by
      simp only [← Finset.mul_sum]
      field_simp
    rw [e]
    have hJ := log_le_topLevel (n := n) hm1 hmn
    have hMlog : log M ≤ log n := Real.log_le_log (by linarith) hMn
    have hJΛ : (1 : ℝ) + log M ≤ 4 * (((topLevel n m hm1 hmn : ℕ) : ℝ) + log (2 * n / m)) ^ 2 := by
      nlinarith
    have h2 : 0 ≤ (∑ y, ∑ z, ‖v y - v z‖ ^ 2) / (2 * (n : ℝ) ^ 2) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
    calc (1 + log M) * (2 * ((∑ y, ∑ z, ‖v y - v z‖ ^ 2) / (2 * (n : ℝ) ^ 2)))
        ≤ 4 * (((topLevel n m hm1 hmn : ℕ) : ℝ) + log (2 * n / m)) ^ 2 * (2 * H) :=
          mul_le_mul hJΛ (by linarith) (by positivity) (by positivity)
      _ ≤ 58982400 * (((topLevel n m hm1 hmn : ℕ) : ℝ) + log (2 * n / m)) ^ 2 * H := by
          have := mul_nonneg (sq_nonneg (((topLevel n m hm1 hmn : ℕ) : ℝ) + log (2 * n / m))) hH0
          nlinarith

theorem stepCost_mul_sum_eq {v : Fin n → Pt n} {J : ℕ} {T : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hT : IsStochasticFrom T J) {i : ℕ} (hi : i + 1 ≤ J) :
    ∑ ω, stepCost v J i ω * chainLaw J T ω =
      10 / 3 * ((i : ℝ) + 1) ^ 2 *
        ((n : ℝ)⁻¹ * ∑ y, ∑ z, T (i + 1) y z * ‖v y - v z‖ ^ 2) := by
  have h := sum_pair_mul_chainLaw J T hT i hi
    (fun y z => 10 / 3 * ((i : ℝ) + 1) ^ 2 * ‖v y - v z‖ ^ 2)
  have e : ∀ ω : Fin (J + 1) → Fin n, stepCost v J i ω =
      10 / 3 * ((i : ℝ) + 1) ^ 2 * ‖v (ω ⟨i, by omega⟩) - v (ω ⟨i + 1, by omega⟩)‖ ^ 2 :=
    fun ω => by
      unfold stepCost stepDist
      rw [dite_eq_left hi]
  rw [Finset.sum_congr rfl fun ω _ => by rw [e ω], h]
  rw [mul_left_comm]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

theorem transport_bound {v : Fin n → Pt n} (hn : 2 ≤ n) {M H : ℝ} (hM1 : 1 ≤ M) (hMn : M ≤ n)
    (hH : IsTruncatedBound M v H) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (1 + log M) * avgSub n m
        (fun B => transportCost v (topLevel n m hm1 hmn) (chainKernel v m hm1 hmn) m B) ≤
      25560000000000 * (1 + log (2 * n / m)) ^ 2 * H := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlM : 0 ≤ log M := Real.log_nonneg hM1
  have hH41 := sum_sq_sub_le_of_isTruncatedBound (v := v) hM1 (by omega) hH
  have hH0 : 0 ≤ H := le_trans (div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) hH41
  have hΛ : log 2 ≤ log (2 * n / m) := by
    refine Real.log_le_log two_pos ?_
    rw [le_div_iff₀ hm0]
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  set J := topLevel n m hm1 hmn with hJdef
  set T := chainKernel v m hm1 hmn with hTdef
  set Λ := log (2 * n / m) with hΛdef
  have hT : IsStochasticFrom T J := isStochasticFrom_chainKernel v hm1 hmn J
  obtain ⟨hJ1, hJn⟩ := topLevel_spec (n := n) hm1 hmn
  set K' : ℕ → ℝ := fun i => if i < J then (scale n m i : ℝ) else n with hK'
  set e : ℕ → ℝ := fun i => if i = 0 then exp (-(1 / 20)) else
    if i ≤ J then exp (-((m : ℝ) / n * K' i) / 20) else 0 with he
  have he0 : ∀ i, 0 ≤ e i := fun i => by
    simp only [he]
    split_ifs <;> first | exact (exp_pos _).le | exact le_rfl
  have hK0 : ∀ i, 0 ≤ K' i := fun i => by
    simp only [hK']
    split_ifs <;> positivity
  have he1 : ∀ i, e i ≤ 1 := fun i => by
    simp only [he]
    split_ifs with h0 h1
    · exact Real.exp_le_one_iff.2 (by norm_num)
    · refine Real.exp_le_one_iff.2 ?_
      have : 0 ≤ (m : ℝ) / n * K' i := mul_nonneg (by positivity) (hK0 i)
      linarith
    · norm_num
  have htail : ∀ i ≤ J, ∀ ω, avgSub n m (fun B => (if 3 / 2 < levelDensity J T m B i ω then 1
      else 0) + max (levelDensity J T m B i ω - 2) 0) ≤ 6 * e i := by
    intro i hi ω
    simp only [levelDensity_eq hi]
    have hTi : IsStochasticFrom T i := fun k hk hki => hT k hk (by omega)
    obtain ⟨hq0, -, hq1⟩ := kernelProd_facts i hTi
    by_cases h0 : i = 0
    · subst h0
      refine (avg_tail_crude hmn hm1 _ (fun x => hq0 _ _) (hq1 _)).trans ?_
      have : e 0 = exp (-(1 / 20)) := by simp only [he, ite_eq_left rfl]
      rw [this]
      have := Real.add_one_le_exp (-(1 / 20) : ℝ)
      linarith
    by_cases hlt : i < J
    · have hsc := scale_le_of_lt_topLevel hm1 hmn (by omega) hlt
      obtain ⟨hTle, -⟩ := chainKernel_spec v hm1 hmn ⟨by omega, hsc⟩
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hK0 : (0 : ℝ) < scale n m (k + 1) := by
        have := one_le_scale (n := n) hm1 hmn (k + 1)
        exact_mod_cast (show 0 < scale n m (k + 1) by omega)
      have hqK : ∀ x, (scale n m (k + 1) : ℝ) * kernelProd T (k + 1) x (ω ⟨k + 1, by omega⟩) ≤ 1 :=
        fun x => by
          have := kernelProd_le hTi (c := ((scale n m (k + 1) : ℕ) : ℝ)⁻¹) hTle x
            (ω ⟨k + 1, by omega⟩)
          calc (scale n m (k + 1) : ℝ) * kernelProd T (k + 1) x (ω ⟨k + 1, by omega⟩)
              ≤ (scale n m (k + 1) : ℝ) * ((scale n m (k + 1) : ℕ) : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left this hK0.le
            _ = 1 := mul_inv_cancel₀ hK0.ne'
      have hs : 1 ≤ (m : ℝ) / n * scale n m (k + 1) := by
        have := two_pow_le_scale_mul (n := n) hm1 (by omega) (k + 1)
        have h2 : (1 : ℝ) ≤ 2 ^ (k + 1 - 1) := one_le_pow₀ one_le_two
        linarith
      refine (avg_tail_le hmn hm1 _ (fun x => hq0 _ _) (hq1 _) hqK hs).trans ?_
      have : e (k + 1) = exp (-((m : ℝ) / n * scale n m (k + 1)) / 20) := by
        simp only [he, hK', ite_eq_right (show k + 1 ≠ 0 by omega), ite_eq_left hi, ite_eq_left hlt]
      rw [this]
      linarith [exp_pos (-((m : ℝ) / n * scale n m (k + 1)) / 20)]
    · have hiJ : i = J := le_antisymm hi (not_lt.1 hlt)
      subst hiJ
      have htop := chainKernel_top v hm1 hmn
      have hqn : ∀ x, kernelProd T J x (ω ⟨J, by omega⟩) = (n : ℝ)⁻¹ := fun x =>
        kernelProd_top hJ1 hT htop x _
      have hqK : ∀ x, (n : ℝ) * kernelProd T J x (ω ⟨J, by omega⟩) ≤ 1 := fun x => by
        rw [hqn, mul_inv_cancel₀ hn0.ne']
      have hs : 1 ≤ (m : ℝ) / n * n := by
        rw [div_mul_cancel₀ _ hn0.ne']
        exact_mod_cast hm1
      have h := avg_tail_le (K := n) hmn hm1 _ (fun x => hq0 _ _) (hq1 _) hqK hs
      refine h.trans ?_
      have : e J = exp (-((m : ℝ) / n * n) / 20) := by
        simp only [he, hK', ite_eq_right h0, ite_eq_left le_rfl, ite_eq_right (lt_irrefl J)]
      rw [this]
      linarith [exp_pos (-((m : ℝ) / n * n) / 20)]
  have hdecay : ∀ i, 9 ≤ i → e i ≤ exp (-((i : ℝ) + 3)) := by
    intro i hi9
    have h20 := two_pow_ge i hi9
    by_cases hiJ : i ≤ J
    · have hval : e i = exp (-((m : ℝ) / n * K' i) / 20) := by
        simp only [he, ite_eq_right (show i ≠ 0 by omega), ite_eq_left hiJ]
      rw [hval]
      refine Real.exp_le_exp.2 ?_
      have hge : (2 : ℝ) ^ (i - 1) ≤ (m : ℝ) / n * K' i := by
        by_cases hlt : i < J
        · simp only [hK', ite_eq_left hlt]
          exact two_pow_le_scale_mul hm1 (by omega) i
        · have hiJ' : i = J := le_antisymm hiJ (not_lt.1 hlt)
          simp only [hK', ite_eq_right hlt]
          rw [div_mul_cancel₀ _ hn0.ne']
          have hsc := scale_le_of_lt_topLevel hm1 hmn (j := J - 1) (by omega) (by omega)
          have h1 := two_pow_le_scale_mul (n := n) hm1 (by omega) (J - 1)
          have h2 : (2 * scale n m (J - 1) : ℝ) ≤ n := by exact_mod_cast hsc
          have h3 : (m : ℝ) / n * scale n m (J - 1) ≤ m / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hn0 (by norm_num)]
            nlinarith
          have e2 : (2 : ℝ) ^ (i - 1) = 2 * 2 ^ (J - 1 - 1) := by
            rw [hiJ', ← pow_succ']
            congr 1
            omega
          rw [e2]
          linarith
      linarith
    · have hval : e i = 0 := by simp only [he, ite_eq_right (show i ≠ 0 by omega), ite_eq_right hiJ]
      rw [hval]
      exact (exp_pos _).le
  have hcost := avg_transportCost_le v hT hmn (fun i => 6 * e i) htail
  have hws := weight_sum_le J e he0 he1 hdecay
  set C1 : ℝ := 10 / 3 * 58982400 * (1 + Λ) ^ 2 * H with hC1
  have hC10 : 0 ≤ C1 := by positivity
  have hper : ∀ i ∈ range J, (1 + log M) * ∑ ω, stepCost v J i ω * chainLaw J T ω ≤
      C1 * ((i : ℝ) + 1) ^ 4 := fun i hi => by
    have hiJ := Finset.mem_range.1 hi
    rw [stepCost_mul_sum_eq hT (by omega)]
    have h1 := level_cost_le (v := v) hn hM1 hMn hH hm1 hmn (j := i + 1) (by omega) (by omega)
    push_cast at h1
    have h2 : ((i : ℝ) + 1 + Λ) ^ 2 ≤ ((i : ℝ) + 1) ^ 2 * (1 + Λ) ^ 2 := by
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hΛ0 : 0 ≤ Λ := le_trans hl2.le hΛ
      have : (i : ℝ) + 1 + Λ ≤ ((i : ℝ) + 1) * (1 + Λ) := by nlinarith
      calc ((i : ℝ) + 1 + Λ) ^ 2 ≤ (((i : ℝ) + 1) * (1 + Λ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) this 2
        _ = _ := by ring
    have h3 : 58982400 * ((i : ℝ) + 1 + Λ) ^ 2 * H ≤
        58982400 * (((i : ℝ) + 1) ^ 2 * (1 + Λ) ^ 2) * H := by
      have := mul_le_mul_of_nonneg_right h2 hH0
      nlinarith
    have h4 : 0 ≤ 10 / 3 * ((i : ℝ) + 1) ^ 2 := by positivity
    calc (1 + log M) * (10 / 3 * ((i : ℝ) + 1) ^ 2 *
          ((n : ℝ)⁻¹ * ∑ y, ∑ z, T (i + 1) y z * ‖v y - v z‖ ^ 2))
        = 10 / 3 * ((i : ℝ) + 1) ^ 2 * ((1 + log M) *
          ((n : ℝ)⁻¹ * ∑ y, ∑ z, T (i + 1) y z * ‖v y - v z‖ ^ 2)) := by ring
      _ ≤ 10 / 3 * ((i : ℝ) + 1) ^ 2 * (58982400 * (((i : ℝ) + 1) ^ 2 * (1 + Λ) ^ 2) * H) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) h4
      _ = C1 * ((i : ℝ) + 1) ^ 4 := by rw [hC1]; ring
  have hw0 : ∀ i, 0 ≤ 6 * e i + 2 * min 1 (capacityWeight (fun i => 6 * e i) J i) := fun i => by
    have h1 : 0 ≤ capacityWeight (fun i => 6 * e i) J i :=
      Finset.sum_nonneg fun h _ => by linarith [he0 (h - 1), he0 h]
    linarith [he0 i, le_min zero_le_one h1]
  calc (1 + log M) * avgSub n m (fun B => transportCost v J T m B)
      ≤ (1 + log M) * ∑ i ∈ range J, (∑ ω, stepCost v J i ω * chainLaw J T ω) *
          (6 * e i + 2 * min 1 (capacityWeight (fun i => 6 * e i) J i)) :=
        mul_le_mul_of_nonneg_left hcost (by linarith)
    _ = ∑ i ∈ range J, ((1 + log M) * ∑ ω, stepCost v J i ω * chainLaw J T ω) *
          (6 * e i + 2 * min 1 (capacityWeight (fun i => 6 * e i) J i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ range J, C1 * ((i : ℝ) + 1) ^ 4 *
          (6 * e i + 2 * min 1 (capacityWeight (fun i => 6 * e i) J i)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hper i hi) (hw0 i)
    _ = C1 * ∑ i ∈ range J, ((i : ℝ) + 1) ^ 4 * (6 * e i + 2 * min 1
          (∑ h ∈ Ico (i + 1) (J + 1), (2 * (6 * e (h - 1)) + 6 * e h))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by unfold capacityWeight; ring
    _ ≤ C1 * 130000 := mul_le_mul_of_nonneg_left hws hC10
    _ ≤ 25560000000000 * (1 + Λ) ^ 2 * H := by
        rw [hC1]
        have : 0 ≤ (1 + Λ) ^ 2 * H := by positivity
        nlinarith

end

end B0167
