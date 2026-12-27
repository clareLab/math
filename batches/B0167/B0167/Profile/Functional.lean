module

public import B0167.Entropy.TruncatedBounds
public import B0167.Graph.RandomWalk

@[expose] public section

namespace B0167

open Finset Real
open B0118 (IsWeight)

noncomputable section

variable {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}

theorem log_two_mul_sum_sq_le_profile (hw : IsWeight w) (hc : IsConnectedWeight w) {m : ℕ}
    (hm : 2 * m ≤ n) {h : Fin n → ℝ} (hcard : 2 * (univ.filter fun x => h x ≠ 0).card ≤ n) :
    log 2 * ∑ x, h x ^ 2 ≤ truncatedProfile w m * edgeEnergy w h := by
  have hU : ∀ x ∉ univ.filter (fun x => h x ≠ 0), h x = 0 := fun x hx => by
    simpa using hx
  rcases Nat.eq_zero_or_pos (univ.filter fun x => h x ≠ 0).card with h0 | h1
  · have hz : h = 0 := funext fun x => hU x (by
      rw [Finset.card_eq_zero] at h0
      rw [h0]
      exact Finset.notMem_empty x)
    rw [hz]
    simp [edgeEnergy_zero]
  have key := log_mul_sum_sq_le hw hc (by omega : m ≤ n) h1 hcard hU
  have hpos : (0 : ℝ) < max (m : ℝ) ((univ.filter fun x => h x ≠ 0).card : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast h1) (le_max_right _ _)
  have hl : log 2 ≤ log (n / max (m : ℝ) ((univ.filter fun x => h x ≠ 0).card : ℝ)) := by
    refine Real.log_le_log two_pos ?_
    rw [le_div_iff₀ hpos]
    have h2 : (2 : ℝ) * m ≤ n := by exact_mod_cast hm
    have h3 : (2 : ℝ) * (univ.filter fun x => h x ≠ 0).card ≤ n := by exact_mod_cast hcard
    rcases le_total (m : ℝ) ((univ.filter fun x => h x ≠ 0).card : ℝ) with h4 | h4
    · rw [max_eq_right h4]
      linarith
    · rw [max_eq_left h4]
      linarith
  exact (mul_le_mul_of_nonneg_right hl (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans key

theorem exists_log_two_mul_sum_sq_sub_le (hw : IsWeight w) (hc : IsConnectedWeight w) {m : ℕ}
    (hm : 2 * m ≤ n) (hn : 2 ≤ n) (g : Fin n → ℝ) :
    ∃ c, log 2 * ∑ x, (g x - c) ^ 2 ≤ truncatedProfile w m * edgeEnergy w g := by
  obtain ⟨c, hc1, hc2⟩ := exists_median (by omega) g
  refine ⟨c, ?_⟩
  have hR : 0 ≤ truncatedProfile w m := truncatedProfile_nonneg hw hc (by omega) hn
  let gp : Fin n → ℝ := fun x => max (g x - c) 0
  let gm : Fin n → ℝ := fun x => max (c - g x) 0
  have hgp : log 2 * ∑ x, gp x ^ 2 ≤ truncatedProfile w m * edgeEnergy w gp := by
    refine log_two_mul_sum_sq_le_profile hw hc hm (le_trans ?_ hc1)
    refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun x hx => ?_)
    simp only [mem_filter, mem_univ, true_and, gp] at hx ⊢
    by_contra hcx
    push Not at hcx
    exact hx (max_eq_right (by linarith))
  have hgm : log 2 * ∑ x, gm x ^ 2 ≤ truncatedProfile w m * edgeEnergy w gm := by
    refine log_two_mul_sum_sq_le_profile hw hc hm (le_trans ?_ hc2)
    refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun x hx => ?_)
    simp only [mem_filter, mem_univ, true_and, gm] at hx ⊢
    by_contra hcx
    push Not at hcx
    exact hx (max_eq_right (by linarith))
  have hpm : edgeEnergy w gp + edgeEnergy w gm ≤ edgeEnergy w g := by
    have := sum_edgeEnergy_le hw.2.2 (univ : Finset Bool)
      (fun s => cond s gp gm) g fun x y => by
        rw [Fintype.sum_bool]
        exact sq_pos_part_add_sq_neg_part (g x) (g y) c
    rw [Fintype.sum_bool] at this
    exact this
  have hcsum : ∑ x, (g x - c) ^ 2 = ∑ x, gp x ^ 2 + ∑ x, gm x ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => sq_sub_eq_pos_part_add_neg_part (g x) c
  rw [hcsum, mul_add]
  have := mul_le_mul_of_nonneg_left hpm hR
  linarith

theorem truncLog_le_level {M A x : ℝ} (hM : 1 ≤ M) (hA : 0 < A) (hx : 0 ≤ x) (i : ℕ)
    (hhi : x ≤ 2 ^ (i + 3) * A) :
    truncLog M (x / A) ≤ 1 + min (log M) (2 * ((i + 3 : ℕ) * log 2)) := by
  have h1 : truncLog M (x / A) ≤ 1 + log M := truncLog_le_one_add_log hM _
  have hc : (1 : ℝ) ≤ ((2 : ℝ) ^ (i + 3)) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
  have h2 : truncLog M (x / A) ≤ 1 + log (((2 : ℝ) ^ (i + 3)) ^ 2) := by
    refine truncLog_le_of_sq_le hM hc ?_
    have h0 : 0 ≤ x / A := div_nonneg hx hA.le
    have h3 : x / A ≤ 2 ^ (i + 3) := (div_le_iff₀ hA).2 hhi
    exact pow_le_pow_left₀ h0 h3 2
  have e : log (((2 : ℝ) ^ (i + 3)) ^ 2) = 2 * ((i + 3 : ℕ) * log 2) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [e] at h2
  rw [← min_add_add_left]
  exact le_min h1 h2

theorem one_add_min_le_level {a : ℝ} (ha : log 2 ≤ a) (j : ℕ) (hj : 1 ≤ j) :
    1 + min a (2 * ((j + 2 : ℕ) * log 2)) ≤ 3.73 * min a (2 * ((j : ℕ) * log 2)) := by
  have hl1 := Real.log_two_gt_d9
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  push_cast
  rcases le_total a (2 * (j * log 2)) with h | h
  · rw [min_eq_left h]
    have := min_le_left a (2 * ((j + 2) * log 2))
    linarith
  · rw [min_eq_right h]
    have := min_le_right a (2 * ((j + 2) * log 2))
    nlinarith

theorem truncatedEnergy_uniform_le_profile (hw : IsWeight w) (hc : IsConnectedWeight w) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) {g : Fin n → ℝ} (hg : ∀ x, 0 ≤ g x) :
    truncatedEnergy ((n : ℝ) / k) (fun _ => (n : ℝ)⁻¹) g ≤
      71 * truncatedProfile w k * (edgeEnergy w g / n) := by
  have hn : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set M : ℝ := (n : ℝ) / k with hMdef
  have hM2 : 2 ≤ M := by
    rw [hMdef, le_div_iff₀ hk0]
    exact_mod_cast hk
  have hM : 1 ≤ M := by linarith
  have hlogM : log 2 ≤ log M := Real.log_le_log two_pos hM2
  have hR : 0 ≤ truncatedProfile w k := truncatedProfile_nonneg hw hc (by omega) hn
  have hD := edgeEnergy_nonneg hw.2.2 g
  have hp : ∀ x : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ => inv_nonneg.2 hn0.le
  have hA2 := l2Norm_sq (g := g) hp
  have hA2' : (n : ℝ) * l2Norm (fun _ => (n : ℝ)⁻¹) g ^ 2 = ∑ x, g x ^ 2 := by
    rw [hA2, ← Finset.mul_sum, mul_inv_cancel_left₀ hn0.ne']
  unfold truncatedEnergy
  beta_reduce
  set A := l2Norm (fun _ => (n : ℝ)⁻¹) g with hAdef
  have hA0 : 0 ≤ A := l2Norm_nonneg _ _
  have hRD : 0 ≤ truncatedProfile w k * edgeEnergy w g := mul_nonneg hR hD
  rcases hA0.eq_or_lt with h0 | hApos
  · rw [← h0] at hA2' ⊢
    simp only [truncWeight_zero]
    have hs : ∑ x, g x ^ 2 = 0 := by rw [← hA2']; ring
    have e : ∑ x : Fin n, (n : ℝ)⁻¹ * (g x ^ 2 * (1 + log M)) =
        (n : ℝ)⁻¹ * (1 + log M) * ∑ x, g x ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, hs, mul_zero]
    positivity
  obtain ⟨c, hcmed⟩ := exists_log_two_mul_sum_sq_sub_le hw hc hk hn g
  let b : ℕ → ℝ := fun i => 2 ^ (i + 1) * A
  have hb : Monotone b := fun i j hij =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hA0
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((∑ x, g x) / A) (one_lt_two : (1 : ℝ) < 2)
  let h : ℕ → Fin n → ℝ := fun i x => min (max (g x) (b i)) (b (i + 1)) - b i
  let U : ℕ → Finset (Fin n) := fun i => univ.filter fun x => b i < g x
  let l : ℕ → ℝ := fun i => min (log M) (2 * ((i + 1 : ℕ) * log 2))
  have hl0 : ∀ i, 0 ≤ l i := fun i =>
    le_min (Real.log_nonneg hM) (by positivity)
  have hcardU : ∀ i, ((U i).card : ℝ) * ((2 : ℝ) ^ (i + 1)) ^ 2 ≤ n := fun i =>
    card_mul_sq_le hg hApos hA2' i
  have hpt : ∀ x, truncWeight M A (g x) ≤
      (1 + log 16) * (g x - A) ^ 2 + 59.68 * ∑ i ∈ range (N + 1), h i x ^ 2 * l i := by
    intro x
    have hsum0 : 0 ≤ ∑ i ∈ range (N + 1), h i x ^ 2 * l i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hl0 i)
    by_cases hx4 : g x ≤ 4 * A
    · have := truncWeight_le_of_le_four hM hApos (hg x) hx4
      linarith
    push Not at hx4
    have hgN : g x ≤ 2 ^ (N + 3) * A := by
      have h1 : g x ≤ ∑ y, g y := Finset.single_le_sum (fun y _ => hg y) (mem_univ x)
      have h2 : ∑ y, g y < 2 ^ N * A := by
        rw [div_lt_iff₀ hApos] at hN
        exact hN
      have h3 : (2 : ℝ) ^ N ≤ 2 ^ (N + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hP : ∃ i : ℕ, g x ≤ 2 ^ (i + 3) * A := ⟨N, hgN⟩
    classical
    let i₀ := Nat.find hP
    have hhi : g x ≤ 2 ^ (i₀ + 3) * A := Nat.find_spec hP
    have hlo : 2 ^ (i₀ + 2) * A < g x := by
      rcases Nat.eq_zero_or_pos i₀ with h0 | h0
      · rw [h0]
        norm_num
        linarith
      · have := Nat.find_min hP (show i₀ - 1 < i₀ by omega)
        push Not at this
        rw [show i₀ - 1 + 3 = i₀ + 2 by omega] at this
        exact this
    have hi₀N : i₀ ∈ range (N + 1) := by
      have h1 : i₀ ≤ N := Nat.find_min' hP hgN
      rw [Finset.mem_range]
      omega
    have hbi : b (i₀ + 1) ≤ g x := by
      show 2 ^ (i₀ + 1 + 1) * A ≤ g x
      rw [show i₀ + 1 + 1 = i₀ + 2 by omega]
      exact hlo.le
    have hhx : h i₀ x = 2 ^ (i₀ + 1) * A := by
      show min (max (g x) (b i₀)) (b (i₀ + 1)) - b i₀ = 2 ^ (i₀ + 1) * A
      rw [max_eq_left ((hb (Nat.le_succ i₀)).trans hbi), min_eq_right hbi]
      show 2 ^ (i₀ + 1 + 1) * A - 2 ^ (i₀ + 1) * A = 2 ^ (i₀ + 1) * A
      ring
    have hT := truncLog_le_level hM hApos (hg x) i₀ hhi
    have hlev := one_add_min_le_level hlogM (i₀ + 1) (by omega)
    rw [show i₀ + 1 + 2 = i₀ + 3 by omega] at hlev
    have hTl : truncLog M (g x / A) ≤ 3.73 * l i₀ := hT.trans hlev
    have hg16 : (g x - A) ^ 2 ≤ 16 * h i₀ x ^ 2 := by
      rw [hhx]
      have e : (2 : ℝ) ^ (i₀ + 3) = 4 * 2 ^ (i₀ + 1) := two_pow_add_three i₀
      rw [e] at hhi
      have h1 : 0 ≤ g x - A := by linarith
      have h2 : g x - A ≤ 4 * (2 ^ (i₀ + 1) * A) := by linarith
      nlinarith
    have hsingle : h i₀ x ^ 2 * l i₀ ≤ ∑ i ∈ range (N + 1), h i x ^ 2 * l i :=
      Finset.single_le_sum (f := fun i => h i x ^ 2 * l i)
        (fun i _ => mul_nonneg (sq_nonneg _) (hl0 i)) hi₀N
    rw [truncWeight_of_ne hApos.ne']
    have hT1 := one_le_truncLog M (g x / A)
    have h1 : (g x - A) ^ 2 * truncLog M (g x / A) ≤ (16 * h i₀ x ^ 2) * (3.73 * l i₀) :=
      mul_le_mul hg16 hTl (by linarith) (by positivity)
    have h16 := mul_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)] :
      (0 : ℝ) ≤ 1 + log 16) (sq_nonneg (g x - A))
    linarith
  have hlevel : ∀ i, l i * ∑ x, h i x ^ 2 ≤ truncatedProfile w k * edgeEnergy w (h i) := by
    intro i
    have hsupp : ∀ x ∉ U i, h i x = 0 := fun x hx => by
      have hx' : g x ≤ b i := by
        simp only [U, mem_filter, mem_univ, true_and, not_lt] at hx
        exact hx
      show min (max (g x) (b i)) (b (i + 1)) - b i = 0
      rw [max_eq_right hx', min_eq_left (hb (Nat.le_succ i)), sub_self]
    rcases Nat.eq_zero_or_pos (U i).card with h0 | h1
    · have hz : h i = 0 := funext fun x => hsupp x (by
        rw [Finset.card_eq_zero] at h0
        rw [h0]
        exact Finset.notMem_empty x)
      rw [hz]
      simp [edgeEnergy_zero]
    · have h4 : (4 : ℝ) ≤ ((2 : ℝ) ^ (i + 1)) ^ 2 := by
        calc (4 : ℝ) = (2 ^ 1) ^ 2 := by norm_num
          _ ≤ ((2 : ℝ) ^ (i + 1)) ^ 2 := pow_le_pow_left₀ (by norm_num)
              (pow_le_pow_right₀ (by norm_num) (by omega)) 2
      have h2 : 2 * (U i).card ≤ n := by
        have := hcardU i
        have h5 : (2 : ℝ) * (U i).card ≤ n := by
          nlinarith [(Nat.cast_nonneg (U i).card : (0 : ℝ) ≤ _)]
        exact_mod_cast h5
      have key := log_mul_sum_sq_le hw hc (by omega : k ≤ n) h1 h2 hsupp
      have hUpos : (0 : ℝ) < (U i).card := by exact_mod_cast h1
      have hli : l i ≤ log ((n : ℝ) / max (k : ℝ) ((U i).card : ℝ)) := by
        rcases le_total (k : ℝ) ((U i).card : ℝ) with h6 | h6
        · rw [max_eq_right h6]
          refine (min_le_right _ _).trans ?_
          have e1 : 2 * ((i + 1 : ℕ) * log 2) = log (((2 : ℝ) ^ (i + 1)) ^ 2) := by
            rw [Real.log_pow, Real.log_pow]
            push_cast
            ring
          rw [e1]
          refine Real.log_le_log (by positivity) ?_
          rw [le_div_iff₀ hUpos, mul_comm]
          exact hcardU i
        · rw [max_eq_left h6]
          exact min_le_left _ _
      exact (mul_le_mul_of_nonneg_right hli (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
        key
  have hhigh : ∑ x, ∑ i ∈ range (N + 1), h i x ^ 2 * l i ≤
      truncatedProfile w k * edgeEnergy w g := by
    rw [Finset.sum_comm]
    calc ∑ i ∈ range (N + 1), ∑ x, h i x ^ 2 * l i
        = ∑ i ∈ range (N + 1), l i * ∑ x, h i x ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ i ∈ range (N + 1), truncatedProfile w k * edgeEnergy w (h i) :=
          Finset.sum_le_sum fun i _ => hlevel i
      _ = truncatedProfile w k * ∑ i ∈ range (N + 1), edgeEnergy w (h i) := by
          rw [Finset.mul_sum]
      _ ≤ truncatedProfile w k * edgeEnergy w g := by
          refine mul_le_mul_of_nonneg_left ?_ hR
          exact sum_edgeEnergy_le hw.2.2 _ h g fun x y =>
            sum_sq_clamp_sub_le b hb (g x) (g y) (N + 1)
  have hA' := sum_sq_sub_le_two_mul (by omega) hg hA0 hA2' c
  have hs0 : 0 ≤ ∑ x, (g x - c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl16 := log_sixteen_lt
  have hl2 := Real.log_two_gt_d9
  have hlowc : 2 * (1 + log 16) * ∑ x, (g x - c) ^ 2 ≤
      10.89 * (truncatedProfile w k * edgeEnergy w g) := by
    have h1 : 2 * (1 + log 16) ≤ 10.89 * log 2 := by linarith
    nlinarith
  have htot : ∑ x, truncWeight M A (g x) ≤ 70.57 * (truncatedProfile w k * edgeEnergy w g) := by
    calc ∑ x, truncWeight M A (g x)
        ≤ ∑ x, ((1 + log 16) * (g x - A) ^ 2 +
            59.68 * ∑ i ∈ range (N + 1), h i x ^ 2 * l i) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = (1 + log 16) * ∑ x, (g x - A) ^ 2 +
            59.68 * ∑ x, ∑ i ∈ range (N + 1), h i x ^ 2 * l i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 70.57 * (truncatedProfile w k * edgeEnergy w g) := by
          have hl16' : 0 ≤ 1 + log 16 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16)]
          have := mul_le_mul_of_nonneg_left hA' hl16'
          nlinarith
  rw [← Finset.mul_sum]
  calc (n : ℝ)⁻¹ * ∑ x, truncWeight M A (g x)
      ≤ (n : ℝ)⁻¹ * (70.57 * (truncatedProfile w k * edgeEnergy w g)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.2 hn0.le)
    _ ≤ (n : ℝ)⁻¹ * (71 * (truncatedProfile w k * edgeEnergy w g)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn0.le)
        linarith
    _ = 71 * truncatedProfile w k * (edgeEnergy w g / n) := by
        rw [div_eq_mul_inv]
        ring

end

end B0167
