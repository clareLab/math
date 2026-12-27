module

public import B0167.Exclusion.StepBound
public import B0167.Exclusion.LowerBound
public import B0167.Exclusion.Projection
public import B0167.Graph.RandomWalk
public import B0167.Profile.Functional

@[expose] public section

namespace B0167

open Finset Real
open B0118 (IsWeight)

def ExclusionTruncatedProfile : Prop :=
  ∀ (n s : ℕ) (k : Fin s → ℕ), 2 ≤ s → (∀ a, 1 ≤ k a) → ∑ a, k a = n →
    ∀ w : Matrix (Fin n) (Fin n) ℝ, IsWeight w → IsConnectedWeight w →
      truncatedProfile w (minCount k) * exchangeConstant k (fun _ _ => 1) w ≤ 98304 ∧
        1 ≤ 10 ^ 21 * truncatedProfile w (minCount k) * exchangeConstant k (fun _ _ => 1) w

noncomputable section

variable {n s : ℕ}

theorem avgSub_congr {m : ℕ} {F G : Finset (Fin n) → ℝ}
    (h : ∀ B : Finset (Fin n), B.card = m → F B = G B) : avgSub n m F = avgSub n m G := by
  unfold avgSub
  congr 1
  exact Finset.sum_congr rfl fun B hB => h B (mem_powersetCard.1 hB).2

theorem avgSub_pair_term_le {k : Fin s → ℕ} {M : ℝ} (hM : 1 ≤ M)
    (hMk : M * minCount k = n) (f : (Fin n → Fin s) → ℝ) {m : ℕ} (hmn : m ≤ n) (hn : 0 < n)
    (x y : Fin n) :
    avgSub n m (fun B => if x ∈ B ∧ y ∈ B then
        ∑ σ, fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 *
          ((m : ℝ) / ((B ∩ (univ.filter fun z => σ z = σ x).erase y).card : ℕ) / M) else 0) ≤
      4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 * swapDefect k f x y := by
  have hM0 : 0 < M := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsd := swapDefect_nonneg k f x y
  by_cases hxy : x = y
  · subst hxy
    have h0 : ∀ B : Finset (Fin n), (if x ∈ B ∧ x ∈ B then
        ∑ σ, fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x x)) ^ 2 *
          ((m : ℝ) / ((B ∩ (univ.filter fun z => σ z = σ x).erase x).card : ℕ) / M) else 0) =
        0 := fun B => by simp [Equiv.swap_self]
    refine (avgSub_le fun B _ => le_of_eq (h0 B)).trans ?_
    rw [avgSub_const hmn]
    exact mul_nonneg (by positivity) hsd
  have hP : ∀ σ : Fin n → Fin s, x ∈ (univ.filter fun z => σ z = σ x).erase y :=
    fun σ => Finset.mem_erase.2 ⟨hxy, by simp⟩
  have hPy : ∀ σ : Fin n → Fin s, y ∉ (univ.filter fun z => σ z = σ x).erase y :=
    fun σ => by simp
  have e : ∀ B : Finset (Fin n), (if x ∈ B ∧ y ∈ B then
      ∑ σ, fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 *
        ((m : ℝ) / ((B ∩ (univ.filter fun z => σ z = σ x).erase y).card : ℕ) / M) else 0) =
      ∑ σ, fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 * ((m : ℝ) / M) *
        (if x ∈ B ∧ y ∈ B then
          (((B ∩ (univ.filter fun z => σ z = σ x).erase y).card : ℕ) : ℝ)⁻¹ else 0) :=
    fun B => by
      split_ifs
      · exact Finset.sum_congr rfl fun σ _ => by ring
      · simp
  refine (le_of_eq (avgSub_congr fun B _ => e B)).trans ?_
  rw [avgSub_sum]
  have key : ∀ σ : Fin n → Fin s, avgSub n m (fun B =>
      fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 * ((m : ℝ) / M) *
        (if x ∈ B ∧ y ∈ B then
          (((B ∩ (univ.filter fun z => σ z = σ x).erase y).card : ℕ) : ℝ)⁻¹ else 0)) ≤
      fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 *
        (2 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2) := fun σ => by
    rw [avgSub_mul_left]
    have hU0 : 0 ≤ fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 :=
      mul_nonneg (fieldLaw_one_nonneg σ) (sq_nonneg _)
    by_cases hU : fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 = 0
    · rw [hU, zero_mul, zero_mul, zero_mul]
    have hσ : σ ∈ colourings k :=
      mem_colourings_of_fieldLaw_ne fun h => hU (by rw [h, zero_mul])
    have hpair := avgSub_pair_le (hP σ) (hPy σ) hmn hn
    have hc2 := minCount_le_two_mul_card hσ hxy
    have hcpos : (0 : ℝ) < ((univ.filter fun z => σ z = σ x).erase y).card := by
      exact_mod_cast Finset.card_pos.2 ⟨x, hP σ⟩
    have hc2' : ((minCount k : ℕ) : ℝ) ≤
        2 * (((univ.filter fun z => σ z = σ x).erase y).card : ℝ) := by
      exact_mod_cast hc2
    have hnle : (n : ℝ) ≤ 2 * M * ((univ.filter fun z => σ z = σ x).erase y).card := by
      rw [← hMk]
      have := mul_le_mul_of_nonneg_left hc2' hM0.le
      linarith
    have hq : (m : ℝ) / M * ((m : ℝ) / n / ((univ.filter fun z => σ z = σ x).erase y).card) ≤
        2 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
      rw [show (m : ℝ) / M * ((m : ℝ) / n / ((univ.filter fun z => σ z = σ x).erase y).card) =
          (m : ℝ) ^ 2 / (n * (M * ((univ.filter fun z => σ z = σ x).erase y).card)) by ring]
      rw [div_le_div_iff₀ (mul_pos hn0 (mul_pos hM0 hcpos)) (pow_pos hn0 2)]
      have := mul_le_mul_of_nonneg_left hnle (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * n)
      linarith
    calc fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 * ((m : ℝ) / M) *
          avgSub n m (fun B => if x ∈ B ∧ y ∈ B then
            (((B ∩ (univ.filter fun z => σ z = σ x).erase y).card : ℕ) : ℝ)⁻¹ else 0) ≤
        fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 * ((m : ℝ) / M) *
          ((m : ℝ) / n / ((univ.filter fun z => σ z = σ x).erase y).card) :=
          mul_le_mul_of_nonneg_left hpair (mul_nonneg hU0 (div_nonneg (Nat.cast_nonneg m) hM0.le))
      _ = fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 *
          ((m : ℝ) / M * ((m : ℝ) / n / ((univ.filter fun z => σ z = σ x).erase y).card)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hU0
  refine (Finset.sum_le_sum fun σ _ => key σ).trans (le_of_eq ?_)
  unfold swapDefect
  rw [← Finset.sum_mul]
  ring

theorem avgSub_sum_ent_le {k : Fin s → ℕ} (hn : 2 ≤ n) {M H : ℝ} (hM1 : 1 ≤ M) (hMn : M ≤ n)
    (hMk : M * minCount k = n) {v : Fin n → Pt n} (hH : IsTruncatedBound M v H)
    (f : (Fin n → Fin s) → ℝ) (hv : ∀ x y, swapDefect k f x y ≤ ‖v x - v y‖ ^ 2) {m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (c : Fin s) :
    avgSub n m (fun B => ∑ p, ent (unifOn m B)
        (fun x => siteClassMass B c (fun σ => fieldLaw k (fun _ _ => 1) σ * f σ ^ 2) x p)) ≤
      1456 * H + 288 * 25560000000000 * (1 + log (2 * n / m)) ^ 2 * H := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlM : 0 ≤ log M := Real.log_nonneg hM1
  have h1 : avgSub n m (fun B => ∑ p, ent (unifOn m B)
        (fun x => siteClassMass B c (fun σ => fieldLaw k (fun _ _ => 1) σ * f σ ^ 2) x p)) ≤
      avgSub n m (fun B => 1440 * H + 288 * ((1 + log M) *
          transportCost v (topLevel n m hm1 hmn) (chainKernel v m hm1 hmn) m B) +
        4 * ∑ p, ((m : ℝ) / remainingCount k B p.1 p.2 / M) * variance (unifOn m B)
          (fun x => √(siteClassMass B c
            (fun σ => fieldLaw k (fun _ _ => 1) σ * f σ ^ 2) x p))) := by
    refine avgSub_le fun B hB => ?_
    have h := sum_ent_le_of_isTruncatedBound hn hM1 hMn hH f hv hm1 hmn
      (mem_powersetCard.1 hB).2 c
    linarith
  rw [avgSub_add, avgSub_add, avgSub_const hmn, avgSub_mul_left, avgSub_mul_left,
    avgSub_mul_left] at h1
  have hT := transport_bound hn hM1 hMn hH hm1 hmn
  have hV : avgSub n m (fun B => ∑ p, ((m : ℝ) / remainingCount k B p.1 p.2 / M) *
      variance (unifOn m B) (fun x => √(siteClassMass B c
        (fun σ => fieldLaw k (fun _ _ => 1) σ * f σ ^ 2) x p))) ≤ 4 * H := by
    have h2 : avgSub n m (fun B => ∑ p, ((m : ℝ) / remainingCount k B p.1 p.2 / M) *
        variance (unifOn m B) (fun x => √(siteClassMass B c
          (fun σ => fieldLaw k (fun _ _ => 1) σ * f σ ^ 2) x p))) ≤
        avgSub n m (fun B => ((2 : ℝ) * m ^ 2)⁻¹ * ∑ x, ∑ y, if x ∈ B ∧ y ∈ B then
          ∑ σ, fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 *
            ((m : ℝ) / ((B ∩ (univ.filter fun z => σ z = σ x).erase y).card : ℕ) / M)
          else 0) :=
      avgSub_le fun B hB => sum_variance_le hM1 f hm1 (mem_powersetCard.1 hB).2 c
    have e1 : avgSub n m (fun B => ((2 : ℝ) * m ^ 2)⁻¹ * ∑ x, ∑ y, if x ∈ B ∧ y ∈ B then
          ∑ σ, fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 *
            ((m : ℝ) / ((B ∩ (univ.filter fun z => σ z = σ x).erase y).card : ℕ) / M)
          else 0) = ((2 : ℝ) * m ^ 2)⁻¹ * ∑ x, ∑ y, avgSub n m (fun B => if x ∈ B ∧ y ∈ B then
          ∑ σ, fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 *
            ((m : ℝ) / ((B ∩ (univ.filter fun z => σ z = σ x).erase y).card : ℕ) / M)
          else 0) := by
      rw [avgSub_mul_left, avgSub_sum]
      simp only [avgSub_sum]
    rw [e1] at h2
    have h3 : ∑ x, ∑ y, avgSub n m (fun B => if x ∈ B ∧ y ∈ B then
          ∑ σ, fieldLaw k (fun _ _ => 1) σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 *
            ((m : ℝ) / ((B ∩ (univ.filter fun z => σ z = σ x).erase y).card : ℕ) / M)
          else 0) ≤ ∑ x, ∑ y, 4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 * ‖v x - v y‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        (avgSub_pair_term_le hM1 hMk f hmn hn0 x y).trans
          (mul_le_mul_of_nonneg_left (hv x y) (by positivity))
    have h4 := sum_sq_sub_le_of_isTruncatedBound (v := v) hM1 hn0 hH
    have e : ∑ x, ∑ y, 4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 * ‖v x - v y‖ ^ 2 =
        4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 * ∑ x, ∑ y, ‖v x - v y‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    rw [e] at h3
    have hQ : ∑ x, ∑ y, ‖v x - v y‖ ^ 2 ≤ 2 * (n : ℝ) ^ 2 * H := by
      rw [div_le_iff₀ (mul_pos two_pos (pow_pos hnR 2))] at h4
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) * m ^ 2)⁻¹)
    have h6 := mul_le_mul_of_nonneg_left hQ
      (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2)
    have e2 : ((2 : ℝ) * m ^ 2)⁻¹ * (4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2 * H)) =
        4 * H := by
      field_simp
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) * m ^ 2)⁻¹)
    rw [e2] at h7
    linarith
  linarith

theorem fieldDirichletForm_one_eq (k : Fin s → ℕ) (w : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → Fin s) → ℝ) :
    fieldDirichletForm k (fun _ _ => 1) w f =
      ∑ x, ∑ y, if x < y then w x y * swapDefect k f x y else 0 := by
  unfold fieldDirichletForm swapDefect
  simp only [mul_one, div_one]

theorem fieldDirichletForm_one_nonneg (k : Fin s → ℕ) {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : IsWeight w) (f : (Fin n → Fin s) → ℝ) :
    0 ≤ fieldDirichletForm k (fun _ _ => 1) w f := by
  rw [fieldDirichletForm_one_eq]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact mul_nonneg (hw.2.2 x y) (swapDefect_nonneg k f x y)
  · exact le_rfl

theorem isTruncatedBound_profile {k : Fin s → ℕ} {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : IsWeight w) (hc : IsConnectedWeight w) (hk1 : 1 ≤ minCount k)
    (hk2 : 2 * minCount k ≤ n) (f : (Fin n → Fin s) → ℝ) {v : Fin n → Pt n}
    (hv : ∀ x y, ‖v x - v y‖ ^ 2 ≤ 146 * swapDefect k f x y) :
    IsTruncatedBound ((n : ℝ) / minCount k) v
      (10366 * truncatedProfile w (minCount k) * fieldDirichletForm k (fun _ _ => 1) w f / n) := by
  intro ι _ G hG0 hGL
  have hR := truncatedProfile_nonneg hw hc (by omega : minCount k ≤ n) (by omega)
  have h1 : ∀ j, truncatedEnergy ((n : ℝ) / minCount k) (fun _ => (n : ℝ)⁻¹)
      (fun x => G x j) ≤
      71 * truncatedProfile w (minCount k) * (edgeEnergy w (fun x => G x j) / n) := fun j =>
    truncatedEnergy_uniform_le_profile hw hc hk1 hk2 (fun x => hG0 x j)
  have h2 : ∑ j, edgeEnergy w (fun x => G x j) ≤
      146 * fieldDirichletForm k (fun _ _ => 1) w f := by
    rw [fieldDirichletForm_one_eq]
    unfold edgeEnergy
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hxy : x < y
    · simp only [ite_eq_left hxy]
      rw [← Finset.mul_sum]
      calc w x y * ∑ j, (G x j - G y j) ^ 2 ≤ w x y * ‖v x - v y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hGL x y) (hw.2.2 x y)
        _ ≤ w x y * (146 * swapDefect k f x y) :=
            mul_le_mul_of_nonneg_left (hv x y) (hw.2.2 x y)
        _ = 146 * (w x y * swapDefect k f x y) := by ring
    · simp only [ite_eq_right hxy, Finset.sum_const_zero, mul_zero, le_refl]
  calc ∑ j, truncatedEnergy ((n : ℝ) / minCount k) (fun _ => (n : ℝ)⁻¹) (fun x => G x j) ≤
        ∑ j, 71 * truncatedProfile w (minCount k) * (edgeEnergy w (fun x => G x j) / n) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = 71 * truncatedProfile w (minCount k) / n * ∑ j, edgeEnergy w (fun x => G x j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 71 * truncatedProfile w (minCount k) / n *
          (146 * fieldDirichletForm k (fun _ _ => 1) w f) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (mul_nonneg (by norm_num) hR) (Nat.cast_nonneg n))
    _ = _ := by ring

theorem one_add_log_two_mul_sq_le {t : ℝ} (ht : 1 ≤ t) :
    (1 + log (2 * t)) ^ 2 ≤ 6.25 * √t := by
  have hq1 : 1 ≤ √t := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt ht
  have hu1 : 1 ≤ √(√t) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hq1
  have htq : log t = 2 * log (√t) := by
    rw [Real.log_sqrt (by linarith : (0 : ℝ) ≤ t)]
    ring
  have hqu : log (√t) = 2 * log (√(√t)) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg t)]
    ring
  have hlog2 : log (2 * t) = log 2 + log t := Real.log_mul two_ne_zero (by linarith)
  have hl : log (√(√t)) ≤ log 2 + √(√t) / 2 - 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < √(√t) / 2 by linarith)
    rw [Real.log_div (ne_of_gt (by linarith)) two_ne_zero] at h
    linarith
  have hl2 := Real.log_two_lt_d9
  have hpos : 0 ≤ 1 + log (2 * t) := by
    have : 0 ≤ log (2 * t) := Real.log_nonneg (by linarith)
    linarith
  have hb : 1 + log (2 * t) ≤ 2.5 * √(√t) := by
    rw [hlog2, htq, hqu]
    linarith
  have hu2 : √(√t) ^ 2 = √t := Real.sq_sqrt (by linarith)
  calc (1 + log (2 * t)) ^ 2 ≤ (2.5 * √(√t)) ^ 2 := pow_le_pow_left₀ hpos hb 2
    _ = 6.25 * √t := by
      rw [mul_pow, hu2]
      norm_num

theorem sum_inv_sqrt_le (N : ℕ) : ∑ j ∈ range N, (√((j : ℝ) + 1))⁻¹ ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have ha := Real.sqrt_nonneg (N : ℝ)
    have hb : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have ha2 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
    have hb2 : √((N : ℝ) + 1) ^ 2 = N + 1 := Real.sq_sqrt (by positivity)
    have h1 : 1 ≤ √((N : ℝ) + 1) * (2 * √((N : ℝ) + 1) - 2 * √(N : ℝ)) := by
      nlinarith [sq_nonneg (√(N : ℝ) - √((N : ℝ) + 1))]
    have key : (√((N : ℝ) + 1))⁻¹ ≤ 2 * √((N : ℝ) + 1) - 2 * √(N : ℝ) :=
      calc (√((N : ℝ) + 1))⁻¹ = (√((N : ℝ) + 1))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (√((N : ℝ) + 1))⁻¹ *
            (√((N : ℝ) + 1) * (2 * √((N : ℝ) + 1) - 2 * √(N : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hb.le)
        _ = 2 * √((N : ℝ) + 1) - 2 * √(N : ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
    push_cast
    linarith

theorem sum_one_add_log_sq_le (n : ℕ) :
    ∑ j ∈ range n, (1 + log (2 * n / ((j + 1 : ℕ) : ℝ))) ^ 2 ≤ (12.5 : ℝ) * n := by
  have h1 : ∀ j ∈ range n, (1 + log (2 * n / ((j + 1 : ℕ) : ℝ))) ^ 2 ≤
      6.25 * (√(n : ℝ) * (√((j : ℝ) + 1))⁻¹) := fun j hj => by
    have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
    have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have ht : 1 ≤ (n : ℝ) / ((j : ℝ) + 1) := by
      rw [le_div_iff₀ hj0, one_mul]
      exact_mod_cast hj'
    have e : 2 * (n : ℝ) / ((j + 1 : ℕ) : ℝ) = 2 * ((n : ℝ) / ((j : ℝ) + 1)) := by
      push_cast
      ring
    rw [e]
    refine (one_add_log_two_mul_sq_le ht).trans (le_of_eq ?_)
    rw [Real.sqrt_div' _ hj0.le, div_eq_mul_inv]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := sum_inv_sqrt_le n
  have h3 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (n : ℝ))
  nlinarith

theorem ent_le_profile_mul_dirichletForm {k : Fin s → ℕ} (hs : 2 ≤ s) (hk1 : ∀ a, 1 ≤ k a)
    (hk : ∑ a, k a = n) {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hc : IsConnectedWeight w) (f : (Fin n → Fin s) → ℝ) :
    ent (fieldLaw k (fun _ _ => 1)) (fun σ => f σ ^ 2) ≤
      10 ^ 21 * truncatedProfile w (minCount k) * fieldDirichletForm k (fun _ _ => 1) w f := by
  have hn := two_le_of_sum hs hk1 hk
  obtain ⟨a, hma, hmin⟩ := exists_minCount hs k
  have hka := two_mul_minCount_le hs hk hmin
  rw [hma] at hka
  have hk1' : 1 ≤ minCount k := hma ▸ hk1 a
  have hR0 : 0 ≤ truncatedProfile w (minCount k) :=
    truncatedProfile_nonneg hw hc (by omega) hn
  have hE0 := fieldDirichletForm_one_nonneg k hw f
  have hkR : (0 : ℝ) < minCount k := by exact_mod_cast hk1'
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM1 : 1 ≤ (n : ℝ) / minCount k := by
    rw [le_div_iff₀ hkR, one_mul]
    exact_mod_cast (by omega : minCount k ≤ n)
  have hMn : (n : ℝ) / minCount k ≤ n := by
    rw [div_le_iff₀ hkR]
    have : (1 : ℝ) ≤ minCount k := by exact_mod_cast hk1'
    nlinarith
  have hMk : (n : ℝ) / minCount k * minCount k = n := div_mul_cancel₀ (n : ℝ) hkR.ne'
  obtain ⟨v, hv⟩ := exists_embedding_swapDefect (by omega : 1 ≤ n) (by omega : 1 ≤ s) hk f
  have hHt := isTruncatedBound_profile hw hc hk1' hka f (fun x y => (hv x y).2)
  have hH0 : 0 ≤ 10366 * truncatedProfile w (minCount k) *
      fieldDirichletForm k (fun _ _ => 1) w f / n :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR0) hE0) hnR.le
  have hμ1 := (isLaw_fieldLaw (k := k) (A := fun _ _ => (1 : ℝ)) (fun _ _ => one_pos) hk).2
  rw [ent_eq_sum_avgSub (fun σ => fieldLaw_one_nonneg σ) hμ1
    (fun σ h => mem_colourings_of_fieldLaw_ne h) (fun σ x y => fieldLaw_one_comp (Equiv.swap x y) σ)
    ⟨0, by omega⟩ f]
  have hstep := fun j (hj : j ∈ range n) => avgSub_sum_ent_le hn hM1 hMn hMk hHt f
    (fun x y => (hv x y).1) (Nat.succ_pos j) (Finset.mem_range.1 hj) ⟨0, by omega⟩
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set H := 10366 * truncatedProfile w (minCount k) * fieldDirichletForm k (fun _ _ => 1) w f / n
    with hH
  have e : ∑ j ∈ range n, 288 * 25560000000000 * (1 + log (2 * n / ((j + 1 : ℕ) : ℝ))) ^ 2 * H =
      288 * 25560000000000 * H * ∑ j ∈ range n, (1 + log (2 * n / ((j + 1 : ℕ) : ℝ))) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have hsum := sum_one_add_log_sq_le n
  have h1 := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (by norm_num) hH0 : (0 : ℝ) ≤ 288 * 25560000000000 * H)
  have hnH : (n : ℝ) * H = 10366 * truncatedProfile w (minCount k) *
      fieldDirichletForm k (fun _ _ => 1) w f := by
    rw [hH, mul_div_assoc', mul_div_cancel_left₀ _ hnR.ne']
  have hRE := mul_nonneg hR0 hE0
  have h2 : (n : ℝ) * (1456 * H) + 288 * 25560000000000 * H * (12.5 * n) =
      (1456 + 288 * 25560000000000 * 12.5) * ((n : ℝ) * H) := by ring
  rw [hnH] at h2
  linarith

theorem exists_ent_fieldLaw_pos {k : Fin s → ℕ} (hs : 2 ≤ s) (hk1 : ∀ a, 1 ≤ k a)
    (hk : ∑ a, k a = n) :
    ∃ f : (Fin n → Fin s) → ℝ, 0 < ent (fieldLaw k (fun _ _ => 1)) (fun σ => f σ ^ 2) := by
  obtain ⟨σ₀, hσ₀⟩ := colourings_nonempty hk
  have hex : ∀ a : Fin s, ∃ x, σ₀ x = a := fun a => by
    have h := (mem_filter.1 hσ₀).2 a
    have h' : 0 < (univ.filter fun x => σ₀ x = a).card := by
      rw [h]
      exact hk1 a
    obtain ⟨x, hx⟩ := Finset.card_pos.1 h'
    exact ⟨x, (mem_filter.1 hx).2⟩
  obtain ⟨x, hx⟩ := hex ⟨0, by omega⟩
  obtain ⟨y, hy⟩ := hex ⟨1, by omega⟩
  have hne : σ₀ ∘ Equiv.swap x y ≠ σ₀ := fun h => by
    have h' := congrFun h x
    simp [Equiv.swap_apply_left, hx, hy] at h'
  have hmem : σ₀ ∘ Equiv.swap x y ∈ colourings k := comp_mem_colourings hσ₀ _
  have hN : 2 ≤ (colourings (n := n) k).card := by
    have hsub : ({σ₀, σ₀ ∘ Equiv.swap x y} : Finset (Fin n → Fin s)) ⊆ colourings k := by
      intro σ hσ
      rw [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with h | h
      · rw [h]
        exact hσ₀
      · rw [h]
        exact hmem
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne)] at h2
    exact h2
  refine ⟨fun σ => if σ = σ₀ then 1 else 0, ?_⟩
  unfold ent
  beta_reduce
  have e1 : ∀ σ, fieldLaw k (fun _ _ => 1) σ * ((if σ = σ₀ then (1 : ℝ) else 0) ^ 2 *
      log ((if σ = σ₀ then (1 : ℝ) else 0) ^ 2)) = 0 := fun σ => by
    split_ifs <;> simp
  have e2 : ∑ σ, fieldLaw k (fun _ _ => 1) σ * (if σ = σ₀ then (1 : ℝ) else 0) ^ 2 =
      ((colourings (n := n) k).card : ℝ)⁻¹ := by
    have e3 : ∀ σ, fieldLaw k (fun _ _ => 1) σ * (if σ = σ₀ then (1 : ℝ) else 0) ^ 2 =
        if σ = σ₀ then fieldLaw k (fun _ _ => 1) σ else 0 := fun σ => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun σ _ => e3 σ, Finset.sum_ite_eq', ite_eq_left (mem_univ _),
      fieldLaw_one_eq, ite_eq_left hσ₀]
  rw [Finset.sum_congr rfl fun σ _ => e1 σ, Finset.sum_const_zero, e2, zero_sub, Real.log_inv,
    mul_neg, neg_neg]
  have hNpos : (1 : ℝ) < (colourings (n := n) k).card := by exact_mod_cast hN
  exact mul_pos (inv_pos.2 (by linarith)) (Real.log_pos hNpos)

theorem one_le_profile_mul_exchangeConstant {k : Fin s → ℕ} (hs : 2 ≤ s)
    (hk1 : ∀ a, 1 ≤ k a) (hk : ∑ a, k a = n) {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hc : IsConnectedWeight w) :
    1 ≤ 10 ^ 21 * truncatedProfile w (minCount k) * exchangeConstant k (fun _ _ => 1) w := by
  have hn := two_le_of_sum hs hk1 hk
  obtain ⟨a, hma, hmin⟩ := exists_minCount hs k
  have hka := two_mul_minCount_le hs hk hmin
  obtain ⟨f₀, hf₀⟩ := exists_ent_fieldLaw_pos hs hk1 hk
  have hR0 : 0 ≤ truncatedProfile w (minCount k) :=
    truncatedProfile_nonneg hw hc (by omega) hn
  have hRpos : 0 < truncatedProfile w (minCount k) := by
    rcases hR0.eq_or_lt with h0 | h0
    · have h := ent_le_profile_mul_dirichletForm hs hk1 hk hw hc f₀
      rw [← h0, mul_zero, zero_mul] at h
      linarith
    · exact h0
  have hC : 0 < (10 : ℝ) ^ 21 * truncatedProfile w (minCount k) := by positivity
  unfold exchangeConstant logSobolevConstant
  have hle : ((10 : ℝ) ^ 21 * truncatedProfile w (minCount k))⁻¹ ≤
      sInf ((fun f => fieldDirichletForm k (fun _ _ => 1) w f /
          ent (fieldLaw k (fun _ _ => 1)) (fun ω => f ω ^ 2)) ''
        {f | 0 < ent (fieldLaw k (fun _ _ => 1)) (fun ω => f ω ^ 2)}) := by
    refine le_csInf ⟨_, ⟨f₀, hf₀, rfl⟩⟩ ?_
    rintro b ⟨f, hf, rfl⟩
    have hf' : 0 < ent (fieldLaw k (fun _ _ => 1)) (fun ω => f ω ^ 2) := hf
    show _ ≤ fieldDirichletForm k (fun _ _ => 1) w f /
      ent (fieldLaw k (fun _ _ => 1)) (fun ω => f ω ^ 2)
    rw [le_div_iff₀ hf']
    have h := ent_le_profile_mul_dirichletForm hs hk1 hk hw hc f
    calc ((10 : ℝ) ^ 21 * truncatedProfile w (minCount k))⁻¹ *
          ent (fieldLaw k (fun _ _ => 1)) (fun ω => f ω ^ 2) ≤
        ((10 : ℝ) ^ 21 * truncatedProfile w (minCount k))⁻¹ *
          ((10 : ℝ) ^ 21 * truncatedProfile w (minCount k) *
            fieldDirichletForm k (fun _ _ => 1) w f) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hC.le)
      _ = fieldDirichletForm k (fun _ _ => 1) w f := inv_mul_cancel_left₀ hC.ne' _
  calc (1 : ℝ) = (10 : ℝ) ^ 21 * truncatedProfile w (minCount k) *
        ((10 : ℝ) ^ 21 * truncatedProfile w (minCount k))⁻¹ := (mul_inv_cancel₀ hC.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hC.le

theorem exclusion_truncated_profile : ExclusionTruncatedProfile := by
  intro n s k hs hk1 hk w hw hc
  refine ⟨?_, one_le_profile_mul_exchangeConstant hs hk1 hk hw hc⟩
  have h := truncatedProfile_mul_exchangeConstant_le (K := 1) le_rfl (A := fun _ _ => 1)
    (fun _ _ => ⟨le_rfl, le_rfl⟩) hs hk1 hk hw hc
  have e : max (98304 * (1 : ℝ) ^ 4) (16384 * (1 : ℝ) ^ 12) = 98304 := by norm_num
  rw [e] at h
  exact h

theorem minCount_one (hn : 1 ≤ n) : minCount (fun _ : Fin n => 1) = 1 := by
  unfold minCount
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ciInf_const

theorem interchange_versus_one_particle : Statements.InterchangeVersusOneParticle := by
  intro n hn w hw hc
  refine ⟨?_, interchangeConstant_le_oneParticleConstant hn hw⟩
  have h1 := truncatedProfile_mul_oneParticleConstant_le_one hn hw hc
  have h2 := one_le_profile_mul_exchangeConstant (k := fun _ : Fin n => 1) hn (fun _ => le_rfl)
    (by simp) hw hc
  rw [minCount_one (by omega)] at h2
  have hR := truncatedProfile_one_pos hn hw hc
  have h3 : (10 : ℝ) ^ (-21 : ℤ) = 1 / 10 ^ 21 := by norm_num [zpow_neg]
  rw [h3]
  unfold interchangeConstant
  refine le_of_mul_le_mul_left ?_ hR
  linarith

end

end B0167
