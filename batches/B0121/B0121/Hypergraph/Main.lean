module

public import B0121.Hypergraph.ConeMoments
public import B0121.Hypergraph.Cut
public import B0121.Hypergraph.Average

@[expose] public section

namespace B0121

open Finset B0049
open scoped RealInnerProductSpace

theorem sum_filter_mem_eq_sum_fiber {J : Type} [Fintype J] {k : ℕ} (σ : J → Fin k)
    (A : Finset (Fin k)) {M : Type*} [AddCommMonoid M] (F : J → M) :
    ∑ j with σ j ∈ A, F j = ∑ i ∈ A, ∑ j with σ j = i, F j := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun j ↦ σ j ∈ A) (t := A) (g := σ)
    (fun j hj ↦ (mem_filter.1 hj).2)]
  refine sum_congr rfl fun i hi ↦ sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h ↦ h.2
  · exact fun h ↦ ⟨h ▸ hi, h⟩

theorem sum_eq_sum_fiber {J : Type} [Fintype J] {k : ℕ} (σ : J → Fin k) {M : Type*}
    [AddCommMonoid M] (F : J → M) : ∑ j, F j = ∑ i, ∑ j with σ j = i, F j :=
  (sum_fiberwise univ σ F).symm

theorem sqrt_div_two_mul_sub_one (k : ℕ) (hk : 2 ≤ k) :
    √((k : ℝ) / (2 * ((k : ℝ) - 1))) = √((k : ℝ) / (k - 1)) * (√2 / 2) := by
  have hK : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k : ℝ) / (2 * ((k : ℝ) - 1)) = (k : ℝ) / (k - 1) * (1 / 2) := by
    field_simp
  have h2 : √(1 / 2 : ℝ) = √2 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  rw [h1, Real.sqrt_mul (div_nonneg (by linarith) (by linarith)), h2]

theorem half_sqrt_add_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (√X + √Y) / 2 ≤ √2 / 2 * √(X + Y) := by
  have h1 : (√X + √Y) ^ 2 ≤ (√2 * √(X + Y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
    nlinarith [Real.sq_sqrt hX, Real.sq_sqrt hY, sq_nonneg (√X - √Y)]
  have h2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  linarith

variable {k n : ℕ}

theorem balanced_cut_bound (hk : 2 ≤ k) (W : Finset (Fin k) → ℝ) (hW : ∀ S, 0 ≤ W S)
    (hW1 : ∀ S, S.card < 2 → W S = 0) (x : Finset (Fin k) → Fin k → EuclideanSpace ℝ (Fin n)) :
    ∃ A : Finset (Fin k), A.card = (k + 1) / 2 ∧ ∀ y z : EuclideanSpace ℝ (Fin n),
      edgeIntrinsicVolumeSum W x - cutDistanceSum W x A y z ≤
        max 0 (√((k : ℝ) / (2 * ((k : ℝ) - 1))) * √(∑ i, weightedDegree W i ^ 2) -
          (2 - √3) / 8 * largeEdgeIncidence W) * ‖y - z‖ := by
  classical
  set σ : Finset (Fin k) × Fin k → Fin k := Prod.snd
  set w : Finset (Fin k) × Fin k → ℝ := fun p ↦ if p.2 ∈ p.1 then W p.1 else 0 with hwdef
  set B : Finset (Fin k) × Fin k → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ if p.2 ∈ p.1 then coneMomentVector p.1 (x p.1) p.2 else 0 with hBdef
  set X : Finset (Fin k) × Fin k → EuclideanSpace ℝ (Fin n) := fun p ↦ x p.1 p.2
  set s : Finset (Fin k) × Fin k → ℝ := fun p ↦ w p * (1 - ‖B p‖) with hsdef
  have hw : ∀ p, 0 ≤ w p := fun p ↦ by simp only [hwdef]; split_ifs <;> simp [hW]
  have hB : ∀ p, ‖B p‖ ≤ 1 := fun p ↦ by
    simp only [hBdef]
    split_ifs
    · exact norm_coneMomentVector_le_one _ _ _
    · simp
  have hs : ∀ p, 0 ≤ s p := fun p ↦ mul_nonneg (hw p) (by linarith [hB p])
  have hsw : ∀ p, s p ≤ w p := fun p ↦ by
    have := mul_le_mul_of_nonneg_left (show 1 - ‖B p‖ ≤ 1 by linarith [norm_nonneg (B p)]) (hw p)
    simpa [hsdef] using this
  have hWe : W ∅ = 0 := hW1 ∅ (by simp)
  have hBs : ∑ p, w p • B p = 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun S _ ↦ ?_
    have e : ∀ i, w (S, i) • B (S, i) = if i ∈ S then W S • coneMomentVector S (x S) i else 0 := by
      intro i
      by_cases hi : i ∈ S <;> simp [hwdef, hBdef, hi]
    rw [sum_congr rfl fun i _ ↦ e i, sum_ite_mem, univ_inter, ← smul_sum]
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    · rw [sum_coneMomentVector h, smul_zero]
  obtain ⟨q, o, hq0, hqs, hqM⟩ := exists_dual_vectors_sum_zero s hs X
  have hH : ∑ p, w p * ⟪B p, X p⟫ = edgeIntrinsicVolumeSum W x := by
    rw [Fintype.sum_prod_type, edgeIntrinsicVolumeSum]
    refine sum_congr rfl fun S _ ↦ ?_
    have e : ∀ i, w (S, i) * ⟪B (S, i), X (S, i)⟫ =
        if i ∈ S then W S * ⟪coneMomentVector S (x S) i, x S i⟫ else 0 := by
      intro i
      by_cases hi : i ∈ S <;> simp [hwdef, hBdef, X, hi]
    rw [sum_congr rfl fun i _ ↦ e i, sum_ite_mem, univ_inter, ← mul_sum]
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h, hWe]
    · rw [sum_inner_coneMomentVector h]
  have hU : ∀ (A : Finset (Fin k)) (y z : EuclideanSpace ℝ (Fin n)),
      ∑ p, w p * ‖X p - if σ p ∈ A then y else z‖ = cutDistanceSum W x A y z := by
    intro A y z
    rw [Fintype.sum_prod_type, cutDistanceSum]
    refine sum_congr rfl fun S _ ↦ ?_
    have e : ∀ i, w (S, i) * ‖X (S, i) - if σ (S, i) ∈ A then y else z‖ =
        if i ∈ S then W S * ‖x S i - if i ∈ A then y else z‖ else 0 := by
      intro i
      by_cases hi : i ∈ S <;> simp [hwdef, X, σ, hi]
    rw [sum_congr rfl fun i _ ↦ e i, sum_ite_mem, univ_inter, ← mul_sum]
  set g : Fin k → EuclideanSpace ℝ (Fin n) := fun i ↦ ∑ p with σ p = i, w p • B p
  set qs : Fin k → EuclideanSpace ℝ (Fin n) := fun i ↦ ∑ p with σ p = i, q p
  set ss : Fin k → ℝ := fun i ↦ ∑ p with σ p = i, s p
  set d : Fin k → ℝ := fun i ↦ ∑ p with σ p = i, w p
  set D := ∑ p, s p
  have hd : ∀ i, d i = weightedDegree W i := by
    intro i
    simp only [d, weightedDegree, sum_filter, Fintype.sum_prod_type, σ]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [sum_ite_eq']
    simp [hwdef]
  have hg0 : ∑ i, g i = 0 := by rw [← sum_eq_sum_fiber σ, hBs]
  have hq0' : ∑ i, qs i = 0 := by rw [← sum_eq_sum_fiber σ, hq0]
  have hsD : ∑ i, ss i = D := (sum_eq_sum_fiber σ s).symm
  have hgn : ∀ i, ‖g i‖ ≤ d i - ss i := by
    intro i
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun p _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw p)]
    have : w p - s p = w p * ‖B p‖ := by simp only [hsdef]; ring
    rw [this]
  have hqn : ∀ i, ‖qs i‖ ≤ ss i := fun i ↦ (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ hqs p)
  have hss0 : ∀ i, 0 ≤ ss i := fun i ↦ sum_nonneg fun p _ ↦ hs p
  have hssd : ∀ i, ss i ≤ d i := fun i ↦ sum_le_sum fun p _ ↦ hsw p
  have hcut : ∀ (A : Finset (Fin k)) (y z : EuclideanSpace ℝ (Fin n)),
      edgeIntrinsicVolumeSum W x - cutDistanceSum W x A y z ≤
        (‖∑ i ∈ A, g i‖ + ‖∑ i ∈ A, qs i‖ / 2 + |∑ i ∈ A, ss i - D / 2| / 2 - D / 4) *
          ‖y - z‖ := by
    intro A y z
    have h := cut_bound σ A y z (fun p ↦ if σ p ∈ A then y else z) (fun _ ↦ rfl) w s hw X B hB
      (fun _ ↦ rfl) hBs q o hq0 hqs hqM
    rw [hH, hU, sum_filter_mem_eq_sum_fiber σ A, sum_filter_mem_eq_sum_fiber σ A,
      sum_filter_mem_eq_sum_fiber σ A] at h
    exact h
  set 𝒜 := powersetCard ((k + 1) / 2) (univ : Finset (Fin k))
  set N := (𝒜.card : ℝ)
  set c := √((k : ℝ) / (k - 1)) with hcdef
  set Rg := √(∑ i, ‖g i‖ ^ 2)
  set Rq := √(∑ i, ‖qs i‖ ^ 2)
  set Rs := √(∑ i, ‖ss i‖ ^ 2)
  have h𝒜 : 𝒜.Nonempty := powersetCard_nonempty.2 (by simp; omega)
  have hsum : ∑ A ∈ 𝒜, (‖(2 : ℝ) • (∑ i ∈ A, g i) - ∑ i, g i‖ / 2 +
      ‖(2 : ℝ) • (∑ i ∈ A, qs i) - ∑ i, qs i‖ / 4 +
        ‖(2 : ℝ) • (∑ i ∈ A, ss i) - ∑ i, ss i‖ / 4) ≤
      ∑ A ∈ 𝒜, c * (Rg / 2 + Rq / 4 + Rs / 4) := by
    rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div, sum_const,
      nsmul_eq_mul]
    have h1 := sum_norm_le hk g
    have h2 := sum_norm_le hk qs
    have h3 := sum_norm_le hk ss
    have e : N * (c * (Rg / 2 + Rq / 4 + Rs / 4)) =
        N * (c * Rg) / 2 + N * (c * Rq) / 4 + N * (c * Rs) / 4 := by ring
    rw [e]
    linarith
  obtain ⟨A, hA, hAle⟩ := exists_le_of_sum_le h𝒜 hsum
  have hAc : A.card = (k + 1) / 2 := (mem_powersetCard.1 hA).2
  refine ⟨A, hAc, fun y z ↦ ?_⟩
  rw [hg0, hq0', hsD, sub_zero, sub_zero, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, smul_eq_mul, abs_two] at hAle
  have e2 : |(2 : ℝ) * ∑ i ∈ A, ss i - D| / 4 = |∑ i ∈ A, ss i - D / 2| / 2 := by
    rw [show (2 : ℝ) * ∑ i ∈ A, ss i - D = 2 * (∑ i ∈ A, ss i - D / 2) by ring, abs_mul]
    norm_num
    ring
  rw [e2] at hAle
  have hRg : Rg ≤ √(∑ i, (d i - ss i) ^ 2) := Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hgn i) 2)
  have hRq : Rq ≤ √(∑ i, ss i ^ 2) := Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hqn i) 2)
  have hRs : Rs = √(∑ i, ss i ^ 2) := by
    simp only [Rs, Real.norm_eq_abs, sq_abs]
  have hXY : ∑ i, (d i - ss i) ^ 2 + ∑ i, ss i ^ 2 ≤ ∑ i, weightedDegree W i ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← hd i]
    nlinarith [hss0 i, hssd i]
  have hmid : Rg / 2 + Rq / 4 + Rs / 4 ≤ √2 / 2 * √(∑ i, weightedDegree W i ^ 2) := by
    have h1 := half_sqrt_add_le (X := ∑ i, (d i - ss i) ^ 2) (Y := ∑ i, ss i ^ 2)
      (sum_nonneg fun i _ ↦ sq_nonneg _) (sum_nonneg fun i _ ↦ sq_nonneg _)
    have h2 := Real.sqrt_le_sqrt hXY
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ √2 / 2)
    rw [hRs]
    linarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hD : (2 - √3) / 8 * largeEdgeIncidence W ≤ D / 4 := by
    have hD' : (1 - √3 / 2) * largeEdgeIncidence W ≤ D := by
      rw [largeEdgeIncidence, mul_sum, sum_filter]
      simp only [D, Fintype.sum_prod_type]
      refine sum_le_sum fun S _ ↦ ?_
      have e : ∑ i, s (S, i) = W S * (S.card - ∑ i ∈ S, ‖coneMomentVector S (x S) i‖) := by
        have e1 : ∀ i, s (S, i) =
            if i ∈ S then W S * (1 - ‖coneMomentVector S (x S) i‖) else 0 := by
          intro i
          by_cases hi : i ∈ S <;> simp [hsdef, hwdef, hBdef, hi]
        rw [sum_congr rfl fun i _ ↦ e1 i, sum_ite_mem, univ_inter, ← mul_sum, sum_sub_distrib,
          sum_const, nsmul_eq_mul, mul_one]
      rw [e]
      split_ifs with h3
      · have hb : ∑ i ∈ S, ‖coneMomentVector S (x S) i‖ ≤ S.card * (√3 / 2) := by
          rcases (show S.card = 3 ∨ 4 ≤ S.card by omega) with h | h
          · rw [h]
            push_cast
            exact sum_norm_coneMomentVector_three h (x S)
          · exact sum_norm_coneMomentVector_four h (x S)
        nlinarith [hW S]
      · have hb : ∑ i ∈ S, ‖coneMomentVector S (x S) i‖ ≤ S.card := by
          calc ∑ i ∈ S, ‖coneMomentVector S (x S) i‖ ≤ ∑ _i ∈ S, (1 : ℝ) :=
                sum_le_sum fun i _ ↦ norm_coneMomentVector_le_one _ _ _
            _ = S.card := by rw [sum_const, nsmul_eq_mul, mul_one]
        nlinarith [hW S]
    linarith
  calc edgeIntrinsicVolumeSum W x - cutDistanceSum W x A y z
      ≤ (‖∑ i ∈ A, g i‖ + ‖∑ i ∈ A, qs i‖ / 2 + |∑ i ∈ A, ss i - D / 2| / 2 - D / 4) *
          ‖y - z‖ := hcut A y z
    _ ≤ max 0 (√((k : ℝ) / (2 * ((k : ℝ) - 1))) * √(∑ i, weightedDegree W i ^ 2) -
          (2 - √3) / 8 * largeEdgeIncidence W) * ‖y - z‖ := by
        refine mul_le_mul_of_nonneg_right (le_max_of_le_right ?_) (norm_nonneg _)
        rw [sqrt_div_two_mul_sub_one k hk, ← hcdef]
        have h4 := mul_le_mul_of_nonneg_left hmid hc0
        have h5 : c * (√2 / 2 * √(∑ i, weightedDegree W i ^ 2)) =
            c * (√2 / 2) * √(∑ i, weightedDegree W i ^ 2) := by ring
        linarith

theorem bound_nonpos (hk : 447 ≤ k) (W : Finset (Fin k) → ℝ) (hW : ∀ S, 0 ≤ W S)
    (hW2 : ∀ S, S.card ≤ 2 → W S = 0) (hd : ∀ i j, weightedDegree W i = weightedDegree W j) :
    √((k : ℝ) / (2 * ((k : ℝ) - 1))) * √(∑ i, weightedDegree W i ^ 2) -
      (2 - √3) / 8 * largeEdgeIncidence W ≤ 0 := by
  classical
  have hK : (447 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set i0 : Fin k := ⟨0, by omega⟩
  set δ := weightedDegree W i0
  set K := (k : ℝ)
  have hδ : 0 ≤ δ := sum_nonneg fun S _ ↦ hW S
  have hsq : ∑ i, weightedDegree W i ^ 2 = K * δ ^ 2 := by
    rw [sum_congr rfl fun i _ ↦ by rw [hd i i0], sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hI : largeEdgeIncidence W = K * δ := by
    have h1 : largeEdgeIncidence W = ∑ S, (S.card : ℝ) * W S := by
      rw [largeEdgeIncidence]
      refine sum_filter_of_ne fun S _ hS ↦ ?_
      by_contra h
      exact hS (by rw [hW2 S (by omega), mul_zero])
    have h2 : ∑ S : Finset (Fin k), (S.card : ℝ) * W S =
        ∑ i, weightedDegree W i := by
      simp only [weightedDegree, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun S _ ↦ ?_
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rw [h1, h2, sum_congr rfl fun i _ ↦ hd i i0, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsq, hI, Real.sqrt_mul (by linarith) (δ ^ 2), Real.sqrt_sq hδ]
  have h3 : √3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h4 : (0.2679 : ℝ) ≤ 2 - √3 := by linarith
  have h5 : (32 : ℝ) ≤ (2 - √3) ^ 2 * (K - 1) := by
    have h6 : (0.2679 : ℝ) ^ 2 ≤ (2 - √3) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
    calc (32 : ℝ) ≤ 0.2679 ^ 2 * 446 := by norm_num
      _ ≤ (2 - √3) ^ 2 * (K - 1) := mul_le_mul h6 (by linarith) (by norm_num) (sq_nonneg _)
  have hL : √(K / (2 * (K - 1))) * √K ≤ (2 - √3) / 8 * K := by
    have ha : 0 ≤ K / (2 * (K - 1)) := div_nonneg (by linarith) (by linarith)
    have h7 : (√(K / (2 * (K - 1))) * √K) ^ 2 ≤ ((2 - √3) / 8 * K) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt (by linarith), div_mul_eq_mul_div,
        div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg K)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by nlinarith) two_ne_zero).1 h7
  nlinarith [mul_le_mul_of_nonneg_right hL hδ]

noncomputable def uniformHypergraphWeight (k r : ℕ) (S : Finset (Fin k)) : ℝ :=
  if S.card = r then 1 else 0

theorem weightedDegree_uniform (r : ℕ) (i : Fin k) :
    weightedDegree (uniformHypergraphWeight k r) i = pairCount r i i := by
  classical
  have hP : powersetCard r (univ : Finset (Fin k)) = univ.filter (fun S ↦ S.card = r) := by
    ext S
    simp
  simp only [weightedDegree, uniformHypergraphWeight, pairCount, subsetIndicator_mul_self, hP,
    sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases h1 : i ∈ S <;> by_cases h2 : S.card = r <;> simp [h1, h2, subsetIndicator]

theorem regular_cut_bound (hk : 447 ≤ k) (W : Finset (Fin k) → ℝ) (hW : ∀ S, 0 ≤ W S)
    (hW2 : ∀ S, S.card ≤ 2 → W S = 0) (hd : ∀ i j, weightedDegree W i = weightedDegree W j)
    (x : Finset (Fin k) → Fin k → EuclideanSpace ℝ (Fin n)) :
    ∃ A : Finset (Fin k), A.card = (k + 1) / 2 ∧ ∀ y z : EuclideanSpace ℝ (Fin n),
      edgeIntrinsicVolumeSum W x ≤ cutDistanceSum W x A y z := by
  obtain ⟨A, hA, hle⟩ := balanced_cut_bound (by omega) W hW (fun S hS ↦ hW2 S (by omega)) x
  refine ⟨A, hA, fun y z ↦ ?_⟩
  have h := hle y z
  rw [max_eq_left (bound_nonpos hk W hW hW2 hd), zero_mul] at h
  linarith

theorem uniform_cut_bound {r : ℕ} (hk : 447 ≤ k) (hr : 3 ≤ r)
    (x : Finset (Fin k) → Fin k → EuclideanSpace ℝ (Fin n)) :
    ∃ A : Finset (Fin k), A.card = (k + 1) / 2 ∧ ∀ y z : EuclideanSpace ℝ (Fin n),
      edgeIntrinsicVolumeSum (uniformHypergraphWeight k r) x ≤
        cutDistanceSum (uniformHypergraphWeight k r) x A y z := by
  have hW : ∀ S : Finset (Fin k), 0 ≤ uniformHypergraphWeight k r S := fun S ↦ by
    unfold uniformHypergraphWeight
    split_ifs <;> norm_num
  have hW2 : ∀ S : Finset (Fin k), S.card ≤ 2 → uniformHypergraphWeight k r S = 0 :=
    fun S hS ↦ by
      unfold uniformHypergraphWeight
      rw [ite_eq_right (by omega)]
  have hd : ∀ i j, weightedDegree (uniformHypergraphWeight k r) i =
      weightedDegree (uniformHypergraphWeight k r) j := fun i j ↦ by
    rw [weightedDegree_uniform, weightedDegree_uniform, pairCount_self r (by omega) i,
      pairCount_self r (by omega) j]
  exact regular_cut_bound hk _ hW hW2 hd x

theorem hypergraph_incidence_bound : Statements.HypergraphIncidenceBound :=
  ⟨fun _ hk W hW hW1 _ x ↦ balanced_cut_bound hk W hW hW1 x,
    fun _ hk W hW hW2 hd _ x ↦ regular_cut_bound hk W hW hW2 hd x⟩

end B0121
