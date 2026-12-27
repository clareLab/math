module

public import B0157.KroneckerVariance

@[expose] public section

namespace B0157

open Finset Matrix B0034.Statements B0061.Statements B0061 B0157.Statements
open scoped Kronecker

section Telescoping

variable {τ : Type*} [DecidableEq τ]

theorem exists_insert_sub_le (φ : Finset τ → ℝ) (n : ℕ) :
    ∀ U W : Finset τ, U ⊆ W → (W \ U).card = n + 1 →
      ∃ T a, U ⊆ T ∧ a ∉ T ∧ insert a T ⊆ W ∧
        φ (insert a T) - φ T ≤ (φ W - φ U) / (n + 1 : ℕ) := by
  induction n with
  | zero =>
    intro U W hUW hcard
    obtain ⟨a, ha⟩ := card_eq_one.mp hcard
    have haW : a ∈ W \ U := by rw [ha]; exact mem_singleton_self a
    have hW : W = insert a U := by
      rw [Finset.insert_eq, ← ha, sdiff_union_of_subset hUW]
    refine ⟨U, a, subset_refl U, (mem_sdiff.mp haW).2, by rw [hW], ?_⟩
    rw [← hW]
    simp
  | succ n ih =>
    intro U W hUW hcard
    obtain ⟨a, ha⟩ : (W \ U).Nonempty := card_pos.mp (by omega)
    have haW := (mem_sdiff.mp ha).1
    have haU := (mem_sdiff.mp ha).2
    by_cases hstep : φ (insert a U) - φ U ≤ (φ W - φ U) / (n + 1 + 1 : ℕ)
    · exact ⟨U, a, subset_refl U, haU, insert_subset haW hUW, hstep⟩
    · push Not at hstep
      have hcard' : (W \ insert a U).card = n + 1 := by
        rw [Finset.sdiff_insert, card_erase_of_mem ha, hcard]
        rfl
      obtain ⟨T, b, h1, h2, h3, h4⟩ := ih (insert a U) W (insert_subset haW hUW) hcard'
      refine ⟨T, b, (subset_insert a U).trans h1, h2, h3, h4.trans ?_⟩
      have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hn2 : (0 : ℝ) < (n + 1 + 1 : ℕ) := by positivity
      rw [div_le_div_iff₀ hn1 hn2]
      rw [div_lt_iff₀ hn2] at hstep
      push_cast at hstep ⊢
      nlinarith

end Telescoping

section Minimum

variable {τ : Type*} (φ : Finset τ → ℝ) (M : Finset τ)

noncomputable def minOfCard (n : ℕ) : ℝ :=
  if h : n ≤ M.card then (M.powersetCard n).inf' (powersetCard_nonempty.mpr h) φ else 0

theorem minOfCard_le {n : ℕ} {S : Finset τ} (hS : S ⊆ M) (hcard : S.card = n) :
    minOfCard φ M n ≤ φ S := by
  have h : n ≤ M.card := hcard ▸ card_le_card hS
  simp only [minOfCard, h, ↓reduceDIte]
  exact Finset.inf'_le φ (mem_powersetCard.mpr ⟨hS, hcard⟩)

theorem exists_minOfCard_eq {n : ℕ} (h : n ≤ M.card) :
    ∃ S ⊆ M, S.card = n ∧ φ S = minOfCard φ M n := by
  simp only [minOfCard, h, ↓reduceDIte]
  obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_inf' (powersetCard_nonempty.mpr h) φ
  exact ⟨S, (mem_powersetCard.mp hS).1, (mem_powersetCard.mp hS).2, hSeq.symm⟩

variable {φ}

theorem minOfCard_le_of_card_le (hφ : ∀ S S', S ⊆ S' → φ S ≤ φ S') {n : ℕ} {S : Finset τ}
    (hS : S ⊆ M) (hn : n ≤ S.card) : minOfCard φ M n ≤ φ S := by
  obtain ⟨S₀, hS₀, hcard⟩ := exists_subset_card_eq hn
  exact (minOfCard_le φ M (hS₀.trans hS) hcard).trans (hφ _ _ hS₀)

theorem minOfCard_mono (hφ : ∀ S S', S ⊆ S' → φ S ≤ φ S') {n n' : ℕ} (hnn' : n ≤ n')
    (hn' : n' ≤ M.card) : minOfCard φ M n ≤ minOfCard φ M n' := by
  obtain ⟨S, hS, hcard, heq⟩ := exists_minOfCard_eq φ M hn'
  rw [← heq]
  exact minOfCard_le_of_card_le M hφ hS (hcard ▸ hnn')

end Minimum

section Exponent

theorem mul_two_pow_div_pow_le {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) {η : ℝ} (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) : (d : ℝ) * 2 ^ (d - 1) / η ^ d ≤ D * 2 ^ (D - 1) / η ^ D := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hdD
  have e1 : d + j - 1 = d - 1 + j := by omega
  have hX : (0 : ℝ) ≤ 2 ^ (d - 1) / η ^ d := by positivity
  have hY : (1 : ℝ) ≤ 2 ^ j / η ^ j := by
    rw [← div_pow]
    exact one_le_pow₀ (by rw [le_div_iff₀ hη]; linarith)
  have key : (2 : ℝ) ^ (d - 1) / η ^ d ≤ 2 ^ (d - 1 + j) / η ^ (d + j) := by
    rw [pow_add, pow_add, mul_div_mul_comm]
    exact le_mul_of_one_le_right hX hY
  have hdj : (d : ℝ) ≤ ((d + j : ℕ) : ℝ) := by exact_mod_cast (show d ≤ d + j by omega)
  rw [e1]
  calc (d : ℝ) * 2 ^ (d - 1) / η ^ d = d * (2 ^ (d - 1) / η ^ d) := by ring
    _ ≤ ((d + j : ℕ) : ℝ) * (2 ^ (d - 1 + j) / η ^ (d + j)) :=
        mul_le_mul hdj key hX (Nat.cast_nonneg _)
    _ = ((d + j : ℕ) : ℝ) * 2 ^ (d - 1 + j) / η ^ (d + j) := by ring

theorem rpow_neg_inv_bounds {D : ℕ} {n : ℝ} (hn : (2 : ℝ) ^ (2 * D + 2) ≤ n) :
    0 < n ^ (-(1 / (2 * D + 2 : ℝ))) ∧ n ^ (-(1 / (2 * D + 2 : ℝ))) ≤ 1 / 2 ∧
      (n ^ (-(1 / (2 * D + 2 : ℝ)))) ^ (2 * D + 2) = 1 / n := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hc : (0 : ℝ) < 2 * D + 2 := by positivity
  refine ⟨Real.rpow_pos_of_pos hn0 _, ?_, ?_⟩
  · rw [Real.rpow_neg hn0.le]
    have h2 : (2 : ℝ) ≤ n ^ (1 / (2 * D + 2 : ℝ)) := by
      have e : ((2 : ℝ) ^ (2 * D + 2)) ^ (1 / (2 * D + 2 : ℝ)) = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        push_cast
        rw [mul_one_div_cancel hc.ne', Real.rpow_one]
      calc (2 : ℝ) = ((2 : ℝ) ^ (2 * D + 2)) ^ (1 / (2 * D + 2 : ℝ)) := e.symm
        _ ≤ n ^ (1 / (2 * D + 2 : ℝ)) := Real.rpow_le_rpow (by positivity) hn (by positivity)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    push_cast
    rw [neg_mul, one_div_mul_cancel hc.ne', Real.rpow_neg_one, inv_eq_one_div]

theorem half_add_mul_le {d D : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D) (hD : 1 ≤ D) {η ε : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hε : ε ≤ η ^ (2 * D + 2)) :
    η / 2 + d * 2 ^ (d - 1) / η ^ d * (ε / η ^ (D + 1) + η ^ (D + 1)) ≤
      (1 / 2 + D * 2 ^ D) * η := by
  have hδ : 0 < η ^ (D + 1) := by positivity
  have h1 : ε / η ^ (D + 1) ≤ η ^ (D + 1) := by
    rw [div_le_iff₀ hδ, ← pow_add]
    convert hε using 2
    ring
  have hc0 : (0 : ℝ) ≤ d * 2 ^ (d - 1) / η ^ d := by positivity
  have h2 := mul_two_pow_div_pow_le hd hdD hη hη2
  have h3 : (d : ℝ) * 2 ^ (d - 1) / η ^ d * (ε / η ^ (D + 1) + η ^ (D + 1)) ≤
      D * 2 ^ (D - 1) / η ^ D * (2 * η ^ (D + 1)) := by
    calc (d : ℝ) * 2 ^ (d - 1) / η ^ d * (ε / η ^ (D + 1) + η ^ (D + 1))
        ≤ d * 2 ^ (d - 1) / η ^ d * (2 * η ^ (D + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ ≤ D * 2 ^ (D - 1) / η ^ D * (2 * η ^ (D + 1)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
  have e : (D : ℝ) * 2 ^ (D - 1) / η ^ D * (2 * η ^ (D + 1)) = D * 2 ^ D * η := by
    have h2D : (2 : ℝ) ^ D = 2 ^ (D - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hD]
    rw [h2D, pow_succ η D, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  linarith

end Exponent

section Deficit

variable {K : Type*} [Field K] {k : ℕ} {d : Fin k → ℕ}

noncomputable def integralRank (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (t : ℝ)
    (S : Finset (Fin k)) : ℝ :=
  ∫ s in (0 : ℝ)..1, normExpRank (subKron A S) s t

noncomputable def integralMin (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, min (s + t) 1

noncomputable def deficitBound (D : ℕ) (n Δ : ℝ) : ℝ :=
  4 * ((1 / 2 + D * 2 ^ D) * n ^ (-(1 / (2 * D + 2 : ℝ))) + 12 * Δ ^ ((1 : ℝ) / 3))

theorem normExpRank_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι K)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ normExpRank C s t := by
  unfold normExpRank
  refine div_nonneg (bern_nonneg hs0 hs1 fun S _ => ?_) (Nat.cast_nonneg _)
  exact bern_nonneg ht0 ht1 fun T _ => Nat.cast_nonneg _

theorem continuous_min_add (t : ℝ) : Continuous fun s : ℝ => min (s + t) 1 :=
  (continuous_id.add continuous_const).min continuous_const

theorem integralRank_mono {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K} (hA : ∀ i, IsUnit (A i))
    (hd : ∀ i, 1 ≤ d i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (S S' : Finset (Fin k))
    (h : S ⊆ S') : integralRank A t S ≤ integralRank A t S' :=
  intervalIntegral.integral_mono_on zero_le_one
    ((continuous_normExpRank _ t).intervalIntegrable 0 1)
    ((continuous_normExpRank _ t).intervalIntegrable 0 1)
    fun _ hs => normExpRank_subKron_mono hA hd h hs.1 hs.2 ht0 ht1

theorem integralRank_nonneg (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (S : Finset (Fin k)) : 0 ≤ integralRank A t S :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hs =>
    normExpRank_nonneg _ hs.1 hs.2 ht0 ht1

theorem integralRank_le_integralMin (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (S : Finset (Fin k)) : integralRank A t S ≤ integralMin t :=
  intervalIntegral.integral_mono_on zero_le_one
    ((continuous_normExpRank _ t).intervalIntegrable 0 1)
    ((continuous_min_add t).intervalIntegrable 0 1)
    fun _ hs => normExpRank_le_min _ hs.1 hs.2 ht0 ht1

theorem integralMin_le_one (t : ℝ) : integralMin t ≤ 1 := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((continuous_min_add t).intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
    (fun s _ => min_le_right (s + t) (1 : ℝ))
  simpa [integralMin] using h

theorem min_sub_normExpRank_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {C : Matrix ι ι K} (hC : IsUnit C) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    min (s + t) 1 - normExpRank C s t ≤
      4 * ∫ u in (0 : ℝ)..1, (bernGainVar C u t + gainVar C u t) := by
  have hR := normExpRank_eq_add_integral_meanGain hC s t
  have hR1 := normExpRank_eq_add_integral_meanGain hC 1 t
  rw [normExpRank_one_left] at hR1
  have h := abs_integral_sub_min_le (b := fun u => meanGain C u t)
    (continuous_meanGain _ t).continuousOn (meanGain_antitoneOn _ ht0 ht1)
    (fun u hu => (meanGain_mem_Icc _ hu.1 hu.2 ht0 ht1).1)
    (fun u hu => (meanGain_mem_Icc _ hu.1 hu.2 ht0 ht1).2) hs0 hs1
  have hc : ∫ u in (0 : ℝ)..1, meanGain C u t = 1 - t := by linarith
  rw [hc] at h
  have hmin : min (s + t) 1 = t + min s (1 - t) := by
    rcases le_total s (1 - t) with h' | h'
    · rw [min_eq_left h', min_eq_left (show s + t ≤ 1 by linarith)]
      ring
    · rw [min_eq_right h', min_eq_right (show 1 ≤ s + t by linarith)]
      ring
  have hl : ∫ u in (0 : ℝ)..1, meanGain C u t * (1 - meanGain C u t) =
      ∫ u in (0 : ℝ)..1, (bernGainVar C u t + gainVar C u t) :=
    intervalIntegral.integral_congr fun u _ => meanGain_mul_one_sub C u t
  rw [hl] at h
  rw [hR, hmin]
  have := neg_abs_le ((∫ u in (0 : ℝ)..s, meanGain C u t) - min s (1 - t))
  linarith

variable {D : ℕ} {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K}

theorem integralRank_insert_sub {a : Fin k} {T : Finset (Fin k)} (ha : a ∉ T)
    (t : ℝ) :
    integralRank A t (insert a T) - integralRank A t T =
      ∫ s in (0 : ℝ)..1, normExpRank (A a ⊗ₖ subKron A T) s t - normExpRank (subKron A T) s t := by
  unfold integralRank
  rw [← intervalIntegral.integral_sub ((continuous_normExpRank _ t).intervalIntegrable 0 1)
    ((continuous_normExpRank _ t).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [normExpRank_subKron_insert A ha]

theorem integralRank_union_sub {S T : Finset (Fin k)} (h : Disjoint S T) (t : ℝ)
    (R : Finset (Fin k)) :
    integralRank A t (S ∪ T) - integralRank A t R =
      ∫ s in (0 : ℝ)..1, normExpRank (subKron A S ⊗ₖ subKron A T) s t -
        normExpRank (subKron A R) s t := by
  unfold integralRank
  rw [← intervalIntegral.integral_sub ((continuous_normExpRank _ t).intervalIntegrable 0 1)
    ((continuous_normExpRank _ t).intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [normExpRank_subKron_union A h]

theorem exists_subset_integral_gainVar_le (hD : 1 ≤ D) (hA : ∀ i, IsUnit (A i))
    (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D) {M : Finset (Fin k)} (hM : ∀ a ∈ M, ¬ IsMonomial (A a))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : ℕ} (hn1 : 1 ≤ n) (h3n : 3 * n ≤ M.card)
    (hn : (2 : ℝ) ^ (2 * D + 2) ≤ n)
    {S : Finset (Fin k)} (hSM : S ⊆ M) (hS : S.card = 3 * n)
    (hSmin : integralRank A t S = minOfCard (integralRank A t) M (3 * n)) :
    ∃ T ⊆ S, ∫ u in (0 : ℝ)..1, (bernGainVar (subKron A T) u t + gainVar (subKron A T) u t) ≤
      (1 / 2 + D * 2 ^ D) * (n : ℝ) ^ (-(1 / (2 * D + 2 : ℝ))) +
        12 * (minOfCard (integralRank A t) M (3 * n) -
          minOfCard (integralRank A t) M n) ^ ((1 : ℝ) / 3) := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => (hd i).1
  have hφ : ∀ S S' : Finset (Fin k), S ⊆ S' → integralRank A t S ≤ integralRank A t S' :=
    integralRank_mono hA hd1 ht0 ht1
  have hφ0 := integralRank_nonneg A ht0 ht1
  have hφ1 : ∀ S, integralRank A t S ≤ 1 := fun S =>
    (integralRank_le_integralMin A ht0 ht1 S).trans (integralMin_le_one t)
  obtain ⟨W, hWS, hWcard⟩ := exists_subset_card_eq (show 2 * n ≤ S.card by omega)
  obtain ⟨U, hUW, hUcard⟩ := exists_subset_card_eq (show n ≤ W.card by omega)
  have hWU : (W \ U).card = (n - 1) + 1 := by
    rw [card_sdiff_of_subset hUW]
    omega
  obtain ⟨T, a, hUT, haT, hTW, hstep⟩ := exists_insert_sub_le (integralRank A t) (n - 1) U W hUW hWU
  have hn' : ((n - 1 + 1 : ℕ) : ℝ) = n := by
    rw [Nat.sub_add_cancel hn1]
  rw [hn'] at hstep
  have hTS : T ⊆ S := ((subset_insert a T).trans hTW).trans hWS
  have haS : a ∈ S := hWS (hTW (mem_insert_self a T))
  have hTcard : n ≤ T.card := hUcard ▸ card_le_card hUT
  set P₀ := S \ W with hP₀
  have hP₀card : P₀.card = n := by
    rw [hP₀, card_sdiff_of_subset hWS]
    omega
  have hdisj : Disjoint P₀ T :=
    Finset.disjoint_of_subset_right ((subset_insert a T).trans hTW) Finset.sdiff_disjoint
  have hunion : P₀ ∪ T ⊆ S :=
    union_subset Finset.sdiff_subset hTS
  set Δ := minOfCard (integralRank A t) M (3 * n) - minOfCard (integralRank A t) M n with hΔdef
  have hΔ0 : 0 ≤ Δ := by
    have := minOfCard_mono M hφ (show n ≤ 3 * n by omega) h3n
    linarith
  have hβn : minOfCard (integralRank A t) M n ≥ 0 := by
    obtain ⟨S₁, -, -, h⟩ := exists_minOfCard_eq (integralRank A t) M (show n ≤ M.card by omega)
    rw [← h]
    exact hφ0 S₁
  have hΔ1 : Δ ≤ 1 := by
    have := hφ1 S
    rw [hSmin] at this
    linarith
  have hεa : integralRank A t (insert a T) - integralRank A t T ≤ 1 / n := by
    have hW1 : integralRank A t W ≤ minOfCard (integralRank A t) M (3 * n) :=
      hSmin ▸ hφ W S hWS
    have hU1 : minOfCard (integralRank A t) M n ≤ integralRank A t U :=
      minOfCard_le _ M ((hUW.trans hWS).trans hSM) hUcard
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    calc integralRank A t (insert a T) - integralRank A t T
        ≤ (integralRank A t W - integralRank A t U) / n := hstep
      _ ≤ Δ / n := div_le_div_of_nonneg_right (by linarith) hnR.le
      _ ≤ 1 / n := div_le_div_of_nonneg_right hΔ1 hnR.le
  obtain ⟨hη0, hη2, hηn⟩ := rpow_neg_inv_bounds hn
  set η := (n : ℝ) ^ (-(1 / (2 * D + 2 : ℝ))) with hηdef
  have hδ0 : 0 < η ^ (D + 1) := by positivity
  have hδη : η ^ (D + 1) ≤ η / 2 := by
    rw [pow_succ]
    have : η ^ D ≤ 1 / 2 := (pow_le_of_le_one hη0.le (by linarith) (by omega)).trans hη2
    nlinarith
  have hBernVar := integral_bernGainVar_le (hA a) (hM a (hSM haS)) (subKron A T) ht0 ht1 hη0 hη2
    hδ0 hδη
  rw [← integralRank_insert_sub haT t] at hBernVar
  have hv : ∫ u in (0 : ℝ)..1, bernGainVar (subKron A T) u t ≤ (1 / 2 + D * 2 ^ D) * η :=
    hBernVar.trans (half_add_mul_le (hd a).1 (hd a).2 hD hη0 hη2 (hεa.trans_eq (by rw [hηn])))
  have := nonempty_subKron_index hd1 P₀
  have := nonempty_subKron_index hd1 T
  have hεQ : ∫ s in (0 : ℝ)..1, normExpRank (subKron A P₀ ⊗ₖ subKron A T) s t -
      normExpRank (subKron A T) s t ≤ Δ := by
    rw [← integralRank_union_sub hdisj t T]
    have h1 : integralRank A t (P₀ ∪ T) ≤ minOfCard (integralRank A t) M (3 * n) :=
      hSmin ▸ hφ _ S hunion
    have h2 : minOfCard (integralRank A t) M n ≤ integralRank A t T :=
      minOfCard_le_of_card_le M hφ (hTS.trans hSM) hTcard
    linarith
  have hεP : ∫ s in (0 : ℝ)..1, normExpRank (subKron A P₀ ⊗ₖ subKron A T) s t -
      normExpRank (subKron A P₀) s t ≤ Δ := by
    rw [← integralRank_union_sub hdisj t P₀]
    have h1 : integralRank A t (P₀ ∪ T) ≤ minOfCard (integralRank A t) M (3 * n) :=
      hSmin ▸ hφ _ S hunion
    have h2 : minOfCard (integralRank A t) M n ≤ integralRank A t P₀ :=
      minOfCard_le _ M (Finset.sdiff_subset.trans hSM) hP₀card
    linarith
  have hq := integral_gainVar_le_cbrt (subKron_isUnit hA P₀) (subKron_isUnit hA T) ht0 ht1 hΔ0
    hεQ hεP
  refine ⟨T, hTS, ?_⟩
  rw [intervalIntegral.integral_add ((continuous_bernGainVar _ t).intervalIntegrable 0 1)
    ((continuous_gainVar _ t).intervalIntegrable 0 1)]
  linarith

theorem deficit_le_deficitBound (hD : 1 ≤ D) (hA : ∀ i, IsUnit (A i)) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    {M : Finset (Fin k)} (hM : ∀ a ∈ M, ¬ IsMonomial (A a)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {n : ℕ} (hn1 : 1 ≤ n) (h3n : 3 * n ≤ M.card) (hn : (2 : ℝ) ^ (2 * D + 2) ≤ n)
    {S : Finset (Fin k)} (hSM : S ⊆ M) (hS : S.card = 3 * n)
    (hSmin : integralRank A t S = minOfCard (integralRank A t) M (3 * n)) :
    (∀ S' : Finset (Fin k), S ⊆ S' → ∀ s, 0 ≤ s → s ≤ 1 →
      min (s + t) 1 - normExpRank (subKron A S') s t ≤
        deficitBound D n (minOfCard (integralRank A t) M (3 * n) -
          minOfCard (integralRank A t) M n)) ∧
      integralMin t - minOfCard (integralRank A t) M (3 * n) ≤
        deficitBound D n (minOfCard (integralRank A t) M (3 * n) -
          minOfCard (integralRank A t) M n) := by
  have hd1 : ∀ i, 1 ≤ d i := fun i => (hd i).1
  obtain ⟨T, hTS, hT⟩ :=
    exists_subset_integral_gainVar_le hD hA hd hM ht0 ht1 hn1 h3n hn hSM hS hSmin
  have := nonempty_subKron_index hd1 T
  have hpt : ∀ S' : Finset (Fin k), S ⊆ S' → ∀ s, 0 ≤ s → s ≤ 1 →
      min (s + t) 1 - normExpRank (subKron A S') s t ≤
        deficitBound D n (minOfCard (integralRank A t) M (3 * n) -
          minOfCard (integralRank A t) M n) := by
    intro S' hSS' s hs0 hs1
    have h1 := normExpRank_subKron_mono hA hd1 (hTS.trans hSS') hs0 hs1 ht0 ht1
    have h2 := min_sub_normExpRank_le (subKron_isUnit hA T) hs0 hs1 ht0 ht1
    unfold deficitBound
    linarith
  refine ⟨hpt, ?_⟩
  have hsub : integralMin t - integralRank A t S =
      ∫ s in (0 : ℝ)..1, (min (s + t) 1 - normExpRank (subKron A S) s t) := by
    unfold integralMin integralRank
    rw [← intervalIntegral.integral_sub ((continuous_min_add t).intervalIntegrable 0 1)
      ((continuous_normExpRank _ t).intervalIntegrable 0 1)]
  have hsub' : integralMin t - minOfCard (integralRank A t) M (3 * n) =
      ∫ s in (0 : ℝ)..1, (min (s + t) 1 - normExpRank (subKron A S) s t) := by
    rw [← hSmin, hsub]
  rw [hsub']
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (((continuous_min_add t).sub (continuous_normExpRank (subKron A S) t)).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) (fun s hs => hpt S (subset_refl S) s hs.1 hs.2)
  simpa using h

end Deficit

end B0157
