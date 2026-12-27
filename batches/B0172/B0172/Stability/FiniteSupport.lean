module

public import B0172.Propeller.Optimality
public import B0172.Stability.Limit
public import B0172.Stability.CellBound
public import B0172.Stability.Packing
public import B0172.Gaussian.BoxBound

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Finset Filter
open scoped RealInnerProductSpace

theorem exists_tailBound_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → tailBound N ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (161280 / ε ^ 4)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hε4 : 0 < ε ^ 4 := by positivity
  have h4 : tailBound N ^ 4 ≤ ε ^ 4 := by
    rw [tailBound_pow_four, div_le_iff₀ (by positivity)]
    have h1 : (N₀ : ℝ) ≤ (N : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h2 : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith [N.cast_nonneg (α := ℝ)]) (by norm_num)
    have h3 : 161280 < N₀ * ε ^ 4 := by rwa [div_lt_iff₀ hε4] at hN₀
    have h5 : (N₀ : ℝ) * ε ^ 4 ≤ ((N : ℝ) + 1) ^ 3 * ε ^ 4 :=
      mul_le_mul_of_nonneg_right (h1.trans h2) hε4.le
    linarith
  exact (pow_le_pow_iff_left₀ (tailBound_nonneg N) hε.le (by norm_num)).1 h4

theorem norm_sum_range_coordinateVector_sq_eq {c : ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → c i j = 0)
    {m N N' : ℕ} (hN : m ≤ N) (hN' : m ≤ N') :
    ‖∑ j ∈ range m, coordinateVector c N j‖ ^ 2 = ‖∑ j ∈ range m, coordinateVector c N' j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hj' := Finset.mem_range.1 hj
  exact inner_coordinateVector_eq hc (by omega) (by omega)

theorem cell_parameter_bound {t m mc σ8 KJ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hm1 : 1 ≤ m * t ^ 28) (hm2 : m ≤ (t ^ 28)⁻¹ + 1) (hmc0 : 0 ≤ mc) (hmc : mc ≤ m)
    (_hσ0 : 0 ≤ σ8) (hσ : σ8 ≤ 161280 / (m + 1) ^ 3) (hKJ : 0 ≤ KJ) :
    161280 * (t ^ 40) ^ 8 / (t ^ 30) ^ 8 + 161280 * σ8 / (t ^ 4) ^ 8 +
      KJ * (t ^ 4 + (mc + 1) * t ^ 30) ^ 32 ≤
        (161280 + 161280 ^ 2 + KJ * 4 ^ 32) * t ^ 52 := by
  have hm0 : 0 < m := by
    by_contra h
    have : m * t ^ 28 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
    linarith
  have ht28 : 0 < t ^ 28 := by positivity
  have T1 : 161280 * (t ^ 40) ^ 8 / (t ^ 30) ^ 8 ≤ 161280 * t ^ 52 := by
    rw [div_le_iff₀ (by positivity), ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    have : t ^ (40 * 8) ≤ t ^ (52 + 30 * 8) := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    linarith
  have hcube : 1 ≤ (m + 1) ^ 3 * t ^ 84 := by
    have h1 : (1 : ℝ) ≤ (m * t ^ 28) ^ 3 := one_le_pow₀ hm1
    have h2 : (m * t ^ 28) ^ 3 ≤ ((m + 1) * t ^ 28) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 3
    calc (1 : ℝ) ≤ ((m + 1) * t ^ 28) ^ 3 := h1.trans h2
      _ = (m + 1) ^ 3 * t ^ 84 := by ring
  have hσ' : σ8 ≤ 161280 * t ^ 84 := by
    refine hσ.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have T2 : 161280 * σ8 / (t ^ 4) ^ 8 ≤ 161280 ^ 2 * t ^ 52 := by
    rw [div_le_iff₀ (by positivity)]
    have e : 161280 ^ 2 * t ^ 52 * (t ^ 4) ^ 8 = 161280 * (161280 * t ^ 84) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hσ' (by norm_num)
  have hsum : t ^ 4 + (mc + 1) * t ^ 30 ≤ 4 * t ^ 2 := by
    have h1 : (mc + 1) * t ^ 30 ≤ ((t ^ 28)⁻¹ + 2) * t ^ 30 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : ((t ^ 28)⁻¹ + 2) * t ^ 30 = t ^ 2 + 2 * t ^ 30 := by
      field_simp
    have h3 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    have h4 : t ^ 30 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    linarith
  have T3 : KJ * (t ^ 4 + (mc + 1) * t ^ 30) ^ 32 ≤ KJ * 4 ^ 32 * t ^ 52 := by
    have h1 : (t ^ 4 + (mc + 1) * t ^ 30) ^ 32 ≤ (4 * t ^ 2) ^ 32 :=
      pow_le_pow_left₀ (by positivity) hsum 32
    have h2 : (4 * t ^ 2) ^ 32 = 4 ^ 32 * t ^ 64 := by ring
    have h3 : t ^ 64 ≤ t ^ 52 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
    rw [h2] at h1
    have h4 : (4 : ℝ) ^ 32 * t ^ 64 ≤ 4 ^ 32 * t ^ 52 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h4) hKJ
  linarith

theorem false_of_cell_parameter {t Q γv z8 : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hQ : 0 ≤ Q)
    (htQ : t * (256 * 161280 * Q ^ 7) < 1) (hγ0 : 0 ≤ γv) (hγ : γv ≤ Q * t ^ 52)
    (hz : (t ^ 40 / 2) ^ 8 ≤ z8) (hz8 : z8 ≤ 161280 * γv ^ 7) : False := by
  have h1 : γv ^ 7 ≤ (Q * t ^ 52) ^ 7 := pow_le_pow_left₀ hγ0 hγ 7
  have h2 : (t ^ 40 / 2) ^ 8 = t ^ 320 / 256 := by ring
  have h3 : (Q * t ^ 52) ^ 7 = Q ^ 7 * t ^ 44 * t ^ 320 := by ring
  have h44 : t ^ 44 ≤ t := by
    calc t ^ 44 ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
      _ = t := pow_one t
  have h320 : 0 < t ^ 320 := by positivity
  have hQ7 : 0 ≤ Q ^ 7 := by positivity
  have h4 : t ^ 320 / 256 ≤ 161280 * (Q ^ 7 * t * t ^ 320) := by
    have h5 : 161280 * γv ^ 7 ≤ 161280 * (Q ^ 7 * t ^ 44 * t ^ 320) := by
      rw [← h3]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h6 : Q ^ 7 * t ^ 44 * t ^ 320 ≤ Q ^ 7 * t * t ^ 320 := by
      have := mul_le_mul_of_nonneg_left h44 hQ7
      exact mul_le_mul_of_nonneg_right this h320.le
    rw [← h2]
    linarith [mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℝ) ≤ 161280)]
  have h7 : t ^ 320 * 1 ≤ t ^ 320 * (t * (256 * 161280 * Q ^ 7)) := by nlinarith
  have h8 := le_of_mul_le_mul_left h7 h320
  linarith

theorem finite_support (hP : PropellerEquality) {c : ℕ → ℕ → ℝ}
    (hc : IsLimitCoordinates c) : ∃ N₀, ∀ i, N₀ ≤ i → ∀ j, c i j = 0 := by
  by_contra hcon
  push Not at hcon
  set S : Set ℕ := {i | ∃ j, c i j ≠ 0}
  have hc0 := hc.1
  have hinf : S.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ ↦ ?_
    obtain ⟨i, hi, j, hj⟩ := hcon (b + 1)
    have := hb (show i ∈ S from ⟨j, hj⟩)
    omega
  have hrow : ∀ i ∈ S, ∀ N, i < N → coordinateVector c N i ≠ 0 := by
    intro i hi N hiN h0
    obtain ⟨j, hj⟩ := hi
    have hji : j ≤ i := by
      by_contra h
      exact hj (hc0 i j (not_le.1 h))
    have := congrArg (fun y : EuclideanSpace ℝ (Fin N) ↦ y ⟨j, by omega⟩) h0
    simp [coordinateVector] at this
    exact hj this
  have hS : ∀ N₀, ∃ i ∈ S, ∃ j, N₀ ≤ j ∧ c i j ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨N₀, hN₀⟩ := h
    refine hinf (finite_of_inner_nonpos (u := fun i ↦ coordinateVector c N₀ i)
      (fun i hi h0 ↦ ?_) fun i hi l hl hil ↦ ?_)
    · obtain ⟨j, hj⟩ := hi
      have hjN : j < N₀ := by
        by_contra h
        exact hj (hN₀ i ⟨j, hj⟩ j (not_lt.1 h))
      have := congrArg (fun y : EuclideanSpace ℝ (Fin N₀) ↦ y ⟨j, hjN⟩) h0
      simp [coordinateVector] at this
      exact hj this
    · set N := max N₀ (max i l + 1)
      have h5 : ⟪coordinateVector c N i, coordinateVector c N l⟫ ≤ 0 :=
        hc.2.2.2.2 N ⟨i, by omega⟩ ⟨l, by omega⟩ (fun h ↦ hil (congrArg Fin.val h))
      simp only [inner_coordinateVector] at h5 ⊢
      have e : ∑ j ∈ range N, c i j * c l j = ∑ j ∈ range N₀, c i j * c l j := by
        refine (Finset.sum_subset (range_subset_range.2 (le_max_left _ _))
          fun j _ hj' ↦ ?_).symm
        simp only [Finset.mem_range, not_lt] at hj'
        rw [hN₀ i hi j hj', zero_mul]
      linarith
  have hsmall : ∀ a₀ > 0, ∃ i ∈ S, ‖coordinateVector c (i + 1) i‖ ^ 2 ≤ a₀ := by
    intro a₀ ha₀
    by_contra h
    push Not at h
    obtain ⟨m, hm⟩ := exists_nat_gt (9 / (8 * Real.pi) / a₀)
    obtain ⟨F, hFS, hFc⟩ := hinf.exists_subset_card_eq m
    set N := F.sup id + 1
    have hFN : ∀ i ∈ F, i < N := fun i hi ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have h2 := hc.2.1 N
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ‖coordinateVector c N i‖ ^ 2) N] at h2
    have h3 : ∑ i ∈ F, ‖coordinateVector c N i‖ ^ 2 ≤
        ∑ i ∈ range N, ‖coordinateVector c N i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_range.2 (hFN i hi))
        fun _ _ _ ↦ by positivity
    have h4 : ∑ i ∈ F, a₀ ≤ ∑ i ∈ F, ‖coordinateVector c N i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [norm_coordinateVector_sq_eq hc0 (hFN i hi) (Nat.lt_succ_self i)]
      exact (h i (hFS hi)).le
    rw [Finset.sum_const, hFc, nsmul_eq_mul] at h4
    have : 9 / (8 * Real.pi) < m * a₀ := by rwa [div_lt_iff₀ ha₀] at hm
    linarith
  obtain ⟨ι, p, hιS, hp, hlt, hmono⟩ := exists_pivots hc0 hS
  set d : ℕ := 32
  set N₁ := ι d
  have hιN₁ : ∀ r < d, ι r < N₁ := fun r hr ↦ hmono hr
  have hG := posDef_gram_of_pivots hc0 hp hlt hιN₁
  obtain ⟨K₀, hK₀⟩ := exists_measureReal_box_le hG
  set KJ := |K₀|
  set Q : ℝ := 161280 + 161280 ^ 2 + KJ * 4 ^ 32
  have hQ : 0 ≤ Q := by positivity
  set τ : ℝ := min (1 / 2) (min (1 / (256 * 161280 * Q ^ 7 + 1)) (1 / ((N₁ : ℝ) + 1)))
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 2 := min_le_left _ _
  have hτQ : τ ≤ 1 / (256 * 161280 * Q ^ 7 + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hτN : τ ≤ 1 / ((N₁ : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨i, hiS, hia⟩ := hsmall (τ ^ 80) (by positivity)
  set a := ‖coordinateVector c (i + 1) i‖
  have ha : 0 < a := norm_pos_iff.2 (hrow i hiS (i + 1) (Nat.lt_succ_self i))
  have ha40 : a ≤ τ ^ 40 := by
    have h : a ^ 2 ≤ (τ ^ 40) ^ 2 := by rw [← pow_mul]; exact hia
    exact (pow_le_pow_iff_left₀ ha.le (by positivity) (by norm_num)).1 h
  set t := a ^ ((40 : ℕ) : ℝ)⁻¹
  have ht40 : t ^ 40 = a := Real.rpow_inv_natCast_pow ha.le (by norm_num)
  have ht0 : 0 < t := Real.rpow_pos_of_pos ha _
  have htτ : t ≤ τ := by
    have h : t ^ 40 ≤ τ ^ 40 := by rw [ht40]; exact ha40
    exact (pow_le_pow_iff_left₀ ht0.le hτ0.le (by norm_num)).1 h
  have ht1 : t ≤ 1 := by linarith
  set m := ⌈(t ^ 28)⁻¹⌉₊
  have hm1 : (t ^ 28)⁻¹ ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < (t ^ 28)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmt : 1 ≤ (m : ℝ) * t ^ 28 := by
    rw [← inv_mul_cancel₀ (pow_pos ht0 28).ne']
    exact mul_le_mul_of_nonneg_right hm1 (by positivity)
  have hιm : ∀ r < d, ι r < m := by
    intro r hr
    have h1 : (t ^ 28)⁻¹ ≥ t⁻¹ := by
      have : t ^ 28 ≤ t := by
        calc t ^ 28 ≤ t ^ 1 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
          _ = t := pow_one t
      exact inv_anti₀ (pow_pos ht0 28) this
    have h2 : (N₁ : ℝ) + 1 ≤ t⁻¹ := by
      have h3 : t ≤ 1 / ((N₁ : ℝ) + 1) := htτ.trans hτN
      rw [le_div_iff₀ (by positivity)] at h3
      rw [le_inv_comm₀ (by positivity) ht0]
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith
    have h4 : (ι r : ℝ) < N₁ := by exact_mod_cast hιN₁ r hr
    have h5 : (ι r : ℝ) < m := by linarith
    exact_mod_cast h5
  obtain ⟨N₂, hN₂⟩ := exists_tailBound_le (show 0 < a ^ 2 / 8 by positivity)
  set N := max N₂ (max m (max (i + 1) N₁))
  have hmN : m ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN₁N : N₁ ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hiN : i < N := lt_of_lt_of_le (Nat.lt_succ_self i)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hιN : ∀ r < d, ι r < N := fun r hr ↦ lt_of_lt_of_le (hιN₁ r hr) hN₁N
  have htN := hN₂ N (le_max_left _ _)
  set w : Fin (N + 1) → EuclideanSpace ℝ (Fin N) :=
    Matrix.vecCons 0 fun j : Fin N ↦ coordinateVector c N j
  have hC : ∀ (k' : ℕ) (B : Fin k' → Set (EuclideanSpace ℝ (Fin N))),
      IsPartition B → ∑ l, ‖moment (B l)‖ ^ 2 ≤ 9 / (8 * Real.pi) :=
    fun k' B hB ↦ (hP N k' B hB).1
  have hw : ∑ l, ‖w l‖ ^ 2 ≤ 9 / (8 * Real.pi) := by
    rw [Fin.sum_univ_succ]
    simpa [w] using hc.2.1 N
  have hΨ := hc.2.2.1 N
  have hclose := sum_norm_moment_argmaxCell_sub_sq_le w hC hw hΨ
  set i' : Fin (N + 1) := Fin.succ ⟨i, hiN⟩
  have hwi : w i' = coordinateVector c N i := by simp [w, i']
  have hnorm : ‖coordinateVector c N i‖ = a :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (norm_coordinateVector_sq_eq hc0 hiN (Nat.lt_succ_self i))
  have hone : ‖moment (argmaxCell w i') - w i'‖ ^ 2 ≤ 2 * tailBound N :=
    (Finset.single_le_sum (f := fun l ↦ ‖moment (argmaxCell w l) - w l‖ ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i')).trans hclose
  have hlow : a / 2 ≤ ‖moment (argmaxCell w i')‖ := by
    have h1 : ‖moment (argmaxCell w i') - w i'‖ ≤ a / 2 := by
      have h2 : ‖moment (argmaxCell w i') - w i'‖ ^ 2 ≤ (a / 2) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h2
    have h3 : ‖w i'‖ - ‖moment (argmaxCell w i')‖ ≤ ‖moment (argmaxCell w i') - w i'‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    have hwn : ‖w i'‖ = a := by rw [hwi, hnorm]
    linarith
  have h8 := norm_moment_pow_eight_le (n := N) (measurableSet_argmaxCell w i')
  set M : Finset (Fin (N + 1)) := Finset.univ.filter fun l ↦ 1 ≤ (l : ℕ) ∧ (l : ℕ) ≤ m
  set J : Fin d → Fin (N + 1) := fun r ↦ Fin.succ ⟨ι r, hιN r r.isLt⟩
  have hJ : ∀ r, J r ∈ M := by
    intro r
    simp only [M, J, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
    have := hιm r r.isLt
    omega
  have hK : ∀ (b : Fin d → ℝ) (L : ℝ), 0 ≤ L →
      (stdGaussian (EuclideanSpace ℝ (Fin N))).real
        {x | ∀ r, b r ≤ ⟪w (J r), x⟫ ∧ ⟪w (J r), x⟫ ≤ b r + L} ≤ KJ * L ^ d := by
    intro b L hL
    refine (hK₀ N (fun r ↦ w (J r)) (fun r s ↦ ?_) b L hL).trans ?_
    · simp only [w, J, Matrix.cons_val_succ, Matrix.of_apply]
      exact inner_coordinateVector_eq hc0 (hιN r r.isLt) (hιN₁ r r.isLt)
    · exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hs0 : 0 < t ^ 30 := by positivity
  have hl0 : 0 < t ^ 4 := by positivity
  have hcell := measureReal_cell_le w i' M J hJ hs0 hl0 hK
  have hsubset : argmaxCell w i' ⊆ {x | ∀ j, ⟪w j, x⟫ ≤ ⟪w i', x⟫} := fun x hx ↦ hx.1
  have hγ := (measureReal_mono (μ := stdGaussian (EuclideanSpace ℝ (Fin N))) hsubset).trans hcell
  have hsumM : ∑ l ∈ M, w l = ∑ j ∈ range m, coordinateVector c N j := by
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    have h0 : ¬(1 ≤ ((0 : Fin (N + 1)) : ℕ) ∧ ((0 : Fin (N + 1)) : ℕ) ≤ m) := by simp
    simp only [h0, ↓reduceIte, zero_add]
    have h1 : ∀ j : Fin N, (if 1 ≤ ((Fin.succ j : Fin (N + 1)) : ℕ) ∧
        ((Fin.succ j : Fin (N + 1)) : ℕ) ≤ m then w (Fin.succ j) else 0) =
          if (j : ℕ) < m then coordinateVector c N j else 0 := by
      intro j
      have e : (1 ≤ ((Fin.succ j : Fin (N + 1)) : ℕ) ∧ ((Fin.succ j : Fin (N + 1)) : ℕ) ≤ m) ↔
          (j : ℕ) < m := by
        rw [Fin.val_succ]
        omega
      rw [if_congr e rfl rfl]
      simp [w]
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j,
      Fin.sum_univ_eq_sum_range (fun j ↦ if j < m then coordinateVector c N j else 0) N,
      ← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hMc : (M.card : ℝ) ≤ m := by
    have : M.card ≤ (range m).card := by
      refine Finset.card_le_card_of_injOn (fun l ↦ (l : ℕ) - 1) (fun l hl ↦ ?_) ?_
      · simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        simp only [Finset.mem_coe, Finset.mem_range]
        omega
      · intro l hl l' hl' h
        simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
        simp only at h
        exact Fin.ext (by omega)
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hσ : ‖∑ l ∈ M, w l‖ ^ 2 ≤ tailBound m := by
    rw [hsumM, norm_sum_range_coordinateVector_sq_eq hc0 hmN le_rfl,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ coordinateVector c m j) m]
    exact hc.2.2.2.1 m
  have hσ8 : ‖∑ l ∈ M, w l‖ ^ 8 ≤ 161280 / ((m : ℝ) + 1) ^ 3 := by
    rw [← tailBound_pow_four, show (8 : ℕ) = 2 * 4 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hσ 4
  have hbound := cell_parameter_bound ht0 ht1 hmt hm2.le (Nat.cast_nonneg _) hMc
    (by positivity) hσ8 (abs_nonneg K₀)
  rw [hwi, hnorm, ← ht40] at hγ
  have htQ : t * (256 * 161280 * Q ^ 7) < 1 := by
    have h1 : t ≤ 1 / (256 * 161280 * Q ^ 7 + 1) := htτ.trans hτQ
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : t * (256 * 161280 * Q ^ 7) + t ≤ 1 := by rw [← mul_add_one]; exact h1
    linarith
  refine false_of_cell_parameter ht0 ht1 hQ htQ measureReal_nonneg (hγ.trans hbound) ?_ h8
  rw [ht40]
  exact pow_le_pow_left₀ (by positivity) hlow 8

end B0172
