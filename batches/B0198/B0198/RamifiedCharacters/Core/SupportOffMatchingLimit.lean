module

public import B0198.RamifiedCharacters.Core.PairDeletionBound
public import B0198.RamifiedCharacters.Core.WindowCounts
public import B0198.RamifiedCharacters.Matching.SupportOffMatching

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

theorem half_le_log_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + u)
  have hu' : (1 + u) ≠ 0 := by linarith
  have e : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    field_simp
    ring
  rw [e] at h
  refine le_trans ?_ h
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

theorem exp_bOf_eq {X : ℕ} (hb : 0 < bOf X) : Real.exp (bOf X) = Real.log X := by
  have hX : (1 : ℝ) ≤ X := one_le_natCast_of_bOf hb
  rcases (Real.log_nonneg hX).lt_or_eq with h | h
  · exact Real.exp_log h
  · exfalso
    have h0 : bOf X = 0 := by
      unfold bOf
      rw [← h, Real.log_zero]
    linarith

theorem card_cellSet_le_exp {X : ℕ} (hb : 0 < bOf X) :
    ((cellSet X).card : ℝ) ≤ 3 * Real.exp (2 * bOf X) := by
  have hX := one_le_natCast_of_bOf hb
  refine (card_cellSet_le hb hX).trans ?_
  have hu := Real.exp_pos (-bOf X)
  have hu1 : Real.exp (-bOf X) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hl := half_le_log_one_add hu.le hu1
  have hl0 : 0 < Real.log (1 + Real.exp (-bOf X)) := lt_of_lt_of_le (by positivity) hl
  have hprod : Real.exp (2 * bOf X) * Real.exp (-bOf X) = Real.exp (bOf X) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hq : Real.log X / Real.log (1 + Real.exp (-bOf X)) ≤ 2 * Real.exp (2 * bOf X) := by
    rw [← exp_bOf_eq hb, div_le_iff₀ hl0]
    calc Real.exp (bOf X) = 2 * Real.exp (2 * bOf X) * (Real.exp (-bOf X) / 2) := by
          rw [← hprod]
          ring
      _ ≤ 2 * Real.exp (2 * bOf X) * Real.log (1 + Real.exp (-bOf X)) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
  have h1 : 1 ≤ Real.exp (2 * bOf X) := Real.one_le_exp (by linarith)
  linarith

theorem eventually_cell_bound (κ γ c C₀ : ℝ) (n : ℕ) (hκ : 0 ≤ κ) (hγ : 1 ≤ γ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, κ * ((cellSet X).card : ℝ) ^ 2 * (1 + Real.log X) ^ n *
      (γ ^ ⌊C₀ * bOf X⌋₊ * (1 + c * (1 + Real.log X)) ^ ⌊C₀ * bOf X⌋₊) ≤
        Real.sqrt (Real.exp (bOf X ^ 8)) := by
  have hγ0 : 0 < γ := by linarith
  have hc2 : 1 ≤ 1 + 2 * c := by linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = |9 * κ + n| +
      |4 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c)| + |C₀| + 1 := ⟨_, rfl⟩
  filter_upwards [tendsto_bOf.eventually_ge_atTop (max 1 (2 * S))] with X hX
  have hb1 : 1 ≤ bOf X := le_of_max_le_left hX
  have hbS : 2 * S ≤ bOf X := le_of_max_le_right hX
  have hb0 : 0 < bOf X := by linarith
  have hu : Real.log X = Real.exp (bOf X) := (exp_bOf_eq hb0).symm
  have hk : (⌊C₀ * bOf X⌋₊ : ℝ) ≤ |C₀| * bOf X := by
    rcases le_or_gt 0 (C₀ * bOf X) with h | h
    · exact (Nat.floor_le h).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) hb0.le)
    · rw [Nat.floor_eq_zero.2 (by linarith)]
      push_cast
      exact mul_nonneg (abs_nonneg _) hb0.le
  have heb : 1 ≤ Real.exp (bOf X) := Real.one_le_exp hb0.le
  have hC2 : ((cellSet X).card : ℝ) ^ 2 ≤ 9 * Real.exp (4 * bOf X) := by
    calc ((cellSet X).card : ℝ) ^ 2 ≤ (3 * Real.exp (2 * bOf X)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (card_cellSet_le_exp hb0) 2
      _ = 9 * Real.exp (4 * bOf X) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          push_cast
          ring_nf
  have hL : (1 + Real.log X) ^ n ≤ Real.exp (n * (bOf X + 1)) := by
    rw [Real.exp_nat_mul, hu]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [Real.exp_add]
    nlinarith [two_le_exp_one]
  have hγk : γ ^ ⌊C₀ * bOf X⌋₊ ≤ Real.exp (|C₀| * bOf X * Real.log γ) := by
    calc γ ^ ⌊C₀ * bOf X⌋₊ = Real.exp (Real.log γ) ^ ⌊C₀ * bOf X⌋₊ := by
          rw [Real.exp_log hγ0]
      _ = Real.exp (⌊C₀ * bOf X⌋₊ * Real.log γ) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (|C₀| * bOf X * Real.log γ) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hk (Real.log_nonneg hγ))
  have hck : (1 + c * (1 + Real.log X)) ^ ⌊C₀ * bOf X⌋₊ ≤
      Real.exp (|C₀| * bOf X * (Real.log (1 + 2 * c) + bOf X)) := by
    have hbase : 1 + c * (1 + Real.log X) ≤ Real.exp (Real.log (1 + 2 * c) + bOf X) := by
      rw [Real.exp_add, Real.exp_log (by linarith), hu]
      nlinarith
    calc (1 + c * (1 + Real.log X)) ^ ⌊C₀ * bOf X⌋₊
        ≤ Real.exp (Real.log (1 + 2 * c) + bOf X) ^ ⌊C₀ * bOf X⌋₊ :=
          pow_le_pow_left₀ (by rw [hu]; positivity) hbase _
      _ = Real.exp (⌊C₀ * bOf X⌋₊ * (Real.log (1 + 2 * c) + bOf X)) :=
          (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (|C₀| * bOf X * (Real.log (1 + 2 * c) + bOf X)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hk
            (by linarith [Real.log_nonneg hc2]))
  have hκ9 : κ * 9 ≤ Real.exp (9 * κ) := by
    have := Real.add_one_le_exp (9 * κ)
    linarith
  have hstep : κ * ((cellSet X).card : ℝ) ^ 2 * (1 + Real.log X) ^ n *
      (γ ^ ⌊C₀ * bOf X⌋₊ * (1 + c * (1 + Real.log X)) ^ ⌊C₀ * bOf X⌋₊) ≤
      κ * (9 * Real.exp (4 * bOf X)) * Real.exp (n * (bOf X + 1)) *
        (Real.exp (|C₀| * bOf X * Real.log γ) *
          Real.exp (|C₀| * bOf X * (Real.log (1 + 2 * c) + bOf X))) := by
    have hL0 : 0 ≤ 1 + Real.log X := by rw [hu]; positivity
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC2 hκ) hL (pow_nonneg hL0 n)
      (mul_nonneg hκ (by positivity))) (mul_le_mul hγk hck (pow_nonneg ?_ _) (Real.exp_pos _).le)
      (mul_nonneg (pow_nonneg hγ0.le _) (pow_nonneg ?_ _)) (by positivity)
    · rw [hu]
      positivity
    · rw [hu]
      positivity
  have hpoly : 9 * κ + (4 * bOf X + n * (bOf X + 1) + |C₀| * bOf X * Real.log γ +
      |C₀| * bOf X * (Real.log (1 + 2 * c) + bOf X)) ≤ bOf X ^ 8 / 2 := by
    have hb2 : bOf X ≤ bOf X ^ 2 := by nlinarith
    have hb21 : 1 ≤ bOf X ^ 2 := one_le_pow₀ hb1
    have hb6 : bOf X ≤ bOf X ^ 6 := by
      have h5 : 1 ≤ bOf X ^ 5 := one_le_pow₀ hb1
      nlinarith
    have e : 9 * κ + (4 * bOf X + n * (bOf X + 1) + |C₀| * bOf X * Real.log γ +
        |C₀| * bOf X * (Real.log (1 + 2 * c) + bOf X)) =
        (9 * κ + n) + (4 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c)) * bOf X +
          |C₀| * bOf X ^ 2 := by ring
    have h1 : 9 * κ + n ≤ |9 * κ + n| * bOf X ^ 2 :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hb21)
    have h2 : (4 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c)) * bOf X ≤
        |4 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c)| * bOf X ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hb0.le).trans
        (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _))
    have h3 : S * bOf X ^ 2 * 2 ≤ bOf X ^ 8 := by
      have : 2 * S * bOf X ^ 2 ≤ bOf X ^ 6 * bOf X ^ 2 :=
        mul_le_mul_of_nonneg_right (hbS.trans hb6) (by positivity)
      nlinarith
    rw [e]
    nlinarith [abs_nonneg (9 * κ + n),
      abs_nonneg (4 + n + |C₀| * Real.log γ + |C₀| * Real.log (1 + 2 * c)), abs_nonneg C₀]
  refine hstep.trans ?_
  rw [← Real.exp_half]
  calc κ * (9 * Real.exp (4 * bOf X)) * Real.exp (n * (bOf X + 1)) *
        (Real.exp (|C₀| * bOf X * Real.log γ) *
          Real.exp (|C₀| * bOf X * (Real.log (1 + 2 * c) + bOf X)))
      = κ * 9 * Real.exp (4 * bOf X + n * (bOf X + 1) + |C₀| * bOf X * Real.log γ +
          |C₀| * bOf X * (Real.log (1 + 2 * c) + bOf X)) := by
        simp only [Real.exp_add]
        ring
    _ ≤ Real.exp (9 * κ) * Real.exp (4 * bOf X + n * (bOf X + 1) +
          |C₀| * bOf X * Real.log γ + |C₀| * bOf X * (Real.log (1 + 2 * c) + bOf X)) :=
        mul_le_mul_of_nonneg_right hκ9 (Real.exp_pos _).le
    _ = Real.exp (9 * κ + (4 * bOf X + n * (bOf X + 1) + |C₀| * bOf X * Real.log γ +
          |C₀| * bOf X * (Real.log (1 + 2 * c) + bOf X))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (bOf X ^ 8 / 2) := Real.exp_le_exp.2 hpoly

open scoped Classical in
theorem supportOffMatchingSums_of_rectangles (hrect : B0198.Moment.Arith.GaloisRectangleDyadic)
    (hrow : Means.RowCharacters) (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : Local.SectionFamilies) : SupportOffMatchingSums := by
  intro D hS d _
  obtain ⟨n, E, K, Cc, -, hK, hCc, h⟩ := exists_supportOffMatching_le hrect hrow hbig hsec D hS d
  obtain ⟨c, hc, hU⟩ := exists_sum_pairDeletion_supports_le D
  have hκ0 : 0 ≤ pairDeletionConst D hS d := by
    unfold pairDeletionConst
    positivity
  have hκ : 0 ≤ pairDeletionConst D hS d * Cc * K := mul_nonneg (mul_nonneg hκ0 hCc) hK.le
  refine ⟨Real.log (2 * (E + 1)), 1, ?_⟩
  filter_upwards [eventually_cell_bound (pairDeletionConst D hS d * Cc * K) (pairDeletionBase D d) c
    (regConst' D).1 n hκ (one_le_pairDeletionBase D d) hc,
    tendsto_bOf.eventually_ge_atTop 1] with X hX hb
  refine (h X _ le_rfl hb).trans ?_
  have hsum := hU X hb (pairDeletionBase D d) (one_le_pairDeletionBase D d)
  have hX1 : (1 : ℝ) ≤ X := one_le_natCast_of_bOf (by linarith)
  have hL0 : 0 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX1]
  have hZ : 0 < Real.sqrt (Real.exp (bOf X ^ 8)) := Real.sqrt_pos.2 (Real.exp_pos _)
  have hfac : 0 ≤ pairDeletionConst D hS d * Cc * ((cellSet X).card : ℝ) ^ 2 *
      (K * X * (1 + Real.log X) ^ n / Real.sqrt (Real.exp (bOf X ^ 8))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hκ0 hCc) (by positivity))
      (div_nonneg (mul_nonneg (mul_nonneg hK.le (by linarith)) (pow_nonneg hL0 n)) hZ.le)
  calc pairDeletionConst D hS d * Cc * ((cellSet X).card : ℝ) ^ 2 *
        (K * X * (1 + Real.log X) ^ n / Real.sqrt (Real.exp (bOf X ^ 8))) *
        ∑ U ∈ (triplesAfterDeletion (regularSupports_finite (D := D) X).toFinset).image Prod.fst,
          pairDeletionBase D d ^ U.card * ∏ q ∈ U, (primeNorm q)⁻¹
      ≤ pairDeletionConst D hS d * Cc * ((cellSet X).card : ℝ) ^ 2 *
        (K * X * (1 + Real.log X) ^ n / Real.sqrt (Real.exp (bOf X ^ 8))) *
        (pairDeletionBase D d ^ ⌊(regConst' D).1 * bOf X⌋₊ *
          (1 + c * (1 + Real.log X)) ^ ⌊(regConst' D).1 * bOf X⌋₊) :=
        mul_le_mul_of_nonneg_left hsum hfac
    _ = pairDeletionConst D hS d * Cc * K * ((cellSet X).card : ℝ) ^ 2 * (1 + Real.log X) ^ n *
        (pairDeletionBase D d ^ ⌊(regConst' D).1 * bOf X⌋₊ *
          (1 + c * (1 + Real.log X)) ^ ⌊(regConst' D).1 * bOf X⌋₊) * X /
            Real.sqrt (Real.exp (bOf X ^ 8)) := by ring
    _ ≤ Real.sqrt (Real.exp (bOf X ^ 8)) * X / Real.sqrt (Real.exp (bOf X ^ 8)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hX (by linarith)) hZ.le
    _ = 1 * X := by
        rw [one_mul]
        field_simp

end B0198.Moment
