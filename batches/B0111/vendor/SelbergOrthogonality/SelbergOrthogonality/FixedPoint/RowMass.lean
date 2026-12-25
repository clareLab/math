module

public import SelbergDefinitions.FixedPoint.RowMass
public import SelbergOrthogonality.FixedPoint.Short
public import SelbergOrthogonality.Interpolation.Dinfty
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical
open Selberg.Interpolation

namespace Selberg.FixedPoint

theorem lvP_ge {L : ℕ} (a : ℕ) : (L : ℝ) ≤ lvP L a := by
  unfold lvP
  have : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  nlinarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)]

theorem lvP_one {L : ℕ} (hL : 1 ≤ L) (a : ℕ) : 1 ≤ lvP L a :=
  (by exact_mod_cast hL : (1 : ℝ) ≤ L).trans (lvP_ge a)

theorem reached_lt {P : ℝ} {i j : ℕ} (h : mainLevels.Reached P i j) : j < mainLevels.count P i := by
  cases i with
  | zero => exact h
  | succ i => exact h.1

theorem mem_retFin {L a i j : ℕ} (hL : 1 ≤ L) (h : mainLevels.Retained (lvP L a) i j) :
    (i, j) ∈ retFin L a := by
  have hi : i ≤ 7 := h.1
  have hj := reached_lt h.2.1
  have hc : mainLevels.count (lvP L a) i ≤ mainLevels.count (lvP L a) 7 :=
    Nat.pow_le_pow_right (by norm_num) (Levels.expo_mono (lvP_one hL a) hi)
  simp only [retFin, mem_filter, mem_product, mem_range]
  exact ⟨⟨by omega, by omega⟩, h⟩

theorem retFin_retained {L a : ℕ} {ij : ℕ × ℕ} (h : ij ∈ retFin L a) :
    mainLevels.Retained (lvP L a) ij.1 ij.2 := (mem_filter.mp h).2

theorem cast_mem_Ico {L a n : ℕ} (hn : n ∈ Ico (2 ^ a * L) (2 ^ (a + 1) * L)) :
    (n : ℝ) ∈ Set.Ico (lvP L a) (2 * lvP L a) := by
  obtain ⟨h1, h2⟩ := mem_Ico.mp hn
  unfold lvP
  constructor
  · exact_mod_cast h1
  · have : ((2 ^ (a + 1) * L : ℕ) : ℝ) = 2 * (2 ^ a * L) := by push_cast; ring
    rw [← this]
    exact_mod_cast h2

theorem sum_pieces {L : ℕ} (hL : 1 ≤ L) (a : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ Ico (2 ^ a * L) (2 ^ (a + 1) * L), g n =
      ∑ ij ∈ retFin L a, ∑ n ∈ (Ico (2 ^ a * L) (2 ^ (a + 1) * L)).filter
        (fun n : ℕ => (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2), g n := by
  have hP := lvP_one hL a
  calc ∑ n ∈ Ico (2 ^ a * L) (2 ^ (a + 1) * L), g n
      = ∑ n ∈ Ico (2 ^ a * L) (2 ^ (a + 1) * L), ∑ ij ∈ retFin L a,
          if (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2 then g n else 0 := by
        refine sum_congr rfl fun n hn => ?_
        obtain ⟨ij, ⟨hr, hp⟩, hu⟩ := Levels.exists_unique_retained (D := mainLevels) hP
          (cast_mem_Ico hn)
        have hT : ij ∈ retFin L a := mem_retFin hL hr
        rw [sum_eq_single ij (fun b hb hne => ite_eq_right_iff.mpr fun hb' =>
          absurd (hu b ⟨retFin_retained hb, hb'⟩) hne) (fun h => absurd hT h), ite_eq_left hp]
    _ = ∑ ij ∈ retFin L a, ∑ n ∈ Ico (2 ^ a * L) (2 ^ (a + 1) * L),
          if (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2 then g n else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun ij _ => ?_
        rw [sum_filter]

theorem piece_facts {L a : ℕ} (hL : 1 ≤ L) {ij : ℕ × ℕ} (h : ij ∈ retFin L a) :
    lvP L a ≤ mainLevels.left (lvP L a) ij.1 ij.2 ∧
    mainLevels.left (lvP L a) ij.1 ij.2 + mainLevels.len (lvP L a) ij.1 ≤ 2 * lvP L a ∧
    mainLevels.len (lvP L a) ij.1 ≤ lvP L a ∧
    lvP L a ^ (0.3 : ℝ) ≤ mainLevels.len (lvP L a) ij.1 := by
  have hP := lvP_one hL a
  have hP0 : 0 < lvP L a := by linarith
  have hr := retFin_retained h
  have hi : ij.1 ≤ 7 := hr.1
  refine ⟨Levels.left_ge hP0 _ _, Levels.right_le hP0 (reached_lt hr.2.1), ?_, ?_⟩
  · unfold Levels.len
    exact div_le_self hP0.le (one_le_pow₀ (by norm_num))
  · refine le_trans ?_ (len_ge_rpow hP ij.1)
    apply rpow_le_rpow_of_exponent_le hP
    have := u_le ij.1 hi
    norm_num
    linarith

theorem piece_mass {C C0 θ κ : ℝ} (hC : 1 ≤ C) (hC0 : 0 ≤ C0) (hθ : 0 ≤ θ) (hθκ : θ < κ)
    (hκ : κ < 1 / 1500) :
    ∃ L0 : ℕ, 3 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → ∀ a : ℕ, ∀ ij ∈ retFin L a,
      ∑ n ∈ (Ico (2 ^ a * L) (2 ^ (a + 1) * L)).filter
        (fun n : ℕ => (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2 ∧ ¬ n.Prime),
        maj C C0 θ L n ≤ mainLevels.len (lvP L a) ij.1 := by
  obtain ⟨L1, -, hL1⟩ := short_mass hC hC0 hθ hθκ hκ (show (1 : ℝ) ≤ 2 by norm_num) 1 one_pos
  refine ⟨max L1 3, le_max_right _ _, fun L hL a ij hij => ?_⟩
  have hL3 : 3 ≤ L := (le_max_right L1 3).trans hL
  obtain ⟨h1, h2, h3, h4⟩ := piece_facts (by omega) hij
  set P := lvP L a
  set X := mainLevels.left P ij.1 ij.2
  set H := mainLevels.len P ij.1
  have hP1 := lvP_one (by omega : 1 ≤ L) a
  have hLX : (L : ℝ) ≤ X := (lvP_ge a).trans h1
  have hX3 : (3 : ℝ) ≤ X := le_trans (by exact_mod_cast hL3) hLX
  have hH0 : 0 < H := Levels.len_pos (by linarith) _
  have hXH : X ^ (0.3 : ℝ) / 2 ≤ H := by
    have hX2 : X ≤ 2 * P := by linarith
    have e1 : X ^ (0.3 : ℝ) ≤ (2 * P) ^ (0.3 : ℝ) := rpow_le_rpow (by linarith) hX2 (by norm_num)
    rw [mul_rpow (by norm_num) (by linarith)] at e1
    have e2 : (2 : ℝ) ^ (0.3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (0.3 : ℝ) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := rpow_one 2
    have e3 : 0 ≤ P ^ (0.3 : ℝ) := rpow_nonneg (by linarith) _
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hHX : H ≤ X := h3.trans h1
  have hb := hL1 L ((le_max_left L1 3).trans hL) X H hLX hXH hHX
    ((Ico (2 ^ a * L) (2 ^ (a + 1) * L)).filter
      (fun n : ℕ => (n : ℝ) ∈ mainLevels.piece P ij.1 ij.2 ∧ ¬ n.Prime))
    (fun n hn => by
      obtain ⟨-, hp, hnp⟩ := mem_filter.mp hn
      exact ⟨hp.1, hp.2, hnp⟩)
  refine hb.trans ?_
  have hlog : 1 ≤ log X := by
    rw [le_log_iff_exp_le (by linarith)]
    exact (exp_one_lt_d9.le.trans (by norm_num)).trans hX3
  have hXθ : X ^ (-θ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hl4 : 1 ≤ log X ^ 4 := one_le_pow₀ hlog
  rw [div_le_iff₀ (by linarith), one_mul]
  calc X ^ (-θ) * H ≤ 1 * H := mul_le_mul_of_nonneg_right hXθ hH0.le
    _ = H * 1 := by ring
    _ ≤ H * log X ^ 4 := mul_le_mul_of_nonneg_left hl4 hH0.le

theorem dyadic_sum (g : ℕ → ℝ) {L : ℕ} (A : ℕ) :
    ∑ n ∈ Ico L (2 ^ A * L), g n =
      ∑ a ∈ range A, ∑ n ∈ Ico (2 ^ a * L) (2 ^ (a + 1) * L), g n := by
  induction A with
  | zero => simp
  | succ A ih =>
    have h1 : L ≤ 2 ^ A * L := Nat.le_mul_of_pos_left L (by positivity)
    have h2 : 2 ^ A * L ≤ 2 ^ (A + 1) * L :=
      Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ A))
    rw [← sum_Ico_consecutive _ h1 h2, ih, sum_range_succ]

theorem lvP_rpow (L a : ℕ) (s : ℝ) :
    lvP L a ^ s = ((2 : ℝ) ^ s) ^ a * (L : ℝ) ^ s := by
  unfold lvP
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [mul_rpow (by positivity) hL0, ← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num),
    ← rpow_mul (by norm_num), mul_comm s (a : ℝ)]

theorem row_mass {C C0 θ κ : ℝ} (hC : 1 ≤ C) (hC0 : 0 ≤ C0) (hθ : 0 ≤ θ) (hθκ : θ < κ)
    (hκ : κ < 1 / 1500) :
    ∃ L0 : ℕ, 3 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → ∀ (ev lam : ℕ → ℝ) (CE Cul : ℝ),
      0 ≤ CE → (∀ n, 0 ≤ ev n) →
      (∀ a, ∀ ij ∈ retFin L a, ∀ n : ℕ, (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2 →
        ev n ≤ CE * lvP L a ^ (-(lam ij.1) - 0.004)) →
      (∀ a i, ∑ _ij ∈ (retFin L a).filter (fun ij => ij.1 = i), mainLevels.len (lvP L a) i ≤
        Cul * lvP L a ^ lam i) →
      Summable (fun n => if L ≤ n ∧ ¬ n.Prime then ev n * maj C C0 θ L n else 0) ∧
      ∑' n, (if L ≤ n ∧ ¬ n.Prime then ev n * maj C C0 θ L n else 0) ≤
        8 * CE * Cul * (L : ℝ) ^ (-0.004 : ℝ) / (1 - 2 ^ (-0.004 : ℝ)) := by
  obtain ⟨L0, hL0, hm⟩ := piece_mass hC hC0 hθ hθκ hκ
  refine ⟨L0, hL0, fun L hL ev lam CE Cul hCE hev hb hul => ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hC0' : (0 : ℝ) ≤ C := by linarith
  set g : ℕ → ℝ := fun n => if L ≤ n ∧ ¬ n.Prime then ev n * maj C C0 θ L n else 0 with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [g]
    split_ifs
    · exact mul_nonneg (hev n) (maj_nonneg hC0' n)
    · exact le_refl 0
  have hblock : ∀ a, ∑ n ∈ Ico (2 ^ a * L) (2 ^ (a + 1) * L), g n ≤
      8 * (CE * Cul * lvP L a ^ (-0.004 : ℝ)) := by
    intro a
    have hP := lvP_one hL1 a
    have hP0 : 0 < lvP L a := by linarith
    rw [sum_pieces hL1 a g]
    have hij : ∀ ij ∈ retFin L a, ∑ n ∈ (Ico (2 ^ a * L) (2 ^ (a + 1) * L)).filter
        (fun n : ℕ => (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2), g n ≤
        CE * lvP L a ^ (-(lam ij.1) - 0.004) * mainLevels.len (lvP L a) ij.1 := by
      intro ij hT
      have e : ∑ n ∈ (Ico (2 ^ a * L) (2 ^ (a + 1) * L)).filter
          (fun n : ℕ => (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2), g n =
          ∑ n ∈ (Ico (2 ^ a * L) (2 ^ (a + 1) * L)).filter
          (fun n : ℕ => (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2 ∧ ¬ n.Prime),
            ev n * maj C C0 θ L n := by
        conv_rhs => rw [← filter_filter, sum_filter]
        refine sum_congr rfl fun n hn => ?_
        have hLn : L ≤ n := by
          have h1 := (mem_Ico.mp (mem_filter.mp hn).1).1
          exact le_trans (Nat.le_mul_of_pos_left L (by positivity)) h1
        simp only [g, hLn, true_and]
      rw [e]
      calc _ ≤ ∑ n ∈ (Ico (2 ^ a * L) (2 ^ (a + 1) * L)).filter
            (fun n : ℕ => (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2 ∧ ¬ n.Prime),
              CE * lvP L a ^ (-(lam ij.1) - 0.004) * maj C C0 θ L n := by
            refine sum_le_sum fun n hn => ?_
            exact mul_le_mul_of_nonneg_right (hb a ij hT n (mem_filter.mp hn).2.1)
              (maj_nonneg hC0' n)
        _ = CE * lvP L a ^ (-(lam ij.1) - 0.004) * ∑ n ∈ (Ico (2 ^ a * L) (2 ^ (a + 1) * L)).filter
            (fun n : ℕ => (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2 ∧ ¬ n.Prime),
              maj C C0 θ L n := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hm L hL a ij hT)
            (mul_nonneg hCE (rpow_nonneg hP0.le _))
    refine (sum_le_sum hij).trans ?_
    have hmaps : ∀ ij ∈ retFin L a, ij.1 ∈ range 8 := fun ij h =>
      (mem_product.mp (mem_filter.mp h).1).1
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hlev : ∀ i ∈ range 8, ∑ ij ∈ (retFin L a).filter (fun ij => ij.1 = i),
        CE * lvP L a ^ (-(lam ij.1) - 0.004) * mainLevels.len (lvP L a) ij.1 ≤
        CE * Cul * lvP L a ^ (-0.004 : ℝ) := by
      intro i _
      calc ∑ ij ∈ (retFin L a).filter (fun ij => ij.1 = i),
            CE * lvP L a ^ (-(lam ij.1) - 0.004) * mainLevels.len (lvP L a) ij.1
          = CE * lvP L a ^ (-(lam i) - 0.004) *
              ∑ _ij ∈ (retFin L a).filter (fun ij => ij.1 = i), mainLevels.len (lvP L a) i := by
            rw [mul_sum]
            refine sum_congr rfl fun ij hij => ?_
            rw [(mem_filter.mp hij).2]
        _ ≤ CE * lvP L a ^ (-(lam i) - 0.004) * (Cul * lvP L a ^ lam i) :=
            mul_le_mul_of_nonneg_left (hul a i) (mul_nonneg hCE (rpow_nonneg hP0.le _))
        _ = CE * Cul * (lvP L a ^ (-(lam i) - 0.004) * lvP L a ^ lam i) := by ring
        _ = CE * Cul * lvP L a ^ (-0.004 : ℝ) := by
            rw [← rpow_add hP0]
            congr 2
            ring
    refine (sum_le_sum hlev).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    norm_num
  set q : ℝ := (2 : ℝ) ^ (-0.004 : ℝ)
  have hq0 : 0 ≤ q := rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hLs : 0 ≤ (L : ℝ) ^ (-0.004 : ℝ) := rpow_nonneg (Nat.cast_nonneg L) _
  have hCul : 0 ≤ Cul := by
    have h := hul 0 0
    have hs : 0 ≤ ∑ _ij ∈ (retFin L 0).filter (fun ij => ij.1 = 0), mainLevels.len (lvP L 0) 0 :=
      sum_nonneg fun _ _ => (Levels.len_pos (by linarith [lvP_one hL1 0]) 0).le
    by_contra hneg'
    have hneg := lt_of_not_ge hneg'
    have : Cul * lvP L 0 ^ lam 0 < 0 :=
      mul_neg_of_neg_of_pos hneg (rpow_pos_of_pos (by linarith [lvP_one hL1 0]) _)
    linarith
  have hpart : ∀ N, ∑ n ∈ range N, g n ≤
      8 * CE * Cul * (L : ℝ) ^ (-0.004 : ℝ) / (1 - 2 ^ (-0.004 : ℝ)) := by
    intro N
    have hN : N ≤ 2 ^ N * L :=
      (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hLN : L ≤ 2 ^ N * L := Nat.le_mul_of_pos_left L (by positivity)
    calc ∑ n ∈ range N, g n ≤ ∑ n ∈ range (2 ^ N * L), g n :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hN) (fun n _ _ => hg0 n)
      _ = ∑ n ∈ range L, g n + ∑ n ∈ Ico L (2 ^ N * L), g n := (sum_range_add_sum_Ico _ hLN).symm
      _ = ∑ n ∈ Ico L (2 ^ N * L), g n := by
          rw [sum_eq_zero (fun n hn => by
            have : ¬ L ≤ n := not_le.mpr (mem_range.mp hn)
            simp only [g, this, false_and, ite_false]), zero_add]
      _ = ∑ a ∈ range N, ∑ n ∈ Ico (2 ^ a * L) (2 ^ (a + 1) * L), g n := dyadic_sum g N
      _ ≤ ∑ a ∈ range N, 8 * (CE * Cul * lvP L a ^ (-0.004 : ℝ)) := sum_le_sum fun a _ => hblock a
      _ = 8 * CE * Cul * (L : ℝ) ^ (-0.004 : ℝ) * ∑ a ∈ range N, q ^ a := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [lvP_rpow]
          ring
      _ ≤ 8 * CE * Cul * (L : ℝ) ^ (-0.004 : ℝ) * (1 / (1 - q)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hq0 hq1
          rwa [← range_eq_Ico, pow_zero] at h
      _ = _ := by ring
  exact ⟨summable_of_sum_range_le hg0 hpart, Real.tsum_le_of_sum_range_le hg0 hpart⟩

end Selberg.FixedPoint
