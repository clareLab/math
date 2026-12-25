module

public import SelbergOrthogonality.Interpolation.KOp
public import SelbergOrthogonality.Interpolation.SpSum

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace Selberg.Interpolation

namespace Data

variable (D : Data)

theorem piece_unique (hL : 1 ≤ D.L) {I I' : Idx} (hI : D.Retained I) (hI' : D.Retained I') {y : ℝ}
    (hy : y ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2)
    (hy' : y ∈ mainLevels.piece (D.bigP I'.1) I'.2.1 I'.2.2) : I = I' := by
  obtain ⟨h1, h2⟩ := D.piece_bounds hL hI hy
  obtain ⟨h1', h2'⟩ := D.piece_bounds hL hI' hy'
  have e1 : I.1 = I'.1 := (D.scale_eq hL h1 h2).symm.trans (D.scale_eq hL h1' h2')
  have hP1 : 1 ≤ D.bigP I.1 := le_trans (by exact_mod_cast hL) (D.bigP_ge hL I.1)
  have huniq := mainLevels.exists_unique_retained hP1 ⟨h1, h2⟩
  have hI'' : mainLevels.Retained (D.bigP I.1) I'.2.1 I'.2.2 := by rw [e1]; exact hI'
  have hy'' : y ∈ mainLevels.piece (D.bigP I.1) I'.2.1 I'.2.2 := by rw [e1]; exact hy'
  have e2 : (I'.2.1, I'.2.2) = (I.2.1, I.2.2) := huniq.unique ⟨hI'', hy''⟩ ⟨hI, hy⟩
  obtain ⟨a, i, j⟩ := I
  obtain ⟨a', i', j'⟩ := I'
  simp only [Prod.mk.injEq] at e1 e2 ⊢
  exact ⟨e1, e2.1.symm, e2.2.symm⟩

def phi (z : Idx → Fin 2 → ℂ) (I : Idx) (y : ℝ) : ℂ :=
  if D.Retained I ∧ y ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2 then
    recover 2 (D.X I) (D.H I) (z I) y else 0

theorem Dz_eq (hL : 1 ≤ D.L) (z : Idx → Fin 2 → ℂ) (y : ℝ) :
    D.Dz z y = ∑' I, D.phi z I y := by
  by_cases h : ∃ I, D.Retained I ∧ y ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2
  · obtain ⟨I, hI, hy⟩ := h
    rw [tsum_eq_single I (fun I' hne => by
      unfold phi
      rw [ite_eq_right (fun h' => hne (D.piece_unique hL h'.1 hI h'.2 hy))])]
    unfold phi Dz
    rw [ite_eq_left ⟨hI, hy⟩, D.pieceSum_eq hL _ hI hy]
  · have h0 : ∀ I, D.phi z I y = 0 := fun I => by
      unfold phi
      exact ite_eq_right fun h' => h ⟨I, h'⟩
    simp only [h0, tsum_zero]
    unfold Dz pieceSum
    split_ifs with hy
    · rfl
    · refine sum_eq_zero fun ij hij => ?_
      unfold retSet at hij
      rw [mem_filter] at hij
      exact ite_eq_right fun hm => h ⟨(D.scale y, ij), hij.2, hm⟩

def Jt (z : Idx → Fin 2 → ℂ) (I : Idx) (x : ℝ) : ℂ :=
  if D.Retained I then D.Jp I (z I) x else 0

theorem Jt_eq (z : Idx → Fin 2 → ℂ) (I : Idx) {x : ℝ} (hx : (D.L : ℝ) ≤ x) :
    D.Jt z I x = ∑' m : ℕ, D.b m * D.phi z I (m * x) := by
  unfold Jt
  split_ifs with hI
  · unfold Jp
    rw [ite_eq_right (not_lt.mpr hx)]
    refine tsum_congr fun m => ?_
    unfold phi
    by_cases hm : (m : ℝ) * x ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2
    · rw [Set.indicator_of_mem hm, ite_eq_left ⟨hI, hm⟩]
    · rw [Set.indicator_of_notMem hm, ite_eq_right (fun h => hm h.2)]
  · have : ∀ m : ℕ, D.phi z I (m * x) = 0 := fun m => by
      unfold phi
      exact ite_eq_right fun h => hI h.1
    simp [this]

theorem Jt_low (z : Idx → Fin 2 → ℂ) (I : Idx) {x : ℝ} (hx : x < D.L) : D.Jt z I x = 0 := by
  unfold Jt
  split_ifs
  · exact D.Jp_low I _ hx
  · rfl

theorem Jt_measurable (hL : 1 ≤ D.L) (z : Idx → Fin 2 → ℂ) (I : Idx) : Measurable (D.Jt z I) := by
  unfold Jt
  split_ifs
  · exact D.Jp_measurable hL I _
  · exact measurable_const

theorem count7_le {P : ℝ} (hP : 1 ≤ P) : (mainLevels.count P 7 : ℝ) ≤ P := by
  unfold Levels.count
  push_cast
  refine (mainLevels.rpow_expo_le hP 7).trans ?_
  calc P ^ mainLevels.u 7 ≤ P ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le hP (by linarith [u_le 7 le_rfl])
    _ = P := rpow_one P

theorem retSet_card (hL : 1 ≤ D.L) (a : ℕ) : ((D.retSet a).card : ℝ) ≤ 8 * D.bigP a := by
  have hP1 : 1 ≤ D.bigP a := le_trans (by exact_mod_cast hL) (D.bigP_ge hL a)
  have h1 : (D.retSet a).card ≤ 8 * mainLevels.count (D.bigP a) 7 := by
    unfold retSet
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_range, card_range]
  have h2 : ((D.retSet a).card : ℝ) ≤ 8 * (mainLevels.count (D.bigP a) 7 : ℝ) := by
    exact_mod_cast h1
  linarith [count7_le hP1]

theorem ret_summable (hL : 1 ≤ D.L) {s : ℝ} (hs : 1 < s) :
    Summable fun I : Idx => if D.Retained I then D.X I ^ (-s) else 0 := by
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast hL
  have hnn : 0 ≤ fun I : Idx => if D.Retained I then D.X I ^ (-s) else 0 := fun I => by
    simp only [Pi.zero_apply]
    split_ifs
    · exact rpow_nonneg (D.X_nonneg hL I) _
    · exact le_rfl
  refine (summable_prod_of_nonneg hnn).mpr ⟨fun a => ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := D.retSet a) fun ij hij => ?_
    exact ite_eq_right fun h => hij (D.mem_retSet hL h)
  · have hb : ∀ a : ℕ, ∑' ij : ℕ × ℕ, (if D.Retained (a, ij) then D.X (a, ij) ^ (-s) else 0) ≤
        8 * (D.L : ℝ) ^ (1 - s) * ((2 : ℝ) ^ (1 - s)) ^ a := by
      intro a
      have hP1 : 1 ≤ D.bigP a := le_trans hL1 (D.bigP_ge hL a)
      have hP0 : 0 < D.bigP a := by linarith
      rw [tsum_eq_sum (s := D.retSet a)
        (f := fun ij : ℕ × ℕ => if D.Retained (a, ij) then D.X (a, ij) ^ (-s) else 0)
        (fun ij hij => ite_eq_right fun h => hij (D.mem_retSet hL h))]
      have hterm : ∀ ij ∈ D.retSet a, (if D.Retained (a, ij) then D.X (a, ij) ^ (-s) else 0) ≤
          D.bigP a ^ (-s) := by
        intro ij _
        split_ifs
        · exact rpow_le_rpow_of_nonpos hP0 (mainLevels.left_ge hP0 _ _) (by linarith)
        · exact rpow_nonneg hP0.le _
      refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      have hc := D.retSet_card hL a
      have hpos : 0 ≤ D.bigP a ^ (-s) := rpow_nonneg hP0.le _
      have e : 8 * D.bigP a * D.bigP a ^ (-s) = 8 * (D.L : ℝ) ^ (1 - s) * ((2 : ℝ) ^ (1 - s)) ^ a := by
        have e1 : D.bigP a * D.bigP a ^ (-s) = D.bigP a ^ (1 - s) := by
          rw [sub_eq_add_neg, add_comm, rpow_add_one hP0.ne', mul_comm]
        rw [mul_assoc, e1]
        unfold bigP
        rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_mul (by norm_num),
          mul_comm (a : ℝ), rpow_mul (by norm_num), rpow_natCast]
        ring
      calc ((D.retSet a).card : ℝ) * D.bigP a ^ (-s) ≤ 8 * D.bigP a * D.bigP a ^ (-s) :=
            mul_le_mul_of_nonneg_right hc hpos
        _ = _ := e
    refine Summable.of_nonneg_of_le (fun a => tsum_nonneg fun ij => hnn (a, ij)) hb ?_
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
    exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem mom_le {g : ℕ → ℂ} {B : ℝ} (I : Idx) (hX : 1 ≤ D.X I) (hH : 0 < D.H I)
    (hHX : D.H I ≤ D.X I) (hB : 0 ≤ B)
    (hg : ∀ p : ℕ, D.X I ≤ p → ‖g p‖ ≤ B * (p : ℝ) ^ (-4 : ℝ)) :
    ‖D.mom g I‖ ≤ 2 * B * D.X I ^ (-3 : ℝ) := by
  have hX0 : 0 < D.X I := by linarith
  have hXp : 0 ≤ D.X I ^ (-4 : ℝ) := rpow_nonneg hX0.le _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r => ?_
  unfold mom moment
  have hterm : ∀ p ∈ primesIn (D.X I) (D.H I),
      ‖(coord (D.X I) (D.H I) p : ℂ) ^ r.val * g p‖ ≤ B * D.X I ^ (-4 : ℝ) := by
    intro p hp
    obtain ⟨-, hp1, hp2⟩ := (mem_primesIn hX0.le).mp hp
    obtain ⟨hc0, hc1⟩ := coord_mem hH hp1 hp2
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
    have h1 : coord (D.X I) (D.H I) p ^ r.val ≤ 1 := pow_le_one₀ hc0 hc1.le
    have h2 : ‖g p‖ ≤ B * D.X I ^ (-4 : ℝ) :=
      (hg p hp1).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hX0 hp1 (by norm_num)) hB)
    calc coord (D.X I) (D.H I) p ^ r.val * ‖g p‖ ≤ 1 * (B * D.X I ^ (-4 : ℝ)) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = B * D.X I ^ (-4 : ℝ) := one_mul _
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [nsmul_eq_mul]
  have hcard : ((primesIn (D.X I) (D.H I)).card : ℝ) ≤ 2 * D.X I := by
    have h1 : (primesIn (D.X I) (D.H I)).card ≤ ⌈D.X I + D.H I⌉₊ - ⌈D.X I⌉₊ := by
      unfold primesIn
      exact (card_filter_le _ _).trans (Nat.card_Ico _ _).le
    have hle : ⌈D.X I⌉₊ ≤ ⌈D.X I + D.H I⌉₊ := Nat.ceil_mono (by linarith)
    have h2 : ((primesIn (D.X I) (D.H I)).card : ℝ) ≤ (⌈D.X I + D.H I⌉₊ : ℝ) - ⌈D.X I⌉₊ := by
      rw [← Nat.cast_sub hle]
      exact_mod_cast h1
    have h3 := Nat.ceil_lt_add_one (show 0 ≤ D.X I + D.H I by linarith)
    have h4 := Nat.le_ceil (D.X I)
    linarith
  have e : D.X I ^ (-3 : ℝ) = D.X I ^ (-4 : ℝ) * D.X I := by
    rw [← rpow_add_one hX0.ne']
    norm_num
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hcard (mul_nonneg hB hXp)]

end Data

end Selberg.Interpolation
