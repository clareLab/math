module

public import SelbergDefinitions.FixedPoint.PieceIndex
public import SelbergOrthogonality.FixedPoint.RowMass

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical
open Selberg.Interpolation

namespace Selberg.FixedPoint

theorem dyadic_mem {L p : ℕ} (hL : 1 ≤ L) (hp : L ≤ p) :
    p ∈ Ico (2 ^ Nat.log 2 (p / L) * L) (2 ^ (Nat.log 2 (p / L) + 1) * L) := by
  have h1 : 1 ≤ p / L := (Nat.one_le_div_iff (by omega)).mpr hp
  have ha := Nat.pow_log_le_self 2 (by omega : p / L ≠ 0)
  have hb := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p / L)
  refine mem_Ico.mpr ⟨?_, ?_⟩
  · calc 2 ^ Nat.log 2 (p / L) * L ≤ p / L * L := Nat.mul_le_mul_right L ha
      _ ≤ p := Nat.div_mul_le_self p L
  · exact (Nat.div_lt_iff_lt_mul (by omega)).mp hb

theorem exists_piece {L p : ℕ} (hL : 1 ≤ L) (hp : L ≤ p) : ∃ I, InPiece L I p := by
  set a := Nat.log 2 (p / L)
  have hm := dyadic_mem hL hp
  obtain ⟨ij, ⟨hr, hpi⟩, -⟩ := Levels.exists_unique_retained (D := mainLevels) (lvP_one hL a)
    (cast_mem_Ico hm)
  exact ⟨(a, ij), mem_retFin hL hr, hpi⟩

theorem piece_bounds {L : ℕ} (hL : 1 ≤ L) {I : ℕ × ℕ × ℕ} {x : ℝ} (h : InPiece L I x) :
    lvP L I.1 ≤ Xof L I ∧ Xof L I ≤ x ∧ x < Xof L I + Hof L I ∧ Xof L I + Hof L I ≤ 2 * lvP L I.1 ∧
      Hof L I ≤ lvP L I.1 ∧ lvP L I.1 ^ (0.3 : ℝ) ≤ Hof L I := by
  obtain ⟨h1, h2, h3, h4⟩ := piece_facts hL h.1
  exact ⟨h1, h.2.1, h.2.2, h2, h3, h4⟩

theorem piece_unique {L : ℕ} (hL : 1 ≤ L) {I I' : ℕ × ℕ × ℕ} {x : ℝ} (h : InPiece L I x)
    (h' : InPiece L I' x) : I = I' := by
  obtain ⟨b1, b2, b3, b4, -, -⟩ := piece_bounds hL h
  obtain ⟨b1', b2', b3', b4', -, -⟩ := piece_bounds hL h'
  have hP : lvP L I.1 ≤ x ∧ x < 2 * lvP L I.1 := ⟨b1.trans b2, by linarith⟩
  have hP' : lvP L I'.1 ≤ x ∧ x < 2 * lvP L I'.1 := ⟨b1'.trans b2', by linarith⟩
  have ha : I.1 = I'.1 := by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    unfold lvP at hP hP'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : (2 : ℝ) ^ (I.1 + 1) ≤ 2 ^ I'.1 := pow_le_pow_right₀ (by norm_num) hlt
      rw [pow_succ] at this
      nlinarith
    · have : (2 : ℝ) ^ (I'.1 + 1) ≤ 2 ^ I.1 := pow_le_pow_right₀ (by norm_num) hlt
      rw [pow_succ] at this
      nlinarith
  obtain ⟨a, i, j⟩ := I
  obtain ⟨a', i', j'⟩ := I'
  simp only at ha
  subst ha
  have hP1 := lvP_one hL a
  obtain ⟨_, _, hu⟩ := Levels.exists_unique_retained (D := mainLevels) hP1
    (x := x) ⟨hP.1, hP.2⟩
  have e1 := hu (i, j) ⟨retFin_retained h.1, h.2⟩
  have e2 := hu (i', j') ⟨retFin_retained h'.1, h'.2⟩
  rw [← e2] at e1
  simp only [Prod.mk.injEq] at e1
  rw [e1.1, e1.2]

theorem pieceOf_spec {L p : ℕ} (hL : 1 ≤ L) (hp : L ≤ p) : InPiece L (pieceOf L p) p := by
  have h := exists_piece hL hp
  unfold pieceOf
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem pieceOf_eq {L p : ℕ} (hL : 1 ≤ L) {I : ℕ × ℕ × ℕ} (h : InPiece L I p) :
    pieceOf L p = I := by
  have hp : L ≤ p := by
    obtain ⟨b1, b2, -⟩ := piece_bounds hL h
    have := (lvP_ge (L := L) I.1).trans (b1.trans b2)
    exact_mod_cast this
  exact piece_unique hL (pieceOf_spec hL hp) h

theorem vOf_mem {L p : ℕ} (hL : 1 ≤ L) (hp : L ≤ p) : 0 ≤ vOf L p ∧ vOf L p ≤ 1 := by
  obtain ⟨b1, b2, b3, -, -, b6⟩ := piece_bounds hL (pieceOf_spec hL hp)
  have hH : 0 < Hof L (pieceOf L p) :=
    lt_of_lt_of_le (rpow_pos_of_pos (by linarith [lvP_one hL (pieceOf L p).1]) _) b6
  unfold vOf
  constructor
  · exact div_nonneg (by linarith) hH.le
  · rw [div_le_one hH]
    linarith

end Selberg.FixedPoint
