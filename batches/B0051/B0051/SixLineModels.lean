module

public import B0017.SortedTriples
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0051
open B0017.Statements B0017.Z4Cube
open Finset

def sixLineVectors : Label → Label → ℤ × ℤ × ℤ :=
  ![![(0, 0, 1), (0, 1, 1), (0, 1, 0), (1, 0, 1), (1, 0, 0), (1, 1, 0), (1, 1, 1)], ![(0, 1, 1),
    (0, 0, 1), (0, 1, 0), (1, 0, 1), (1, 1, 0), (1, 0, 0), (1, 1, 1)], ![(0, 0, 1), (0, 1, 0), (0,
    1, 1), (1, 0, 1), (1, 0, 0), (1, 1, 1), (1, 1, 0)], ![(0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 0,
    1), (0, 1, 0), (1, 0, 0), (1, 1, 1)], ![(0, 0, 1), (0, 1, 1), (0, 1, 0), (1, 0, 0), (1, 0, 1),
    (1, 1, 1), (1, 1, 0)], ![(0, 1, 1), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1), (1, 0, 1), (1,
    1, 0)], ![(0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]]
def intDet (u v w : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) + u.2.1 * (v.2.2 * w.1 - v.1 * w.2.2) +
    u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

theorem six_line_dets : ∀ a i j : Label, i < j → ∀ k, j < k →
    (intDet (sixLineVectors a i) (sixLineVectors a j) (sixLineVectors a k) = 0 ↔
      InPairClosure (fun b => decide (b ≠ a)) i j k) ∧
    (intDet (sixLineVectors a i) (sixLineVectors a j) (sixLineVectors a k)).natAbs ≤ 2 := by
  decide +kernel

variable {q : ℕ} [Fact q.Prime]

def castTriple (q : ℕ) (u : ℤ × ℤ × ℤ) : Triple (ZMod q) :=
  ((u.1 : ZMod q), (u.2.1 : ZMod q), (u.2.2 : ZMod q))

theorem det_cast (u v w : ℤ × ℤ × ℤ) :
    det (castTriple q u) (castTriple q v) (castTriple q w) = (intDet u v w : ZMod q) := by
  simp only [det, castTriple, intDet]
  push_cast
  ring

theorem cast_eq_zero (hq : q ≠ 2) {z : ℤ} (hz : z.natAbs ≤ 2) : (z : ZMod q) = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have hd : q ∣ z.natAbs := Int.ofNat_dvd_left.mp h
    by_contra ne
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) hd
    have two := (Fact.out : q.Prime).two_le
    omega
  · rintro rfl
    simp

theorem six_line_model (hq : q ≠ 2) (a : Label) :
    Model (fun b => decide (b ≠ a)) (fun i => castTriple q (sixLineVectors a i)) := by
  apply ModelOnIncreasing.model
  intro i j ij k jk
  obtain ⟨iff, bound⟩ := six_line_dets a i j ij k jk
  dsimp only
  rw [det_cast, cast_eq_zero hq bound, iff]

end B0051
