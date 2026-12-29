module

public import B0184.Ratios.Mixing
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios



theorem attainable_field {s : ℕ} (hs : 4 ≤ s) {t : ℝ} (ht : 0 ≤ t)
    (hu : t ≤ (s - 3 : ℝ) * log 2) :
    Attainable (2 * s * log 2) (2 * s * log 2) t t := by
  let K := GaloisField 2 s
  let _ : Fintype K := Fintype.ofFinite _
  have hn : Fintype.card K = 2 ^ s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 s (by omega)
  have hc : 8 ≤ (univ : Finset K).card := by
    rw [card_univ, hn]
    exact (by norm_num : 8 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hs)
  obtain ⟨L, _, hl⟩ := exists_subset_card_eq hc
  have he : log (Fintype.card (Plane K)) = 2 * s * log 2 := by
    rw [Fintype.card_prod, hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  rw [← he]
  have hp : (0 : ℝ) < L.card * (Fintype.card K : ℝ) := by rw [hl]; positivity
  apply attainable_regular hp (row_shifts L) (col_shifts L) (shifts_zero_one L)
    (shifts_hypercontractive L hl) ht
  rw [he, hl, hn, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Nat.cast_ofNat]
  linarith

theorem attainable_symmetric {t : ℝ} (ht : 0 < t) :
    ∃ u : ℝ, Attainable u u t t ∧ u - t ≤ t + 8 * log 2 := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let n := ⌈t / log 2⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hu : t ≤ n * log 2 := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hv : (n : ℝ) < t / log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hw : ((n : ℝ) - 1) * log 2 < t :=
    (lt_div_iff₀ hl).mp (by linarith)
  refine ⟨_, attainable_field (s := n + 3) (by omega) ht.le ?_, ?_⟩ <;>
    push_cast <;> linarith

theorem unscaled (x y z : ℝ) (hz : 0 ≤ z) (h : z ≤ min x y) :
    Attainable x y z (min z (max 0 (min (x - z) (y - z) - 8 * log 2))) := by
  let t := min z (max 0 (min (x - z) (y - z) - 8 * log 2))
  have ht : 0 ≤ t := le_min hz (le_max_left _ _)
  rcases ht.eq_or_lt with ht | ht
  · change Attainable x y z t
    rw [← ht]
    exact attainable_zero hz h
  · obtain ⟨u, hu, hb⟩ := attainable_symmetric ht
    have hc : t ≤ min (x - z) (y - z) - 8 * log 2 := by
      have hh : t ≤ max 0 (min (x - z) (y - z) - 8 * log 2) := min_le_right _ _
      exact (le_max_iff.mp hh).resolve_left ht.not_ge
    refine attainable_add hu (min_le_left _ _) ?_ ?_ <;>
      linarith [min_le_left (x - z) (y - z), min_le_right (x - z) (y - z)]

end Ratios

end B0184
