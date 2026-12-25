module

public import B0107.Basic.Coordinates

@[expose] public section

universe u

namespace B0107

open Finset

theorem odd_cycle_identity (R : Type u) [CommRing R] (k : ℕ) (c w : Coordinate k → R) :
    (∑ i, c i * (w i + ∏ t ∈ range k, c (i + 1 + 2 * (t : Coordinate k))) *
        (w (i + 1) + ∏ t ∈ range k, c (i + 1 + 1 + 2 * (t : Coordinate k)))) -
      ∑ i, c i * w i * w (i + 1) =
      2 * ∑ i, c i * (∏ t ∈ range k, c (i + 1 + 1 + 2 * (t : Coordinate k))) * w i +
        (2 * k + 1) * ∏ j, c j := by
  set u : Coordinate k → R := fun i => ∏ t ∈ range k, c (i + 1 + 2 * (t : Coordinate k))
    with hu
  have hshift : ∀ j : Coordinate k, c (j - 1) * u (j - 1) = c j * u (j + 1) := by
    intro j
    simpa [hu] using prod_shift k c j
  have hcycle : ∀ i : Coordinate k, c i * u i * u (i + 1) = ∏ j, c j := by
    intro i
    simpa [hu] using prod_cycle k c i
  have hsecond : ∑ i, c i * u i * w (i + 1) = ∑ i, c i * u (i + 1) * w i := by
    rw [← (Equiv.subRight (1 : Coordinate k)).sum_comp (fun i => c i * u i * w (i + 1))]
    refine sum_congr rfl fun j _ => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [hshift]
  have hthird : ∑ i, c i * u i * u (i + 1) = (2 * k + 1) * ∏ j, c j := by
    simp only [hcycle, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  change (∑ i, c i * (w i + u i) * (w (i + 1) + u (i + 1))) - ∑ i, c i * w i * w (i + 1) =
    2 * ∑ i, c i * u (i + 1) * w i + (2 * k + 1) * ∏ j, c j
  have hexp : ∑ i, c i * (w i + u i) * (w (i + 1) + u (i + 1)) =
      ∑ i, c i * w i * w (i + 1) + ∑ i, c i * u (i + 1) * w i + ∑ i, c i * u i * w (i + 1) +
        ∑ i, c i * u i * u (i + 1) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hexp, hsecond, hthird]
  ring

theorem cycleForm_add_mul {k : ℕ} (c w : Coordinate k → ZMod 2) (e : ZMod 2) :
    cycleForm c (fun i => w i + e * ∏ t ∈ range k, c (i + 1 + 2 * (t : Coordinate k))) =
      cycleForm c w + e * ∏ j, c j := by
  have h := odd_cycle_identity (ZMod 2) k c w
  have h2 : (2 : ZMod 2) = 0 := rfl
  rcases (show e = 0 ∨ e = 1 by revert e; decide) with he | he
  · simp [he]
  · subst he
    simp only [cycleForm, one_mul, h2, zero_mul, zero_add] at h ⊢
    linear_combination h

end B0107
