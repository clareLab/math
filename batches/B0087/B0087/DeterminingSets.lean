module

public import B0087.Statements.Main
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace B0087

open Finset Equiv

theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

variable {I : Type*}

def Determining (H : Finset (I × I)) : Prop :=
  ∀ p q : Perm I, Avoids H p → Avoids H q → p = q

theorem avoids_of_subset {H K : Finset (I × I)} (hHK : H ⊆ K) {p : Perm I} (hp : Avoids K p) :
    Avoids H p := fun i hi => hp i (hHK hi)

theorem mem_or_mem_of_determining [DecidableEq I] {H : Finset (I × I)} {p : Perm I}
    (hp : Avoids H p) (hH : Determining H) {i j : I} (hij : i ≠ j) :
    (i, p j) ∈ H ∨ (j, p i) ∈ H := by
  by_contra h
  push Not at h
  have hq : Avoids H (p * swap i j) := by
    intro k
    rw [Perm.mul_apply]
    by_cases hki : k = i
    · rw [hki, swap_apply_left]
      exact h.1
    · by_cases hkj : k = j
      · rw [hkj, swap_apply_right]
        exact h.2
      · rw [swap_apply_of_ne_of_ne hki hkj]
        exact hp k
  have hpq := hH _ _ hq hp
  have h2 : p (swap i j i) = p i := by rw [← Perm.mul_apply, hpq]
  rw [swap_apply_left] at h2
  exact hij (p.injective h2).symm

theorem card_le_two_mul_of_cover [DecidableEq I] {K : Finset (I × I)} {p : Perm I}
    (P : Finset (I × I)) (hcov : ∀ c ∈ P, (c.1, p c.2) ∈ K ∨ (c.2, p c.1) ∈ K) :
    P.card ≤ 2 * K.card := by
  have hsub : P ⊆ K.image (fun d => (d.1, p.symm d.2)) ∪ K.image (fun d => (p.symm d.2, d.1)) := by
    intro c hc
    rcases hcov c hc with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨_, h, by simp⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_, h, by simp⟩)
  calc P.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ K.card + K.card := add_le_add card_image_le card_image_le
    _ = 2 * K.card := by ring

theorem choose_two_le_card [Fintype I] {H : Finset (I × I)} {p : Perm I} (hp : Avoids H p)
    (hH : Determining H) : (Fintype.card I).choose 2 ≤ H.card := by
  classical
  have h := card_le_two_mul_of_cover (p := p) (K := H) (univ : Finset I).offDiag fun c hc => by
    rw [mem_offDiag] at hc
    exact mem_or_mem_of_determining hp hH hc.2.2
  rw [offDiag_card, card_univ] at h
  have h2 := two_mul_choose_two (Fintype.card I)
  have h3 := Nat.mul_sub_one (Fintype.card I) (Fintype.card I)
  omega

end B0087
