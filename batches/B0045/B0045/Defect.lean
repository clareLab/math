module

public import B0045.Images
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0045

open Statements Finset

theorem rankDefect_eq {L I : Type*} [SemilatticeSup L] [OrderBot L] [Fintype I] [DecidableEq I]
    (h : L → ℝ) (A D : I → L) (G X : L) (a l : I)
    (h1 : h (G ⊔ (X ⊔ A l ⊔ A a)) - h (X ⊔ A l ⊔ A a) = 0)
    (h2 : h (X ⊔ (univ.erase l).sup A) - h ((univ.erase l).sup A) + (h (X ⊔ A l) - h (A l)) -
      h X + (h ((univ.erase l).sup A) + h (A l) - h ((univ.erase l).sup A ⊔ A l)) = 0)
    (h3 : h (X ⊔ univ.sup D) - h (univ.sup D) = 0)
    (h4 : ∀ i, h (A i) + h ((univ.erase i).sup A) - h (A i ⊔ (univ.erase i).sup A) = 0)
    (h5 : ∀ i, h G + h ((univ.erase i).sup A) - h (G ⊔ (univ.erase i).sup A) = 0)
    (h6 : ∀ i, h (D i ⊔ (univ.erase i).sup A) - h ((univ.erase i).sup A) = 0)
    (h7 : ∀ i, h (D i ⊔ (G ⊔ A i)) - h (G ⊔ A i) = 0)
    (h8 : ∀ i, h (G ⊔ (D i ⊔ A i)) - h (D i ⊔ A i) = 0) :
    rankDefect h A D G X a l = h (G ⊔ (X ⊔ A l)) - h (X ⊔ A l) - (h (G ⊔ X) - h X) +
      (h (G ⊔ univ.sup D) - h (univ.sup D)) := by
  simp only [rankDefect]
  rw [Finset.sum_eq_zero fun i _ => by linarith [h4 i, h5 i, h6 i, h7 i, h8 i]]
  linarith

variable {M I : Type} [AddCommGroup M] [Finite M] [Fintype I] [DecidableEq I] {k : ℕ} {a l : I}

theorem finsetRankDefect_eq (hc : Fintype.card I = k + 1) (hal : a ≠ l) :
    finsetRankDefect (profile 2 (kernelFamily (M := M) k a l)) a l =
      Real.logb 2 (Nat.card ↥(nsmulRange (M := M) k ⊓ nsmulKernel k)) := by
  have eA : ∀ i, kernelFamily (M := M) k a l (Sum.inl i) =
      (Pi.evalAddMonoidHom (fun _ => M) i).ker := fun _ => rfl
  have eG : kernelFamily (M := M) k a l (Sum.inr (Sum.inr 0)) = totalSum.ker := rfl
  have t1 := profile_sup_sub eG ({Sum.inr (Sum.inr 1)} ⊔ {Sum.inl l})
  rw [map_total_difference_coordinate hc hal] at t1
  have t5 := profile_sup_sub eG {Sum.inr (Sum.inr 1)}
  rw [Finset.inf_singleton, map_total_difference hc hal] at t5
  have t6 := profile_sup_sub eG (univ.sup fun j => {Sum.inr (Sum.inl j)})
  rw [map_total_omitted hc] at t6
  have b1 := profile_of_eq_bot (coordinates_erase_eq_bot (M := M) (k := k) (a := a) (l := l))
  have b2 := profile_sup_sub (eA l)
    ({Sum.inr (Sum.inr 1)} ⊔ (univ.erase l).sup fun j => {Sum.inl j})
  rw [map_coordinate_difference_erase hal] at b2
  have b3 := profile_of_eq_bot
    (coordinate_difference_erase_eq_bot (M := M) (k := k) (a := a) (l := l))
  have b4 := profile_sup_sub (eA l) {Sum.inr (Sum.inr 1)}
  rw [Finset.inf_singleton, map_coordinate_difference, sup_comm] at b4
  rw [finsetRankDefect, rankDefect_eq]
  · have hr : (0 : ℝ) < Nat.card ↥(nsmulRange (M := M) k) := by exact_mod_cast Nat.card_pos
    have ht : (0 : ℝ) < Nat.card ↥(nsmulKernel (M := M) k) := by exact_mod_cast Nat.card_pos
    have hs : (0 : ℝ) < Nat.card ↥(nsmulRange (M := M) k ⊔ nsmulKernel k) := by
      exact_mod_cast Nat.card_pos
    have hu : (0 : ℝ) < Nat.card ↥(nsmulRange (M := M) k ⊓ nsmulKernel k) := by
      exact_mod_cast Nat.card_pos
    have hp := card_sup_mul_card_inf (nsmulRange (M := M) k) (nsmulKernel k)
    have hl : Real.log (Nat.card ↥(nsmulRange (M := M) k ⊔ nsmulKernel k)) +
        Real.log (Nat.card ↥(nsmulRange (M := M) k ⊓ nsmulKernel k)) =
        Real.log (Nat.card ↥(nsmulRange (M := M) k)) +
          Real.log (Nat.card ↥(nsmulKernel (M := M) k)) := by
      rw [← Real.log_mul hs.ne' hu.ne', ← Real.log_mul hr.ne' ht.ne']
      exact_mod_cast congrArg (fun n : ℕ => Real.log n) hp
    rw [t1, t5, t6, Real.logb, ← sub_div, ← add_div]
    congr 1
    linarith [hl]
  · exact profile_sup_sub_of_le difference_coordinates_le
  · linarith
  · exact profile_sup_sub_of_le (omitted_le_difference hc)
  · exact fun i => profile_add_sub_of_map_eq_top (eA i) (map_erase_eq_top i _ fun _ => by simp)
  · exact fun i => profile_add_sub_of_map_eq_top eG
      (map_erase_eq_top i _ fun _ => by simp [totalSum_apply])
  · exact fun i => profile_sup_sub_of_le (coordinates_erase_le_omitted i)
  · exact fun i => profile_sup_sub_of_le (total_coordinate_le_omitted i)
  · exact fun i => profile_sup_sub_of_le (omitted_coordinate_le_total i)

end B0045
