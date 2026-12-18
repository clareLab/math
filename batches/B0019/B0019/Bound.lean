module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

@[expose] public section

namespace B0019
open Matrix Finset

private theorem combine_square {a b k s t : ℕ} (left : a^2 ≤ k*s) (right : b^2 ≤ t) :
    (a+b)^2 ≤ (k+1)*(s+t) := by
  have cross : 2*a*b ≤ s+k*b^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    zify at left ⊢
    nlinarith only [sq_nonneg ((s:ℤ)-k*b^2),
      mul_le_mul_of_nonneg_right left (sq_nonneg (b:ℤ))]
  nlinarith only [left, right, cross, Nat.mul_le_mul_left k right]

variable {K I : Type*} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
  (M : Matrix I I K)

def nonzeroCount : ℕ := ∑ i, (univ.filter fun j => M i j ≠ 0).card

private def IndependentAt (S : Finset I) : Prop :=
  ∀ c : I → K, (∀ i ∈ S, ∑ j ∈ S, M i j * c j = 0) → ∀ i ∈ S, c i = 0

omit [DecidableEq K] in
private theorem minor_rank (S : Finset I) (h : IndependentAt M S) : S.card ≤ M.rank := by
  let ix := fun i : ↥S => i.val
  have good : (M.submatrix ix ix).det ≠ 0 := by
    intro bad
    obtain ⟨v, nz, zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
    let c (i : I) := if hi : i ∈ S then v ⟨i, hi⟩ else 0
    have rows (i : I) (hi : i ∈ S) : ∑ j ∈ S, M i j * c j = 0 := by
      rw [sum_subtype S (p := fun j => j ∈ S) (fun _ => Iff.rfl)]
      have eq := congrFun zero ⟨i, hi⟩
      simpa only [c, dite_eq_left (Subtype.property _), mulVec, dotProduct,
        submatrix_apply, ix, Pi.zero_apply] using eq
    apply nz
    funext j
    simpa only [c, dite_eq_left j.property, Pi.zero_apply] using h c rows j j.property
  simpa only [rank_of_det_ne_zero good, Fintype.card_coe] using M.rank_submatrix_le ix ix

theorem sq_card_le_rank_mul_nonzeroCount (diag : ∀ i, M i i ≠ 0) :
    Fintype.card I ^ 2 ≤ M.rank * nonzeroCount M := by
  let weight (i : I) := (univ.filter fun j => M i j ≠ 0).card
  have peel (D : Finset I) :
      ∃ S ⊆ D, IndependentAt M S ∧ D.card^2 ≤ S.card * ∑ i ∈ D, weight i := by
    induction D using Finset.strongInductionOn with
    | _ D ih =>
      rcases D.eq_empty_or_nonempty with rfl|live
      · exact ⟨∅, Finset.Subset.refl _, fun _ _ _ h => (notMem_empty _ h).elim, by simp⟩
      obtain ⟨i, inside, least⟩ := D.exists_min_image weight live
      let A := D.filter fun j => M i j ≠ 0
      have sub : A ⊆ D := filter_subset ..
      have hit : i ∈ A := mem_filter.mpr ⟨inside, diag i⟩
      obtain ⟨S, old, free, bound⟩ := ih (D \ A) (sdiff_ssubset sub ⟨i, hit⟩)
      have off : i ∉ S := fun hi => (mem_sdiff.mp (old hi)).2 hit
      have few : A.card ≤ weight i := card_le_card (filter_subset_filter _ (subset_univ D))
      have paid : A.card^2 ≤ ∑ j ∈ A, weight j := by
        simpa only [pow_two, smul_eq_mul] using
          card_nsmul_le_sum A weight A.card (fun j hj => few.trans (least j (sub hj)))
      refine ⟨insert i S, insert_subset inside (old.trans sdiff_subset), ?_, ?_⟩
      · intro c vanishes
        have first := vanishes i (mem_insert_self ..)
        have tail : ∑ j ∈ S, M i j * c j = 0 := by
          refine sum_eq_zero fun j hj => ?_
          obtain ⟨inD, out⟩ := mem_sdiff.mp (old hj)
          have z : M i j = 0 := by_contra fun ne => out (mem_filter.mpr ⟨inD, ne⟩)
          rw [z, zero_mul]
        rw [sum_insert off, tail, add_zero] at first
        have ci := (mul_eq_zero.mp first).resolve_left (diag i)
        have rest := free c (fun j hj => by
          have row := vanishes j (mem_insert_of_mem hj)
          rwa [sum_insert off, ci, mul_zero, zero_add] at row)
        intro j hj
        exact (mem_insert.mp hj).elim (fun e => e.symm ▸ ci) (rest j)
      · rw [card_insert_of_notMem off]
        have both := combine_square bound paid
        rwa [card_sdiff_add_card_eq_card sub, sum_sdiff sub] at both
  obtain ⟨S, _, free, bound⟩ := peel univ
  rw [card_univ] at bound
  exact bound.trans (Nat.mul_le_mul_right _ (minor_rank M S free))

end B0019
