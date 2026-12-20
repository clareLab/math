module

public import B0028.Rows
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace B0028
open Finset Matrix Submodule
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

def keep [DecidableEq I] (s : Finset I) (S : Quad I K) : Quad I K :=
  fun i j c d => if i ∈ s then S i j c d else 0

def pairRange (S : Quad I K) := spanOf K (fun z : I × I => values S z.1 z.2)

theorem paired_iff (S T : Quad I K) : Paired S T ↔ pairRange T ≤ pairRange S := by
  constructor
  · rintro ⟨H, h⟩
    apply span_le.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    have mem := mix_mem (K := K) (fun z : I × I => H a b z.1 z.2)
      (fun z : I × I => values S z.1 z.2)
    have eq : mix (fun z : I × I => H a b z.1 z.2) (fun z => values S z.1 z.2) =
        values T a b := by
      funext z
      simp only [mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
        values, h]
    rw [eq] at mem
    exact mem
  intro inc
  have one (a b : I) := (Submodule.mem_span_range_iff_exists_fun K).mp
    (inc (mem_spanOf (K := K) (fun z : I × I => values T z.1 z.2) (a, b)))
  choose w eq using one
  refine ⟨fun a b i j => w a b (i, j), fun a b c d => ?_⟩
  have same := congrFun (eq a b) (c, d)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, values] at same
  exact same.symm

theorem Paired.change {S T : Quad I K} (go : Paired S T) (C D : I → I → K) :
    Paired (side S C D) (side T C D) := by
  obtain ⟨H, eq⟩ := go
  refine ⟨H, fun a b c d => ?_⟩
  simp only [side, eq, mul_sum]
  have commute (f : I → I → I → I → K) :
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    have same := Equiv.sum_comp (Equiv.prodComm (I × I) (I × I))
      (fun z => f z.2.1 z.2.2 z.1.1 z.1.2)
    simpa only [Fintype.sum_prod_type, Equiv.prodComm_apply, Prod.swap_prod_mk] using same
  rw [commute]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ac_rfl

theorem thin [DecidableEq I] {S T : Quad I K} {m : ℕ} (go : Grouped S T)
    (low : Small S m) :
    ∃ s : Finset I, (flat (keep s S)).rank ≤ 4*m^2 ∧ Grouped (keep s S) T := by
  obtain ⟨s, size, cover⟩ := rows_of_mix (values S) (2*m*m) (slice_bound low)
  have kept : Paired (keep s S) S := by
    apply (paired_iff ..).mpr
    apply span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    apply (show spanOf K (fun z : s × I => values S z.1.val z.2) ≤ pairRange (keep s S) from ?_)
      (cover i j)
    apply span_le.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    have h := mem_spanOf (K := K) (fun z : I × I => values (keep s S) z.1 z.2) (a.val, b)
    have e : values (keep s S) a.val b = values S a.val b := by
      funext v
      simp [values, keep, a.property]
    dsimp only at h
    rw [e] at h
    exact h
  refine ⟨s, ?_, ?_⟩
  · let f := fun a : s => (flat S).row a.val
    have sub : spanOf K (flat (keep s S)).row ≤ spanOf K f := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ s
      · have e : (flat (keep s S)).row i = f ⟨i, hi⟩ := by
          funext z; simp [row, flat, keep, f, hi]
        rw [e]
        exact mem_spanOf (K := K) f _
      have e : (flat (keep s S)).row i = 0 := by
        funext z; simp [row, flat, keep, hi]
      rw [e]
      exact zero_mem _
    rw [rank_eq_finrank_span_row]
    refine (Submodule.finrank_mono sub).trans ?_
    have bound := finrank_range_le_card (R := K) f
    rw [Fintype.card_coe] at bound
    exact bound.trans (size.trans_eq (by ring))
  obtain ⟨C, D, h⟩ := go
  exact ⟨C, D, (paired_iff ..).mpr (((paired_iff ..).mp h).trans
    ((paired_iff ..).mp (kept.change C D)))⟩

theorem thin_joint_restricts {S T : Quad I K} (go : Grouped S T) {m : ℕ} (low : Small S m)
    (W : Quad J K) (u v : J → K) (room : (flat T).rank * (4*m^2) ≤ (cut W u v).rank) :
    QuadRestricts (joint S W) T := by
  classical
  obtain ⟨s, rank, ready⟩ := thin go low
  obtain ⟨A, B, C, D, h⟩ := joint_restricts ready W u v ((Nat.mul_le_mul_left _ rank).trans room)
  refine ⟨fun a x => if x.1 ∈ s then A a x else 0, B, C, D, fun a b c d => ?_⟩
  rw [h]
  apply sum_congr rfl
  intro x _
  by_cases hx : x.1 ∈ s <;> simp [joint, keep, hx]

end
end B0028
