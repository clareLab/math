module

public import B0028.Rows
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace B0028
open Finset Matrix Submodule
noncomputable section

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

def restrictRows [DecidableEq I] (s : Finset I) (S : Tensor4 I K) : Tensor4 I K :=
  fun i j c d => if i ∈ s then S i j c d else 0

def pairRange (S : Tensor4 I K) := spanOf K (fun z : I × I => values S z.1 z.2)

theorem paired_iff (S T : Tensor4 I K) : Paired S T ↔ pairRange T ≤ pairRange S := by
  constructor
  · rintro ⟨H, h⟩
    apply span_le.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    have mem := linComb_mem (K := K) (fun z : I × I => H a b z.1 z.2)
      (fun z : I × I => values S z.1 z.2)
    have eq : linComb (fun z : I × I => H a b z.1 z.2) (fun z => values S z.1 z.2) =
        values T a b := by
      funext z
      simp only [linComb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
        values, h]
    rw [eq] at mem
    exact mem
  intro hle
  have hmem (a b : I) := (Submodule.mem_span_range_iff_exists_fun K).mp
    (hle (mem_spanOf (K := K) (fun z : I × I => values T z.1 z.2) (a, b)))
  choose w eq using hmem
  refine ⟨fun a b i j => w a b (i, j), fun a b c d => ?_⟩
  have hab := congrFun (eq a b) (c, d)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, values] at hab
  exact hab.symm

theorem Paired.congr_mapLast2 {S T : Tensor4 I K} (hG : Paired S T) (C D : I → I → K) :
    Paired (mapLast2 S C D) (mapLast2 T C D) := by
  obtain ⟨H, eq⟩ := hG
  refine ⟨H, fun a b c d => ?_⟩
  simp only [mapLast2, eq, mul_sum]
  have commute (f : I → I → I → I → K) :
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    have hab := Equiv.sum_comp (Equiv.prodComm (I × I) (I × I))
      (fun z => f z.2.1 z.2.2 z.1.1 z.1.2)
    simpa only [Fintype.sum_prod_type, Equiv.prodComm_apply, Prod.swap_prod_mk] using hab
  rw [commute]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ac_rfl

theorem exists_restrictRows [DecidableEq I] {S T : Tensor4 I K} {m : ℕ} (hG : Grouped S T)
    (hlow : SlicesRankLE S m) :
    ∃ s : Finset I,
      (flattening (restrictRows s S)).rank ≤ 4*m^2 ∧ Grouped (restrictRows s S) T := by
  obtain ⟨s, size, cover⟩ := exists_rows_of_linComb (values S) (2*m*m) (slice_bound hlow)
  have hkeep : Paired (restrictRows s S) S := by
    apply (paired_iff ..).mpr
    apply span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    apply (show spanOf K (fun z : s × I => values S z.1.val z.2) ≤
      pairRange (restrictRows s S) from ?_) (cover i j)
    apply span_le.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    have h := mem_spanOf (K := K) (fun z : I × I => values (restrictRows s S) z.1 z.2) (a.val, b)
    have e : values (restrictRows s S) a.val b = values S a.val b := by
      funext v
      simp [values, restrictRows, a.property]
    dsimp only at h
    rw [e] at h
    exact h
  refine ⟨s, ?_, ?_⟩
  · let f := fun a : s => (flattening S).row a.val
    have sub : spanOf K (flattening (restrictRows s S)).row ≤ spanOf K f := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ s
      · have e : (flattening (restrictRows s S)).row i = f ⟨i, hi⟩ := by
          funext z; simp [row, flattening, restrictRows, f, hi]
        rw [e]
        exact mem_spanOf (K := K) f _
      have e : (flattening (restrictRows s S)).row i = 0 := by
        funext z; simp [row, flattening, restrictRows, hi]
      rw [e]
      exact zero_mem _
    rw [rank_eq_finrank_span_row]
    refine (Submodule.finrank_mono sub).trans ?_
    have bound := finrank_range_le_card (R := K) f
    rw [Fintype.card_coe] at bound
    exact bound.trans (size.trans_eq (by ring))
  obtain ⟨C, D, h⟩ := hG
  exact ⟨C, D, (paired_iff ..).mpr (((paired_iff ..).mp h).trans
    ((paired_iff ..).mp (hkeep.congr_mapLast2 C D)))⟩

theorem kron4_restricts_of_slicesRankLE {S T : Tensor4 I K} (hG : Grouped S T) {m : ℕ}
    (hlow : SlicesRankLE S m) (W : Tensor4 J K) (u v : J → K)
    (hrank : (flattening T).rank * (4*m^2) ≤ (sliceMatrix W u v).rank) :
    Restricts4 (kron4 S W) T := by
  classical
  obtain ⟨s, rank, hG'⟩ := exists_restrictRows hG hlow
  obtain ⟨A, B, C, D, h⟩ := kron4_restricts hG' W u v ((Nat.mul_le_mul_left _ rank).trans hrank)
  refine ⟨fun a x => if x.1 ∈ s then A a x else 0, B, C, D, fun a b c d => ?_⟩
  rw [h]
  apply sum_congr rfl
  intro x _
  by_cases hx : x.1 ∈ s <;> simp [kron4, restrictRows, hx]

end
end B0028
