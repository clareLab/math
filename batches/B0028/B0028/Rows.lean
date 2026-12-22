module

public import B0028.Concat
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0028
open Finset Submodule Matrix
noncomputable section

variable {K I V : Type*} [Field K] [Fintype I] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem exists_rows_of_linComb (F : I → I → V) (m : ℕ)
    (hlow : ∀ w : I → K, dim K (fun i => linComb w (F i)) ≤ m) :
    ∃ s : Finset I, s.card ≤ 2*m ∧ ∀ i j,
      F i j ∈ spanOf K (fun z : s × I => F z.1.val z.2) := by
  classical
  let P := fun i => spanOf K (F i)
  let covering := univ.filter (fun s : Finset I => (⨆ i, P i) ≤ ⨆ i ∈ s, P i)
  have huniv : univ ∈ covering := by simp [covering]; exact fun i => le_iSup P i
  obtain ⟨s, hs, hmin⟩ := exists_min_image covering Finset.card ⟨_, huniv⟩
  have hcov := (mem_filter.mp hs).2
  have hnot (i : I) (hi : i ∈ s) : ∃ j, F i j ∉ others P s i := by
    by_contra! h
    have hle : P i ≤ others P s i := span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h j)
    have hmem : s.erase i ∈ covering := by
      refine mem_filter.mpr ⟨mem_univ _, hcov.trans ?_⟩
      refine iSup_le fun j => iSup_le fun hj => ?_
      by_cases eq : j = i
      · subst j
        refine hle.trans (iSup_le fun k => iSup_le fun hk => iSup_le fun ne => ?_)
        exact le_iSup_of_le k (le_iSup_of_le (mem_erase.mpr ⟨ne, hk⟩) le_rfl)
      exact le_iSup_of_le j (le_iSup_of_le (mem_erase.mpr ⟨eq, hj⟩) le_rfl)
    exact (card_erase_lt_of_mem hi).not_ge (hmin _ hmem)
  obtain ⟨w, t, sub, hhalf, hnot'⟩ := exists_linComb_notMem_half s F (others P s) hnot
  have hmany := independent P s t sub (fun i => linComb w (F i)) (fun _ => linComb_mem _ _) hnot'
  refine ⟨s, hhalf.trans (Nat.mul_le_mul_left _ (hmany.trans (hlow w))), fun i j => ?_⟩
  have hsub : (⨆ i ∈ s, P i) ≤ spanOf K (fun z : s × I => F z.1.val z.2) := by
    refine iSup_le fun a => iSup_le fun ha => span_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    exact mem_spanOf (K := K) (fun z : s × I => F z.1.val z.2) (⟨a, ha⟩, b)
  exact ((le_iSup P i).trans (hcov.trans hsub)) (mem_spanOf (K := K) _ _)

def values (S : Tensor4 I K) (a b : I) (z : I × I) := S a b z.1 z.2

def SlicesRankLE (S : Tensor4 I K) (m : ℕ) :=
  (∀ w v : I → K, (sliceMatrix (fun a c b d => S a b c d) w v).rank ≤ m) ∧
  (∀ w v : I → K, (sliceMatrix (fun a d b c => S a b c d) w v).rank ≤ m)

theorem slice_bound {S : Tensor4 I K} {m : ℕ} (h : SlicesRankLE S m) (w : I → K) :
    dim K (fun i => linComb w (values S i)) ≤ 2*m*m := by
  classical
  let F := fun c d a => ∑ b, w b * S a b c d
  let M : Matrix I (I × I) K := Matrix.of fun a z => F z.1 z.2 a
  change Module.finrank K (spanOf K _) ≤ _
  have row : (fun i => linComb w (values S i)) = M.row := by
    funext a z
    simp [linComb, values, Matrix.row, M, F]
  rw [row]
  change dim K M.row ≤ _
  have shift : dim K M.row = dim K M.col :=
    M.rank_eq_finrank_span_row.symm.trans M.rank_eq_finrank_span_cols
  rw [shift]
  refine dim_pairs_le F m m (fun v => ?_) (fun c => ?_)
  · have eq : (fun c => linComb v (F c)) =
        contract2 (moveFirstToLast (fun a c b d => S a b c d)) w v := by
      funext c a
      simp only [linComb, contract2, moveFirstToLast, F, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
    rw [eq, ← rank_sliceMatrix]
    exact h.1 _ _
  have eq : F c = contract2 (moveFirstToLast (fun a d b c => S a b c d)) w (unitVec c) := by
    funext d a
    simp only [contract2, linComb_unitVec]
    simp only [F, moveFirstToLast, linComb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [eq, ← rank_sliceMatrix]
  exact h.2 _ _

end
end B0028
