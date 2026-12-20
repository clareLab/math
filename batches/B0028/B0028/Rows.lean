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

theorem rows_of_mix (F : I → I → V) (m : ℕ)
    (low : ∀ w : I → K, dim K (fun i => mix w (F i)) ≤ m) :
    ∃ s : Finset I, s.card ≤ 2*m ∧ ∀ i j,
      F i j ∈ spanOf K (fun z : s × I => F z.1.val z.2) := by
  classical
  let P := fun i => spanOf K (F i)
  let eligible := univ.filter (fun s : Finset I => (⨆ i, P i) ≤ ⨆ i ∈ s, P i)
  have valid : univ ∈ eligible := by simp [eligible]; exact fun i => le_iSup P i
  obtain ⟨s, hs, minimal⟩ := exists_min_image eligible Finset.card ⟨_, valid⟩
  have all := (mem_filter.mp hs).2
  have live (i : I) (hi : i ∈ s) : ∃ j, F i j ∉ others P s i := by
    by_contra! h
    have bad : P i ≤ others P s i := span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h j)
    have keep : s.erase i ∈ eligible := by
      refine mem_filter.mpr ⟨mem_univ _, all.trans ?_⟩
      refine iSup_le fun j => iSup_le fun hj => ?_
      by_cases eq : j = i
      · subst j
        refine bad.trans (iSup_le fun k => iSup_le fun hk => iSup_le fun ne => ?_)
        exact le_iSup_of_le k (le_iSup_of_le (mem_erase.mpr ⟨ne, hk⟩) le_rfl)
      exact le_iSup_of_le j (le_iSup_of_le (mem_erase.mpr ⟨eq, hj⟩) le_rfl)
    exact (card_erase_lt_of_mem hi).not_ge (minimal _ keep)
  obtain ⟨w, t, sub, half, seen⟩ := half_avoid s F (others P s) live
  have many := independent P s t sub (fun i => mix w (F i)) (fun _ => mix_mem _ _) seen
  refine ⟨s, half.trans (Nat.mul_le_mul_left _ (many.trans (low w))), fun i j => ?_⟩
  have small : (⨆ i ∈ s, P i) ≤ spanOf K (fun z : s × I => F z.1.val z.2) := by
    refine iSup_le fun a => iSup_le fun ha => span_le.mpr ?_
    rintro _ ⟨b, rfl⟩
    exact mem_spanOf (K := K) (fun z : s × I => F z.1.val z.2) (⟨a, ha⟩, b)
  exact ((le_iSup P i).trans (all.trans small)) (mem_spanOf (K := K) _ _)

def values (S : Quad I K) (a b : I) (z : I × I) := S a b z.1 z.2

def Small (S : Quad I K) (m : ℕ) :=
  (∀ w v : I → K, (cut (fun a c b d => S a b c d) w v).rank ≤ m) ∧
  (∀ w v : I → K, (cut (fun a d b c => S a b c d) w v).rank ≤ m)

theorem slice_bound {S : Quad I K} {m : ℕ} (h : Small S m) (w : I → K) :
    dim K (fun i => mix w (values S i)) ≤ 2*m*m := by
  classical
  let F := fun c d a => ∑ b, w b * S a b c d
  let M : Matrix I (I × I) K := Matrix.of fun a z => F z.1 z.2 a
  change Module.finrank K (spanOf K _) ≤ _
  have row : (fun i => mix w (values S i)) = M.row := by
    funext a z
    simp [mix, values, Matrix.row, M, F]
  rw [row]
  change dim K M.row ≤ _
  have shift : dim K M.row = dim K M.col :=
    M.rank_eq_finrank_span_row.symm.trans M.rank_eq_finrank_span_cols
  rw [shift]
  refine two_axes F m m (fun v => ?_) (fun c => ?_)
  · have eq : (fun c => mix v (F c)) =
        view (columns (fun a c b d => S a b c d)) w v := by
      funext c a
      simp only [mix, view, columns, F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
    rw [eq, ← cut_rank]
    exact h.1 _ _
  have eq : F c = view (columns (fun a d b c => S a b c d)) w (probe c) := by
    funext d a
    simp only [view, single]
    simp only [F, columns, mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [eq, ← cut_rank]
  exact h.2 _ _

end
end B0028
