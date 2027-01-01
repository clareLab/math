module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

variable {I V : Type} [DecidableEq I] [AddCommGroup V]

theorem alternating_insert (c : Finset I → V) {s : Finset I} {i : I} (hi : i ∉ s) :
    alternatingSum c (insert i s) =
      alternatingSum c s - alternatingSum (fun t => c (insert i t)) s := by
  unfold alternatingSum
  rw [Finset.sum_powerset_insert hi, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have h : i ∉ t := fun hit => hi (Finset.mem_powerset.mp ht hit)
  rw [Finset.card_insert_of_notMem h, pow_succ, mul_neg_one, neg_smul]

theorem alternating_unchanged (c : Finset I → V) (l : List I) {s : Finset I} {i : I}
    (hi : i ∉ s) : alternatingSum (twist (i :: l) c) s = alternatingSum (twist l c) s := by
  apply Finset.sum_congr rfl
  intro t ht
  have h : i ∉ t := fun hit => hi (Finset.mem_powerset.mp ht hit)
  simp [twist, h]

theorem alternating_change (c : Finset I → V) (l : List I) {s : Finset I} {i : I}
    (hi : i ∉ s) :
    alternatingSum (twist (i :: l) c) (insert i s) =
      (2 : ℕ) • alternatingSum (twist l c) s - alternatingSum (twist l c) (insert i s) := by
  rw [alternating_insert _ hi, alternating_insert (twist l c) hi,
    alternating_unchanged _ _ hi, two_smul]
  have h : alternatingSum (fun t => twist (i :: l) c (insert i t)) s =
      -alternatingSum (fun t => twist l c (insert i t)) s := by
    simp [alternatingSum, twist, Finset.sum_neg_distrib]
  rw [h]
  abel

theorem sign_changes : Statements.SignChanges := by
  intro I V _ _ s c h l
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro t ht
    by_cases hi : i ∈ t
    · obtain ⟨x, hx⟩ := ih (t.erase i) (Finset.Subset.trans (Finset.erase_subset _ _) ht)
      obtain ⟨y, hy⟩ := ih t ht
      have he := alternating_change c l (Finset.notMem_erase i t)
      rw [Finset.insert_erase hi] at he
      have hc : (t.erase i).card + 1 = t.card := Finset.card_erase_add_one hi
      refine ⟨x - y, ?_⟩
      rw [he, hx, hy, smul_sub, ← mul_smul, ← pow_succ', hc]
    · rw [alternating_unchanged c l hi]
      exact ih t ht

end B0198.RamifiedCharacters
