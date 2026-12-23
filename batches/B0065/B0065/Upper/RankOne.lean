module

public import B0065.Finite.Extension
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0065

open Finset B0041 B0041.Statements B0065.Statements

variable {X : Type*} [Fintype X] [DecidableEq X] {l : ℕ}

theorem defectCount_natAdd_le (s : Fin (1 + l) → Equiv.Perm X) :
    defectCount (fun ν => s (Fin.natAdd 1 ν)) ≤ defectCount s := by
  rw [defectCount_eq_sum, defectCount_eq_sum, Fin.sum_univ_add]
  refine le_add_left (sum_le_sum fun ν _ => ?_)
  rw [Fin.sum_univ_add]
  refine le_add_left (le_of_eq (sum_congr rfl fun ν' _ => ?_))
  simp only [Fin.natAdd_lt_natAdd_iff]

theorem sum_commutator_le (s : Fin (1 + l) → Equiv.Perm X) :
    ∑ ν, (univ.filter fun x => s (Fin.castAdd l 0) (s (Fin.natAdd 1 ν) x) ≠
      s (Fin.natAdd 1 ν) (s (Fin.castAdd l 0) x)).card ≤ defectCount s := by
  rw [defectCount_eq_sum, Fin.sum_univ_add, Fin.sum_univ_one]
  refine le_add_right ?_
  rw [Fin.sum_univ_add]
  refine le_add_left (le_of_eq (sum_congr rfl fun ν _ => ?_))
  rw [ite_eq_left (Fin.lt_def.2 (by simp))]

theorem torsionSum_natAdd (q : Fin l → ℕ) (s : Fin (1 + l) → Equiv.Perm X) :
    torsionSum q (fun ν => s (Fin.natAdd 1 ν)) = torsionCount q s := by
  unfold torsionCount torsionSum
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_prod]

theorem stability_rank_one (q : Fin l → ℕ) (hq : ∀ ν, 1 ≤ q ν) (s : Fin (1 + l) → Equiv.Perm X) :
    ∃ t : Fin (1 + l) → Equiv.Perm X, SatisfiesRelations q t ∧
      changeCount s t ≤
        ((∏ ν, q ν) * (1 + 8 * l * ∏ ν, q ν) + 4 * l * ∏ ν, q ν) * relatorCount q s := by
  obtain ⟨u', hu', hu'q, hE1⟩ :=
    exists_relations_of_finite (s := fun ν => s (Fin.natAdd 1 ν)) (o := q) hq
  have hB : (defectSet q fun ν => s (Fin.natAdd 1 ν)).card ≤ 4 * relatorCount q s := by
    have h1 := card_defectSet_le q fun ν => s (Fin.natAdd 1 ν)
    have h2 := defectCount_natAdd_le s
    rw [torsionSum_natAdd] at h1
    unfold relatorCount
    omega
  have hDev : changeCount (fun ν => s (Fin.natAdd 1 ν)) u' ≤
      4 * l * (∏ ν, q ν) * relatorCount q s := by
    calc changeCount (fun ν => s (Fin.natAdd 1 ν)) u'
        ≤ l * (∏ ν, q ν) * (defectSet q fun ν => s (Fin.natAdd 1 ν)).card := hE1
      _ ≤ l * (∏ ν, q ν) * (4 * relatorCount q s) := Nat.mul_le_mul_left _ hB
      _ = 4 * l * (∏ ν, q ν) * relatorCount q s := by ring
  obtain ⟨a', ha'c, ha'E⟩ := exists_commuting_extension u' hu' q hu'q hq (s (Fin.castAdd l 0))
  set Dev := univ.filter fun z => ∃ ν, s (Fin.natAdd 1 ν) z ≠ u' ν z
  have hnd : ∀ z, z ∉ Dev → ∀ ν, s (Fin.natAdd 1 ν) z = u' ν z := fun z hz ν => by
    by_contra h
    exact hz (mem_filter.2 ⟨mem_univ z, ν, h⟩)
  have hDevc : Dev.card ≤ changeCount (fun ν => s (Fin.natAdd 1 ν)) u' := by
    rw [changeCount_eq_sum]
    refine (card_le_card ?_).trans card_biUnion_le
    intro z hz
    obtain ⟨ν, hν⟩ := (mem_filter.1 hz).2
    exact mem_biUnion.2 ⟨ν, mem_univ ν, mem_filter.2 ⟨mem_univ z, hν⟩⟩
  set Ca := univ.filter fun x => ∃ ν, s (Fin.castAdd l 0) (s (Fin.natAdd 1 ν) x) ≠
    s (Fin.natAdd 1 ν) (s (Fin.castAdd l 0) x)
  have hCa : Ca.card ≤ relatorCount q s := by
    refine (card_le_card ?_).trans (card_biUnion_le.trans ((sum_commutator_le s).trans
      (Nat.le_add_right _ _)))
    intro x hx
    obtain ⟨ν, hν⟩ := (mem_filter.1 hx).2
    exact mem_biUnion.2 ⟨ν, mem_univ ν, mem_filter.2 ⟨mem_univ x, hν⟩⟩
  have hNonComm : (univ.filter fun x => ∃ ν, s (Fin.castAdd l 0) (u' ν x) ≠
      u' ν (s (Fin.castAdd l 0) x)).card ≤ (1 + 8 * l * ∏ ν, q ν) * relatorCount q s := by
    have hsub : (univ.filter fun x => ∃ ν, s (Fin.castAdd l 0) (u' ν x) ≠
        u' ν (s (Fin.castAdd l 0) x)) ⊆ Ca ∪ (Dev ∪ Dev.image ⇑((s (Fin.castAdd l 0))⁻¹)) := by
      intro x hx
      obtain ⟨ν, hν⟩ := (mem_filter.1 hx).2
      rw [mem_union, mem_union]
      by_cases h1 : x ∈ Dev
      · exact Or.inr (Or.inl h1)
      by_cases h2 : s (Fin.castAdd l 0) x ∈ Dev
      · exact Or.inr (Or.inr (mem_image.2 ⟨_, h2, perm_inv_apply _ _⟩))
      refine Or.inl (mem_filter.2 ⟨mem_univ x, ν, ?_⟩)
      rw [hnd x h1 ν, hnd _ h2 ν]
      exact hν
    calc _ ≤ _ := card_le_card hsub
      _ ≤ Ca.card + (Dev.card + Dev.card) :=
          (card_union_le _ _).trans (Nat.add_le_add_left
            ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)
      _ ≤ relatorCount q s + (4 * l * (∏ ν, q ν) * relatorCount q s +
            4 * l * (∏ ν, q ν) * relatorCount q s) :=
          Nat.add_le_add hCa (Nat.add_le_add (hDevc.trans hDev) (hDevc.trans hDev))
      _ = (1 + 8 * l * ∏ ν, q ν) * relatorCount q s := by ring
  refine ⟨Fin.append (fun _ : Fin 1 => a') u', ⟨fun i j => ?_, fun ν => ?_⟩, ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simp only [Fin.append_left]
      | right ν => simp only [Fin.append_left, Fin.append_right]; exact ha'c ν
    | right ν =>
      induction j using Fin.addCases with
      | left j => simp only [Fin.append_left, Fin.append_right]; exact (ha'c ν).symm
      | right ν' => simp only [Fin.append_right]; exact hu' ν ν'
  · rw [Fin.append_right]
    exact hu'q ν
  · have hsplit : changeCount s (Fin.append (fun _ : Fin 1 => a') u') =
        (univ.filter fun x => s (Fin.castAdd l 0) x ≠ a' x).card +
          changeCount (fun ν => s (Fin.natAdd 1 ν)) u' := by
      rw [changeCount_eq_sum, changeCount_eq_sum (fun ν => s (Fin.natAdd 1 ν)) u',
        Fin.sum_univ_add, Fin.sum_univ_one]
      simp only [Fin.append_left, Fin.append_right]
    rw [hsplit]
    calc (univ.filter fun x => s (Fin.castAdd l 0) x ≠ a' x).card +
          changeCount (fun ν => s (Fin.natAdd 1 ν)) u'
        ≤ (∏ ν, q ν) * ((1 + 8 * l * ∏ ν, q ν) * relatorCount q s) +
            4 * l * (∏ ν, q ν) * relatorCount q s :=
          Nat.add_le_add (ha'E.trans (Nat.mul_le_mul_left _ hNonComm)) hDev
      _ = ((∏ ν, q ν) * (1 + 8 * l * ∏ ν, q ν) + 4 * l * ∏ ν, q ν) * relatorCount q s := by
          ring

theorem abelian_group_linear_stability : AbelianGroupLinearStability := by
  intro m l hm q hq
  refine ⟨(∏ ν, q ν) * (1 + 8 * l * ∏ ν, q ν) + 4 * l * ∏ ν, q ν, fun n s => ?_⟩
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · obtain ⟨t, ht, hE⟩ := stability_rank_zero q hq s
    exact ⟨t, ht, hE.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩
  · exact stability_rank_one q hq s

end B0065
