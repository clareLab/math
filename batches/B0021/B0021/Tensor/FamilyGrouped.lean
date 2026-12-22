module

public import B0021.Tensor.RowPerm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

private def unitGraph (e : Fin 6) : Graph := fun x => if x = e then 1 else 0

private theorem profile_eq_sum (i : Fin 6) (j : Fin 3) (g : Graph) :
    profile i g j = ∑ e, g e * profile i (unitGraph e) j := by
  fin_cases i <;> fin_cases j <;> simp [profile, unitGraph, Fin.sum_univ_six]

private theorem profile_unitGraph_le :
    ∀ (i : Fin 6) (j : Fin 3) (e : Fin 6), profile i (unitGraph e) j ≤ 1 := by
  decide

private theorem merged_cases : ∀ u w : Fin 4, u ≠ w → ∀ e' : Fin 6,
    (∀ e, mergedEdge u w (some e) ≠ some e') ∨
      ∃ j : Fin 3, ∀ e,
        (mergedEdge u w (some e) = some e' ↔ profile (edgeOf u w) (unitGraph e) j = 1) := by
  decide

private theorem sum_lt_ite (D k : ℕ) (hk : k ≤ D) (a b : ℕ) :
    ∑ c : Fin D, (if c.val < k then a else b) = k * a + (D - k) * b := by
  have h₁ : #{c : Fin D | c.val < k} = k := by
    rw [Fin.card_filter_val_lt, min_eq_right hk]
  have h₂ : #{c : Fin D | ¬ c.val < k} = D - k := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin D)))
      fun c : Fin D => c.val < k
    rw [card_univ, Fintype.card_fin, h₁] at h
    omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, h₁, h₂]

private theorem count_formula (D : ℕ) (g : Graph) (hg : ∀ e, g e ≤ D) (u w : Fin 4)
    (t : Option (Fin 6)) :
    #{r | mergedEdge u w (graphLayout D g r) = t} =
      ∑ e, (g e * (if mergedEdge u w (some e) = t then 1 else 0) +
        (D - g e) * (if mergedEdge u w none = t then 1 else 0)) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sum_lt_ite D (g e) (hg e)]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c.val < g e
  · simp only [graphLayout, hc, ↓reduceIte]
  · simp only [graphLayout, hc, ↓reduceIte]

private theorem sum_count (D : ℕ) (g : Graph) (u w : Fin 4) :
    ∑ t : Option (Fin 6), #{r | mergedEdge u w (graphLayout D g r) = t} = 6 * D := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem count_mergedEdge_eq (D : ℕ) {g g' : Graph} (hg : ∀ e, g e ≤ D) (hg' : ∀ e, g' e ≤ D)
    {u w : Fin 4} (huw : u ≠ w) (h : profile (edgeOf u w) g = profile (edgeOf u w) g')
    (t : Option (Fin 6)) :
    #{r | mergedEdge u w (graphLayout D g r) = t} =
      #{r | mergedEdge u w (graphLayout D g' r) = t} := by
  have hsome : ∀ e', #{r | mergedEdge u w (graphLayout D g r) = some e'} =
      #{r | mergedEdge u w (graphLayout D g' r) = some e'} := by
    intro e'
    have hn : (if mergedEdge u w none = some e' then 1 else 0) = 0 :=
      ite_eq_right fun h' => by simp [mergedEdge] at h'
    rw [count_formula D g hg, count_formula D g' hg']
    simp only [hn, mul_zero, add_zero]
    rcases merged_cases u w huw e' with h0 | ⟨j, hj⟩
    · simp [h0]
    · have key : ∀ f : Graph,
          ∑ e, f e * (if mergedEdge u w (some e) = some e' then 1 else 0) =
            profile (edgeOf u w) f j := by
        intro f
        rw [profile_eq_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1
        by_cases he : mergedEdge u w (some e) = some e'
        · rw [ite_eq_left he, (hj e).mp he]
        · rw [ite_eq_right he]
          have h₁ := profile_unitGraph_le (edgeOf u w) j e
          have h₂ : profile (edgeOf u w) (unitGraph e) j ≠ 1 := fun h' => he ((hj e).mpr h')
          omega
      rw [key g, key g', h]
  cases t with
  | some e' => exact hsome e'
  | none =>
    have h₁ := sum_count D g u w
    have h₂ := sum_count D g' u w
    rw [Fintype.sum_option] at h₁ h₂
    rw [Finset.sum_congr rfl fun e' _ => hsome e'] at h₁
    omega

theorem graphFamilyTensor_grouped (s D : ℕ) [NeZero s] {N : ℕ} {p q : Fin N → Graph}
    (hp : ∀ k e, p k e ≤ D) (hq : ∀ k e, q k e ≤ D)
    (h : MergeEquivalent (univ.val.map p) (univ.val.map q)) {c : Fin 4 → Fin 4}
    (hc : ¬ Function.Injective c) :
    GroupedEquivalent c (graphFamilyTensor s D p) (graphFamilyTensor s D q) := by
  obtain ⟨u, w, huw, hcuw⟩ := exists_merge_of_not_injective hc
  refine groupedEquivalent_of_pairEquivalent huw hcuw ?_
  have hm : univ.val.map (profile (edgeOf u w) ∘ p) =
      univ.val.map (profile (edgeOf u w) ∘ q) := by
    have h' := h (edgeOf u w)
    rwa [Multiset.map_map, Multiset.map_map] at h'
  obtain ⟨β, hβ⟩ := exists_perm_of_map_eq hm
  exact pairEquivalent_directSum huw β fun k => pairEquivalent_rowTensor s huw
    (count_mergedEdge_eq D (hp k) (hq (β k)) huw (hβ k).symm)

end

end B0021
