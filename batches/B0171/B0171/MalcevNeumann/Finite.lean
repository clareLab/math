module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.WellFoundedSet

@[expose] public section

namespace B0171

open Pointwise

theorem finite_of_isWF_of_strictAnti {α : Type*} [LinearOrder α] {Y T : Set α} (hY : Y.IsWF)
    (hT : T.IsWF) (f : α → α)
    (hf : StrictAnti f) (hYT : ∀ y ∈ Y, f y ∈ T) : Y.Finite := by
  by_contra h
  have : Infinite Y := Set.infinite_coe_iff.mpr h
  obtain ⟨g, hg | hg⟩ := Infinite.exists_strictMono_or_strictAnti Y
  · refine Set.isWF_iff_no_descending_seq.mp hT (fun n => f (g n)) ?_ (fun n => hYT _ (g n).2)
    intro m n hmn
    exact hf (show (g m : α) < g n from hg hmn)
  · refine Set.isWF_iff_no_descending_seq.mp hY (fun n => (g n : α)) ?_ (fun n => (g n).2)
    intro m n hmn
    exact show (g n : α) < g m from hg hmn

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]

theorem finite_inv_mul_mem {S T : Set G} (hS : S.IsWF) (hT : T.IsWF) (x : G) :
    {y | y ∈ S ∧ y⁻¹ * x ∈ T}.Finite :=
  finite_of_isWF_of_strictAnti (hS.mono fun _ h => h.1) hT (fun y => y⁻¹ * x)
    (fun _ _ h => mul_lt_mul_left (inv_lt_inv_iff.mpr h) x) (fun _ h => h.2)

theorem finite_mul_inv_mem {S T : Set G} (hS : S.IsWF) (hT : T.IsWF) (x : G) :
    {z | z ∈ T ∧ x * z⁻¹ ∈ S}.Finite :=
  finite_of_isWF_of_strictAnti (hT.mono fun _ h => h.1) hS (fun z => x * z⁻¹)
    (fun _ _ h => mul_lt_mul_right (inv_lt_inv_iff.mpr h) x) (fun _ h => h.2)

theorem isWF_mul {S T : Set G} (hS : S.IsWF) (hT : T.IsWF) : (S * T).IsWF := by
  have := mulLeftMono_of_mulLeftStrictMono G
  have := mulRightMono_of_mulRightStrictMono G
  rw [← Set.image_mul_prod]
  refine (Set.IsPWO.image_of_monotone (hS.isPWO.prod hT.isPWO) ?_).isWF
  intro p q h
  exact mul_le_mul' h.1 h.2

omit [MulRightStrictMono G] in
theorem one_le_prod_of_forall_one_lt {l : List G} (hl : ∀ y ∈ l, 1 < y) : 1 ≤ l.prod := by
  have := mulLeftMono_of_mulLeftStrictMono G
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact (hl a (by simp)).le.trans (le_mul_of_one_le_right' (ih fun y hy => hl y (by simp [hy])))

omit [MulRightStrictMono G] in
theorem one_lt_prod_of_forall_one_lt {l : List G} (hl : ∀ y ∈ l, 1 < y) (hne : l ≠ []) :
    1 < l.prod := by
  have := mulLeftMono_of_mulLeftStrictMono G
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.prod_cons]
  exact (hl a (by simp)).trans_le
    (le_mul_of_one_le_right' (one_le_prod_of_forall_one_lt fun y hy => hl y (by simp [hy])))

theorem prod_le_prod_of_sublistForall₂ {w w' : List G} (hw' : ∀ y ∈ w', 1 < y)
    (h : List.SublistForall₂ (· ≤ ·) w w') : w.prod ≤ w'.prod ∧ (w.prod = w'.prod → w = w') := by
  have := mulLeftMono_of_mulLeftStrictMono G
  have := mulRightMono_of_mulRightStrictMono G
  induction h with
  | @nil l =>
    refine ⟨by simpa using one_le_prod_of_forall_one_lt hw', fun he => ?_⟩
    by_contra hne
    have := one_lt_prod_of_forall_one_lt hw' (Ne.symm hne)
    simp only [List.prod_nil] at he
    exact this.ne he
  | @cons a b l₁ l₂ hab _ ih =>
    obtain ⟨hle, heq⟩ := ih fun y hy => hw' y (by simp [hy])
    simp only [List.prod_cons]
    refine ⟨mul_le_mul' hab hle, fun he => ?_⟩
    rcases hab.lt_or_eq with hlt | rfl
    · exact absurd he (mul_lt_mul_of_lt_of_le hlt hle).ne
    · rw [heq (mul_left_cancel he)]
  | @cons_right b l₁ l₂ _ ih =>
    obtain ⟨hle, -⟩ := ih fun y hy => hw' y (by simp [hy])
    have hlt : l₁.prod < (b :: l₂).prod := by
      rw [List.prod_cons]
      exact hle.trans_lt (lt_mul_of_one_lt_left' _ (hw' b (by simp)))
    exact ⟨hlt.le, fun he => absurd he hlt.ne⟩

theorem isWF_image_prod {S : Set G} (hS1 : ∀ s ∈ S, 1 < s) (hS : S.IsWF) :
    (List.prod '' {l : List G | ∀ y ∈ l, y ∈ S}).IsWF := by
  have hP := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·) hS.isPWO
  refine Set.IsPWO.isWF (hP.image_of_monotone_on ?_)
  intro a _ b hb hab
  exact (prod_le_prod_of_sublistForall₂ (fun y hy => hS1 y (hb y hy)) hab).1

theorem finite_setOf_prod_eq {S : Set G} (hS1 : ∀ s ∈ S, 1 < s) (hS : S.IsWF) (x : G) :
    {l : List G | (∀ y ∈ l, y ∈ S) ∧ l.prod = x}.Finite := by
  have hP := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·) hS.isPWO
  by_contra h
  let f := Set.Infinite.natEmbedding _ h
  obtain ⟨m, n, hmn, hr⟩ :=
    Set.partiallyWellOrderedOn_iff_exists_lt.mp hP (fun n => (f n : List G)) (fun n => (f n).2.1)
  have he : (f m : List G).prod = (f n : List G).prod := by rw [(f m).2.2, (f n).2.2]
  have := (prod_le_prod_of_sublistForall₂ (fun y hy => hS1 y ((f n).2.1 y hy)) hr).2 he
  exact hmn.ne (f.injective (Subtype.ext this))

end B0171
