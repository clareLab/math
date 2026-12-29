module

public import B0180.Commuting.Witness
public import B0180.Commuting.Grid
import Mathlib.Tactic.Common

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {d : ℕ}

def cutValues (F : Finset (Fin d)) (K : Finset (Fin d × ℤ)) (lo hi : Fin d → ℤ) (t : Fin d) :
    Finset ℤ :=
  ((cutsIn F K lo hi).filter fun κ => κ.1 = t).image Prod.snd

def cellLower (F : Finset (Fin d)) (K : Finset (Fin d × ℤ)) (lo hi z : Fin d → ℤ) :
    Fin d → ℤ := fun t =>
  (insert (lo t) ((cutValues F K lo hi t).filter fun v => v ≤ z t)).max' (insert_nonempty _ _)

def cellUpper (F : Finset (Fin d)) (K : Finset (Fin d × ℤ)) (lo hi a : Fin d → ℤ) :
    Fin d → ℤ := fun t =>
  (insert (hi t + 1) ((cutValues F K lo hi t).filter fun v => a t < v)).min'
    (insert_nonempty _ _) - 1

section Cells

variable {F : Finset (Fin d)} {K : Finset (Fin d × ℤ)} {lo hi : Fin d → ℤ}

theorem mem_cutValues {t : Fin d} {v : ℤ} :
    v ∈ cutValues F K lo hi t ↔ (t, v) ∈ K ∧ t ∈ F ∧ lo t < v ∧ v ≤ hi t := by
  unfold cutValues cutsIn
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨⟨t', v'⟩, ⟨⟨hK, hF, h1, h2⟩, rfl⟩, rfl⟩
    exact ⟨hK, hF, h1, h2⟩
  · rintro ⟨hK, hF, h1, h2⟩
    exact ⟨(t, v), ⟨⟨hK, hF, h1, h2⟩, rfl⟩, rfl⟩

theorem cellLower_le {z : Fin d → ℤ} {t : Fin d} (h : lo t ≤ z t) :
    cellLower F K lo hi z t ≤ z t := by
  refine max'_le _ _ _ fun y hy => ?_
  rcases mem_insert.1 hy with rfl | hy
  · exact h
  · exact (mem_filter.1 hy).2

theorem le_cellLower_of_mem {z : Fin d → ℤ} {t : Fin d} {v : ℤ}
    (hv : v ∈ insert (lo t) ((cutValues F K lo hi t).filter fun v => v ≤ z t)) :
    v ≤ cellLower F K lo hi z t :=
  le_max' _ v hv

theorem cellLower_mem (z : Fin d → ℤ) (t : Fin d) :
    cellLower F K lo hi z t ∈ insert (lo t) (cutValues F K lo hi t) := by
  have h := max'_mem (insert (lo t) ((cutValues F K lo hi t).filter fun v => v ≤ z t))
    (insert_nonempty _ _)
  rcases mem_insert.1 h with h | h
  · exact mem_insert.2 (Or.inl h)
  · exact mem_insert_of_mem (mem_filter.1 h).1

theorem lo_le_of_mem {a : ℤ} {t : Fin d} (ha : a ∈ insert (lo t) (cutValues F K lo hi t)) :
    lo t ≤ a := by
  rcases mem_insert.1 ha with rfl | ha
  · exact le_rfl
  · exact (mem_cutValues.1 ha).2.2.1.le

theorem cellUpper_le (a : Fin d → ℤ) (t : Fin d) : cellUpper F K lo hi a t ≤ hi t := by
  have := min'_le (insert (hi t + 1) ((cutValues F K lo hi t).filter fun v => a t < v))
    (hi t + 1) (mem_insert_self _ _)
  unfold cellUpper
  omega

theorem cellUpper_lt {a : Fin d → ℤ} {t : Fin d} {v : ℤ} (hv : v ∈ cutValues F K lo hi t)
    (hav : a t < v) : cellUpper F K lo hi a t < v := by
  have := min'_le (insert (hi t + 1) ((cutValues F K lo hi t).filter fun v => a t < v)) v
    (mem_insert_of_mem (mem_filter.2 ⟨hv, hav⟩))
  unfold cellUpper
  omega

theorem le_cellUpper {a : Fin d → ℤ} {t : Fin d} {x : ℤ} (hx : x ≤ hi t)
    (h : ∀ v ∈ cutValues F K lo hi t, a t < v → x < v) : x ≤ cellUpper F K lo hi a t := by
  have : x + 1 ≤ (insert (hi t + 1) ((cutValues F K lo hi t).filter fun v => a t < v)).min'
      (insert_nonempty _ _) := by
    refine le_min' _ _ _ fun y hy => ?_
    rcases mem_insert.1 hy with rfl | hy
    · omega
    · have := h y (mem_filter.1 hy).1 (mem_filter.1 hy).2
      omega
  unfold cellUpper
  omega

theorem filter_cellLower_eq (R : Finset (Fin d → ℤ)) {a : Fin d → ℤ}
    (ha : ∀ t, a t ∈ insert (lo t) (cutValues F K lo hi t)) :
    (R.filter (InBox F lo hi)).filter (fun z => cellLower F K lo hi z = a) =
      R.filter (InBox F a (cellUpper F K lo hi a)) := by
  ext z
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hz, hb⟩, rfl⟩
    refine ⟨hz, fun t ht => ⟨cellLower_le (hb t ht).1, le_cellUpper (hb t ht).2 fun v hv hlt => ?_⟩⟩
    by_contra hle
    have := le_cellLower_of_mem (z := z) (mem_insert_of_mem (mem_filter.2 ⟨hv, not_lt.1 hle⟩))
    omega
  · rintro ⟨hz, hb⟩
    have hlo : ∀ t, lo t ≤ a t := fun t => lo_le_of_mem (ha t)
    refine ⟨⟨hz, fun t ht => ⟨(hlo t).trans (hb t ht).1, (hb t ht).2.trans (cellUpper_le a t)⟩⟩,
      funext fun t => le_antisymm ?_ ?_⟩
    · refine max'_le _ _ _ fun y hy => ?_
      rcases mem_insert.1 hy with rfl | hy
      · exact hlo t
      · obtain ⟨hyv, hyz⟩ := mem_filter.1 hy
        by_contra hlt
        have hlt' : a t < y := not_le.1 hlt
        have h1 := cellUpper_lt hyv hlt'
        have h2 := (hb t (mem_cutValues.1 hyv).2.1).2
        omega
    · refine le_cellLower_of_mem ?_
      rcases mem_insert.1 (ha t) with h | h
      · rw [h]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.2 ⟨h, (hb t (mem_cutValues.1 h).2.1).1⟩)

theorem subBox_cell {a : Fin d → ℤ} (ha : ∀ t, a t ∈ insert (lo t) (cutValues F K lo hi t)) :
    SubBox F a (cellUpper F K lo hi a) lo hi :=
  fun t _ => ⟨lo_le_of_mem (ha t), cellUpper_le a t⟩

theorem unsplit_cell {a : Fin d → ℤ} (ha : ∀ t, a t ∈ insert (lo t) (cutValues F K lo hi t)) :
    AvoidsCuts F K a (cellUpper F K lo hi a) := by
  intro κ hκ hF
  by_cases h1 : κ.2 ≤ lo κ.1
  · exact Or.inl (h1.trans (lo_le_of_mem (ha κ.1)))
  · by_cases h2 : hi κ.1 < κ.2
    · exact Or.inr ((cellUpper_le a κ.1).trans_lt h2)
    · have hv : κ.2 ∈ cutValues F K lo hi κ.1 :=
        mem_cutValues.2 ⟨hκ, hF, not_le.1 h1, not_lt.1 h2⟩
      by_cases h3 : κ.2 ≤ a κ.1
      · exact Or.inl h3
      · exact Or.inr (cellUpper_lt hv (not_le.1 h3))

theorem card_cells_le :
    (Fintype.piFinset fun t => insert (lo t) (cutValues F K lo hi t)).card ≤
      ∏ t ∈ F, (cutCount F K lo hi t + 1) := by
  classical
  rw [Fintype.card_piFinset]
  calc ∏ t, (insert (lo t) (cutValues F K lo hi t)).card
      ≤ ∏ t, (if t ∈ F then cutCount F K lo hi t + 1 else 1) := by
        refine prod_le_prod fun t _ => ?_
        split_ifs with ht
        · exact (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
        · have he : cutValues F K lo hi t = ∅ :=
            eq_empty_of_forall_notMem fun v hv => ht (mem_cutValues.1 hv).2.1
          rw [he]
          simp
    _ = ∏ t ∈ F, (cutCount F K lo hi t + 1) := by
        rw [prod_ite_mem univ F, univ_inter]

end Cells

theorem approximatedBy_grid {T : Fin d → (Fin d → ℤ) → Fin d → ℤ} (F : Finset (Fin d))
    (R : Finset (Fin d → ℤ)) (c : ℕ) (K : Finset (Fin d × ℤ)) (lo hi : Fin d → ℤ)
    (W : (Fin d → ℤ) → (Fin d → ℤ) → Fin d → (Fin d → ℤ) → Fin d → ℤ)
    (H : ∀ lo' hi', SubBox F lo' hi' lo hi → AvoidsCuts F K lo' hi' →
      ApproximatedBy T (R.filter (InBox F lo' hi')) c (W lo' hi')) :
    ApproximatedBy T (R.filter (InBox F lo hi)) ((∏ t ∈ F, (cutCount F K lo hi t + 1)) * c)
      (fiberMap (cellLower F K lo hi) fun a => W a (cellUpper F K lo hi a)) := by
  classical
  set S := Fintype.piFinset fun t => insert (lo t) (cutValues F K lo hi t) with hS
  have key := approximatedBy_fibers (T := T) (cellLower F K lo hi) (fun _ => c)
    (fun a => W a (cellUpper F K lo hi a)) S (R.filter (InBox F lo hi))
    (fun z _ => Fintype.mem_piFinset.2 fun t => cellLower_mem z t) (fun a ha => by
      have ha' : ∀ t, a t ∈ insert (lo t) (cutValues F K lo hi t) := Fintype.mem_piFinset.1 ha
      rw [filter_cellLower_eq R ha']
      exact H a _ (subBox_cell ha') (unsplit_cell ha'))
  refine key.mono ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ card_cells_le

end B0180
