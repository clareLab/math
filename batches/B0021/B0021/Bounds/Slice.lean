module

public import B0021.Tensor.Rows
public import B0021.Slice.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

def paddedMatMul (K : Type*) [CommSemiring K] (q : ℕ) : Tensor (Fin q × Fin q) K :=
  fun x => if (x 0).1.val = 0 ∧ (x 0).2.val = 0 then matMul K q (x 1) (x 2) (x 3) else 0

private theorem blank_zero (s : ℕ) : blank s 0 = 1 := by
  simp [blank]

private theorem column_none_one (s : ℕ) (y : Fin 4 → Slot s) (h : ∀ i, (y i).2 = 0) :
    column s none y = 1 :=
  Finset.prod_eq_one fun i _ => by simp [blank, h i]

private theorem column_some_one (s : ℕ) (e : Fin 6) (y : Fin 4 → Slot s)
    (h₁ : y (ends e).1 = y (ends e).2) (h₂ : ∀ i, touches e i = false → (y i).2 = 0) :
    column s (some e) y = 1 := by
  show (if y (ends e).1 = y (ends e).2 then 1 else 0) *
    (∏ i, if touches e i then 1 else blank s (y i)) = 1
  rw [ite_eq_left h₁, one_mul]
  refine Finset.prod_eq_one fun i _ => ?_
  cases ht : touches e i
  · simp [blank, h₂ i ht]
  · simp

private theorem column_some_zero (s : ℕ) (e : Fin 6) (y : Fin 4 → Slot s)
    (h : y (ends e).1 ≠ y (ends e).2) : column s (some e) y = 0 := by
  show (if y (ends e).1 = y (ends e).2 then 1 else 0) *
    (∏ i, if touches e i then 1 else blank s (y i)) = 0
  rw [ite_eq_right h, zero_mul]

private theorem column_split (s : ℕ) (v : Fin 4) (t : Option (Fin 6)) (y : Fin 4 → Slot s)
    (ht : ∀ e, t = some e → touches e v = false) :
    column s t y = blank s (y v) * column s t (Function.update y v 0) := by
  cases t with
  | none =>
    have key : ∀ i, blank s (y i) =
        (if i = v then blank s (y v) else 1) * blank s (Function.update y v 0 i) := by
      intro i
      by_cases hi : i = v
      · subst hi
        simp [blank_zero]
      · simp [hi]
    show ∏ i, blank s (y i) = blank s (y v) * ∏ i, blank s (Function.update y v 0 i)
    rw [Finset.prod_congr rfl fun i _ => key i, Finset.prod_mul_distrib]
    simp
  | some e =>
    have hv := ht e rfl
    have h₁ : (ends e).1 ≠ v := fun h => by simp [touches, h] at hv
    have h₂ : (ends e).2 ≠ v := fun h => by simp [touches, h] at hv
    have key : ∀ i, (if touches e i then 1 else blank s (y i)) =
        (if i = v then blank s (y v) else 1) *
          (if touches e i then 1 else blank s (Function.update y v 0 i)) := by
      intro i
      by_cases hi : i = v
      · subst hi
        simp [hv, blank_zero]
      · simp [hi]
    show (if y (ends e).1 = y (ends e).2 then 1 else 0) *
        (∏ i, if touches e i then 1 else blank s (y i)) =
      blank s (y v) * ((if Function.update y v 0 (ends e).1 = Function.update y v 0 (ends e).2
        then 1 else 0) * ∏ i, if touches e i then 1 else blank s (Function.update y v 0 i))
    rw [Function.update_of_ne h₁, Function.update_of_ne h₂,
      Finset.prod_congr rfl fun i _ => key i, Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    ring

private theorem restricts_of_weight {K : Type*} [CommSemiring K] {ι κ : Type*} [Fintype ι]
    (S : Tensor ι K) {T : Tensor κ K} (f : Fin 4 → κ → ι) (w : Fin 4 → κ → K)
    (hT : ∀ y, T y = (∏ i, w i (y i)) * S fun i => f i (y i)) : Restricts S T := by
  classical
  refine ⟨fun i y x => if x = f i y then w i y else 0, fun y => ?_⟩
  rw [hT y, Fintype.sum_eq_single (fun i => f i (y i))]
  · simp
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi]), zero_mul]

private theorem exists_code (s : ℕ) [NeZero s] {R : Type*} [Fintype R] [DecidableEq R]
    (lay : R → Option (Fin 6)) (e : Fin 6) (t : ℕ) (h : #{r | lay r = some e} = t) :
    ∃ g : Fin ((s ^ 2) ^ t) → R → Slot s, (∀ a r, lay r ≠ some e → g a r = 0) ∧
      ∀ a b, (∀ r, lay r = some e → g a r = g b r) → a = b := by
  have hc : Fintype.card (Fin ((s ^ 2) ^ t)) =
      Fintype.card ({r // lay r = some e} → Slot s) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, ZMod.card,
      Fintype.card_subtype, h, sq]
  obtain ⟨φ⟩ : Nonempty (Fin ((s ^ 2) ^ t) ≃ ({r // lay r = some e} → Slot s)) :=
    ⟨Fintype.equivOfCardEq hc⟩
  refine ⟨fun a r => if hr : lay r = some e then φ a ⟨r, hr⟩ else 0,
    fun a r hr => dite_eq_right hr, fun a b hab => φ.injective (funext fun r => ?_)⟩
  have hr := hab r.1 r.2
  dsimp only at hr
  rw [dite_eq_left r.2, dite_eq_left r.2] at hr
  exact hr

private theorem fin_six_ge_three : ∀ e : Fin 6, 3 ≤ e.val → e = 3 ∨ e = 4 ∨ e = 5 := by
  decide

private theorem touches_three : ∀ i : Fin 4, touches 3 i = false → i = 0 ∨ i = 3 := by
  decide

private theorem touches_four : ∀ i : Fin 4, touches 4 i = false → i = 0 ∨ i = 2 := by
  decide

private theorem touches_five : ∀ i : Fin 4, touches 5 i = false → i = 0 ∨ i = 1 := by
  decide

theorem restricts_paddedMatMul_of_triangle {K : Type*} [CommSemiring K] (s : ℕ) [NeZero s]
    {R : Type*} [Fintype R] [DecidableEq R] (lay : R → Option (Fin 6)) (t : ℕ)
    (h : ∀ e : Fin 6, #{r | lay r = some e} = if 3 ≤ e.val then t else 0) :
    Restricts (castTensor K (rowTensor s lay)) (paddedMatMul K ((s ^ 2) ^ t)) := by
  obtain ⟨g₃, hg₃, hi₃⟩ := exists_code s lay 3 t ((h 3).trans (ite_eq_left (by decide)))
  obtain ⟨g₄, hg₄, hi₄⟩ := exists_code s lay 4 t ((h 4).trans (ite_eq_left (by decide)))
  obtain ⟨g₅, hg₅, hi₅⟩ := exists_code s lay 5 t ((h 5).trans (ite_eq_left (by decide)))
  have hl : ∀ r, lay r = none ∨ lay r = some 3 ∨ lay r = some 4 ∨ lay r = some 5 := by
    intro r
    rcases hr : lay r with _ | e
    · exact Or.inl rfl
    · have hv : 3 ≤ e.val := by
        refine Classical.byContradiction fun hlt => ?_
        have h0 := h e
        rw [ite_eq_right hlt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        exact h0 (mem_univ r) hr
      rcases fin_six_ge_three e hv with rfl | rfl | rfl <;> simp
  obtain ⟨f, hf₀, hf₁, hf₂, hf₃⟩ : ∃ f : Fin 4 → Fin ((s ^ 2) ^ t) × Fin ((s ^ 2) ^ t) →
      R → Slot s, (∀ a r, f 0 a r = 0) ∧ (∀ a r, f 1 a r = g₃ a.2 r + g₄ a.1 r) ∧
      (∀ a r, f 2 a r = g₃ a.1 r + g₅ a.2 r) ∧ (∀ a r, f 3 a r = g₄ a.1 r + g₅ a.2 r) :=
    ⟨![fun _ _ => 0, fun a r => g₃ a.2 r + g₄ a.1 r, fun a r => g₃ a.1 r + g₅ a.2 r,
      fun a r => g₄ a.1 r + g₅ a.2 r], fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  refine restricts_of_weight _ f
    (fun i y => if i = 0 then (if y.1.val = 0 ∧ y.2.val = 0 then 1 else 0) else 1) fun y => ?_
  have key : rowTensor s lay (fun i => f i (y i)) =
      if (y 1).2 = (y 2).1 ∧ (y 2).2 = (y 3).2 ∧ (y 1).1 = (y 3).1 then 1 else 0 := by
    by_cases hc : (y 1).2 = (y 2).1 ∧ (y 2).2 = (y 3).2 ∧ (y 1).1 = (y 3).1
    · rw [ite_eq_left hc]
      obtain ⟨c₁, c₂, c₃⟩ := hc
      refine Finset.prod_eq_one fun r _ => ?_
      rcases hl r with hr | hr | hr | hr
      · have z₃ : ∀ a, g₃ a r = 0 := fun a => hg₃ a r (by simp [hr])
        have z₄ : ∀ a, g₄ a r = 0 := fun a => hg₄ a r (by simp [hr])
        have z₅ : ∀ a, g₅ a r = 0 := fun a => hg₅ a r (by simp [hr])
        rw [hr]
        refine column_none_one s _ fun i => ?_
        fin_cases i <;> simp [hf₀, hf₁, hf₂, hf₃, z₃, z₄, z₅]
      · have z₄ : ∀ a, g₄ a r = 0 := fun a => hg₄ a r (by simp [hr])
        have z₅ : ∀ a, g₅ a r = 0 := fun a => hg₅ a r (by simp [hr])
        rw [hr]
        refine column_some_one s 3 _ ?_ fun i hi => ?_
        · show f 1 (y 1) r = f 2 (y 2) r
          rw [hf₁, hf₂, z₄, z₅, c₁]
        · rcases touches_three i hi with rfl | rfl
          · simp [hf₀]
          · simp [hf₃, z₄, z₅]
      · have z₃ : ∀ a, g₃ a r = 0 := fun a => hg₃ a r (by simp [hr])
        have z₅ : ∀ a, g₅ a r = 0 := fun a => hg₅ a r (by simp [hr])
        rw [hr]
        refine column_some_one s 4 _ ?_ fun i hi => ?_
        · show f 1 (y 1) r = f 3 (y 3) r
          rw [hf₁, hf₃, z₃, z₅, c₃, zero_add, add_zero]
        · rcases touches_four i hi with rfl | rfl
          · simp [hf₀]
          · simp [hf₂, z₃, z₅]
      · have z₃ : ∀ a, g₃ a r = 0 := fun a => hg₃ a r (by simp [hr])
        have z₄ : ∀ a, g₄ a r = 0 := fun a => hg₄ a r (by simp [hr])
        rw [hr]
        refine column_some_one s 5 _ ?_ fun i hi => ?_
        · show f 2 (y 2) r = f 3 (y 3) r
          rw [hf₂, hf₃, z₃, z₄, c₂]
        · rcases touches_five i hi with rfl | rfl
          · simp [hf₀]
          · simp [hf₁, z₃, z₄]
    · rw [ite_eq_right hc]
      have hz : ∃ r, column s (lay r) (fun i => f i (y i) r) = 0 := by
        by_cases c₁ : (y 1).2 = (y 2).1
        · by_cases c₂ : (y 2).2 = (y 3).2
          · have c₃ : (y 1).1 ≠ (y 3).1 := fun c₃ => hc ⟨c₁, c₂, c₃⟩
            obtain ⟨r, hr, hne⟩ : ∃ r, lay r = some 4 ∧ g₄ (y 1).1 r ≠ g₄ (y 3).1 r :=
              Classical.byContradiction fun hn => c₃ (hi₄ _ _ fun r hr =>
                Classical.byContradiction fun hne => hn ⟨r, hr, hne⟩)
            have z₃ : ∀ a, g₃ a r = 0 := fun a => hg₃ a r (by simp [hr])
            have z₅ : ∀ a, g₅ a r = 0 := fun a => hg₅ a r (by simp [hr])
            refine ⟨r, ?_⟩
            rw [hr]
            refine column_some_zero s 4 _ ?_
            show f 1 (y 1) r ≠ f 3 (y 3) r
            rw [hf₁, hf₃, z₃, z₅, zero_add, add_zero]
            exact hne
          · obtain ⟨r, hr, hne⟩ : ∃ r, lay r = some 5 ∧ g₅ (y 2).2 r ≠ g₅ (y 3).2 r :=
              Classical.byContradiction fun hn => c₂ (hi₅ _ _ fun r hr =>
                Classical.byContradiction fun hne => hn ⟨r, hr, hne⟩)
            have z₃ : ∀ a, g₃ a r = 0 := fun a => hg₃ a r (by simp [hr])
            have z₄ : ∀ a, g₄ a r = 0 := fun a => hg₄ a r (by simp [hr])
            refine ⟨r, ?_⟩
            rw [hr]
            refine column_some_zero s 5 _ ?_
            show f 2 (y 2) r ≠ f 3 (y 3) r
            rw [hf₂, hf₃, z₃, z₄, zero_add, zero_add]
            exact hne
        · obtain ⟨r, hr, hne⟩ : ∃ r, lay r = some 3 ∧ g₃ (y 1).2 r ≠ g₃ (y 2).1 r :=
            Classical.byContradiction fun hn => c₁ (hi₃ _ _ fun r hr =>
              Classical.byContradiction fun hne => hn ⟨r, hr, hne⟩)
          have z₄ : ∀ a, g₄ a r = 0 := fun a => hg₄ a r (by simp [hr])
          have z₅ : ∀ a, g₅ a r = 0 := fun a => hg₅ a r (by simp [hr])
          refine ⟨r, ?_⟩
          rw [hr]
          refine column_some_zero s 3 _ ?_
          show f 1 (y 1) r ≠ f 2 (y 2) r
          rw [hf₁, hf₂, z₄, z₅, add_zero, add_zero]
          exact hne
      obtain ⟨r, hr⟩ := hz
      exact Finset.prod_eq_zero (mem_univ r) hr
  rw [Fin.prod_univ_four]
  simp only [castTensor, key, paddedMatMul, matMul]
  by_cases h₀ : (y 0).1.val = 0 ∧ (y 0).2.val = 0 <;>
    by_cases hm : (y 1).2 = (y 2).1 ∧ (y 2).2 = (y 3).2 ∧ (y 1).1 = (y 3).1 <;>
    simp [h₀, hm]

private theorem rowTensor_update_split (s : ℕ) {R : Type*} [Fintype R] [DecidableEq R]
    (lay : R → Option (Fin 6)) (v : Fin 4) (y : Fin 4 → R → Slot s) (z : R → Slot s) :
    rowTensor s lay (Function.update y v z) =
      rowTensor s lay (Function.update y v fun r =>
        if ∃ e, lay r = some e ∧ touches e v = true then z r else 0) *
      ∏ r, if ∃ e, lay r = some e ∧ touches e v = true then 1 else blank s (z r) := by
  unfold rowTensor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases hP : ∃ e, lay r = some e ∧ touches e v = true
  · rw [ite_eq_left hP, mul_one]
    congr 1
    funext i
    by_cases hi : i = v
    · subst hi
      simp [hP]
    · simp [Function.update_of_ne hi]
  · rw [ite_eq_right hP]
    have ht : ∀ e, lay r = some e → touches e v = false := fun e he => by
      cases hb : touches e v
      · rfl
      · exact absurd ⟨e, he, hb⟩ hP
    rw [column_split s v (lay r) _ ht, mul_comm]
    congr 1
    · congr 1
      funext i
      by_cases hi : i = v
      · subst hi
        simp [hP]
      · simp [Function.update_of_ne hi]
    · simp

private theorem exists_span (s : ℕ) [NeZero s] {R : Type*} [Fintype R] [DecidableEq R]
    (lay : R → Option (Fin 6)) (v : Fin 4) :
    ∃ B : Fin ((s ^ 2) ^ degree lay v) → (R → Slot s) → ℕ, ∀ y : Fin 4 → R → Slot s,
      ∃ W : Fin ((s ^ 2) ^ degree lay v) → ℕ, ∀ z,
        rowTensor s lay (Function.update y v z) = ∑ k, W k * B k z := by
  have hc : Fintype.card (Fin ((s ^ 2) ^ degree lay v)) =
      Fintype.card ({r // ∃ e, lay r = some e ∧ touches e v = true} → Slot s) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, ZMod.card,
      Fintype.card_subtype, sq]
    rfl
  obtain ⟨φ⟩ : Nonempty (Fin ((s ^ 2) ^ degree lay v) ≃
      ({r // ∃ e, lay r = some e ∧ touches e v = true} → Slot s)) :=
    ⟨Fintype.equivOfCardEq hc⟩
  refine ⟨fun k z => if (fun r => if h : ∃ e, lay r = some e ∧ touches e v = true then
      φ k ⟨r, h⟩ else 0) = (fun r => if ∃ e, lay r = some e ∧ touches e v = true then z r else 0)
      then ∏ r, (if ∃ e, lay r = some e ∧ touches e v = true then 1 else blank s (z r)) else 0,
    fun y => ⟨fun k => rowTensor s lay (Function.update y v fun r =>
      if h : ∃ e, lay r = some e ∧ touches e v = true then φ k ⟨r, h⟩ else 0), fun z => ?_⟩⟩
  have hk : (fun r => if h : ∃ e, lay r = some e ∧ touches e v = true then
      φ (φ.symm fun r => z r.1) ⟨r, h⟩ else 0) =
      (fun r => if ∃ e, lay r = some e ∧ touches e v = true then z r else 0) := by
    funext r
    by_cases hP : ∃ e, lay r = some e ∧ touches e v = true
    · rw [dite_eq_left hP, ite_eq_left hP, Equiv.apply_symm_apply]
    · rw [dite_eq_right hP, ite_eq_right hP]
  rw [Fintype.sum_eq_single (φ.symm fun r => z r.1)]
  · dsimp only
    rw [ite_eq_left hk, hk]
    exact rowTensor_update_split s lay v y z
  · intro k hne
    dsimp only
    rw [ite_eq_right, mul_zero]
    intro heq
    apply hne
    apply φ.injective
    funext r
    have hr := congrFun (heq.trans hk.symm) r.1
    rw [dite_eq_left r.2, dite_eq_left r.2] at hr
    exact hr

private def blockFun {K : Type*} [CommSemiring K] (s : ℕ) [NeZero s] {F R : Type*}
    [DecidableEq F] [Fintype R] [DecidableEq R] (lay : F → R → Option (Fin 6))
    (ψ : F × (R → Slot s) → K) (f : F) (x : Fin 4 → F × (R → Slot s)) : K :=
  if ∀ i, i ≠ 0 → (x i).1 = f then
    ∑ z, ψ (f, z) * ((rowTensor s (lay f) (Function.update (fun i => (x i).2) 0 z) : ℕ) : K)
  else 0

private theorem blockFun_congr {K : Type*} [CommSemiring K] (s : ℕ) [NeZero s] {F R : Type*}
    [DecidableEq F] [Fintype R] [DecidableEq R] (lay : F → R → Option (Fin 6))
    (ψ : F × (R → Slot s) → K) (f : F) {x x' : Fin 4 → F × (R → Slot s)}
    (h : ∀ i, i ≠ 0 → x i = x' i) : blockFun s lay ψ f x = blockFun s lay ψ f x' := by
  have h₁ : (∀ i, i ≠ 0 → (x i).1 = f) ↔ ∀ i, i ≠ 0 → (x' i).1 = f :=
    forall_congr' fun i => imp_congr_right fun hi => by rw [h i hi]
  have h₂ : ∀ z, Function.update (fun i => (x i).2) 0 z =
      Function.update (fun i => (x' i).2) 0 z := by
    intro z
    funext i
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [Function.update_of_ne hi, h i hi]
  unfold blockFun
  simp only [h₂]
  split_ifs with ha hb hb
  · rfl
  · exact absurd (h₁.mp ha) hb
  · exact absurd (h₁.mpr hb) ha
  · rfl

private theorem exists_block_span {K : Type*} [CommSemiring K] (s : ℕ) [NeZero s] {F R : Type*}
    [DecidableEq F] [Fintype R] [DecidableEq R] (lay : F → R → Option (Fin 6))
    (ψ : F × (R → Slot s) → K) (f : F) (v : Fin 4) (hv : v ≠ 0) :
    ∃ vec : Fin ((s ^ 2) ^ degree (lay f) v) → F × (R → Slot s) → K,
      ∀ x, ∃ w : Fin ((s ^ 2) ^ degree (lay f) v) → K, ∀ a,
        blockFun s lay ψ f (Function.update x v a) = ∑ k, w k * vec k a := by
  obtain ⟨B, hB⟩ := exists_span s (lay f) v
  choose W hW using hB
  refine ⟨fun k a => if a.1 = f then (B k a.2 : K) else 0, fun x =>
    ⟨fun k => if ∀ i, i ≠ 0 → i ≠ v → (x i).1 = f then
      ∑ z, ψ (f, z) * (W (Function.update (fun i => (x i).2) 0 z) k : K) else 0,
      fun a => ?_⟩⟩
  have hsnd : ∀ z, Function.update (fun i => (Function.update x v a i).2) 0 z =
      Function.update (Function.update (fun i => (x i).2) 0 z) v a.2 := by
    intro z
    funext i
    by_cases h0 : i = 0
    · subst h0
      simp [Function.update_of_ne hv.symm]
    · by_cases h1 : i = v
      · subst h1
        simp [Function.update_of_ne h0]
      · simp [Function.update_of_ne h0, Function.update_of_ne h1]
  have hcond : (∀ i, i ≠ 0 → (Function.update x v a i).1 = f) ↔
      a.1 = f ∧ ∀ i, i ≠ 0 → i ≠ v → (x i).1 = f := by
    constructor
    · intro h
      refine ⟨by simpa using h v hv, fun i hi hiv => ?_⟩
      simpa [Function.update_of_ne hiv] using h i hi
    · rintro ⟨ha, h⟩ i hi
      by_cases hiv : i = v
      · subst hiv
        simpa using ha
      · simpa [Function.update_of_ne hiv] using h i hi hiv
  unfold blockFun
  simp only [hsnd]
  by_cases ha : a.1 = f
  · by_cases hx : ∀ i, i ≠ 0 → i ≠ v → (x i).1 = f
    · rw [ite_eq_left (hcond.mpr ⟨ha, hx⟩)]
      simp only [ite_eq_left ha, ite_eq_left hx, hW, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum,
        Finset.sum_mul]
      exact Finset.sum_comm.trans
        (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by ring)
    · rw [ite_eq_right fun h => hx (hcond.mp h).2]
      simp [hx]
  · rw [ite_eq_right fun h => ha (hcond.mp h).1]
    simp [ha]

private theorem sliceBound_block {K : Type*} [CommSemiring K] (s : ℕ) [NeZero s] {F R : Type*}
    [DecidableEq F] [Fintype R] [DecidableEq R] (lay : F → R → Option (Fin 6))
    (ψ : F × (R → Slot s) → K) (f : F) :
    SliceBound (fun a b c => blockFun s lay ψ f ![a, a, b, c])
      ((s ^ 2) ^ min (degree (lay f) 1) (min (degree (lay f) 2) (degree (lay f) 3))) := by
  rcases min_choice (degree (lay f) 1) (min (degree (lay f) 2) (degree (lay f) 3)) with h | h
  · rw [h]
    obtain ⟨vec, hvec⟩ := exists_block_span s lay ψ f 1 (by decide)
    refine SliceBound.of_first vec fun b c => ?_
    obtain ⟨w, hw⟩ := hvec ![b, b, b, c]
    refine ⟨w, fun a => ?_⟩
    rw [← hw a]
    refine blockFun_congr s lay ψ f fun i hi => ?_
    fin_cases i <;> simp_all
  rw [h]
  rcases min_choice (degree (lay f) 2) (degree (lay f) 3) with h' | h'
  · rw [h']
    obtain ⟨vec, hvec⟩ := exists_block_span s lay ψ f 2 (by decide)
    refine SliceBound.of_second vec fun a c => ?_
    obtain ⟨w, hw⟩ := hvec ![a, a, a, c]
    refine ⟨w, fun b => ?_⟩
    rw [← hw b]
    refine blockFun_congr s lay ψ f fun i hi => ?_
    fin_cases i <;> simp_all
  · rw [h']
    obtain ⟨vec, hvec⟩ := exists_block_span s lay ψ f 3 (by decide)
    refine SliceBound.of_third vec fun a b => ?_
    obtain ⟨w, hw⟩ := hvec ![a, a, b, a]
    refine ⟨w, fun c => ?_⟩
    rw [← hw c]
    refine blockFun_congr s lay ψ f fun i hi => ?_
    fin_cases i <;> simp_all

private theorem flagSum_update {K F κ : Type*} [CommSemiring K] [DecidableEq F]
    (B : F → Tensor κ K) (x : Fin 4 → F × κ) (g : F) (z : κ) :
    flagSum B (Function.update x 0 (g, z)) =
      if ∀ i, i ≠ 0 → (x i).1 = g then B g (Function.update (fun i => (x i).2) 0 z) else 0 := by
  have h₁ : (fun i => (Function.update x 0 (g, z) i).2) =
      Function.update (fun i => (x i).2) 0 z := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  have h₂ : (∀ i, (Function.update x 0 (g, z) i).1 = g) ↔ ∀ i, i ≠ 0 → (x i).1 = g := by
    constructor
    · intro h i hi
      simpa [Function.update_of_ne hi] using h i
    · intro h i
      by_cases hi : i = 0
      · subst hi
        simp
      · simpa [Function.update_of_ne hi] using h i hi
  unfold flagSum
  rw [Function.update_self, h₁]
  split_ifs with ha hb hb
  · rfl
  · exact absurd (h₂.mp ha) hb
  · exact absurd (h₂.mpr hb) ha
  · rfl

private theorem sum_flagSum_update {K : Type*} [CommSemiring K] (s : ℕ) [NeZero s]
    {F R : Type*} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    (lay : F → R → Option (Fin 6)) (ψ : F × (R → Slot s) → K)
    (x : Fin 4 → F × (R → Slot s)) :
    ∑ x₀, ψ x₀ * castTensor K (flagSum fun f => rowTensor s (lay f)) (Function.update x 0 x₀) =
      ∑ f, blockFun s lay ψ f x := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold blockFun
  simp only [castTensor, flagSum_update]
  by_cases hg : ∀ i, i ≠ 0 → (x i).1 = g
  · simp only [ite_eq_left hg]
  · simp [hg]

private theorem sum_fin_four {α M : Type*} [Fintype α] [AddCommMonoid M]
    (g : (Fin 4 → α) → M) : ∑ x, g x = ∑ a, ∑ b, ∑ c, ∑ d, g ![a, b, c, d] := by
  let e : α × α × α × α ≃ (Fin 4 → α) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun x => (x 0, x 1, x 2, x 3)
      left_inv := fun _ => rfl
      right_inv := fun x => funext fun i => by fin_cases i <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

theorem sq_le_of_restricts_paddedMatMul {K : Type*} [Field K] (s : ℕ) [NeZero s] {F R : Type*}
    [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R] (lay : F → R → Option (Fin 6)) (q : ℕ)
    (h : Restricts (castTensor K (flagSum fun f => rowTensor s (lay f))) (paddedMatMul K q)) :
    q ^ 2 ≤ ∑ f, (s ^ 2) ^ min (degree (lay f) 1) (min (degree (lay f) 2) (degree (lay f) 3)) :=
  by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  obtain ⟨A, hA⟩ := h
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin q × Fin q, z₀.1.val = 0 ∧ z₀.2.val = 0 :=
    ⟨(⟨0, hq⟩, ⟨0, hq⟩), rfl, rfl⟩
  have hblock := SliceBound.sum
    (T := fun f a b c => blockFun s lay (A 0 z₀) f ![a, a, b, c])
    (d := fun f => (s ^ 2) ^ min (degree (lay f) 1) (min (degree (lay f) 2) (degree (lay f) 3)))
    fun f => sliceBound_block s lay (A 0 z₀) f
  have hM : matMul K q = fun a b c => ∑ x, ∑ y, ∑ z, A 1 a x * A 2 b y * A 3 c z *
      (∑ f, fun a b c => blockFun s lay (A 0 z₀) f ![a, a, b, c]) x y z := by
    funext a b c
    have hp : paddedMatMul K q ![z₀, a, b, c] = matMul K q a b c := by
      simp [paddedMatMul, hz₀]
    rw [← hp, hA, sum_fin_four]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => ?_)
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => ?_)
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => ?_)
    simp only [Finset.sum_apply]
    rw [← sum_flagSum_update, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    have hx : Function.update ![u, u, v, w] 0 x₀ = ![x₀, u, v, w] := by
      funext i
      fin_cases i <;> rfl
    rw [hx, Fin.prod_univ_four]
    change A 0 z₀ x₀ * A 1 a u * A 2 b v * A 3 c w * _ = _
    ring
  have hmat : SliceBound (matMul K q)
      (∑ f, (s ^ 2) ^ min (degree (lay f) 1) (min (degree (lay f) 2) (degree (lay f) 3))) := by
    rw [hM]
    exact SliceBound.map (A 1) (A 2) (A 3) hblock
  exact sq_le_of_sliceBound_matMul hmat

end

end B0021
