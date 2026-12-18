module

public import B0021.Tensor.Rows
public import B0021.Tensor.Grouping
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

def slotShear (s : ℕ) : Slot s × Slot s ≃ Slot s × Slot s where
  toFun z := ((z.1.1, z.2.1 - z.1.1), (z.1.2, z.2.2 - z.1.2))
  invFun z := ((z.1.1, z.2.1), (z.1.2 + z.1.1, z.2.2 + z.2.1))
  left_inv z := by simp
  right_inv z := by simp

theorem blank_slotShear (s : ℕ) (z : Slot s × Slot s) :
    blank s (slotShear s z).1 * blank s (slotShear s z).2 = if z.1 = z.2 then 1 else 0 := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := z
  simp only [slotShear, Equiv.coe_fn_mk, blank, sub_eq_zero, Prod.mk.injEq]
  by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;>
    simp [h₁, h₂, eq_comm (a := b₁), eq_comm (a := b₂)]

def mergedEdge (u w : Fin 4) : Option (Fin 6) → Option (Fin 6)
  | none => none
  | some e => if touches e u && touches e w then none else
      some (edgeOf (if (ends e).1 = w then u else (ends e).1)
        (if (ends e).2 = w then u else (ends e).2))

private theorem ends_edgeOf :
    ∀ a b : Fin 4, a ≠ b → ends (edgeOf a b) = (a, b) ∨ ends (edgeOf a b) = (b, a) := by
  decide

private theorem ends_ne : ∀ e : Fin 6, (ends e).1 ≠ (ends e).2 := by
  decide

private theorem touches_edgeOf : ∀ a b : Fin 4, a ≠ b →
    ∀ v, touches (edgeOf a b) v = (decide (a = v) || decide (b = v)) := by
  decide

private theorem merge_cases : ∀ u w : Fin 4, u ≠ w → ∀ t t' : Option (Fin 6),
    mergedEdge u w t = mergedEdge u w t' → t' = t ∨ t' = t.map (edgeMap (Equiv.swap u w)) ∨
      (t = none ∧ t' = some (edgeOf u w)) ∨ (t = some (edgeOf u w) ∧ t' = none) := by
  decide

private def pairSet {α : Type*} (u w : Fin 4) (p : α × α) (z : Fin 4 → α) : Fin 4 → α :=
  fun i => if i = u then p.1 else if i = w then p.2 else z i

private theorem pairSet_self {α : Type*} (u w : Fin 4) (z : Fin 4 → α) :
    pairSet u w (z u, z w) z = z := by
  funext i
  simp only [pairSet]
  split_ifs with h₁ h₂
  · rw [h₁]
  · rw [h₂]
  · rfl

private theorem pairSet_swap {α : Type*} (u w : Fin 4) (z : Fin 4 → α) :
    pairSet u w (z w, z u) z = fun i => z (Equiv.swap u w i) := by
  funext i
  simp only [pairSet]
  split_ifs with h₁ h₂
  · rw [h₁, Equiv.swap_apply_left]
  · rw [h₂, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private theorem pairSet_left {α : Type*} (u w : Fin 4) (p : α × α) (z : Fin 4 → α) :
    pairSet u w p z u = p.1 := by
  simp [pairSet]

private theorem pairSet_right {α : Type*} {u w : Fin 4} (huw : u ≠ w) (p : α × α)
    (z : Fin 4 → α) : pairSet u w p z w = p.2 := by
  simp [pairSet, Ne.symm huw]

private theorem column_comp (s : ℕ) (π : Equiv.Perm (Fin 4)) (t : Option (Fin 6))
    (z : Fin 4 → Slot s) : column s t (fun i => z (π i)) = column s (t.map (edgeMap π)) z := by
  cases t with
  | none => exact Equiv.prod_comp π fun i => blank s (z i)
  | some e =>
    show (if z (π (ends e).1) = z (π (ends e).2) then 1 else 0) *
        (∏ i, if touches e i then 1 else blank s (z (π i))) =
      (if z (ends (edgeMap π e)).1 = z (ends (edgeMap π e)).2 then 1 else 0) *
        ∏ i, if touches (edgeMap π e) i then 1 else blank s (z i)
    congr 1
    · rcases ends_edgeOf (π (ends e).1) (π (ends e).2) (π.injective.ne (ends_ne e)) with h | h
      · rw [edgeMap, h]
      · rw [edgeMap, h]
        exact if_congr eq_comm rfl rfl
    · rw [← Equiv.prod_comp π fun i => if touches (edgeMap π e) i then 1 else blank s (z i)]
      simp only [touches_edgeMap]

private def offPair (s : ℕ) (u w : Fin 4) (z : Fin 4 → Slot s) : ℕ :=
  ∏ i, if touches (edgeOf u w) i then 1 else blank s (z i)

private theorem column_edgeOf (s : ℕ) {u w : Fin 4} (huw : u ≠ w) (z : Fin 4 → Slot s) :
    column s (some (edgeOf u w)) z = (if z u = z w then 1 else 0) * offPair s u w z := by
  show (if z (ends (edgeOf u w)).1 = z (ends (edgeOf u w)).2 then 1 else 0) * offPair s u w z =
    (if z u = z w then 1 else 0) * offPair s u w z
  rcases ends_edgeOf u w huw with h | h
  · rw [h]
  · rw [h]
    exact congrArg (· * offPair s u w z) (if_congr eq_comm rfl rfl)

private theorem column_none_eq (s : ℕ) {u w : Fin 4} (huw : u ≠ w) (z : Fin 4 → Slot s) :
    column s none z = blank s (z u) * blank s (z w) * offPair s u w z := by
  have h₁ : ∀ i, blank s (z i) =
      (if touches (edgeOf u w) i then blank s (z i) else 1) *
        if touches (edgeOf u w) i then 1 else blank s (z i) := fun i => by
    split <;> simp
  have h₂ : ∏ i, (if touches (edgeOf u w) i then blank s (z i) else 1) =
      blank s (z u) * blank s (z w) := by
    rw [Fintype.prod_eq_mul u w huw]
    · simp [touches_edgeOf u w huw]
    · intro c hc
      simp [touches_edgeOf u w huw, Ne.symm hc.1, Ne.symm hc.2]
  show ∏ i, blank s (z i) = _
  rw [Finset.prod_congr rfl fun i _ => h₁ i, Finset.prod_mul_distrib, h₂]
  rfl

private theorem offPair_pairSet (s : ℕ) {u w : Fin 4} (huw : u ≠ w) (p : Slot s × Slot s)
    (z : Fin 4 → Slot s) : offPair s u w (pairSet u w p z) = offPair s u w z := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases ht : touches (edgeOf u w) i = true
  · simp [ht]
  · have ht' := ht
    rw [touches_edgeOf u w huw] at ht'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at ht'
    have hu : i ≠ u := fun e => ht'.1 e.symm
    have hw : i ≠ w := fun e => ht'.2 e.symm
    simp [ht, pairSet, hu, hw]

private theorem exists_slotPerm (s : ℕ) {u w : Fin 4} (huw : u ≠ w) (t t' : Option (Fin 6))
    (h : mergedEdge u w t = mergedEdge u w t') :
    ∃ φ : Equiv.Perm (Slot s × Slot s),
      ∀ z, column s t' z = column s t (pairSet u w (φ (z u, z w)) z) := by
  rcases merge_cases u w huw t t' h with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Equiv.refl _, fun z => by rw [Equiv.refl_apply, pairSet_self]⟩
  · refine ⟨Equiv.prodComm _ _, fun z => ?_⟩
    rw [Equiv.prodComm_apply, Prod.swap_prod_mk, pairSet_swap, column_comp]
  · refine ⟨slotShear s, fun z => ?_⟩
    rw [column_edgeOf s huw, column_none_eq s huw, pairSet_left, pairSet_right huw,
      offPair_pairSet s huw, blank_slotShear]
  · refine ⟨(slotShear s).symm, fun z => ?_⟩
    rw [column_none_eq s huw, column_edgeOf s huw, pairSet_left, pairSet_right huw,
      offPair_pairSet s huw]
    have hb := blank_slotShear s ((slotShear s).symm (z u, z w))
    simp only [Equiv.apply_symm_apply] at hb
    rw [hb]

theorem pairEquivalent_rowTensor (s : ℕ) [NeZero s] {R : Type*} [Fintype R] [DecidableEq R]
    {u w : Fin 4} (huw : u ≠ w) {lay lay' : R → Option (Fin 6)}
    (h : ∀ t, #{r | mergedEdge u w (lay r) = t} = #{r | mergedEdge u w (lay' r) = t}) :
    PairEquivalent u w (rowTensor s lay) (rowTensor s lay') := by
  have hcard : ∀ t, Fintype.card {r // mergedEdge u w (lay' r) = t} =
      Fintype.card {r // mergedEdge u w (lay r) = t} := by
    intro t
    rw [Fintype.card_subtype, Fintype.card_subtype, h t]
  let β : R ≃ R := Equiv.ofFiberEquiv fun t => Fintype.equivOfCardEq (hcard t)
  have hβ : ∀ r, mergedEdge u w (lay (β r)) = mergedEdge u w (lay' r) := fun r =>
    Equiv.ofFiberEquiv_map (fun t => Fintype.equivOfCardEq (hcard t)) r
  choose φ hφ using fun r => exists_slotPerm s huw (lay (β r)) (lay' r) (hβ r)
  let σ : Equiv.Perm ((R → Slot s) × (R → Slot s)) :=
    (Equiv.arrowProdEquivProdArrow R (fun _ => Slot s) (fun _ => Slot s)).symm.trans
      ((Equiv.piCongrRight φ).trans ((Equiv.arrowCongr β (Equiv.refl _)).trans
        (Equiv.arrowProdEquivProdArrow R (fun _ => Slot s) (fun _ => Slot s))))
  have hσ : ∀ a b r, ((σ (a, b)).1 (β r), (σ (a, b)).2 (β r)) = φ r (a r, b r) := by
    intro a b r
    show ((φ (β.symm (β r)) (a (β.symm (β r)), b (β.symm (β r)))).1,
      (φ (β.symm (β r)) (a (β.symm (β r)), b (β.symm (β r)))).2) = φ r (a r, b r)
    rw [β.symm_apply_apply]
  refine ⟨σ, fun _ => Equiv.arrowCongr β (Equiv.refl _), fun x => ?_⟩
  unfold rowTensor
  refine Fintype.prod_equiv β _ _ fun r => ?_
  rw [hφ r]
  congr 1
  funext i
  simp only [pairApply, pairSet]
  split_ifs
  · exact (congrArg Prod.fst (hσ (x u) (x w) r)).symm
  · exact (congrArg Prod.snd (hσ (x u) (x w) r)).symm
  · simp [Equiv.arrowCongr_apply]

end

end B0021
