module

public import B0021.Tensor.Rows
public import B0021.Tensor.Grouping
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

@[expose] public section

namespace B0021

open Statements Finset

noncomputable section

def localIndexShear (s : ℕ) : LocalIndex s × LocalIndex s ≃ LocalIndex s × LocalIndex s where
  toFun z := ((z.1.1, z.2.1 - z.1.1), (z.1.2, z.2.2 - z.1.2))
  invFun z := ((z.1.1, z.2.1), (z.1.2 + z.1.1, z.2.2 + z.2.1))
  left_inv z := by simp
  right_inv z := by simp

theorem sndZero_localIndexShear (s : ℕ) (z : LocalIndex s × LocalIndex s) :
    sndZero s (localIndexShear s z).1 * sndZero s (localIndexShear s z).2 =
      if z.1 = z.2 then 1 else 0 := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := z
  simp only [localIndexShear, Equiv.coe_fn_mk, sndZero, sub_eq_zero, Prod.mk.injEq]
  by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;>
    simp [h₁, h₂, eq_comm (a := b₁), eq_comm (a := b₂)]

def mergedEdge (u w : Fin 4) : Option (Fin 6) → Option (Fin 6)
  | none => none
  | some e => if touches e u && touches e w then none else
      some (edgeOf (if (ends e).1 = w then u else (ends e).1)
        (if (ends e).2 = w then u else (ends e).2))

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

private def offPair (s : ℕ) (u w : Fin 4) (z : Fin 4 → LocalIndex s) : ℕ :=
  ∏ i, if touches (edgeOf u w) i then 1 else sndZero s (z i)

private theorem rowFactor_edgeOf (s : ℕ) {u w : Fin 4} (huw : u ≠ w) (z : Fin 4 → LocalIndex s) :
    rowFactor s (some (edgeOf u w)) z = (if z u = z w then 1 else 0) * offPair s u w z := by
  show (if z (ends (edgeOf u w)).1 = z (ends (edgeOf u w)).2 then 1 else 0) * offPair s u w z =
    (if z u = z w then 1 else 0) * offPair s u w z
  rcases ends_edgeOf u w huw with h | h
  · rw [h]
  · rw [h]
    exact congrArg (· * offPair s u w z) (if_congr eq_comm rfl rfl)

private theorem rowFactor_none_eq (s : ℕ) {u w : Fin 4} (huw : u ≠ w) (z : Fin 4 → LocalIndex s) :
    rowFactor s none z = sndZero s (z u) * sndZero s (z w) * offPair s u w z := by
  have h₁ : ∀ i, sndZero s (z i) =
      (if touches (edgeOf u w) i then sndZero s (z i) else 1) *
        if touches (edgeOf u w) i then 1 else sndZero s (z i) := fun i => by
    split <;> simp
  have h₂ : ∏ i, (if touches (edgeOf u w) i then sndZero s (z i) else 1) =
      sndZero s (z u) * sndZero s (z w) := by
    rw [Fintype.prod_eq_mul u w huw]
    · simp [touches_edgeOf u w huw]
    · intro c hc
      simp [touches_edgeOf u w huw, Ne.symm hc.1, Ne.symm hc.2]
  show ∏ i, sndZero s (z i) = _
  rw [Finset.prod_congr rfl fun i _ => h₁ i, Finset.prod_mul_distrib, h₂]
  rfl

private theorem offPair_pairSet (s : ℕ) {u w : Fin 4} (huw : u ≠ w)
    (p : LocalIndex s × LocalIndex s) (z : Fin 4 → LocalIndex s) :
    offPair s u w (pairSet u w p z) = offPair s u w z := by
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases ht : touches (edgeOf u w) i = true
  · simp [ht]
  · have ht' := ht
    rw [touches_edgeOf u w huw] at ht'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at ht'
    have hu : i ≠ u := fun e => ht'.1 e.symm
    have hw : i ≠ w := fun e => ht'.2 e.symm
    simp [ht, pairSet, hu, hw]

private theorem exists_localIndexPerm (s : ℕ) {u w : Fin 4} (huw : u ≠ w) (t t' : Option (Fin 6))
    (h : mergedEdge u w t = mergedEdge u w t') :
    ∃ φ : Equiv.Perm (LocalIndex s × LocalIndex s),
      ∀ z, rowFactor s t' z = rowFactor s t (pairSet u w (φ (z u, z w)) z) := by
  rcases merge_cases u w huw t t' h with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Equiv.refl _, fun z => by rw [Equiv.refl_apply, pairSet_self]⟩
  · refine ⟨Equiv.prodComm _ _, fun z => ?_⟩
    rw [Equiv.prodComm_apply, Prod.swap_prod_mk, pairSet_swap, rowFactor_comp]
  · refine ⟨localIndexShear s, fun z => ?_⟩
    rw [rowFactor_edgeOf s huw, rowFactor_none_eq s huw, pairSet_left, pairSet_right huw,
      offPair_pairSet s huw, sndZero_localIndexShear]
  · refine ⟨(localIndexShear s).symm, fun z => ?_⟩
    rw [rowFactor_none_eq s huw, rowFactor_edgeOf s huw, pairSet_left, pairSet_right huw,
      offPair_pairSet s huw]
    have hb := sndZero_localIndexShear s ((localIndexShear s).symm (z u, z w))
    simp only [Equiv.apply_symm_apply] at hb
    rw [hb]

theorem pairEquivalent_rowTensor (s : ℕ) [NeZero s] {R : Type*} [Fintype R] [DecidableEq R]
    {u w : Fin 4} (huw : u ≠ w) {ℓ ℓ' : R → Option (Fin 6)}
    (h : ∀ t, #{r | mergedEdge u w (ℓ r) = t} = #{r | mergedEdge u w (ℓ' r) = t}) :
    PairEquivalent u w (rowTensor s ℓ) (rowTensor s ℓ') := by
  have hcard : ∀ t, Fintype.card {r // mergedEdge u w (ℓ' r) = t} =
      Fintype.card {r // mergedEdge u w (ℓ r) = t} := by
    intro t
    rw [Fintype.card_subtype, Fintype.card_subtype, h t]
  let β : R ≃ R := Equiv.ofFiberEquiv fun t => Fintype.equivOfCardEq (hcard t)
  have hβ : ∀ r, mergedEdge u w (ℓ (β r)) = mergedEdge u w (ℓ' r) := fun r =>
    Equiv.ofFiberEquiv_map (fun t => Fintype.equivOfCardEq (hcard t)) r
  choose φ hφ using fun r => exists_localIndexPerm s huw (ℓ (β r)) (ℓ' r) (hβ r)
  let σ : Equiv.Perm ((R → LocalIndex s) × (R → LocalIndex s)) :=
    (Equiv.arrowProdEquivProdArrow R (fun _ => LocalIndex s) (fun _ => LocalIndex s)).symm.trans
      ((Equiv.piCongrRight φ).trans ((Equiv.arrowCongr β (Equiv.refl _)).trans
        (Equiv.arrowProdEquivProdArrow R (fun _ => LocalIndex s) (fun _ => LocalIndex s))))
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
