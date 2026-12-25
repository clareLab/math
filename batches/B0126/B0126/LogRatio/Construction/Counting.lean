module

public import B0126.LogRatio.Construction.Network
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0126.LogRatio

open B0073

open Classical

theorem card_subtype_comp_eq_mul {α β : Type*} (g : α → β) (P : β → Prop)
    [Fintype {a // P (g a)}] [Fintype {b // P b}] [∀ b, Fintype {a // g a = b}] (c : ℕ)
    (hc : ∀ b, Fintype.card {a // g a = b} = c) :
    Fintype.card {a // P (g a)} = Fintype.card {b // P b} * c := by
  rw [← Fintype.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype g (q := P) fun _ => Iff.rfl),
    Fintype.card_sigma]
  simp [hc]

theorem card_fin_subtype_interval (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    Fintype.card {i : Fin n // a ≤ i.val ∧ i.val < b} = b - a := by
  rw [← Fintype.card_fin (b - a)]
  exact Fintype.card_congr
    { toFun := fun i => ⟨i.1.val - a, by omega⟩
      invFun := fun m => ⟨⟨m.val + a, by omega⟩, by simp; omega⟩
      left_inv := fun i => by ext; simp; omega
      right_inv := fun m => by ext; simp }

theorem card_filter_interval (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    (Finset.univ.filter fun t : Fin n => a ≤ t.val ∧ t.val < b).card = b - a := by
  rw [← card_fin_subtype_interval n a b hab hb, Fintype.card_subtype]

theorem card_triangle (A : ℕ) :
    Fintype.card {x : Fin A × Fin A // x.1.val + x.2.val + 2 ≤ A} * 2 = A * (A - 1) := by
  have h1 : ∀ a : Fin A, Fintype.card {t : Fin A // a.val + t.val + 2 ≤ A} = A - 1 - a.val := by
    intro a
    have h := card_fin_subtype_interval A 0 (A - 1 - a.val) (Nat.zero_le _) (by omega)
    rw [Nat.sub_zero] at h
    rw [← h]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun t => by omega)
  have h2 : Fintype.card {x : Fin A × Fin A // x.1.val + x.2.val + 2 ≤ A} =
      ∑ a : Fin A, Fintype.card {t : Fin A // a.val + t.val + 2 ≤ A} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y => ⟨(y.1, y.2.1), y.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
  rw [h2, Finset.sum_congr rfl fun a _ => h1 a,
    Fin.sum_univ_eq_sum_range (fun a => A - 1 - a) A]
  rw [Finset.sum_range_reflect (fun a => a) A, Finset.sum_range_id_mul_two]

namespace Construction

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem fieldOrder_pos : 0 < fieldOrder p k := by
  have := (Fact.out : p.Prime).pos
  unfold fieldOrder baseOrder
  positivity

theorem frobenius_frobenius (x : codingField p k) :
    (x ^ baseOrder p k) ^ baseOrder p k = x := by
  rw [← pow_mul, ← fieldOrder_eq, ← card_codingField, FiniteField.pow_card]

variable (p k) in
abbrev LeftFiber (i : Fin (fieldOrder p k)) : Type :=
  {l : LeftVertex p k // colorIndex p k (.inl l) = i}

variable (p k) in
abbrev RightFiber (j : Fin (fieldOrder p k)) : Type :=
  {r : RightVertex p k // colorIndex p k (.inr r) = j}

theorem colorIndex_inr_rightNeighborVertex (l : LeftVertex p k) (j : Fin (fieldOrder p k)) :
    colorIndex p k (.inr (rightNeighborVertex l.1 (label p k j))) = j := by
  show (label p k).symm (coordinate (rightNeighborVertex l.1 (label p k j)).1 0) = j
  rw [color_rightNeighborVertex, Equiv.symm_apply_apply]

theorem colorIndex_inl_leftNeighborVertex (r : RightVertex p k) (i : Fin (fieldOrder p k)) :
    colorIndex p k (.inl (leftNeighborVertex r.1 (label p k i ^ baseOrder p k))) = i := by
  show (label p k).symm (coordinate (leftNeighborVertex r.1 _).1 0 ^ baseOrder p k) = i
  rw [color_leftNeighborVertex, frobenius_frobenius, Equiv.symm_apply_apply]

theorem color_eq_of_colorIndex_inl {l : LeftVertex p k} {i : Fin (fieldOrder p k)}
    (h : colorIndex p k (.inl l) = i) : coordinate l.1 0 = label p k i ^ baseOrder p k := by
  have h' : coordinate l.1 0 ^ baseOrder p k = label p k i := by
    rw [← h]
    exact ((label p k).apply_symm_apply _).symm
  rw [← h', frobenius_frobenius]

theorem color_eq_of_colorIndex_inr {r : RightVertex p k} {j : Fin (fieldOrder p k)}
    (h : colorIndex p k (.inr r) = j) : coordinate r.1 0 = label p k j := by
  rw [← h]
  exact ((label p k).apply_symm_apply _).symm

def fiberEquiv (hk : 2 ≤ k) (i j : Fin (fieldOrder p k)) : LeftFiber p k i ≃ RightFiber p k j where
  toFun l := ⟨rightNeighborVertex l.1.1 (label p k j), colorIndex_inr_rightNeighborVertex l.1 j⟩
  invFun r := ⟨leftNeighborVertex r.1.1 (label p k i ^ baseOrder p k),
    colorIndex_inl_leftNeighborVertex r.1 i⟩
  left_inv l := by
    apply Subtype.ext
    show leftNeighborVertex (rightNeighborVertex l.1.1 _).1 _ = l.1
    rw [← color_eq_of_colorIndex_inl l.2]
    exact leftNeighborVertex_rightNeighborVertex hk l.1 _
  right_inv r := by
    apply Subtype.ext
    show rightNeighborVertex (leftNeighborVertex r.1.1 _).1 _ = r.1
    rw [← color_eq_of_colorIndex_inr r.2]
    exact rightNeighborVertex_leftNeighborVertex hk r.1 _

variable (p k) in
def fiberSize : ℕ := Fintype.card (RightFiber p k ⟨0, fieldOrder_pos⟩)

theorem card_leftFiber (hk : 2 ≤ k) (i : Fin (fieldOrder p k)) :
    Fintype.card (LeftFiber p k i) = fiberSize p k :=
  Fintype.card_congr (fiberEquiv hk i _)

theorem card_rightFiber (hk : 2 ≤ k) (j : Fin (fieldOrder p k)) :
    Fintype.card (RightFiber p k j) = fiberSize p k := by
  rw [← Fintype.card_congr (fiberEquiv hk ⟨0, fieldOrder_pos⟩ j)]
  exact card_leftFiber hk _

theorem card_leftVertex (hk : 2 ≤ k) :
    Fintype.card (LeftVertex p k) = fieldOrder p k * fiberSize p k := by
  rw [← Fintype.card_congr
      (Equiv.sigmaFiberEquiv fun l : LeftVertex p k => colorIndex p k (.inl l)),
    Fintype.card_sigma]
  simp only [fun i => card_leftFiber hk i]
  simp

theorem card_demand (hk : 2 ≤ k) :
    Fintype.card (Demand p k) = Fintype.card
      {ij : Fin (fieldOrder p k) × Fin (fieldOrder p k) // IsDeletedCell p k ij.1.val ij.2.val} *
      fiberSize p k := by
  refine card_subtype_comp_eq_mul (fun x : LeftVertex p k × Fin (fieldOrder p k) =>
    (colorIndex p k (.inl x.1), x.2)) (fun ij => IsDeletedCell p k ij.1.val ij.2.val) _ fun ij => ?_
  rw [← card_leftFiber hk ij.1]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1.1, (Prod.ext_iff.mp x.2).1⟩
      invFun := fun l => ⟨(l.1, ij.2), Prod.ext l.2 rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (Prod.ext_iff.mp x.2).2.symm)
      right_inv := fun l => rfl }

theorem card_coreBaseEdge (hk : 2 ≤ k) :
    Fintype.card (CoreBaseEdge p k) =
      fieldOrder p k * (fieldOrder p k * fiberSize p k) - Fintype.card (Demand p k) := by
  rw [Fintype.card_subtype_compl, Fintype.card_prod, card_leftVertex hk, Fintype.card_fin,
    mul_comm]

theorem card_baseFiber (hk : 2 ≤ k) (i : Fin (fieldOrder p k)) :
    Fintype.card {v : BaseVertex p k // colorIndex p k v = i} = 2 * fiberSize p k := by
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
  rw [show Fintype.card {a // colorIndex p k (Sum.inl a) = i} =
      Fintype.card (LeftFiber p k i) from rfl,
    show Fintype.card {b // colorIndex p k (Sum.inr b) = i} =
      Fintype.card (RightFiber p k i) from rfl,
    card_leftFiber hk, card_rightFiber hk]
  ring

theorem card_middleVertex (hk : 2 ≤ k) :
    Fintype.card (MiddleVertex p k) = middleCount p k * (2 * fiberSize p k) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := card_subtype_comp_eq_mul (colorIndex p k)
    (fun i => earlyCount p k ≤ i.val ∧ i.val < lateStart p k) _ (card_baseFiber hk)
  rw [h, card_fin_subtype_interval _ _ _ (earlyCount_lt_lateStart hp hk).le
    (by unfold lateStart; omega)]
  rfl

theorem card_pathIndex (hk : 2 ≤ k) :
    Fintype.card (PathIndex p k) = middleCount p k * (2 * fiberSize p k) * 2 * earlyCount p k := by
  rw [Fintype.card_prod, Fintype.card_prod, card_middleVertex hk, Fintype.card_bool,
    Fintype.card_fin]
  ring

theorem card_deletedCell (hk : 2 ≤ k) :
    Fintype.card {ij : Fin (fieldOrder p k) × Fin (fieldOrder p k) //
      IsDeletedCell p k ij.1.val ij.2.val} = earlyCount p k * (earlyCount p k - 1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hAB := earlyCount_lt_lateStart hp hk
  have hBq : lateStart p k ≤ fieldOrder p k := by unfold lateStart; omega
  have hqA : lateStart p k + earlyCount p k = fieldOrder p k := by
    unfold lateStart; have := earlyCount_add_degreeBound hp hk; omega
  let P : Fin (fieldOrder p k) × Fin (fieldOrder p k) → Prop := fun ij =>
    ij.1.val < earlyCount p k ∧ lateStart p k ≤ ij.2.val ∧
      ij.1.val + (fieldOrder p k - 1 - ij.2.val) + 2 ≤ earlyCount p k
  have hT : Fintype.card {ij // P ij} =
      Fintype.card {x : Fin (earlyCount p k) × Fin (earlyCount p k) //
        x.1.val + x.2.val + 2 ≤ earlyCount p k} :=
    Fintype.card_congr
      { toFun := fun ij => ⟨(⟨ij.1.1.val, ij.2.1⟩, ⟨fieldOrder p k - 1 - ij.1.2.val, by
          have := ij.1.2.isLt; have := ij.2.2.1; omega⟩), by simp only; exact ij.2.2.2⟩
        invFun := fun x => ⟨(⟨x.1.1.val, by have := x.1.1.isLt; omega⟩,
          ⟨fieldOrder p k - 1 - x.1.2.val, by have := fieldOrder_pos (p := p) (k := k); omega⟩),
          by
            refine ⟨x.1.1.isLt, ?_, ?_⟩
            · simp only; have := x.1.2.isLt; omega
            · simp only; have := x.2; have := x.1.2.isLt; omega⟩
        left_inv := fun ij => by
          apply Subtype.ext
          have := ij.1.2.isLt
          ext <;> simp
          omega
        right_inv := fun x => by
          apply Subtype.ext
          have := x.1.2.isLt
          ext <;> simp
          omega }
  have hS : Fintype.card {ij : Fin (fieldOrder p k) × Fin (fieldOrder p k) // P ij.swap} =
      Fintype.card {ij // P ij} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.prodComm _ _) fun _ => Iff.rfl)
  have hD : Fintype.card {ij : Fin (fieldOrder p k) × Fin (fieldOrder p k) //
      IsDeletedCell p k ij.1.val ij.2.val} =
      Fintype.card {ij : Fin (fieldOrder p k) × Fin (fieldOrder p k) // P ij ∨ P ij.swap} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  rw [hD, Fintype.card_subtype_or_disjoint, hS, hT]
  · have := card_triangle (earlyCount p k)
    omega
  · intro r hrp hrq ij hr
    have h1 := hrp ij hr
    have h2 := hrq ij hr
    simp only [P, Prod.fst_swap, Prod.snd_swap] at h1 h2
    show False
    omega

end

end Construction

end B0126.LogRatio
