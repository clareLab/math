module

public import B0178.Representation.PrismPlanes
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace B0178

open PrismPoint

variable {N l : ℕ} {K : Type} [Field K] {t : PrismParam N → K}
  {x y z : PrismPoint N l}

def RepresentsLine (t : PrismParam N → K) (D : PrismLine N l) (i : PrismPlane N l)
    (w : Fin 3 → K) : Prop :=
  ∀ x, D.Mem x → InPlane prismPlane i x ∧ prismColumn t x ⬝ᵥ w = 0

theorem IsPrismAssignment.represents_vertex (ht : IsPrismAssignment l t)
    (c : Fin 2) (j : Fin (prismSize N)) :
    ∃ w : Fin 3 → K, w ≠ 0 ∧ RepresentsLine t (.vertex c j : PrismLine N l) none w := by
  let a := prismValue (l := l) (xVertex c j) t
  let b := if j.val % 2 = 0 then prismValue (l := l) (edge c j) t
    else prismValue (l := l) (edge c (prismPrev j)) t
  refine ⟨![1, -a, -b], fun h => one_ne_zero (congrFun h 0), ?_⟩
  have he := ht.vertex_eq c j
  have hp := parity_prismPrev j
  have hx := onPencil_xVertex (l := l) c j
  intro u hu
  rw [PrismLine.Mem] at hu
  rcases hu with rfl | rfl | rfl
  · refine ⟨Or.inl (prismPlane_none_iff.mpr hx.1), ?_⟩
    rw [prismColumn_X t hx]
    simp [dotProduct, Fin.sum_univ_succ, a]
  · refine ⟨Or.inr rfl, ?_⟩
    by_cases hj : j.val % 2 = 0
    · have h' : (prismPrev j).val % 2 ≠ 0 := by omega
      simp [prismColumn, dotProduct, Fin.sum_univ_succ, b, a, he, hj, h']
      abel
    · have h' : (prismPrev j).val % 2 = 0 := by omega
      simp [prismColumn, dotProduct, Fin.sum_univ_succ, b, h', hj]
  · refine ⟨Or.inr rfl, ?_⟩
    by_cases hj : j.val % 2 = 0
    · simp [prismColumn, dotProduct, Fin.sum_univ_succ, b, hj]
    · simp [prismColumn, dotProduct, Fin.sum_univ_succ, b, a, he, hj]
      abel

theorem IsPrismAssignment.represents_line (ht : IsPrismAssignment l t) (D : PrismLine N l) :
    ∃ (i : PrismPlane N l) (w : Fin 3 → K), w ≠ 0 ∧ RepresentsLine t D i w := by
  cases D with
  | X =>
    refine ⟨none, ![0, 0, 1], fun h => one_ne_zero (congrFun h 2), fun x hx => ?_⟩
    have h := prismPlane_none_iff.mpr hx
    exact ⟨Or.inl h, by simp [dotProduct, Fin.sum_univ_succ, prismColumn_last, h]⟩
  | Y =>
    refine ⟨none, ![0, 1, 0], fun h => one_ne_zero (congrFun h 1), fun x hx => ?_⟩
    by_cases h : x = P
    · subst x
      exact ⟨Or.inl rfl, by simp [dotProduct, Fin.sum_univ_succ, prismColumn]⟩
    exact ⟨Or.inr (prismPlane_main_iff.mpr (Or.inl ⟨hx, h⟩)),
      by rw [prismColumn_Y t ⟨hx, h⟩]; simp [dotProduct, Fin.sum_univ_succ]⟩
  | Z =>
    refine ⟨none, ![0, 1, -1], fun h => one_ne_zero (congrFun h 1), fun x hx => ?_⟩
    by_cases h : x = P
    · subst x
      exact ⟨Or.inl rfl, by simp [dotProduct, Fin.sum_univ_succ, prismColumn]⟩
    exact ⟨Or.inr (prismPlane_main_iff.mpr (Or.inr ⟨hx, h⟩)),
      by rw [prismColumn_Z t ⟨hx, h⟩]; simp [dotProduct, Fin.sum_univ_succ]⟩
  | AB =>
    refine ⟨none, ![1, 0, 0], fun h => one_ne_zero (congrFun h 0), fun x hx => ?_⟩
    cases x <;> simp_all [PrismLine.Mem, InPlane, prismPlane, prismColumn, dotProduct,
      Fin.sum_univ_succ, prismValue, prismAssignment, prismFlow]
  | vertex c j => exact ⟨none, ht.represents_vertex c j⟩
  | transfer c =>
    let b := prismValue (l := l) (base c) t
    refine ⟨none, ![1, -b, b], fun h => one_ne_zero (congrFun h 0), fun x hx => ?_⟩
    have h : b + prismValue (l := l) (edge c (prismZero N)) t = 0 :=
      prismFlow_transfer (l := l) t 1 c
    rw [add_comm] at h
    rw [PrismLine.Mem] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp [InPlane, prismPlane, prismColumn, dotProduct, Fin.sum_univ_succ, b,
        show (prismZero N).val = 0 from rfl, eq_neg_of_add_eq_zero_left h]
  | gateU q k =>
    refine ⟨some (q, k), ![1, 0, 0], fun h => one_ne_zero (congrFun h 0), fun x hx => ?_⟩
    rw [PrismLine.Mem] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [InPlane, prismPlane, prismColumn, dotProduct, Fin.sum_univ_succ,
        prismValue, prismAssignment, prismFlow]
  | gateV q k =>
    refine ⟨some (q, k), ![0, 1, 0], fun h => one_ne_zero (congrFun h 1), fun x hx => ?_⟩
    rw [PrismLine.Mem] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [InPlane, prismPlane, prismColumn, dotProduct, Fin.sum_univ_succ]
  | gate1 q k =>
    refine ⟨some (q, k), ![1, -1, 1], fun h => one_ne_zero (congrFun h 0), fun x hx => ?_⟩
    rw [PrismLine.Mem] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp [InPlane, prismPlane, prismColumn, dotProduct, Fin.sum_univ_succ,
        prismValue, prismAssignment, prismFlow]
  | gateX q k =>
    let a := prismValue (chainIn₁ q k) t
    refine ⟨some (q, k), ![1, -a, 1], fun h => one_ne_zero (congrFun h 0), fun x hx => ?_⟩
    rw [PrismLine.Mem] at hx
    rcases hx with rfl | rfl | rfl
    · simp [InPlane, prismPlane, prismColumn, dotProduct, Fin.sum_univ_succ, a,
        (ht.chain_values q k).1]
    · simp [InPlane, prismPlane, prismColumn, dotProduct, Fin.sum_univ_succ]
    · have h := onPencil_of_isLinePoint (isLinePoint_chainIn₁ q k) (by simp)
      refine ⟨Or.inl (prismPlane_none_iff.mpr h.1), ?_⟩
      rw [prismColumn_X t h]
      simp [dotProduct, Fin.sum_univ_succ, a]
  | gateY q k =>
    let b := prismValue (chainIn₂ q k) t
    refine ⟨some (q, k), ![1, -b, b], fun h => one_ne_zero (congrFun h 0), fun x hx => ?_⟩
    rw [PrismLine.Mem] at hx
    rcases hx with rfl | rfl | rfl
    · simp [InPlane, prismPlane, prismColumn, dotProduct, Fin.sum_univ_succ]
    · simp [InPlane, prismPlane, prismColumn, dotProduct, Fin.sum_univ_succ, b]
    · have h := onPencil_of_isLinePoint (isLinePoint_chainIn₂ q k) (by simp)
      refine ⟨Or.inl (prismPlane_none_iff.mpr h.1), ?_⟩
      rw [prismColumn_X t h]
      simp [dotProduct, Fin.sum_univ_succ, b]
  | gateZ q k =>
    let b := prismValue (chainIn₂ q k) t
    let d := prismValue (chainOut q k) t
    refine ⟨some (q, k), ![1, -d, b], fun h => one_ne_zero (congrFun h 0), fun x hx => ?_⟩
    rw [PrismLine.Mem] at hx
    rcases hx with rfl | rfl | rfl
    · obtain ⟨ha, -, -, -, he⟩ := ht.chain_values q k
      simp [InPlane, prismPlane, prismColumn, dotProduct, Fin.sum_univ_succ, b, d, he, ha]
    · simp [InPlane, prismPlane, prismColumn, dotProduct, Fin.sum_univ_succ, b]
    · have h := onPencil_of_isLinePoint (isLinePoint_chainOut q k) (by simp)
      refine ⟨Or.inl (prismPlane_none_iff.mpr h.1), ?_⟩
      rw [prismColumn_X t h]
      simp [dotProduct, Fin.sum_univ_succ, d]

theorem IsPrismAssignment.collinear (ht : IsPrismAssignment l t)
    (h : AreCollinear (prismLines N l) x y z) :
    detThree (prismColumn t x) (prismColumn t y) (prismColumn t z) = 0 ∧
      ∃ i, InPlane prismPlane i x ∧ InPlane prismPlane i y ∧ InPlane prismPlane i z := by
  obtain ⟨_, ⟨D, rfl⟩, hx, hy, hz⟩ := h
  obtain ⟨i, w, hw, he⟩ := ht.represents_line D
  refine ⟨?_, i, (he _ hx).1, (he _ hy).1, (he _ hz).1⟩
  unfold detThree
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨w, hw, ?_⟩
  funext j
  fin_cases j
  · exact (he _ hx).2
  · exact (he _ hy).2
  · exact (he _ hz).2

end B0178
