module

public import B0144.CycleCertificate
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Permutation

@[expose] public section

open Finset

namespace B0144

open Statements

def edgeAdjacency (E : List (ℕ × ℕ)) (a b : Fin 7) : Bool :=
  E.any fun e => (e.1 == a.val && e.2 == b.val) || (e.1 == b.val && e.2 == a.val)

theorem edgeAdjacency_comm (E : List (ℕ × ℕ)) (a b : Fin 7) :
    edgeAdjacency E a b = edgeAdjacency E b a := by
  unfold edgeAdjacency
  congr 1
  funext e
  rw [Bool.or_comm]

def edgeGraph (E : List (ℕ × ℕ)) (h : ∀ a, edgeAdjacency E a a = false) :
    SimpleGraph (Fin 7) where
  Adj a b := edgeAdjacency E a b = true
  symm := ⟨fun a b hab => by rw [edgeAdjacency_comm]; exact hab⟩
  loopless := ⟨fun a ha => by rw [h a] at ha; exact Bool.false_ne_true ha⟩

instance (E : List (ℕ × ℕ)) (h : ∀ a, edgeAdjacency E a a = false) :
    DecidableRel (edgeGraph E h).Adj :=
  fun a b => instDecidableEqBool (edgeAdjacency E a b) true

def mismatchCount (E E' : List (ℕ × ℕ)) (f : Fin 7 → Fin 7) : ℤ :=
  ∑ a : Fin 7, ∑ b : Fin 7, mismatch (edgeAdjacency E a b) (edgeAdjacency E' (f a) (f b))

def quadrupleCount (E E' : List (ℕ × ℕ)) (τ : Equiv.Perm (Fin 7)) : ℤ :=
  ∑ a : Fin 7, ∑ b : Fin 7,
    (mismatch (edgeAdjacency E a b) (edgeAdjacency E' a b) +
      mismatch (edgeAdjacency E a b) (edgeAdjacency E' a (τ b)) +
      mismatch (edgeAdjacency E a b) (edgeAdjacency E' (τ a) b) +
      mismatch (edgeAdjacency E a b) (edgeAdjacency E' (τ a) (τ b)))

theorem adjMatrix_edgeGraph (E : List (ℕ × ℕ)) (h : ∀ a, edgeAdjacency E a a = false)
    (a b : Fin 7) :
    (edgeGraph E h).adjMatrix ℝ a b = if edgeAdjacency E a b then 1 else 0 := by
  rw [SimpleGraph.adjMatrix_apply]
  exact if_congr Iff.rfl rfl rfl

theorem costPerm_edgeGraph (E E' : List (ℕ × ℕ)) (h : ∀ a, edgeAdjacency E a a = false)
    (h' : ∀ a, edgeAdjacency E' a a = false) (φ : Fin 7 ≃ Fin 7) :
    costPerm (edgeGraph E h) (edgeGraph E' h') φ = ((mismatchCount E E' φ : ℤ) : ℝ) := by
  unfold costPerm mismatchCount
  push_cast
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [adjMatrix_edgeGraph, adjMatrix_edgeGraph, abs_ite_sub_ite]

theorem getD_map_finRange (φ : Fin 7 → Fin 7) (a : Fin 7) :
    ((List.finRange 7).map φ).getD a.val 0 = φ a := by
  simp [List.getD_eq_getElem?_getD]

theorem le_mismatchCount (E E' : List (ℕ × ℕ)) (m : ℤ)
    (hm : ((List.finRange 7).permutations'.all fun l =>
      decide (m ≤ mismatchCount E E' fun a => l.getD a.val 0)) = true)
    (φ : Fin 7 ≃ Fin 7) : m ≤ mismatchCount E E' φ := by
  rw [List.all_eq_true] at hm
  have hmem : (List.finRange 7).map φ ∈ (List.finRange 7).permutations' :=
    List.mem_permutations'.mpr (Equiv.Perm.map_finRange_perm φ)
  have := of_decide_eq_true (hm _ hmem)
  simpa only [getD_map_finRange] using this

theorem le_of_example (E E' : List (ℕ × ℕ)) (h : ∀ a, edgeAdjacency E a a = false)
    (h' : ∀ a, edgeAdjacency E' a a = false) (τ : Equiv.Perm (Fin 7)) (m n : ℤ)
    (hm : ((List.finRange 7).permutations'.all fun l =>
      decide (m ≤ mismatchCount E E' fun a => l.getD a.val 0)) = true)
    (hn : quadrupleCount E E' τ = n) (hn0 : 0 < n) (c : ℝ)
    (hc : deltaEd (edgeGraph E h) (edgeGraph E' h') ≤
      c * costOT (edgeGraph E h) (edgeGraph E' h') (halfIntegralCoupling (Equiv.refl _) τ)) :
    4 * (m : ℝ) / n ≤ c := by
  have hcard : (Fintype.card (Fin 7) : ℝ) ^ 2 = 49 := by norm_num
  have hδ : (m : ℝ) / 49 ≤ deltaEd (edgeGraph E h) (edgeGraph E' h') := by
    unfold deltaEd
    rw [hcard]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine le_ciInf fun φ => ?_
    rw [costPerm_edgeGraph]
    exact_mod_cast le_mismatchCount E E' m hm φ
  have hot := card_sq_mul_costOT (edgeGraph E h) (edgeGraph E' h') (Equiv.refl _) τ
  have hsum : ∑ v, ∑ v', halfIntegralPairCost (edgeGraph E h) (edgeGraph E' h')
      (Equiv.refl _) τ v v' = (n : ℝ) / 4 := by
    rw [← hn, quadrupleCount]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun b _ => ?_
    simp only [halfIntegralPairCost, Equiv.refl_apply, adjMatrix_edgeGraph, abs_ite_sub_ite]
  rw [hcard, hsum] at hot
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hcost : costOT (edgeGraph E h) (edgeGraph E' h') (halfIntegralCoupling (Equiv.refl _) τ) =
      (n : ℝ) / 196 := by linarith
  rw [hcost] at hc
  rw [div_le_iff₀ hnr]
  nlinarith

def triangleEdges : List (ℕ × ℕ) := [(1, 6), (2, 4), (2, 5), (4, 5)]

def twoTriangleEdges : List (ℕ × ℕ) := [(1, 4), (1, 6), (2, 3), (2, 5), (3, 5), (4, 6)]

def matchingEdges : List (ℕ × ℕ) := [(1, 6), (2, 5), (3, 4)]

def threeCycle : Equiv.Perm (Fin 7) := Equiv.swap 3 5 * Equiv.swap 3 4

def fourCycle : Equiv.Perm (Fin 7) := Equiv.swap 3 6 * Equiv.swap 3 4 * Equiv.swap 3 5

theorem triangleEdges_loopless : ∀ a, edgeAdjacency triangleEdges a a = false := by
  decide +kernel

theorem twoTriangleEdges_loopless : ∀ a, edgeAdjacency twoTriangleEdges a a = false := by
  decide +kernel

theorem matchingEdges_loopless : ∀ a, edgeAdjacency matchingEdges a a = false := by
  decide +kernel

theorem mismatchCount_three : ((List.finRange 7).permutations'.all fun l =>
    decide (6 ≤ mismatchCount triangleEdges matchingEdges fun a => l.getD a.val 0)) = true := by
  decide +kernel

theorem mismatchCount_four : ((List.finRange 7).permutations'.all fun l =>
    decide (10 ≤ mismatchCount twoTriangleEdges matchingEdges fun a => l.getD a.val 0)) =
      true := by
  decide +kernel

theorem quadrupleCount_three : quadrupleCount triangleEdges matchingEdges threeCycle = 20 := by
  decide +kernel

theorem quadrupleCount_four : quadrupleCount twoTriangleEdges matchingEdges fourCycle = 32 := by
  decide +kernel

theorem sameCycle_of_moved {π : Equiv.Perm (Fin 7)}
    (h : ∀ v v' : Fin 7, π v ≠ v → π v' ≠ v' → v' = v ∨ v' = π v ∨ v' = π (π v) ∨
      v' = π (π (π v))) (v v' : Fin 7) (hv : π v ≠ v) (hv' : π v' ≠ v') : π.SameCycle v v' := by
  rcases h v v' hv hv' with rfl | rfl | rfl | rfl
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact (Equiv.Perm.SameCycle.refl _ _).apply_right
  · exact (Equiv.Perm.SameCycle.refl _ _).apply_right.apply_right
  · exact (Equiv.Perm.SameCycle.refl _ _).apply_right.apply_right.apply_right

theorem moved_of_three_le {π : Equiv.Perm (Fin 7)} {v : Fin 7}
    (h : 3 ≤ Function.minimalPeriod π v) : π v ≠ v := by
  intro hv
  have : Function.minimalPeriod π v = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hv
  omega

theorem lower_three (c : ℝ) (hc : IsBoundForSeparatedCycles 3 c) : 6 / 5 ≤ c := by
  have hπ : ∀ v : Fin 7, (⇑(threeCycle.trans (Equiv.refl (Fin 7)).symm))^[3] v = v := by
    decide +kernel
  have hmove : ∀ v v' : Fin 7, (threeCycle.trans (Equiv.refl (Fin 7)).symm) v ≠ v →
      (threeCycle.trans (Equiv.refl (Fin 7)).symm) v' ≠ v' →
      v' = v ∨ v' = (threeCycle.trans (Equiv.refl (Fin 7)).symm) v ∨
      v' = (threeCycle.trans (Equiv.refl (Fin 7)).symm)
        ((threeCycle.trans (Equiv.refl (Fin 7)).symm) v) ∨
      v' = (threeCycle.trans (Equiv.refl (Fin 7)).symm)
        ((threeCycle.trans (Equiv.refl (Fin 7)).symm)
          ((threeCycle.trans (Equiv.refl (Fin 7)).symm) v)) := by
    decide +kernel
  have hb := hc (Fin 7) (Fin 7) (edgeGraph triangleEdges triangleEdges_loopless)
    (edgeGraph matchingEdges matchingEdges_loopless) (Equiv.refl _) threeCycle
    (fun v => Function.IsPeriodicPt.minimalPeriod_le (by norm_num) (hπ v))
    (fun v v' hs hv hv' => absurd (sameCycle_of_moved hmove v v' (moved_of_three_le hv)
      (moved_of_three_le hv')) hs)
  have := le_of_example _ _ _ _ threeCycle 6 20 mismatchCount_three quadrupleCount_three
    (by norm_num) c hb
  norm_num at this
  linarith

theorem lower_four (c : ℝ) (hc : IsBoundForSeparatedCycles 4 c) : 5 / 4 ≤ c := by
  have hπ : ∀ v : Fin 7, (⇑(fourCycle.trans (Equiv.refl (Fin 7)).symm))^[4] v = v := by
    decide +kernel
  have hmove : ∀ v v' : Fin 7, (fourCycle.trans (Equiv.refl (Fin 7)).symm) v ≠ v →
      (fourCycle.trans (Equiv.refl (Fin 7)).symm) v' ≠ v' →
      v' = v ∨ v' = (fourCycle.trans (Equiv.refl (Fin 7)).symm) v ∨
      v' = (fourCycle.trans (Equiv.refl (Fin 7)).symm)
        ((fourCycle.trans (Equiv.refl (Fin 7)).symm) v) ∨
      v' = (fourCycle.trans (Equiv.refl (Fin 7)).symm)
        ((fourCycle.trans (Equiv.refl (Fin 7)).symm)
          ((fourCycle.trans (Equiv.refl (Fin 7)).symm) v)) := by
    decide +kernel
  have hb := hc (Fin 7) (Fin 7) (edgeGraph twoTriangleEdges twoTriangleEdges_loopless)
    (edgeGraph matchingEdges matchingEdges_loopless) (Equiv.refl _) fourCycle
    (fun v => Function.IsPeriodicPt.minimalPeriod_le (by norm_num) (hπ v))
    (fun v v' hs hv hv' => absurd (sameCycle_of_moved hmove v v' (moved_of_three_le hv)
      (moved_of_three_le hv')) hs)
  have := le_of_example _ _ _ _ fourCycle 10 32 mismatchCount_four quadrupleCount_four
    (by norm_num) c hb
  norm_num at this
  linarith

end B0144
