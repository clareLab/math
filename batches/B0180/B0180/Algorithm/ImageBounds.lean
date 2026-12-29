module

public import B0180.Algorithm.ImageLoad
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d : ℕ}

theorem abs_cellLower_le {F : Finset (Fin d)} {K : Finset (Fin d × ℤ)} {lo hi : Fin d → ℤ}
    {V : ℤ} (hK : ∀ κ ∈ K, |κ.2| ≤ V) (z : Fin d → ℤ) (t : Fin d) (hl : |lo t| ≤ V) :
    |cellLower F K lo hi z t| ≤ V := by
  rcases mem_insert.1 (cellLower_mem (F := F) (K := K) (lo := lo) (hi := hi) z t) with h | h
  · rw [h]
    exact hl
  · exact hK _ (mem_cutValues.1 h).1

theorem abs_upperCut_le {F : Finset (Fin d)} {K : Finset (Fin d × ℤ)} {lo hi : Fin d → ℤ}
    {V : ℤ} (hK : ∀ κ ∈ K, |κ.2| ≤ V) (z : Fin d → ℤ) (t : Fin d) (hh : |hi t| ≤ V) :
    |upperCut F K lo hi z t| ≤ V + 1 := by
  have hm := min'_mem (insert (hi t + 1) ((cutValues F K lo hi t).filter fun v => z t < v))
    (insert_nonempty _ _)
  change upperCut F K lo hi z t ∈ _ at hm
  rcases mem_insert.1 hm with h | h
  · rw [h]
    exact (abs_add_le _ _).trans (by simp only [abs_one]; linarith)
  · have := hK _ (mem_cutValues.1 (mem_filter.1 h).1).1
    linarith

theorem recordCuts_bound {rec : ℕ → Fin d × ℤ × ℤ} {len : ℕ} {W : ℤ}
    (h : ∀ u < len, |(rec u).2.1| ≤ W ∧ |(rec u).2.2| ≤ W) :
    ∀ κ ∈ recordCuts rec len, |κ.2| ≤ W := by
  intro κ hκ
  simp only [recordCuts, mem_biUnion, mem_range, cutPair, mem_insert, mem_singleton] at hκ
  obtain ⟨u, hu, rfl | rfl⟩ := hκ
  · exact (h u hu).1
  · exact (h u hu).2

theorem tile_bounds {Pv : Finset (Fin d)} {cl : ℕ} {lo up z : Fin d → ℤ} {p : Fin d} {tc : ℤ}
    {V W : ℤ} (hcl : 1 ≤ cl) (hclW : (cl : ℤ) ≤ W) (htc : |tc| ≤ W) (hWV : 2 * W ≤ V)
    (hb : ∀ t, |lo t| ≤ V ∧ |up t| ≤ V + 1 ∧ |z t| ≤ W) (t : Fin d) :
    |Function.update (tileLo Pv cl lo z) p 0 t| ≤ V + 2 ∧
      |Function.update (tileHi Pv cl lo up z) p tc t| ≤ V + 2 := by
  obtain ⟨hl, hu, hz⟩ := hb t
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  obtain ⟨c1, c2⟩ := abs_le.1 htc
  have hc : (0 : ℤ) < cl := by omega
  have key : (tileShift Pv cl lo z t = 0) ∨
      (z t - cl < lo t + tileShift Pv cl lo z t * cl ∧
        lo t + tileShift Pv cl lo z t * cl ≤ z t) := by
    unfold tileShift
    split_ifs
    · exact Or.inl rfl
    · right
      have a1 := Int.ediv_mul_le (z t - lo t) hc.ne'
      have a2 := Int.lt_ediv_add_one_mul_self (z t - lo t) hc
      constructor <;> nlinarith
  by_cases hp : t = p
  · subst hp
    simp only [Function.update_self, abs_zero]
    constructor <;> linarith
  · rw [Function.update_of_ne hp, Function.update_of_ne hp]
    unfold tileLo tileHi
    rcases key with h0 | ⟨k1, k2⟩
    · rw [h0, zero_mul, add_zero]
      constructor
      · linarith
      · refine abs_le.2 ⟨?_, (min_le_left _ _).trans (by linarith)⟩
        exact le_min (by linarith) (by linarith)
    · constructor
      · exact abs_le.2 ⟨by linarith, by linarith⟩
      · refine abs_le.2 ⟨?_, (min_le_left _ _).trans (by linarith)⟩
        exact le_min (by linarith) (by linarith)

variable [NeZero d]

theorem tileLo_eq (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (lo z : Fin d → ℤ) :
    Function.update (tileLo (Piv Λ (i + 1)) (cl Λ i) lo z) (pv (cv Λ) i) 0 =
      tileLower Λ i lo z := by
  unfold tileLower tileLo
  congr 1
  funext t
  unfold tileShift tileIndex
  by_cases ht : t ∈ Piv Λ (i + 1)
  · rw [ite_eq_left ht, ite_eq_right (fun h => (mem_compl.1 h) ht)]
  · rw [ite_eq_right ht, ite_eq_left (mem_compl.2 ht)]

theorem tileHi_eq (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (lo up z : Fin d → ℤ) :
    Function.update (tileHi (Piv Λ (i + 1)) (cl Λ i) lo up z) (pv (cv Λ) i)
      ((tau i * cl Λ i : ℕ) : ℤ) = tileUpper Λ i lo (fun t => up t - 1) z := by
  unfold tileUpper tileHi
  congr 1
  funext t
  unfold tileShift tileIndex
  by_cases ht : t ∈ Piv Λ (i + 1)
  · rw [ite_eq_left ht, ite_eq_right (fun h => (mem_compl.1 h) ht)]
  · rw [ite_eq_right ht, ite_eq_left (mem_compl.2 ht)]

theorem repMap_eq_wrapValue (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) (lo up : Fin d → ℤ)
    (a : Fin d) (z : Fin d → ℤ) :
    repMap Λ i lo (fun t => up t - 1) a z =
      wrapValue (Piv Λ i) lo up (redS Λ i (z + Pi.single a 1)) := by
  rw [wrapValue_eq]
  rfl

end B0180.Ram
