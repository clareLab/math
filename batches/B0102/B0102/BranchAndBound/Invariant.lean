module

public import B0102.BranchAndBound.Packing
public import B0102.BranchAndBound.Cost

@[expose] public section

namespace B0102.BranchAndBound

open Finset

variable {n : ℕ} {A B : ℕ → ℕ → Bool}

structure Invariant (n : ℕ) (A B : ℕ → ℕ → Bool) (s : State) (L : List (ℕ × ℕ)) : Prop where
  cost : s.cost = pathCost A B L
  free : s.free = n - L.length
  rowSet : ∀ i, s.rowSet.testBit i = (decide (i < n) && decide (i ∉ L.map Prod.fst))
  colSet : ∀ i, s.colSet.testBit i = (decide (i < n) && decide (i ∉ L.map Prod.snd))
  mismatch : s.mismatch = packMatrix n fun x y => mismatch A B L x y
  degRow : s.degRow = packMatrix n fun x _ => freeDegree A n L x
  degCol : s.degCol = packMatrix n fun _ y => freeDegreeCol B n L y
  rowInd : s.rowInd = packMatrix n fun x _ => if x ∈ L.map Prod.fst then 0 else 1
  colInd : s.colInd = packMatrix n fun _ y => if y ∈ L.map Prod.snd then 0 else 1

theorem countBelow_eq (p : ℕ → Bool) (k : ℕ) :
    countBelow p k = ∑ i : Fin k, if p i = true then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if p i = true then 1 else 0) k]
  induction k with
  | zero => rfl
  | succ k ih => rw [countBelow, ih, sum_range_succ]

theorem mismatch_le (L : List (ℕ × ℕ)) (x y : ℕ) : mismatch A B L x y ≤ L.length := by
  unfold mismatch
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split_ifs <;> omega

theorem freeDegree_le (L : List (ℕ × ℕ)) (x : ℕ) : freeDegree A n L x ≤ n := by
  unfold freeDegree
  calc (∑ x' : Fin n, if A x x' = true ∧ (x' : ℕ) ∉ L.map Prod.fst then 1 else 0)
      ≤ ∑ _x' : Fin n, 1 := sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = n := by simp

theorem freeDegreeCol_le (L : List (ℕ × ℕ)) (y : ℕ) : freeDegreeCol B n L y ≤ n := by
  unfold freeDegreeCol
  calc (∑ y' : Fin n, if B y y' = true ∧ (y' : ℕ) ∉ L.map Prod.snd then 1 else 0)
      ≤ ∑ _y' : Fin n, 1 := sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = n := by simp

theorem Valid.length_le {L : List (ℕ × ℕ)} (hL : Valid n L) : L.length ≤ n := by
  have h1 : (L.map Prod.fst).toFinset ⊆ range n := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact mem_range.2 (hL.lt_fst p hp)
  have h2 := card_le_card h1
  rw [card_range, List.toFinset_card_of_nodup hL.nodup_fst, List.length_map] at h2
  exact h2

theorem packStride_indicator (s k j : ℕ) (hj : j < k) :
    packStride s (fun i => if i = j then 1 else 0) k = 2 ^ (s * j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [packStride_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · rw [ih h, ite_eq_right (by omega)]
      simp
    · subst h
      rw [packStride_congr (f := fun i => if i = j then 1 else 0) (g := fun _ => 0)
        (fun i hi => ite_eq_right (by omega)), packStride_zero]
      simp

theorem getD_colA (n bound : ℕ) (adjA adjB : ℕ → ℕ → Bool) {x0 : ℕ} (hx : x0 < n) :
    (Instance.ofGraphs n bound adjA adjB).colA.getD x0 0 =
      packMatrix n fun x _ => if adjA x x0 then 1 else 0 := by
  simp [Instance.ofGraphs, List.getD_eq_getElem?_getD, hx]

theorem getD_colB (n bound : ℕ) (adjA adjB : ℕ → ℕ → Bool) {y0 : ℕ} (hy : y0 < n) :
    (Instance.ofGraphs n bound adjA adjB).colB.getD y0 0 =
      packMatrix n fun _ y => if adjB y y0 then 1 else 0 := by
  simp [Instance.ofGraphs, List.getD_eq_getElem?_getD, hy]

theorem packMatrix_add (n : ℕ) (F G : ℕ → ℕ → ℕ) :
    packMatrix n F + packMatrix n G = packMatrix n fun x y => F x y + G x y :=
  (packStride_add _ _ _ _).symm

theorem packMatrix_sub (n : ℕ) (F G : ℕ → ℕ → ℕ) (h : ∀ x < n, ∀ y < n, G x y ≤ F x y) :
    packMatrix n F - packMatrix n G = packMatrix n fun x y => F x y - G x y := by
  unfold packMatrix
  rw [packStride_sub]
  intro i hi
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · simp at hi
    · exact h0
  exact h _ (Nat.mod_lt _ hn) _ (Nat.div_lt_of_lt_mul hi)

theorem packMatrix_mul_left (n c : ℕ) (F : ℕ → ℕ → ℕ) :
    c * packMatrix n F = packMatrix n fun x y => c * F x y :=
  (packStride_mul_left _ _ _ _).symm

theorem packMatrix_bitwise (n : ℕ) (op : ℕ → ℕ → ℕ) (bop : Bool → Bool → Bool)
    (hop : ∀ x y i, (op x y).testBit i = bop (x.testBit i) (y.testBit i))
    (hff : bop false false = false) (F G : ℕ → ℕ → ℕ)
    (hF : ∀ x < n, ∀ y < n, F x y < 2 ^ 16) (hG : ∀ x < n, ∀ y < n, G x y < 2 ^ 16)
    (hFG : ∀ x < n, ∀ y < n, op (F x y) (G x y) < 2 ^ 16) :
    op (packMatrix n F) (packMatrix n G) = packMatrix n fun x y => op (F x y) (G x y) := by
  unfold packMatrix
  have hn : ∀ i < n * n, i % n < n ∧ i / n < n := by
    intro i hi
    have h0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · simp at hi
      · exact h0
    exact ⟨Nat.mod_lt _ h0, Nat.div_lt_of_lt_mul hi⟩
  rw [← packStride_bitwise 16 (by norm_num) op bop hop hff]
  · exact fun i hi => hF _ (hn i hi).1 _ (hn i hi).2
  · exact fun i hi => hG _ (hn i hi).1 _ (hn i hi).2
  · exact fun i hi => hFG _ (hn i hi).1 _ (hn i hi).2

theorem testBit_packMatrix {F : ℕ → ℕ → ℕ} (hF : ∀ x < n, ∀ y < n, F x y < 2 ^ 16)
    {x y j : ℕ} (hx : x < n) (hy : y < n) (hj : j < 16) :
    (packMatrix n F).testBit (16 * (x + n * y) + j) = (F x y).testBit j := by
  unfold packMatrix
  rw [testBit_packStride 16 _ _ _ _ (index_lt hx hy) hj, mod_of_index hx, div_of_index hx]
  intro i hi
  have h0 : 0 < n := by omega
  exact hF _ (Nat.mod_lt _ h0) _ (Nat.div_lt_of_lt_mul hi)

theorem pathCost_cons (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    (hA0 : ∀ x, A x x = false) (hB0 : ∀ y, B y y = false) (L : List (ℕ × ℕ)) (x0 y0 : ℕ) :
    pathCost A B ((x0, y0) :: L) = pathCost A B L + 2 * mismatch A B L x0 y0 := by
  have hm : ∀ x y, mismatch A B ((x0, y0) :: L) x y =
      (if A x x0 = B y y0 then 0 else 1) + mismatch A B L x y := by
    intro x y
    simp [mismatch]
  unfold pathCost
  rw [List.map_cons, List.sum_cons]
  dsimp only
  rw [hm, hA0, hB0, ite_eq_left rfl, Nat.zero_add]
  have e : (L.map fun p => mismatch A B ((x0, y0) :: L) p.1 p.2) =
      L.map fun p => (if A x0 p.1 = B y0 p.2 then 0 else 1) + mismatch A B L p.1 p.2 := by
    refine List.map_congr_left fun p _ => ?_
    rw [hm, hA p.1 x0, hB p.2 y0]
  rw [e, List.sum_map_add]
  unfold mismatch
  omega

theorem freeDegree_cons {L : List (ℕ × ℕ)} {x0 : ℕ} (hx0 : x0 < n)
    (hnot : x0 ∉ L.map Prod.fst) (y0 x : ℕ) :
    freeDegree A n ((x0, y0) :: L) x = freeDegree A n L x - (if A x x0 then 1 else 0) ∧
      (if A x x0 then 1 else 0) ≤ freeDegree A n L x := by
  have e : freeDegree A n L x = freeDegree A n ((x0, y0) :: L) x + if A x x0 then 1 else 0 := by
    unfold freeDegree
    have h1 : ∀ x' : Fin n, (if A x x' = true ∧ (x' : ℕ) ∉ L.map Prod.fst then 1 else 0) =
        (if A x x' = true ∧ (x' : ℕ) ∉ ((x0, y0) :: L).map Prod.fst then 1 else 0) +
          if x' = ⟨x0, hx0⟩ then (if A x x0 then 1 else 0) else 0 := by
      intro x'
      by_cases hx' : x' = ⟨x0, hx0⟩
      · subst hx'
        by_cases hA : A x x0 = true <;> simp [hA, hnot]
      · have hne : (x' : ℕ) ≠ x0 := fun h => hx' (Fin.ext h)
        have hm : ((x' : ℕ) ∈ ((x0, y0) :: L).map Prod.fst) ↔ ((x' : ℕ) ∈ L.map Prod.fst) := by
          simp [hne]
        rw [ite_eq_right hx', Nat.add_zero]
        simp only [hm]
    rw [sum_congr rfl fun x' _ => h1 x', sum_add_distrib, sum_ite_eq']
    simp
  constructor <;> omega

theorem freeDegreeCol_cons {L : List (ℕ × ℕ)} {y0 : ℕ} (hy0 : y0 < n)
    (hnot : y0 ∉ L.map Prod.snd) (x0 y : ℕ) :
    freeDegreeCol B n ((x0, y0) :: L) y = freeDegreeCol B n L y - (if B y y0 then 1 else 0) ∧
      (if B y y0 then 1 else 0) ≤ freeDegreeCol B n L y := by
  have e : freeDegreeCol B n L y =
      freeDegreeCol B n ((x0, y0) :: L) y + if B y y0 then 1 else 0 := by
    unfold freeDegreeCol
    have h1 : ∀ y' : Fin n, (if B y y' = true ∧ (y' : ℕ) ∉ L.map Prod.snd then 1 else 0) =
        (if B y y' = true ∧ (y' : ℕ) ∉ ((x0, y0) :: L).map Prod.snd then 1 else 0) +
          if y' = ⟨y0, hy0⟩ then (if B y y0 then 1 else 0) else 0 := by
      intro y'
      by_cases hy' : y' = ⟨y0, hy0⟩
      · subst hy'
        by_cases hB : B y y0 = true <;> simp [hB, hnot]
      · have hne : (y' : ℕ) ≠ y0 := fun h => hy' (Fin.ext h)
        have hm : ((y' : ℕ) ∈ ((x0, y0) :: L).map Prod.snd) ↔ ((y' : ℕ) ∈ L.map Prod.snd) := by
          simp [hne]
        rw [ite_eq_right hy', Nat.add_zero]
        simp only [hm]
    rw [sum_congr rfl fun y' _ => h1 y', sum_add_distrib, sum_ite_eq']
    simp
  constructor <;> omega

end B0102.BranchAndBound
