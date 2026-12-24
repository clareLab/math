module

public import B0102.BranchAndBound.Invariant

@[expose] public section

namespace B0102.BranchAndBound

open Finset

variable {n : ℕ} {A B : ℕ → ℕ → Bool}

theorem invariant_start (bound : ℕ) :
    Invariant n A B (Instance.ofGraphs n bound A B).start [] where
  cost := rfl
  free := rfl
  rowSet i := by simp [Instance.start, Instance.ofGraphs, Nat.testBit_two_pow_sub_one]
  colSet i := by simp [Instance.start, Instance.ofGraphs, Nat.testBit_two_pow_sub_one]
  mismatch := by
    simp only [Instance.start]
    unfold packMatrix
    rw [packStride_congr (f := fun i => mismatch A B [] (i % n) (i / n)) (g := fun _ => 0)
      (fun i _ => by simp [mismatch]), packStride_zero]
  degRow := by
    simp only [Instance.start, Instance.ofGraphs]
    refine packMatrix_congr fun x _ y _ => ?_
    rw [countBelow_eq]
    simp [freeDegree]
  degCol := by
    simp only [Instance.start, Instance.ofGraphs]
    refine packMatrix_congr fun x _ y _ => ?_
    rw [countBelow_eq]
    simp [freeDegreeCol]
  rowInd := by
    simp only [Instance.start, Instance.ofGraphs]
    exact packMatrix_congr fun x _ y _ => by simp
  colInd := by
    simp only [Instance.start, Instance.ofGraphs]
    exact packMatrix_congr fun x _ y _ => by simp

theorem bool_xor_indicator (a b : Bool) :
    ((if a then 1 else 0) ^^^ (if b then 1 else 0) : ℕ) = if a = b then 0 else 1 := by
  cases a <;> cases b <;> rfl

theorem invariant_extend (hn : n ≤ 32) (hA : ∀ x y, A x y = A y x) (hB : ∀ x y, B x y = B y x)
    (hA0 : ∀ x, A x x = false) (hB0 : ∀ y, B y y = false) (bound : ℕ) {s : State}
    {L : List (ℕ × ℕ)} (hL : Valid n L) (hs : Invariant n A B s L) {x0 y0 : ℕ} (hx0 : x0 < n)
    (hy0 : y0 < n) (hxL : x0 ∉ L.map Prod.fst) (hyL : y0 ∉ L.map Prod.snd) :
    Valid n ((x0, y0) :: L) ∧
      Invariant n A B (s.extend (Instance.ofGraphs n bound A B) x0 y0) ((x0, y0) :: L) := by
  have hlen := hL.length_le
  have hmis : ∀ x < n, ∀ y < n, mismatch A B L x y < 2 ^ 16 := fun x _ y _ => by
    have := mismatch_le (A := A) (B := B) L x y
    have : (2 : ℕ) ^ 16 = 65536 := by norm_num
    omega
  have hval : Valid n ((x0, y0) :: L) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact List.nodup_cons.2 ⟨hxL, hL.nodup_fst⟩
    · exact List.nodup_cons.2 ⟨hyL, hL.nodup_snd⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hx0
      · exact hL.lt_fst p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hy0
      · exact hL.lt_snd p hp
  have h01 : ∀ b : Bool, (if b then 1 else 0 : ℕ) < 2 ^ 16 := fun b => by
    cases b <;> norm_num
  refine ⟨hval, ?_⟩
  constructor
  · simp only [State.extend, Instance.ofGraphs]
    rw [hs.cost, hs.mismatch, field_packMatrix hmis hx0 hy0,
      pathCost_cons hA hB hA0 hB0]
  · simp only [State.extend, Instance.ofGraphs, hs.free, List.length_cons]
    omega
  · intro i
    simp only [State.extend, Nat.testBit_xor, hs.rowSet, Nat.testBit_two_pow, List.map_cons,
      List.mem_cons]
    by_cases hi : i = x0
    · subst hi
      simp [hx0, hxL]
    · have : x0 ≠ i := fun h => hi h.symm
      simp [hi, this]
  · intro i
    simp only [State.extend, Nat.testBit_xor, hs.colSet, Nat.testBit_two_pow, List.map_cons,
      List.mem_cons]
    by_cases hi : i = y0
    · subst hi
      simp [hy0, hyL]
    · have : y0 ≠ i := fun h => hi h.symm
      simp [hi, this]
  · simp only [State.extend]
    rw [getD_colA n bound A B hx0, getD_colB n bound A B hy0, hs.mismatch,
      packMatrix_bitwise n _ _ Nat.testBit_xor rfl (fun x _ => if A x x0 then 1 else 0)
        (fun _ y => if B y y0 then 1 else 0) (fun x _ y _ => h01 _) (fun x _ y _ => h01 _)
        (fun x _ y _ => by rw [bool_xor_indicator]; split_ifs <;> norm_num),
      packMatrix_add]
    refine packMatrix_congr fun x _ y _ => ?_
    rw [bool_xor_indicator]
    simp only [mismatch, List.map_cons, List.sum_cons]
    omega
  · simp only [State.extend]
    rw [getD_colA n bound A B hx0, hs.degRow,
      packMatrix_sub n (fun x _ => freeDegree A n L x) (fun x _ => if A x x0 then 1 else 0)
        (fun x _ y _ => (freeDegree_cons hx0 hxL y0 x).2)]
    exact packMatrix_congr fun x _ y _ => (freeDegree_cons hx0 hxL y0 x).1.symm
  · simp only [State.extend]
    rw [getD_colB n bound A B hy0, hs.degCol,
      packMatrix_sub n (fun _ y => freeDegreeCol B n L y) (fun _ y => if B y y0 then 1 else 0)
        (fun x _ y _ => (freeDegreeCol_cons hy0 hyL x0 y).2)]
    exact packMatrix_congr fun x _ y _ => (freeDegreeCol_cons hy0 hyL x0 y).1.symm
  · simp only [State.extend, Instance.ofGraphs]
    have e : packStride (16 * n) (fun _ => 1) n <<< (16 * x0) =
        packMatrix n fun x _ => if x = x0 then 1 else 0 := by
      rw [Nat.shiftLeft_eq, mul_comm, ← packStride_indicator 16 n x0 hx0, packMatrix_mul]
      exact packMatrix_congr fun x _ y _ => by simp
    rw [e, hs.rowInd, packMatrix_sub]
    · refine packMatrix_congr fun x _ y _ => ?_
      by_cases h : x = x0
      · subst h
        simp [hxL]
      · have hm : x ∈ ((x0, y0) :: L).map Prod.fst ↔ x ∈ L.map Prod.fst := by
          rw [List.map_cons, List.mem_cons]
          exact ⟨fun h' => h'.resolve_left h, Or.inr⟩
        simp only [hm, ite_eq_right h, Nat.sub_zero]
    · intro x _ y _
      by_cases h : x = x0
      · subst h
        simp [hxL]
      · simp [h]
  · simp only [State.extend, Instance.ofGraphs]
    have e : packStride 16 (fun _ => 1) n <<< (16 * (n * y0)) =
        packMatrix n fun _ y => if y = y0 then 1 else 0 := by
      rw [Nat.shiftLeft_eq, ← mul_assoc, ← packStride_indicator (16 * n) n y0 hy0,
        packMatrix_mul]
      exact packMatrix_congr fun x _ y _ => by simp
    rw [e, hs.colInd, packMatrix_sub]
    · refine packMatrix_congr fun x _ y _ => ?_
      by_cases h : y = y0
      · subst h
        simp [hyL]
      · have hm : y ∈ ((x0, y0) :: L).map Prod.snd ↔ y ∈ L.map Prod.snd := by
          rw [List.map_cons, List.mem_cons]
          exact ⟨fun h' => h'.resolve_left h, Or.inr⟩
        simp only [hm, ite_eq_right h, Nat.sub_zero]
    · intro x _ y _
      by_cases h : y = y0
      · subst h
        simp [hyL]
      · simp [h]

end B0102.BranchAndBound
