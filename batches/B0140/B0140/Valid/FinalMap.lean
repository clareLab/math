module

public import B0047.Bits
public import B0140.Valid.FinalData
public import B0140.Valid.Cells
public import B0140.Statements.Main

@[expose] public section

namespace B0140

open B0047

def finalWeightNat : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 1
  | _ => 2

def finalWeight (j : Fin 9) : ℕ := finalWeightNat j

def finalOutput (q : Fin 5) (z : Fin 9 → Bool) (r : Fin 20) : Bool :=
  (finalCode (512 * q.val + enc z)).testBit r

theorem finalCode_edge : allBelow (fun q => allBelow (fun x => allBelow (fun j =>
    decide (wsum (fun _ => 1) (finalCode (512 * q + x) ^^^ finalCode (512 * q + (x ^^^ 2 ^ j))) 20 ≤
      finalWeightNat j)) 9) 512) 5 = true := by
  decide +kernel

theorem finalCode_across : allBelow (fun x => allBelow (fun q => allBelow (fun q' =>
    decide (wsum (fun _ => 1) (finalCode (512 * (4 * q) + x) ^^^ finalCode (512 * (q' + 1) + x))
      20 ≤ 1)) 3) 2) 512 = true := by
  decide +kernel

theorem hammingDistance_finalOutput (q q' : Fin 5) (z z' : Fin 9 → Bool) :
    hammingDistance (finalOutput q z) (finalOutput q' z') =
      wsum (fun _ => 1)
        (finalCode (512 * q.val + enc z) ^^^ finalCode (512 * q'.val + enc z')) 20 := by
  rw [← sum_fin_testBit]
  simp only [hammingDistance, finalOutput, one_mul]
  rfl

theorem testBit_enc_ge {l : ℕ} (x : Fin l → Bool) {i : ℕ} (hi : l ≤ i) :
    (enc x).testBit i = false := by
  rw [enc, testBit_bits]
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
  exact Or.inl hi

def mixBits (z z' : Fin 9 → Bool) (m : ℕ) (c : Fin 9) : Bool := if c.val < m then z' c else z c

theorem enc_mixBits_succ (z z' : Fin 9 → Bool) {m : ℕ} (hm : m < 9) (hne : z ⟨m, hm⟩ ≠ z' ⟨m, hm⟩) :
    enc (mixBits z z' (m + 1)) = enc (mixBits z z' m) ^^^ 2 ^ m := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hi : i < 9
  · have e1 := testBit_enc (mixBits z z' (m + 1)) ⟨i, hi⟩
    have e2 := testBit_enc (mixBits z z' m) ⟨i, hi⟩
    simp only at e1 e2
    rw [e1, e2]
    simp only [mixBits]
    by_cases him : i = m
    · subst him
      simp only [Nat.lt_add_one, lt_irrefl, ite_true, ite_false, decide_true]
      revert hne
      cases z ⟨i, hi⟩ <;> cases z' ⟨i, hi⟩ <;> simp
    · rw [decide_eq_false (by omega), Bool.xor_false]
      by_cases h1 : i < m
      · rw [ite_eq_left (by omega), ite_eq_left h1]
      · rw [ite_eq_right (by omega), ite_eq_right h1]
  · rw [testBit_enc_ge _ (by omega), testBit_enc_ge _ (by omega),
      decide_eq_false (by omega), Bool.xor_false]

theorem mixBits_succ_of_eq (z z' : Fin 9 → Bool) {m : ℕ} (hm : m < 9)
    (heq : z ⟨m, hm⟩ = z' ⟨m, hm⟩) : mixBits z z' (m + 1) = mixBits z z' m := by
  funext c
  simp only [mixBits]
  by_cases hc : c.val = m
  · have : c = ⟨m, hm⟩ := Fin.ext hc
    subst this
    simp [heq]
  · by_cases h1 : c.val < m
    · rw [ite_eq_left (by omega), ite_eq_left h1]
    · rw [ite_eq_right (by omega), ite_eq_right h1]

theorem enc_lt_512 (z : Fin 9 → Bool) : enc z < 512 := enc_lt z

theorem finalOutput_edge (q : Fin 5) (z z' : Fin 9 → Bool) {m : ℕ} (hm : m < 9) :
    hammingDistance (finalOutput q (mixBits z z' m)) (finalOutput q (mixBits z z' (m + 1))) ≤
      finalWeight ⟨m, hm⟩ * (if z ⟨m, hm⟩ = z' ⟨m, hm⟩ then 0 else 1) := by
  by_cases heq : z ⟨m, hm⟩ = z' ⟨m, hm⟩
  · rw [mixBits_succ_of_eq z z' hm heq]
    simp [hammingDistance]
  · rw [ite_eq_right heq, mul_one, hammingDistance_finalOutput, enc_mixBits_succ z z' hm heq]
    have h := of_allBelow (of_allBelow (of_allBelow finalCode_edge q.val q.isLt)
      (enc (mixBits z z' m)) (enc_lt_512 _)) m hm
    exact of_decide_eq_true h

def finalTerm (z z' : Fin 9 → Bool) (i : ℕ) : ℕ :=
  if h : i < 9 then finalWeight ⟨i, h⟩ * (if z ⟨i, h⟩ = z' ⟨i, h⟩ then 0 else 1) else 0

theorem finalOutput_bits (q : Fin 5) (z z' : Fin 9 → Bool) (m : ℕ) (hm : m ≤ 9) :
    hammingDistance (finalOutput q z) (finalOutput q (mixBits z z' m)) ≤
      ∑ i ∈ Finset.range m, finalTerm z z' i := by
  induction m with
  | zero =>
    have h0 : mixBits z z' 0 = z := by funext c; simp [mixBits]
    rw [h0]
    simp [hammingDistance]
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 := finalOutput_edge q z z' (m := m) (by omega)
    have h3 := hammingDistance_triangle (finalOutput q z) (finalOutput q (mixBits z z' m))
      (finalOutput q (mixBits z z' (m + 1)))
    have h4 : finalTerm z z' m = finalWeight ⟨m, by omega⟩ *
        (if z ⟨m, by omega⟩ = z' ⟨m, by omega⟩ then 0 else 1) := dite_eq_left (by omega)
    rw [Finset.sum_range_succ]
    omega

theorem mixBits_nine (z z' : Fin 9 → Bool) : mixBits z z' 9 = z' := by
  funext c
  simp [mixBits, c.isLt]

theorem finalOutput_inputs (q : Fin 5) (z z' : Fin 9 → Bool) :
    hammingDistance (finalOutput q z) (finalOutput q z') ≤
      ∑ c, finalWeight c * (if z c = z' c then 0 else 1) := by
  have h := finalOutput_bits q z z' 9 le_rfl
  rw [mixBits_nine] at h
  have e : ∑ c, finalWeight c * (if z c = z' c then 0 else 1) =
      ∑ i ∈ Finset.range 9, finalTerm z z' i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [finalTerm, c.isLt]
  rw [e]
  exact h

theorem finalOutput_across (z : Fin 9 → Bool) (q q' : Fin 5) (hq : q = 0 ∨ q = 4)
    (hq' : ¬ (q' = 0 ∨ q' = 4)) : hammingDistance (finalOutput q z) (finalOutput q' z) ≤ 1 := by
  rw [hammingDistance_finalOutput]
  have hx := enc_lt_512 z
  obtain ⟨i, hi, hqv⟩ : ∃ i < 2, q.val = 4 * i := by
    rcases hq with rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
  obtain ⟨i', hi', hq'v⟩ : ∃ i' < 3, q'.val = i' + 1 := by
    refine ⟨q'.val - 1, ?_, ?_⟩
    · have := q'.isLt
      have : q'.val ≠ 4 := fun h => hq' (Or.inr (Fin.ext h))
      omega
    · have : q'.val ≠ 0 := fun h => hq' (Or.inl (Fin.ext h))
      omega
  rw [hqv, hq'v]
  have h := of_allBelow (of_allBelow (of_allBelow finalCode_across (enc z) hx) i hi) i' hi'
  exact of_decide_eq_true h

theorem finalOutput_states (z : Fin 9 → Bool) (q q' : Fin 5) :
    hammingDistance (finalOutput q z) (finalOutput q' z) ≤ bipartiteDistance q q' := by
  unfold bipartiteDistance
  by_cases hqq : q = q'
  · subst hqq
    simp [hammingDistance]
  rw [ite_eq_right hqq]
  by_cases hq : q = 0 ∨ q = 4 <;> by_cases hq' : q' = 0 ∨ q' = 4
  · rw [ite_eq_left (iff_of_true hq hq')]
    have h1 := finalOutput_across z q 1 hq (by decide)
    have h2 := finalOutput_across z q' 1 hq' (by decide)
    have h3 := hammingDistance_triangle (finalOutput q z) (finalOutput 1 z) (finalOutput q' z)
    rw [hammingDistance_comm (finalOutput 1 z) (finalOutput q' z)] at h3
    omega
  · rw [ite_eq_right (by tauto)]
    exact finalOutput_across z q q' hq hq'
  · rw [ite_eq_right (by tauto), hammingDistance_comm]
    exact finalOutput_across z q' q hq' hq
  · rw [ite_eq_left (iff_of_false hq hq')]
    have h1 := finalOutput_across z 0 q (by decide) hq
    have h2 := finalOutput_across z 0 q' (by decide) hq'
    have h3 := hammingDistance_triangle (finalOutput q z) (finalOutput 0 z) (finalOutput q' z)
    rw [hammingDistance_comm (finalOutput q z) (finalOutput 0 z)] at h3
    omega

theorem finalOutput_contraction (q q' : Fin 5) (z z' : Fin 9 → Bool) :
    hammingDistance (finalOutput q z) (finalOutput q' z') ≤
      bipartiteDistance q q' + ∑ c, finalWeight c * (if z c = z' c then 0 else 1) := by
  have h1 := finalOutput_inputs q z z'
  have h2 := finalOutput_states z' q q'
  have h3 := hammingDistance_triangle (finalOutput q z) (finalOutput q z') (finalOutput q' z')
  omega

end B0140
