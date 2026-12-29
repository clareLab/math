module

public import B0179.Statements.Main

@[expose] public noncomputable section

namespace B0179

open B0177

namespace RankProfile

open B0177.RankProfile

variable {N : ℕ}

def binaryIndex (S : Finset (Fin N)) : ℕ := ∑ i ∈ S, 2 ^ i.val

theorem binaryIndex_lt (S : Finset (Fin N)) (k : ℕ) (h : ∀ i ∈ S, i.val < k) :
    binaryIndex S < 2 ^ k := by
  have he : binaryIndex S = ∑ i ∈ S.image Fin.val, 2 ^ i :=
    (Finset.sum_image (f := fun i => 2 ^ i) (Fin.val_injective.injOn)).symm
  have hh : S.image Fin.val ⊆ Finset.range k := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (h j hj)
  have hu (m : ℕ) : (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  rw [he]
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset hh) ?_
  exact Nat.lt_of_succ_le (hu k).le

theorem binaryIndex_lt_of_mem_max {S T : Finset (Fin N)} (i : Fin N) (hi : i ∈ T)
    (hs : ∀ j ∈ S, j < i) : binaryIndex S < binaryIndex T :=
  lt_of_lt_of_le (binaryIndex_lt S i.val hs)
    (Finset.single_le_sum (f := fun j : Fin N => 2 ^ j.val) (fun _ _ => Nat.zero_le _) hi)

theorem binaryIndex_injective : Function.Injective (binaryIndex (N := N)) := by
  intro S T he
  have ha : binaryIndex (S \ T) + binaryIndex (S ∩ T) = binaryIndex S := by
    rw [← show S \ (S ∩ T) = S \ T by ext; simp]
    exact Finset.sum_sdiff Finset.inter_subset_left
  have hb : binaryIndex (T \ S) + binaryIndex (S ∩ T) = binaryIndex T := by
    rw [← show T \ (S ∩ T) = T \ S by ext; simp]
    exact Finset.sum_sdiff Finset.inter_subset_right
  have hd : binaryIndex (S \ T) = binaryIndex (T \ S) := by omega
  by_contra hn
  have h : ((S \ T) ∪ (T \ S)).Nonempty := by
    by_contra! h
    apply hn
    ext i
    have := Finset.eq_empty_iff_forall_notMem.mp h i
    simp at this
    tauto
  let i := _root_.Finset.max' _ h
  have hl (j) (hj : j ∈ (S \ T) ∪ (T \ S)) : j ≤ i := Finset.le_max' _ _ hj
  have hm : i ∈ (S \ T) ∪ (T \ S) := Finset.max'_mem _ h
  rcases Finset.mem_union.mp hm with hi | hi
  · apply hd.le.not_gt
    exact binaryIndex_lt_of_mem_max i hi fun j hj =>
      lt_of_le_of_ne (hl j (Finset.mem_union_right _ hj)) fun heq =>
        (Finset.mem_sdiff.mp hi).2 (heq ▸ (Finset.mem_sdiff.mp hj).1)
  · apply hd.ge.not_gt
    exact binaryIndex_lt_of_mem_max i hi fun j hj =>
      lt_of_le_of_ne (hl j (Finset.mem_union_left _ hj)) fun heq =>
        (Finset.mem_sdiff.mp hi).2 (heq ▸ (Finset.mem_sdiff.mp hj).1)

def writeForm (a : Form N) : List ℤ :=
  List.ofFn fun i : Fin (2 ^ N) => a (Function.invFun binaryIndex i.val)

theorem readForm_writeForm (a : Form N) : readForm N (writeForm a) = a := by
  funext S
  have h : binaryIndex S < 2 ^ N := binaryIndex_lt _ _ fun i _ => i.isLt
  change ((writeForm a)[binaryIndex S]?).getD 0 = a S
  rw [List.getElem?_eq_getElem (by simp [writeForm, h])]
  simp [writeForm, Function.leftInverse_invFun binaryIndex_injective S]

end RankProfile

end B0179
