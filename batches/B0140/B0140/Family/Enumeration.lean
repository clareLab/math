module

public import B0140.Family.Masks

@[expose] public section

namespace B0140

open B0047

def coverWalk {α : Type} (key : α → ℕ) (p : ℕ → Bool) : List ℕ → List α → Bool
  | [], _ => true
  | m :: ms, l =>
    bif p m then
      (match l with
        | [] => false
        | e :: l' => key e == m && coverWalk key p ms l')
    else coverWalk key p ms l

theorem exists_key_of_coverWalk {α : Type} {key : α → ℕ} {p : ℕ → Bool} :
    ∀ {ms : List ℕ} {l : List α}, coverWalk key p ms l = true →
      ∀ m ∈ ms, p m = true → ∃ e ∈ l, key e = m
  | [], _, _, m, hm, _ => by simp at hm
  | m' :: ms, l, h, m, hm, hp => by
    cases hpm : p m' with
    | false =>
      simp only [coverWalk, hpm, Bool.cond_false] at h
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [hpm] at hp
        exact absurd hp (by simp)
      · exact exists_key_of_coverWalk h m hm' hp
    | true =>
      cases l with
      | nil => simp [coverWalk, hpm] at h
      | cons e l' =>
        simp only [coverWalk, hpm, Bool.cond_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨e, List.mem_cons_self .., h.1⟩
        · obtain ⟨e', he', hk⟩ := exists_key_of_coverWalk h.2 m hm' hp
          exact ⟨e', List.mem_cons_of_mem _ he', hk⟩

def coverRows {α : Type} (key : α → ℕ) (p : ℕ → Bool) : List ℕ → List (List α) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | hm :: hs, row :: rows =>
    coverWalk key p ((List.range 128).map (· ||| hm)) row && coverRows key p hs rows

theorem exists_key_of_coverRows {α : Type} {key : α → ℕ} {p : ℕ → Bool} :
    ∀ {hs : List ℕ} {rows : List (List α)}, coverRows key p hs rows = true →
      ∀ hm ∈ hs, ∀ lo < 128, p (lo ||| hm) = true →
        ∃ row ∈ rows, ∃ e ∈ row, key e = lo ||| hm
  | [], _, _, _, hm, _, _, _ => by simp at hm
  | _ :: _, [], h, _, _, _, _, _ => by simp [coverRows] at h
  | hm₀ :: hs, row :: rows, h, hm, hmem, lo, hlo, hp => by
    rw [coverRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · obtain ⟨e, he, hk⟩ := exists_key_of_coverWalk h.1 (lo ||| hm)
        (List.mem_map.mpr ⟨lo, List.mem_range.mpr hlo, rfl⟩) hp
      exact ⟨row, List.mem_cons_self .., e, he, hk⟩
    · obtain ⟨r, hr, e, he, hk⟩ := exists_key_of_coverRows h.2 hm hmem' lo hlo hp
      exact ⟨r, List.mem_cons_of_mem _ hr, e, he, hk⟩

def highMasks (k : ℕ) (good : ℕ → Bool) : List ℕ :=
  ((List.range (2 ^ k)).map (· <<< 7)).filter good

theorem finsetMask_eq_lor {n : ℕ} (E : Finset (Fin n)) :
    finsetMask E = finsetMask (E.filter fun x => x.val < 7) |||
      finsetMask (E.filter fun x => 7 ≤ x.val) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true, testBit_finsetMask, testBit_finsetMask, testBit_finsetMask]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases h7 : x.val < 7
    · exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨hx, h7⟩, rfl⟩
    · exact Or.inr ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩
    · exact ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩

theorem finsetMask_low_lt {n : ℕ} (E : Finset (Fin n)) :
    finsetMask (E.filter fun x => x.val < 7) < 128 := by
  have h : finsetMask (E.filter fun x => x.val < 7) < 2 ^ 7 := by
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    by_contra hb
    obtain ⟨x, hx, rfl⟩ := (testBit_finsetMask _ i).mp (by simpa using hb)
    have := (Finset.mem_filter.mp hx).2
    omega
  simpa using h

theorem finsetMask_high_eq {n : ℕ} (E : Finset (Fin n)) :
    finsetMask (E.filter fun x => 7 ≤ x.val) =
      (finsetMask (E.filter fun x => 7 ≤ x.val) >>> 7) <<< 7 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i ≥ 7
  · rw [decide_eq_true hi, Bool.true_and, show 7 + (i - 7) = i by omega]
  · rw [decide_eq_false hi, Bool.false_and]
    by_contra hb
    obtain ⟨x, hx, rfl⟩ := (testBit_finsetMask _ i).mp (by simpa using hb)
    have := (Finset.mem_filter.mp hx).2
    omega

theorem finsetMask_high_mem {k : ℕ} {good : ℕ → Bool} (E : Finset (Label k))
    (hg : good (finsetMask (E.filter fun x => 7 ≤ x.val)) = true) :
    finsetMask (E.filter fun x => 7 ≤ x.val) ∈ highMasks k good := by
  rw [highMasks, List.mem_filter, List.mem_map]
  refine ⟨⟨_ >>> 7, List.mem_range.mpr ?_, (finsetMask_high_eq _).symm⟩, hg⟩
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  exact finsetMask_lt _

theorem exists_key_of_cover {α : Type} {k : ℕ} {key : α → ℕ} {p good : ℕ → Bool}
    {rows : List (List α)} (hc : coverRows key p (highMasks k good) rows = true)
    (E : Finset (Label k)) (hg : good (finsetMask (E.filter fun x => 7 ≤ x.val)) = true)
    (hp : p (finsetMask E) = true) : ∃ row ∈ rows, ∃ e ∈ row, key e = finsetMask E := by
  rw [finsetMask_eq_lor E] at hp ⊢
  exact exists_key_of_coverRows hc _ (finsetMask_high_mem E hg) _ (finsetMask_low_lt E) hp

theorem bitCount_high {k : ℕ} (E : Finset (Label k)) :
    bitCount (k + 7) (finsetMask (E.filter fun x => 7 ≤ x.val)) = tailCount E := by
  rw [← card_bitSet, bitSet_finsetMask, tailCount]

theorem bitCount_high_inter {k : ℕ} (E T : Finset (Label k)) :
    bitCount (k + 7) (finsetMask (E.filter fun x => 7 ≤ x.val) &&& finsetMask T) ≤
      (E ∩ T).card := by
  rw [← card_inter_bitSet, bitSet_finsetMask]
  exact Finset.card_le_card (Finset.inter_subset_inter_right (Finset.filter_subset _ _))

end B0140
