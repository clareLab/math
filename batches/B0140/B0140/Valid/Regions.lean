module

public import B0140.Statements.Main
public import B0140.Valid.FinalMap
public import B0140.Valid.Transducer

@[expose] public section

namespace B0140

open B0047

def tailSteps (k : ℕ) : ℕ := (k + 1) / 2

def finalInputRegion (k : ℕ) : Fin 9 → Finset (Label k) :=
  ![labelSet k {1, 5, 6} ∪ familyA k, labelSet k {5, 6} ∪ familyB k,
    labelSet k {4, 6} ∪ familyB k, labelSet k {4, 5} ∪ familyB k,
    labelSet k {4, 6} ∪ familyA k, labelSet k {1, 4, 6}, labelSet k {1, 4, 5},
    labelSet k {1, 6} ∪ familyB k, labelSet k {1, 4} ∪ familyB k]

def finalOutputRegion (k : ℕ) : Fin 20 → Finset (Label k) :=
  ![labelSet k {1, 4, 5, 6} ∪ familyA k, labelSet k {1, 4, 5, 6} ∪ familyA k,
    labelSet k {4, 5, 6} ∪ familyB k, labelSet k {1, 4, 6} ∪ familyB k,
    labelSet k {1, 4, 5} ∪ familyB k, labelSet k {1, 4, 5} ∪ familyB k,
    labelSet k {5, 6} ∪ familyA k, labelSet k {4, 6}, labelSet k {4, 5}, labelSet k {4, 5},
    labelSet k {6} ∪ familyB k, labelSet k {5} ∪ familyB k, labelSet k {4} ∪ familyB k,
    labelSet k {4} ∪ familyB k, labelSet k {1, 6}, labelSet k {1, 6}, labelSet k {1, 5},
    labelSet k {1, 4}, labelSet k {1, 4}, familyA k]

def inputRegion (k : ℕ) : TransducerInput (tailSteps k) → Finset (Label k)
  | .inl i => ![labelSet k {4, 5} ∪ familyA k, familyZ k 0 ∪ familyP k 0,
      familyZ k 0 ∪ labelSet k {6}] i
  | .inr (.inl (t, b)) => if b = 0 then familyZ k (t + 1) ∪ familyP k t ∪ labelSet k {6}
      else familyZ k (t + 1) ∪ familyP k (t + 1)
  | .inr (.inr j) => finalInputRegion k j

def outputRegion (k : ℕ) : TransducerOutput (tailSteps k) → Finset (Label k)
  | .inl _ => familyZ k 0
  | .inr (.inl (t, b)) => if b = 0 then familyZ k t ∪ familyP k t ∪ labelSet k {6}
      else familyZ k (t + 1) ∪ familyP k t
  | .inr (.inr r) => finalOutputRegion k r

def profile (p t : ℕ) : ℕ := if p < 7 then p else 7 + 2 * min (p - 2 * t) 10 + p % 2

def profileState (g : ℕ) : Fin 5 :=
  if g < 7 then (if g = 4 ∨ g = 5 then 0 else if g = 2 then 1 else if g = 3 then 2
    else if g = 6 then 3 else 4)
  else if (g - 7) % 2 = 1 then (if 7 ≤ (g - 7) / 2 then 0 else 1)
  else if (g - 7) / 2 < 8 then 2 else 4

def profileNext (g : ℕ) : Fin 5 :=
  if g < 7 then profileState g
  else if (g - 7) % 2 = 1 then (if 9 ≤ (g - 7) / 2 then 0 else 1)
  else if (g - 7) / 2 < 10 then 2 else 4

def profileUpper (g : ℕ) : Bool :=
  decide (g = 3 ∨ g = 4 ∨ g = 5 ∨ (7 ≤ g ∧ (g - 7) % 2 = 1 ∧ 9 ≤ (g - 7) / 2) ∨
    (7 ≤ g ∧ (g - 7) % 2 = 0 ∧ (g - 7) / 2 < 10))

def profileLower (g : ℕ) : Bool :=
  decide (g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ (7 ≤ g ∧ (g - 7) % 2 = 1 ∧ 9 ≤ (g - 7) / 2) ∨
    (7 ≤ g ∧ (g - 7) % 2 = 0 ∧ (g - 7) / 2 < 8))

def profileOutUpper (g : ℕ) : Bool :=
  decide (g = 3 ∨ g = 4 ∨ g = 5 ∨ (7 ≤ g ∧ (g - 7) % 2 = 1 ∧ 9 ≤ (g - 7) / 2) ∨
    (7 ≤ g ∧ (g - 7) % 2 = 0 ∧ (g - 7) / 2 < 8))

def profileOutLower (g : ℕ) : Bool :=
  decide (g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ (7 ≤ g ∧ (g - 7) % 2 = 1 ∧ 7 ≤ (g - 7) / 2) ∨
    (7 ≤ g ∧ (g - 7) % 2 = 0 ∧ (g - 7) / 2 < 8))

def profileInit (g : ℕ) (s : Finset ℕ) : Bool := decide (g ∈ s ∨ (7 ≤ g ∧ (g - 7) % 2 = 1))

theorem stepCell_profile : ∀ g < 29, stepCell (profileState g) ![profileLower g, profileUpper g] =
    (profileNext g, ![profileOutLower g, profileOutUpper g]) := by
  decide +kernel

theorem initialCell_profile : ∀ g < 29,
    (g < 7 ∨ ((g - 7) % 2 = 1 ∧ 7 ≤ (g - 7) / 2) ∨ 8 ≤ (g - 7) / 2) →
    initialCell ![profileInit g {2, 4, 5}, profileInit g {3, 4, 5}, profileInit g {4, 5, 6}] =
      (profileState g, profileInit g {4, 5}) := by
  decide +kernel

theorem profile_lt (p t : ℕ) : profile p t < 29 := by
  unfold profile
  split_ifs <;> omega

theorem profileNext_profile (p t : ℕ) :
    profileNext (profile p t) = profileState (profile p (t + 1)) := by
  unfold profileNext profileState profile
  split_ifs <;> first | rfl | omega

section Membership

variable {k : ℕ} (x : Label k)

theorem mem_familyZ_iff (s : ℕ) :
    x ∈ familyZ k s ↔ x.val = 4 ∨ x.val = 5 ∨ (7 + 2 * s ≤ x.val ∧ x.val % 2 = 1) := by
  simp [familyZ]

theorem mem_familyP_iff (s : ℕ) :
    x ∈ familyP k s ↔ x.val = 3 ∨ (8 ≤ x.val ∧ x.val < 8 + 2 * s ∧ x.val % 2 = 0) := by
  simp [familyP]

theorem mem_familyA_iff : x ∈ familyA k ↔ x.val = 2 ∨ (7 ≤ x.val ∧ x.val % 2 = 1) := by
  simp [familyA]

theorem mem_familyB_iff : x ∈ familyB k ↔ x.val = 3 ∨ (8 ≤ x.val ∧ x.val % 2 = 0) := by
  simp [familyB]

theorem mem_labelSet_iff (s : Finset ℕ) : x ∈ labelSet k s ↔ x.val ∈ s := by
  simp [labelSet]

end Membership

theorem profileUpper_eq {k : ℕ} (x : Label k) (t : ℕ) :
    profileUpper (profile x.val t) = decide (x ∈ familyZ k (t + 1) ∪ familyP k (t + 1)) := by
  simp only [Finset.mem_union, mem_familyZ_iff, mem_familyP_iff]
  unfold profileUpper profile
  refine decide_eq_decide.mpr ?_
  split_ifs <;> omega

theorem profileLower_eq {k : ℕ} (x : Label k) (t : ℕ) :
    profileLower (profile x.val t) =
      decide (x ∈ familyZ k (t + 1) ∪ familyP k t ∪ labelSet k {6}) := by
  simp only [Finset.mem_union, mem_familyZ_iff, mem_familyP_iff, mem_labelSet_iff,
    Finset.mem_singleton]
  unfold profileLower profile
  refine decide_eq_decide.mpr ?_
  split_ifs <;> omega

theorem profileOutUpper_eq {k : ℕ} (x : Label k) (t : ℕ) :
    profileOutUpper (profile x.val t) = decide (x ∈ familyZ k (t + 1) ∪ familyP k t) := by
  simp only [Finset.mem_union, mem_familyZ_iff, mem_familyP_iff]
  unfold profileOutUpper profile
  refine decide_eq_decide.mpr ?_
  split_ifs <;> omega

theorem profileOutLower_eq {k : ℕ} (x : Label k) (t : ℕ) :
    profileOutLower (profile x.val t) =
      decide (x ∈ familyZ k t ∪ familyP k t ∪ labelSet k {6}) := by
  simp only [Finset.mem_union, mem_familyZ_iff, mem_familyP_iff, mem_labelSet_iff,
    Finset.mem_singleton]
  unfold profileOutLower profile
  refine decide_eq_decide.mpr ?_
  split_ifs <;> omega

theorem profileInit_eq {k : ℕ} (x : Label k) (s : Finset ℕ) (R : Finset (Label k))
    (hR : ∀ y : Label k, y ∈ R ↔ y.val ∈ s ∨ (7 ≤ y.val ∧ y.val % 2 = 1))
    (hs : ∀ n ∈ s, n < 7) :
    profileInit (profile x.val 0) s = decide (x ∈ R) := by
  unfold profileInit
  refine decide_eq_decide.mpr ?_
  rw [hR]
  unfold profile
  split_ifs with h
  · have h3 : ¬ 7 ≤ x.val := by omega
    simp only [h3, false_and, or_false, iff_self]
  · have h1 : 7 + 2 * min (x.val - 2 * 0) 10 + x.val % 2 ∉ s := fun hm => by
      have := hs _ hm
      omega
    have h2 : x.val ∉ s := fun hm => by
      have := hs _ hm
      omega
    simp only [h1, h2, false_or]
    omega

theorem inputWord_inl {k : ℕ} (x : Label k) :
    (fun i => decide (x ∈ inputRegion k (.inl i))) =
      ![profileInit (profile x.val 0) {2, 4, 5}, profileInit (profile x.val 0) {3, 4, 5},
        profileInit (profile x.val 0) {4, 5, 6}] := by
  have h0 : decide (x ∈ labelSet k {4, 5} ∪ familyA k) =
      profileInit (profile x.val 0) {2, 4, 5} := by
    refine (profileInit_eq x _ _ (fun y => ?_) (by decide)).symm
    simp only [Finset.mem_union, mem_labelSet_iff, mem_familyA_iff, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have h1 : decide (x ∈ familyZ k 0 ∪ familyP k 0) =
      profileInit (profile x.val 0) {3, 4, 5} := by
    refine (profileInit_eq x _ _ (fun y => ?_) (by decide)).symm
    simp only [Finset.mem_union, mem_familyZ_iff, mem_familyP_iff, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have h2 : decide (x ∈ familyZ k 0 ∪ labelSet k {6}) =
      profileInit (profile x.val 0) {4, 5, 6} := by
    refine (profileInit_eq x _ _ (fun y => ?_) (by decide)).symm
    simp only [Finset.mem_union, mem_familyZ_iff, mem_labelSet_iff, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem profileInit_zero {k : ℕ} (x : Label k) :
    profileInit (profile x.val 0) {4, 5} = decide (x ∈ familyZ k 0) := by
  refine profileInit_eq x _ _ (fun y => ?_) (by decide)
  simp only [mem_familyZ_iff, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem profile_zero_cond (p : ℕ) :
    profile p 0 < 7 ∨ ((profile p 0 - 7) % 2 = 1 ∧ 7 ≤ (profile p 0 - 7) / 2) ∨
      8 ≤ (profile p 0 - 7) / 2 := by
  unfold profile
  split_ifs <;> omega

theorem stepInput_word {k : ℕ} (x : Label k) {t : ℕ} (ht : t < tailSteps k) :
    stepInput (fun i => decide (x ∈ inputRegion k i)) t =
      ![profileLower (profile x.val t), profileUpper (profile x.val t)] := by
  funext b
  rw [stepInput, dite_eq_left ht, profileLower_eq, profileUpper_eq]
  fin_cases b <;> rfl

theorem transducerState_word {k : ℕ} (x : Label k) :
    ∀ t ≤ tailSteps k, transducerState (fun i => decide (x ∈ inputRegion k i)) t =
      profileState (profile x.val t) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [transducerState]
    rw [inputWord_inl x]
    rw [initialCell_profile _ (profile_lt _ _) (profile_zero_cond _)]
  | succ t ih =>
    intro ht
    simp only [transducerState]
    rw [ih (by omega), stepInput_word x (by omega),
      stepCell_profile _ (profile_lt _ _), profileNext_profile]

def baseRepresentative {k : ℕ} (x : Label k) : Label 0 :=
  ⟨if x.val < 7 then x.val else if x.val % 2 = 1 then 2 else 3, by split_ifs <;> omega⟩

theorem baseRepresentative_val {k : ℕ} (x : Label k) : (baseRepresentative x).val =
    if x.val < 7 then x.val else if x.val % 2 = 1 then 2 else 3 :=
  rfl

theorem profileState_final {k : ℕ} (x : Label k) :
    profileState (profile x.val (tailSteps k)) =
      profileState (profile (baseRepresentative x).val 0) := by
  have hx := x.isLt
  rcases Nat.lt_or_ge x.val 7 with h | h
  · have e1 : profile x.val (tailSteps k) = x.val := ite_eq_left h
    have e2 : (baseRepresentative x).val = x.val := ite_eq_left h
    have e3 : profile x.val 0 = x.val := ite_eq_left h
    rw [e1, e2, e3]
  · have e0 : profile x.val (tailSteps k) =
        7 + 2 * min (x.val - 2 * tailSteps k) 10 + x.val % 2 := ite_eq_right (by omega)
    have hl : tailSteps k = (k + 1) / 2 := rfl
    rcases Nat.mod_two_eq_zero_or_one x.val with hp | hp
    · have e2 : (baseRepresentative x).val = 3 := by
        rw [baseRepresentative_val, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [e2, e0]
      have e3 : profileState (profile 3 0) = 2 := by decide
      rw [e3]
      unfold profileState
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    · have e2 : (baseRepresentative x).val = 2 := by
        rw [baseRepresentative_val, ite_eq_right (by omega), ite_eq_left hp]
      rw [e2, e0]
      have e3 : profileState (profile 2 0) = 1 := by decide
      rw [e3]
      unfold profileState
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]

theorem mem_familyA_iff_base {k : ℕ} (x : Label k) :
    x ∈ familyA k ↔ baseRepresentative x ∈ familyA 0 := by
  rw [mem_familyA_iff, mem_familyA_iff, baseRepresentative_val]
  split_ifs <;> omega

theorem mem_familyB_iff_base {k : ℕ} (x : Label k) :
    x ∈ familyB k ↔ baseRepresentative x ∈ familyB 0 := by
  rw [mem_familyB_iff, mem_familyB_iff, baseRepresentative_val]
  split_ifs <;> omega

theorem mem_labelSet_iff_base {k : ℕ} (x : Label k) {s : Finset ℕ}
    (hs : ∀ n ∈ s, n < 7 ∧ n ≠ 2 ∧ n ≠ 3) :
    x ∈ labelSet k s ↔ baseRepresentative x ∈ labelSet 0 s := by
  rw [mem_labelSet_iff, mem_labelSet_iff, baseRepresentative_val]
  split_ifs with h1 h2
  · exact Iff.rfl
  · exact iff_of_false (fun h => by have := hs _ h; omega) fun h => (hs _ h).2.1 rfl
  · exact iff_of_false (fun h => by have := hs _ h; omega) fun h => (hs _ h).2.2 rfl

theorem mem_union_familyA_iff_base {k : ℕ} (x : Label k) {s : Finset ℕ}
    (hs : ∀ n ∈ s, n < 7 ∧ n ≠ 2 ∧ n ≠ 3) :
    x ∈ labelSet k s ∪ familyA k ↔ baseRepresentative x ∈ labelSet 0 s ∪ familyA 0 := by
  rw [Finset.mem_union, Finset.mem_union, mem_labelSet_iff_base x hs, mem_familyA_iff_base x]

theorem mem_union_familyB_iff_base {k : ℕ} (x : Label k) {s : Finset ℕ}
    (hs : ∀ n ∈ s, n < 7 ∧ n ≠ 2 ∧ n ≠ 3) :
    x ∈ labelSet k s ∪ familyB k ↔ baseRepresentative x ∈ labelSet 0 s ∪ familyB 0 := by
  rw [Finset.mem_union, Finset.mem_union, mem_labelSet_iff_base x hs, mem_familyB_iff_base x]

theorem mem_finalInputRegion_iff {k : ℕ} (x : Label k) (c : Fin 9) :
    x ∈ finalInputRegion k c ↔ baseRepresentative x ∈ finalInputRegion 0 c := by
  fin_cases c <;> first
    | exact mem_union_familyA_iff_base x (by decide)
    | exact mem_union_familyB_iff_base x (by decide)
    | exact mem_labelSet_iff_base x (by decide)

theorem mem_finalOutputRegion_iff {k : ℕ} (x : Label k) (r : Fin 20) :
    x ∈ finalOutputRegion k r ↔ baseRepresentative x ∈ finalOutputRegion 0 r := by
  have a1 := mem_union_familyA_iff_base x (s := {1, 4, 5, 6}) (by decide)
  have a2 := mem_union_familyA_iff_base x (s := {5, 6}) (by decide)
  have b1 := mem_union_familyB_iff_base x (s := {4, 5, 6}) (by decide)
  have b2 := mem_union_familyB_iff_base x (s := {1, 4, 6}) (by decide)
  have b3 := mem_union_familyB_iff_base x (s := {1, 4, 5}) (by decide)
  have b4 := mem_union_familyB_iff_base x (s := {6}) (by decide)
  have b5 := mem_union_familyB_iff_base x (s := {5}) (by decide)
  have b6 := mem_union_familyB_iff_base x (s := {4}) (by decide)
  have l1 := mem_labelSet_iff_base x (s := {4, 6}) (by decide)
  have l2 := mem_labelSet_iff_base x (s := {4, 5}) (by decide)
  have l3 := mem_labelSet_iff_base x (s := {1, 6}) (by decide)
  have l4 := mem_labelSet_iff_base x (s := {1, 5}) (by decide)
  have l5 := mem_labelSet_iff_base x (s := {1, 4}) (by decide)
  fin_cases r
  exacts [a1, a1, b1, b2, b3, b3, a2, l1, l2, l2, b4, b5, b6, b6, l3, l3, l4, l5, l5,
    mem_familyA_iff_base x]

theorem finalOutput_base : ∀ (q : Label 0) (r : Fin 20),
    finalOutput (profileState (profile q.val 0)) (fun c => decide (q ∈ finalInputRegion 0 c)) r =
      decide (q ∈ finalOutputRegion 0 r) := by
  decide +kernel

theorem transducerMap_word {k : ℕ} (x : Label k) :
    transducerMap finalOutput (fun i => decide (x ∈ inputRegion k i)) =
      fun j => decide (x ∈ outputRegion k j) := by
  funext j
  rcases j with _ | ⟨t, b⟩ | r
  · show (initialCell fun i => decide (x ∈ inputRegion k (.inl i))).2 =
      decide (x ∈ familyZ k 0)
    rw [inputWord_inl x, initialCell_profile _ (profile_lt _ _) (profile_zero_cond _)]
    exact profileInit_zero x
  · show (stepCell (transducerState (fun i => decide (x ∈ inputRegion k i)) t)
        (stepInput (fun i => decide (x ∈ inputRegion k i)) t)).2 b =
      decide (x ∈ outputRegion k (.inr (.inl (t, b))))
    rw [transducerState_word x t (le_of_lt t.isLt), stepInput_word x t.isLt,
      stepCell_profile _ (profile_lt _ _), profileOutLower_eq, profileOutUpper_eq]
    fin_cases b <;> rfl
  · show finalOutput (transducerState (fun i => decide (x ∈ inputRegion k i)) (tailSteps k))
        (fun c => decide (x ∈ inputRegion k (.inr (.inr c)))) r =
      decide (x ∈ finalOutputRegion k r)
    rw [transducerState_word x _ le_rfl, profileState_final]
    have hin : (fun c => decide (x ∈ inputRegion k (.inr (.inr c)))) =
        fun c => decide (baseRepresentative x ∈ finalInputRegion 0 c) := by
      funext c
      exact decide_eq_decide.mpr (mem_finalInputRegion_iff x c)
    rw [hin, finalOutput_base, decide_eq_decide]
    exact (mem_finalOutputRegion_iff x r).symm

end B0140
