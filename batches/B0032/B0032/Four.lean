module

public import B0032.Four.Data
public import B0032.Basic
import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace B0032.Four
open Finset B0023.Statements B0025.Statements B0025 B0032 B0032.Statements

def testPoint : ℕ → Ex 2 4
  | 0 => (![0, 0], false)
  | 1 => (![0, 1], false)
  | 2 => (![0, 2], false)
  | 3 => (![0, 3], false)
  | 4 => (![0, 3], true)
  | 5 => (![1, 0], false)
  | 6 => (![1, 3], true)
  | 7 => (![2, 0], false)
  | 8 => (![2, 3], true)
  | 9 => (![3, 0], false)
  | 10 => (![3, 0], true)
  | 11 => (![3, 1], true)
  | 12 => (![3, 2], true)
  | _ => (![3, 3], true)

def ix1 (z : Ex 2 4) : ℕ := (if z.2 then [4, 6, 8, 13] else [0, 5, 7, 9]).getD (z.1 0) 0

def ix2 (z : Ex 2 4) : ℕ := (if z.2 then [10, 11, 12, 13] else [0, 1, 2, 3]).getD (z.1 1) 0

theorem ix1_lt (z : Ex 2 4) : ix1 z < 14 := by
  have h : ∀ (x : Fin 4) (b : Bool),
      (if b then [4, 6, 8, 13] else [0, 5, 7, 9]).getD x 0 < 14 := by decide
  exact h _ _

theorem ix2_lt (z : Ex 2 4) : ix2 z < 14 := by
  have h : ∀ (x : Fin 4) (b : Bool),
      (if b then [10, 11, 12, 13] else [0, 1, 2, 3]).getD x 0 < 14 := by decide
  exact h _ _

theorem fits_iff_vec : ∀ c < 10, ∀ x0 x1 : Fin 4, ∀ b : Bool,
    (hyp c ![x0, x1] = b ↔
      hyp c (testPoint (ix1 (![x0, x1], b))).1 = (testPoint (ix1 (![x0, x1], b))).2 ∧
        hyp c (testPoint (ix2 (![x0, x1], b))).1 = (testPoint (ix2 (![x0, x1], b))).2) := by
  decide +kernel

theorem vec_eta (x : Fin 2 → Fin 4) : ![x 0, x 1] = x := by
  funext i
  rcases two_cases i with rfl | rfl <;> rfl

theorem fits_iff {c : ℕ} (hc : c < 10) (z : Ex 2 4) :
    hyp c z.1 = z.2 ↔ hyp c (testPoint (ix1 z)).1 = (testPoint (ix1 z)).2 ∧
      hyp c (testPoint (ix2 z)).1 = (testPoint (ix2 z)).2 := by
  obtain ⟨x, b⟩ := z
  have h := fits_iff_vec c hc (x 0) (x 1) b
  rwa [vec_eta x] at h

def conflictBits : List ℕ := [687, 687, 688, 1038, 720, 3084, 848, 7176, 15696, 15696]

theorem conflictBits_eq : ∀ c < 10,
    conflictBits.getD c 0 = bits (fun m => hyp c (testPoint m).1 != (testPoint m).2) 14 := by
  decide +kernel

theorem fit_of_bit {s c m : ℕ} (zero : s &&& conflictBits.getD c 0 = 0) (hc : c < 10) (hm : m < 14)
    (bit : s.testBit m = true) : hyp c (testPoint m).1 = (testPoint m).2 := by
  have h := congrArg (Nat.testBit · m) zero
  simp only [Nat.testBit_and, Nat.zero_testBit, bit, Bool.true_and] at h
  rw [conflictBits_eq c hc, testBit_bits, decide_eq_true hm, Bool.true_and] at h
  simpa using h

def realizable (s : ℕ) : Bool := (List.range 10).any fun c => s &&& conflictBits.getD c 0 == 0

theorem realizable_mono {s u : ℕ} (r : realizable s = true)
    (sub : ∀ m, u.testBit m = true → s.testBit m = true) : realizable u = true := by
  simp only [realizable, List.any_eq_true, List.mem_range, beq_iff_eq] at r ⊢
  obtain ⟨c, hc, h⟩ := r
  refine ⟨c, hc, eq_zero_of_testBit fun m => ?_⟩
  have hm := congrArg (Nat.testBit · m) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at hm ⊢
  cases hu : u.testBit m
  · rfl
  · rw [sub m hu] at hm
    exact hm

def entry (s : ℕ) : ℕ := field (chunks.getD (s / 512) 0) (18 * (s % 512)) 18

def keepOf (s : ℕ) : ℕ := entry s % 2 ^ 14

def codeOf (s : ℕ) : ℕ := entry s / 2 ^ 14

def popcount (k : ℕ) : ℕ := ((range 14).filter fun m => k.testBit m = true).card

def tableEntryOK (s : ℕ) : Bool :=
  !realizable s ||
    (keepOf s &&& s == keepOf s && decide (popcount (keepOf s) ≤ 2) && decide (codeOf s < 10) &&
      s &&& conflictBits.getD (codeOf s) 0 == 0 &&
      (List.range 14).all fun m =>
        !(s.testBit m && !(keepOf s).testBit m) || entry (s ^^^ 2 ^ m) == entry s)

theorem table_ok : allFrom tableEntryOK 0 (2 ^ 14) = true := by
  decide +kernel

theorem tableEntryOK_spec {s : ℕ} (hs : s < 2 ^ 14) (r : realizable s = true) :
    keepOf s &&& s = keepOf s ∧ popcount (keepOf s) ≤ 2 ∧ codeOf s < 10 ∧
      s &&& conflictBits.getD (codeOf s) 0 = 0 ∧
      ∀ m < 14, s.testBit m = true → (keepOf s).testBit m = false →
        entry (s ^^^ 2 ^ m) = entry s := by
  have g := of_allFrom table_ok s (Nat.zero_le _) (by rw [Nat.zero_add]; exact hs)
  simp only [tableEntryOK, r, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at g
  obtain ⟨⟨⟨⟨k, p⟩, c⟩, b⟩, d⟩ := g
  refine ⟨k, p, c, b, fun m hm sm km => ?_⟩
  have h := d m hm
  simp only [sm, km, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or,
    beq_iff_eq] at h
  exact h

theorem table_stable : ∀ s, s < 2 ^ 14 → realizable s = true → ∀ u,
    (∀ m, (keepOf s).testBit m = true → u.testBit m = true) →
    (∀ m, u.testBit m = true → s.testBit m = true) → entry u = entry s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs rs u ku us
  by_cases eq : u = s
  · rw [eq]
  obtain ⟨m, sm, um⟩ : ∃ m, s.testBit m = true ∧ u.testBit m = false := by
    by_contra! h
    refine eq (Nat.eq_of_testBit_eq fun m => ?_)
    cases hu : u.testBit m
    · cases hsm : s.testBit m
      · rfl
      · exact absurd hu (by simp [h m hsm])
    · exact (us m hu).symm
  have m14 : m < 14 := by
    by_contra! big
    have h := Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) big))
    rw [h] at sm
    exact absurd sm (by decide)
  obtain ⟨-, -, -, -, del⟩ := tableEntryOK_spec hs rs
  have km : (keepOf s).testBit m = false := by
    cases hk : (keepOf s).testBit m
    · rfl
    · rw [ku m hk] at um
      exact absurd um (by decide)
  have step := del m m14 sm km
  have bit (j : ℕ) : (s ^^^ 2 ^ m).testBit j = (s.testBit j ^^ decide (m = j)) := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
  have lt : s ^^^ 2 ^ m < s := Nat.lt_of_testBit m (by rw [bit, sm]; simp) sm
    (fun j hj => by rw [bit]; simp [Nat.ne_of_lt hj])
  have rs' : realizable (s ^^^ 2 ^ m) = true := realizable_mono rs fun j hj => by
    rw [bit] at hj
    cases hsj : s.testBit j
    · rw [hsj, Bool.false_xor, decide_eq_true_eq] at hj
      rw [← hj, sm] at hsj
      exact absurd hsj (by decide)
    · rfl
  have ks : keepOf (s ^^^ 2 ^ m) = keepOf s := by
    unfold keepOf
    rw [step]
  have h := ih _ lt (lt.trans hs) rs' u (by rw [ks]; exact ku) fun j hj => by
    rw [bit, us j hj]
    have ne : m ≠ j := by
      rintro rfl
      rw [um] at hj
      exact absurd hj (by decide)
    simp [ne]
  rw [h, step]

abbrev InProj (S : Finset (Ex 2 4)) (m : ℕ) : Prop := ∃ z ∈ S, m = ix1 z ∨ m = ix2 z

def proj (S : Finset (Ex 2 4)) : ℕ := bits (fun m => decide (InProj S m)) 14

theorem testBit_proj {S : Finset (Ex 2 4)} {m : ℕ} :
    (proj S).testBit m = true ↔ m < 14 ∧ InProj S m := by
  simp only [proj, testBit_bits, Bool.and_eq_true, decide_eq_true_eq]

theorem proj_lt (S : Finset (Ex 2 4)) : proj S < 2 ^ 14 := bits_lt _ _

theorem realizable_proj {S : Finset (Ex 2 4)} (h : ∃ f : Thresholds 2 4, ∀ z ∈ S, fits z f) :
    realizable (proj S) = true := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨j, t, ht, e⟩ := f.2
  have lt := j.isLt
  simp only [realizable, List.any_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨j + 2 * t, by omega, eq_zero_of_testBit fun m => ?_⟩
  rw [Nat.testBit_and]
  cases hm : (proj S).testBit m
  · rfl
  · obtain ⟨m14, z, hz, hzm⟩ := testBit_proj.mp hm
    have fz : hyp (j + 2 * t) z.1 = z.2 := by
      rw [hyp_code, ← e]
      exact hf z hz
    have both := (fits_iff (by omega) z).mp fz
    have hm' : hyp (j + 2 * t) (testPoint m).1 = (testPoint m).2 := by
      rcases hzm with rfl | rfl
      · exact both.1
      · exact both.2
    rw [conflictBits_eq (j + 2 * t) (by omega), testBit_bits, decide_eq_true m14]
    simp [hm']

noncomputable def witness (S : Finset (Ex 2 4)) (m : ℕ) : Finset (Ex 2 4) :=
  if h : InProj S m then {h.choose} else ∅

noncomputable def keepS (S : Finset (Ex 2 4)) : Finset (Ex 2 4) :=
  ((range 14).filter fun m => (keepOf (proj S)).testBit m = true).biUnion (witness S)

def outS (S : Finset (Ex 2 4)) : Thresholds 2 4 :=
  Thresholds.of (axisOf (codeOf (proj S))) (min (codeOf (proj S) / 2) 4) (min_le_right _ _)

theorem keepS_card {S : Finset (Ex 2 4)} (r : realizable (proj S) = true) : (keepS S).card ≤ 2 := by
  obtain ⟨-, p, -⟩ := tableEntryOK_spec (proj_lt S) r
  calc (keepS S).card
      ≤ ((range 14).filter fun m => (keepOf (proj S)).testBit m = true).card * 1 :=
        card_biUnion_le_card_mul _ _ _ fun m _ => by unfold witness; split <;> simp
    _ ≤ 2 := by simpa [popcount] using p

theorem four_scheme : HasScheme 2 4 2 := by
  refine ⟨⟨fun s i => keepS (s i), fun s i => outS (s i), ?_, ?_, ?_, ?_⟩⟩
  · intro s _ i z hz
    obtain ⟨m, -, hm⟩ := mem_biUnion.mp hz
    unfold witness at hm
    split at hm
    · rename_i h
      rw [mem_singleton.mp hm]
      exact h.choose_spec.1
    · simp at hm
  · rintro s ⟨f, hf⟩ i z hz
    have r := realizable_proj ⟨f i, fun z hz => hf i z hz⟩
    obtain ⟨-, -, hc, hb, -⟩ := tableEntryOK_spec (proj_lt _) r
    show cut (axisOf (codeOf (proj (s i)))) (min (codeOf (proj (s i)) / 2) 4) z.1 = z.2
    rw [min_eq_left (show codeOf (proj (s i)) / 2 ≤ 4 by omega)]
    refine (fits_iff hc z).mpr ⟨?_, ?_⟩
    · exact fit_of_bit hb hc (ix1_lt z) (testBit_proj.mpr ⟨ix1_lt z, z, hz, Or.inl rfl⟩)
    · exact fit_of_bit hb hc (ix2_lt z) (testBit_proj.mpr ⟨ix2_lt z, z, hz, Or.inr rfl⟩)
  · rintro s t ⟨f, hf⟩ kept sub
    funext i
    have r := realizable_proj ⟨f i, fun z hz => hf i z hz⟩
    obtain ⟨ks, -⟩ := tableEntryOK_spec (proj_lt _) r
    have k_sub (m : ℕ) (hm : (keepOf (proj (s i))).testBit m = true) :
        (proj (t i)).testBit m = true := by
      have hs : (proj (s i)).testBit m = true := by
        have h := congrArg (Nat.testBit · m) ks
        simp only [Nat.testBit_and, hm, Bool.true_and] at h
        exact h
      obtain ⟨m14, h⟩ := testBit_proj.mp hs
      have mem : h.choose ∈ keepS (s i) := by
        refine mem_biUnion.mpr ⟨m, mem_filter.mpr ⟨mem_range.mpr m14, hm⟩, ?_⟩
        unfold witness
        rw [dite_eq_left h]
        exact mem_singleton_self _
      exact testBit_proj.mpr ⟨m14, h.choose, kept i mem, h.choose_spec.2⟩
    have t_sub (m : ℕ) (hm : (proj (t i)).testBit m = true) : (proj (s i)).testBit m = true := by
      obtain ⟨m14, z, hz, hzm⟩ := testBit_proj.mp hm
      exact testBit_proj.mpr ⟨m14, z, sub i hz, hzm⟩
    have e := table_stable _ (proj_lt _) r (proj (t i)) k_sub t_sub
    have c : codeOf (proj (t i)) = codeOf (proj (s i)) := by
      unfold codeOf
      rw [e]
    show outS (s i) = outS (t i)
    apply Thresholds.ext
    simp only [outS, Thresholds.of_val, c]
  · rintro s ⟨f, hf⟩
    rw [Fintype.sum_unique]
    exact keepS_card (realizable_proj ⟨f default, fun z hz => hf default z hz⟩)

theorem not_works_two_four : ¬ Works 2 4 := fun h => by
  have := (h 4 2 le_rfl).mp four_scheme
  omega

end B0032.Four
