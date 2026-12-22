module

public import B0032.Five
public import B0032.UnitPropagation
public import B0032.Five.Data.Index
import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace B0032.Five
open Finset B0023.Statements B0025.Statements B0025 B0032 B0032.UnitPropagation

def codeBits (T : ℕ) : ℕ := field htab (8 * T) 8

theorem codeBits_ok :
    allFrom (fun T => codeBits T == bits (fun i => cons (i + 2) T) 8) 0 4096 = true := by
  decide +kernel

theorem testBit_codeBits {T i : ℕ} (hT : T < 4096) (hi : i < 8) :
    (codeBits T).testBit i = cons (i + 2) T := by
  have h := of_allFrom codeBits_ok T (Nat.zero_le _) (by omega)
  rw [beq_iff_eq] at h
  rw [h, testBit_bits, decide_eq_true hi, Bool.true_and]

theorem codeBits_lt (T : ℕ) : codeBits T < 2 ^ 8 := Nat.mod_lt _ (by decide)

theorem realizable_of_codeBits {T : ℕ} (hT : T < 4096) (h : codeBits T ≠ 0) :
    ∃ f : Unit → Thresholds 2 5, Agrees fits (fun _ => samp T) f := by
  by_contra! no
  refine h (eq_zero_of_testBit fun i => ?_)
  by_cases hi : i < 8
  · rw [testBit_codeBits hT hi]
    cases hc : cons (i + 2) T
    · rfl
    · obtain ⟨f, hf⟩ := realizable_of_cons (by omega) hc
      exact absurd hf (no f)
  · exact Nat.testBit_lt_two_pow ((codeBits_lt T).trans_le (Nat.pow_le_pow_right (by decide)
      (by omega)))

def baseCode (i : ℕ) : ℕ := field (baseChunk (i / 512)) (30 * (i % 512)) 30

def keepVar (T j : ℕ) : ℕ := 24 * T + j

def outVar (T h : ℕ) : ℕ := 24 * T + 12 + (h - 2)

def baseClause (c : ℕ) : List ℕ :=
  if c % 4 = 0 then
    [2 * keepVar (c / 4 % 4096) (c / 4 / 4096 % 16) + 1,
      2 * keepVar (c / 4 % 4096) (c / 4 / 65536 % 16) + 1,
      2 * keepVar (c / 4 % 4096) (c / 4 / 1048576) + 1]
  else if c % 4 = 1 then
    ((List.range 8).filter fun i => (codeBits (c / 4 % 4096)).testBit i).map
      fun i => 2 * outVar (c / 4 % 4096) (i + 2)
  else if c % 4 = 2 then
    [2 * outVar (c / 4 % 4096) (c / 4 / 4096 % 16) + 1,
      2 * outVar (c / 4 % 4096) (c / 4 / 65536) + 1]
  else
    ((List.range 12).filter fun j =>
        (c / 4 % 4096).testBit j && !(c / 4 / 4096 % 4096).testBit j).map
      (fun j => 2 * keepVar (c / 4 % 4096) j) ++
      [2 * outVar (c / 4 % 4096) (c / 4 / 16777216) + 1,
        2 * outVar (c / 4 / 4096 % 4096) (c / 4 / 16777216)]

def baseClauseValid (c : ℕ) : Bool :=
  if c % 4 = 0 then
    codeBits (c / 4 % 4096) != 0 && decide (c / 4 / 4096 % 16 < c / 4 / 65536 % 16) &&
      decide (c / 4 / 65536 % 16 < c / 4 / 1048576) && decide (c / 4 / 1048576 < 12) &&
      (c / 4 % 4096).testBit (c / 4 / 4096 % 16) && (c / 4 % 4096).testBit (c / 4 / 65536 % 16) &&
      (c / 4 % 4096).testBit (c / 4 / 1048576)
  else if c % 4 = 1 then
    codeBits (c / 4 % 4096) != 0
  else if c % 4 = 2 then
    decide (2 ≤ c / 4 / 4096 % 16) && decide (c / 4 / 4096 % 16 < c / 4 / 65536) &&
      decide (c / 4 / 65536 < 10)
  else
    codeBits (c / 4 % 4096) != 0 &&
      (c / 4 / 4096 % 4096 &&& c / 4 % 4096 == c / 4 / 4096 % 4096) &&
      decide (2 ≤ c / 4 / 16777216) && decide (c / 4 / 16777216 < 10)

open Classical in
noncomputable def model (C : Compression Unit (fits (M := 2) (N := 5)) 2) (v : ℕ) : Bool :=
  if v % 24 < 12 then decide (pt (v % 24) ∈ C.keep (fun _ => samp (v / 24)) ())
  else decide ((C.out (fun _ => samp (v / 24)) ()).1 = hyp (v % 24 - 10))

theorem val_pos (σ : ℕ → Bool) (v : ℕ) : val σ (2 * v) = σ v := by
  unfold UnitPropagation.val
  rw [ite_eq_left (show 2 * v % 2 = 0 by omega), show 2 * v / 2 = v by omega]

theorem val_neg (σ : ℕ → Bool) (v : ℕ) : val σ (2 * v + 1) = !σ v := by
  unfold UnitPropagation.val
  rw [ite_eq_right (show ¬ (2 * v + 1) % 2 = 0 by omega), show (2 * v + 1) / 2 = v by omega]

section Model

variable (C : Compression Unit (fits (M := 2) (N := 5)) 2)

theorem model_keepVar {T j : ℕ} (hj : j < 12) :
    model C (keepVar T j) = true ↔ pt j ∈ C.keep (fun _ => samp T) () := by
  have h1 : keepVar T j % 24 = j := by unfold keepVar; omega
  have h2 : keepVar T j / 24 = T := by unfold keepVar; omega
  unfold model
  rw [h1, h2, ite_eq_left hj, decide_eq_true_iff]

theorem model_outVar {T h : ℕ} (h2 : 2 ≤ h) (h10 : h < 10) :
    model C (outVar T h) = true ↔ (C.out (fun _ => samp T) ()).1 = hyp h := by
  have e1 : outVar T h % 24 = h + 10 := by unfold outVar; omega
  have e2 : outVar T h / 24 = T := by unfold outVar; omega
  unfold model
  rw [e1, e2, ite_eq_right (show ¬ h + 10 < 12 by omega), show h + 10 - 10 = h by omega,
    decide_eq_true_iff]

theorem val_keepVar {T j : ℕ} (hj : j < 12) :
    val (model C) (2 * keepVar T j) = true ↔ pt j ∈ C.keep (fun _ => samp T) () := by
  rw [val_pos, model_keepVar C hj]

theorem val_not_keepVar {T j : ℕ} (hj : j < 12) :
    val (model C) (2 * keepVar T j + 1) = true ↔ pt j ∉ C.keep (fun _ => samp T) () := by
  rw [val_neg, Bool.not_eq_true', ← Bool.not_eq_true, model_keepVar C hj]

theorem val_outVar {T h : ℕ} (h2 : 2 ≤ h) (h10 : h < 10) :
    val (model C) (2 * outVar T h) = true ↔ (C.out (fun _ => samp T) ()).1 = hyp h := by
  rw [val_pos, model_outVar C h2 h10]

theorem val_not_outVar {T h : ℕ} (h2 : 2 ≤ h) (h10 : h < 10) :
    val (model C) (2 * outVar T h + 1) = true ↔ (C.out (fun _ => samp T) ()).1 ≠ hyp h := by
  rw [val_neg, Bool.not_eq_true', ← Bool.not_eq_true, model_outVar C h2 h10]

theorem keep_card {T : ℕ} (r : ∃ f : Unit → Thresholds 2 5, Agrees fits (fun _ => samp T) f) :
    (C.keep (fun _ => samp T) ()).card ≤ 2 := by
  have hc := C.bound _ r
  rw [Fintype.sum_unique] at hc
  exact hc

theorem out_code {T : ℕ} (r : ∃ f : Unit → Thresholds 2 5, Agrees fits (fun _ => samp T) f) :
    ∃ c, 2 ≤ c ∧ c < 10 ∧ cons c T = true ∧ (C.out (fun _ => samp T) ()).1 = hyp c := by
  obtain ⟨c, hc, cs, e⟩ := cons_of_fits (f := C.out (fun _ => samp T) ())
    fun z hz => C.correct _ r () z hz
  have cr := code_range c hc (by
    simp only [cons, Bool.and_eq_true] at cs
    rw [Bool.and_eq_true]
    exact cs.1)
  exact ⟨c, cr.1, cr.2, cs, e⟩

theorem base : ∀ c, baseClauseValid c = true → Holds (model C) (baseClause c) := by
  intro c ok
  have hT : c / 4 % 4096 < 4096 := Nat.mod_lt _ (by decide)
  by_cases t0 : c % 4 = 0
  · rw [baseClauseValid, ite_eq_left t0] at ok
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨hm, l12⟩, l23⟩, l3⟩, b1⟩, b2⟩, b3⟩ := ok
    have r := realizable_of_codeBits hT hm
    by_contra no
    have kept (j : ℕ) (hj : j < 12) (mem : 2 * keepVar (c / 4 % 4096) j + 1 ∈ baseClause c) :
        pt j ∈ C.keep (fun _ => samp (c / 4 % 4096)) () := by
      by_contra out
      exact no ⟨_, mem, (val_not_keepVar C hj).mpr out⟩
    rw [baseClause, ite_eq_left t0] at kept
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kept
    have kept1 := kept (c / 4 / 4096 % 16) (by omega) (.inl rfl)
    have kept2 := kept (c / 4 / 65536 % 16) (by omega) (.inr (.inl rfl))
    have kept3 := kept (c / 4 / 1048576) (by omega) (.inr (.inr rfl))
    have big : 2 < (C.keep (fun _ => samp (c / 4 % 4096)) ()).card :=
      two_lt_card_iff.mpr ⟨_, _, _, kept1, kept2, kept3,
        fun e => by have := pt_inj _ (by omega) _ (by omega) e; omega,
        fun e => by have := pt_inj _ (by omega) _ (by omega) e; omega,
        fun e => by have := pt_inj _ (by omega) _ (by omega) e; omega⟩
    have := keep_card C r
    omega
  by_cases t1 : c % 4 = 1
  · rw [baseClauseValid, ite_eq_right t0, ite_eq_left t1, bne_iff_ne] at ok
    obtain ⟨h, h2, h10, cs, e⟩ := out_code C (realizable_of_codeBits hT ok)
    refine ⟨2 * outVar (c / 4 % 4096) h, ?_, (val_outVar C h2 h10).mpr e⟩
    rw [baseClause, ite_eq_right t0, ite_eq_left t1]
    simp only [List.mem_map, List.mem_filter, List.mem_range]
    refine ⟨h - 2, ⟨by omega, ?_⟩, by rw [Nat.sub_add_cancel h2]⟩
    rw [testBit_codeBits (i := h - 2) hT (by omega), Nat.sub_add_cancel h2]
    exact cs
  by_cases t2 : c % 4 = 2
  · rw [baseClauseValid, ite_eq_right t0, ite_eq_right t1, ite_eq_left t2] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨h2, lt⟩, h10⟩ := ok
    have mem : baseClause c = [2 * outVar (c / 4 % 4096) (c / 4 / 4096 % 16) + 1,
        2 * outVar (c / 4 % 4096) (c / 4 / 65536) + 1] := by
      rw [baseClause, ite_eq_right t0, ite_eq_right t1, ite_eq_left t2]
    by_contra no
    rw [mem] at no
    have e1 : (C.out (fun _ => samp (c / 4 % 4096)) ()).1 = hyp (c / 4 / 4096 % 16) := by
      by_contra ne
      exact no ⟨_, List.mem_cons_self .., (val_not_outVar C h2 (by omega)).mpr ne⟩
    have e2 : (C.out (fun _ => samp (c / 4 % 4096)) ()).1 = hyp (c / 4 / 65536) := by
      by_contra ne
      exact no ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..),
        (val_not_outVar C (by omega) h10).mpr ne⟩
    have := hyp_inj ⟨h2, by omega⟩ ⟨by omega, h10⟩ (e1.symm.trans e2)
    omega
  rw [baseClauseValid, ite_eq_right t0, ite_eq_right t1, ite_eq_right t2] at ok
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hm, sub⟩, h2⟩, h10⟩ := ok
  have r := realizable_of_codeBits hT hm
  have mem : baseClause c =
      ((List.range 12).filter fun j =>
          (c / 4 % 4096).testBit j && !(c / 4 / 4096 % 4096).testBit j).map
        (fun j => 2 * keepVar (c / 4 % 4096) j) ++
        [2 * outVar (c / 4 % 4096) (c / 4 / 16777216) + 1,
          2 * outVar (c / 4 / 4096 % 4096) (c / 4 / 16777216)] := by
    rw [baseClause, ite_eq_right t0, ite_eq_right t1, ite_eq_right t2]
  by_contra no
  rw [mem] at no
  have keepOut (j : ℕ) (hj : j < 12) (inT : (c / 4 % 4096).testBit j = true)
      (notU : (c / 4 / 4096 % 4096).testBit j = false) :
      pt j ∉ C.keep (fun _ => samp (c / 4 % 4096)) () := by
    intro inK
    refine no ⟨2 * keepVar (c / 4 % 4096) j, ?_, (val_keepVar C hj).mpr inK⟩
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
    exact .inl ⟨j, ⟨hj, by rw [inT, notU]; rfl⟩, rfl⟩
  have outT : (C.out (fun _ => samp (c / 4 % 4096)) ()).1 = hyp (c / 4 / 16777216) := by
    by_contra ne
    exact no ⟨_, List.mem_append_right _ (List.mem_cons_self ..), (val_not_outVar C h2 h10).mpr ne⟩
  have outU : ¬ (C.out (fun _ => samp (c / 4 / 4096 % 4096)) ()).1 =
      hyp (c / 4 / 16777216) := by
    intro e
    exact no ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      (val_outVar C h2 h10).mpr e⟩
  have subU (j : ℕ) (hj : (c / 4 / 4096 % 4096).testBit j = true) :
      (c / 4 % 4096).testBit j = true := by
    have h := congrArg (Nat.testBit · j) sub
    simp only [Nat.testBit_and, hj, Bool.true_and] at h
    exact h
  have ks : ∀ i, C.keep (fun _ => samp (c / 4 % 4096)) i ⊆
      (fun _ => samp (c / 4 / 4096 % 4096)) i := by
    intro i e he
    cases i
    rcases mem_samp.mp (C.subset _ r () he) with rfl | rfl | ⟨j, hj, bit, rfl⟩
    · exact mem_samp.mpr (.inl rfl)
    · exact mem_samp.mpr (.inr (.inl rfl))
    · cases hU : (c / 4 / 4096 % 4096).testBit j
      · exact absurd he (keepOut j hj bit hU)
      · exact pt_mem hj hU
  have us : ∀ i, (fun _ => samp (c / 4 / 4096 % 4096)) i ⊆
      (fun (_ : Unit) => samp (c / 4 % 4096)) i := by
    intro i e he
    rcases mem_samp.mp he with rfl | rfl | ⟨j, hj, bit, rfl⟩
    · exact mem_samp.mpr (.inl rfl)
    · exact mem_samp.mpr (.inr (.inl rfl))
    · exact pt_mem hj (subU j bit)
  have stay := C.stays _ _ r ks us
  exact outU (by rw [← stay]; exact outT)

end Model

def readVar (z : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, p => (0, p)
  | n + 1, p =>
    if field z p 8 < 128 then (field z p 8, p + 8)
    else
      match readVar z n (p + 8) with
      | (v, q) => (field z p 8 - 128 + 128 * v, q)

def readLits (z : ℕ) : ℕ → ℕ → ℕ → List ℕ × ℕ
  | 0, p, _ => ([], p)
  | n + 1, p, prev =>
    match readVar z 4 p with
    | (d, q) =>
      match readLits z n q (prev + d) with
      | (ls, r) => ((prev + d) :: ls, r)

def readAntecedents (z : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, p =>
    match readVar z 4 p with
    | (h, q) => h :: readAntecedents z n q

def record (k : ℕ) : List ℕ × List ℕ :=
  match readVar (blk (k / 64)) 4 (field (off (k / 64)) (20 * (k % 64)) 20) with
  | (nl, q) =>
    match readLits (blk (k / 64)) nl q 0 with
    | (ls, r) =>
      match readVar (blk (k / 64)) 4 r with
      | (nh, s) => (ls, readAntecedents (blk (k / 64)) nh s)

def cl (k : ℕ) : List ℕ := (record k).1

def antecedents (k : ℕ) : List ℕ := (record k).2.map fun h => if h % 2 = 0 then 2 * k - h else h

def baseClauseAt (i : ℕ) : List ℕ := baseClause (baseCode i)

def baseValid (i : ℕ) : Bool := baseClauseValid (baseCode i)

def step (k : ℕ) : Bool := stepValid cl baseClauseAt antecedents baseValid k

end B0032.Five
