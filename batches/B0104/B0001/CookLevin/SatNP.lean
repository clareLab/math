module

public import Mathlib
public import B0001.Statements.PNP

@[expose] public section

noncomputable section

namespace B0001.SatNP

open B0001.Statements.PNP B0001.Statements.Logic

def asg (w : List Bool) (v : Var) : Bool := w.getD v false

def litB (w : List Bool) (l : Lit) : Bool := asg w l.1 == l.2

def clauseB (w : List Bool) (c : Clause) : Bool := c.any (litB w)

def cnfB (w : List Bool) (φ : CNF) : Bool := φ.all (clauseB w)

theorem cnfB_iff (w : List Bool) (φ : CNF) : cnfB w φ = true ↔ cnfHolds (asg w) φ := by
  simp [cnfB, clauseB, litB, cnfHolds, clauseHolds, litHolds]

def chk (w : List Bool) : List Bool → Bool → ℕ → Bool → Bool → Bool
  | [], inT, _, _, atB => !inT && atB
  | [_], _, _, _, _ => false
  | true :: true :: r, _, v, cs, _ => chk w r true (v + 1) cs false
  | true :: false :: r, _, v, cs, _ => chk w r false 0 (cs || asg w v) false
  | false :: true :: r, _, v, cs, _ => chk w r false 0 (cs || !asg w v) false
  | false :: false :: r, inT, _, cs, _ => !inT && cs && chk w r false 0 false true

def tick (k : ℕ) : List Bool := (List.replicate k [true, true]).flatten

theorem tick_succ (k : ℕ) : tick (k + 1) = true :: true :: tick k := by rfl

theorem encLit_eq (l : Lit) :
    encLit l = tick l.1 ++ (if l.2 then [true, false] else [false, true]) := rfl

theorem chk_ticks (w : List Bool) : ∀ (k : ℕ) (r : List Bool) (inT : Bool) (v : ℕ)
    (cs atB : Bool), chk w (tick (k + 1) ++ r) inT v cs atB = chk w r true (v + k + 1) cs false
  | 0, r, inT, v, cs, atB => by simp [tick, chk]
  | k + 1, r, inT, v, cs, atB => by
      rw [tick_succ, List.cons_append, List.cons_append, chk, chk_ticks w k r true (v + 1) cs false]
      congr 1; omega

theorem chk_lit (w : List Bool) (l : Lit) (r : List Bool) (cs atB : Bool) :
    chk w (encLit l ++ r) false 0 cs atB = chk w r false 0 (cs || litB w l) false := by
  obtain ⟨v, b⟩ := l
  rw [encLit_eq]
  cases v with
  | zero =>
      cases b <;> simp [tick, chk, litB]
  | succ k =>
      rw [List.append_assoc, chk_ticks]
      cases b <;> simp [chk, litB]

theorem chk_clause (w : List Bool) : ∀ (c : Clause) (r : List Bool) (cs atB : Bool),
    chk w (encClause c ++ r) false 0 cs atB = ((cs || clauseB w c) && chk w r false 0 false true)
  | [], r, cs, atB => by simp [encClause, chk, clauseB]
  | l :: c, r, cs, atB => by
      have h : encClause (l :: c) ++ r = encLit l ++ (encClause c ++ r) := by
        simp [encClause]
      rw [h, chk_lit, chk_clause w c r]
      simp [clauseB, Bool.or_assoc]

theorem chk_cnf (w : List Bool) : ∀ (φ : CNF) (r : List Bool),
    chk w (encCNF φ ++ r) false 0 false true = (cnfB w φ && chk w r false 0 false true)
  | [], r => by simp [encCNF, cnfB]
  | c :: φ, r => by
      have h : encCNF (c :: φ) ++ r = encClause c ++ (encCNF φ ++ r) := by
        simp [encCNF]
      rw [h, chk_clause, chk_cnf w φ r]
      simp [cnfB, Bool.and_assoc]

theorem chk_encCNF (w : List Bool) (φ : CNF) :
    chk w (encCNF φ) false 0 false true = cnfB w φ := by
  simpa [chk] using chk_cnf w φ []

def term (b : Bool) : List Bool := if b then [true, false] else [false, true]

theorem encLit_eq' (l : Lit) : encLit l = tick l.1 ++ term l.2 := rfl

theorem chk_sound (w : List Bool) : ∀ (n : ℕ) (x : List Bool), x.length ≤ n →
    (chk w x false 0 false true = true → ∃ φ : CNF, x = encCNF φ ∧ cnfB w φ = true) ∧
    (∀ cs, chk w x false 0 cs false = true → ∃ (c : Clause) (φ : CNF),
      x = encClause c ++ encCNF φ ∧ (cs || clauseB w c) = true ∧ cnfB w φ = true) ∧
    (∀ v cs, chk w x true v cs false = true → ∃ (k : ℕ) (b : Bool) (c : Clause) (φ : CNF),
      x = tick k ++ term b ++ encClause c ++ encCNF φ ∧
        (cs || litB w (v + k, b) || clauseB w c) = true ∧ cnfB w φ = true)
  | 0, x, hx => by
      have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx0
      exact ⟨fun _ => ⟨[], rfl, rfl⟩, fun cs h => by simp [chk] at h,
        fun v cs h => by simp [chk] at h⟩
  | n + 1, x, hx => by
      match x, hx with
      | [], _ =>
          exact ⟨fun _ => ⟨[], rfl, rfl⟩, fun cs h => by simp [chk] at h,
            fun v cs h => by simp [chk] at h⟩
      | [_], _ =>
          exact ⟨fun h => by simp [chk] at h, fun cs h => by simp [chk] at h,
            fun v cs h => by simp [chk] at h⟩
      | true :: true :: r, hx =>
          obtain ⟨-, -, ih3⟩ := chk_sound w n r (by simp at hx; omega)
          refine ⟨fun h => ?_, fun cs h => ?_, fun v cs h => ?_⟩
          · obtain ⟨k, b, c, φ, hr, hs, hφ⟩ := ih3 (0 + 1) false (by simpa [chk] using h)
            refine ⟨((k + 1, b) :: c) :: φ, ?_, ?_⟩
            · rw [hr]; simp [encCNF, encClause, encLit_eq', tick_succ]
            · rw [show 0 + 1 + k = k + 1 by omega] at hs
              simp only [cnfB, List.all_cons, Bool.and_eq_true]
              refine ⟨?_, hφ⟩
              simpa [clauseB] using hs
          · obtain ⟨k, b, c, φ, hr, hs, hφ⟩ := ih3 (0 + 1) cs (by simpa [chk] using h)
            refine ⟨(k + 1, b) :: c, φ, ?_, ?_, hφ⟩
            · rw [hr]; simp [encClause, encLit_eq', tick_succ]
            · rw [show 0 + 1 + k = k + 1 by omega] at hs
              simpa [clauseB, Bool.or_assoc] using hs
          · obtain ⟨k, b, c, φ, hr, hs, hφ⟩ := ih3 (v + 1) cs (by simpa [chk] using h)
            refine ⟨k + 1, b, c, φ, ?_, ?_, hφ⟩
            · rw [hr, tick_succ]; simp
            · rw [show v + 1 + k = v + (k + 1) by omega] at hs; exact hs
      | true :: false :: r, hx =>
          obtain ⟨-, ih2, -⟩ := chk_sound w n r (by simp at hx; omega)
          refine ⟨fun h => ?_, fun cs h => ?_, fun v cs h => ?_⟩
          · obtain ⟨c, φ, hr, hs, hφ⟩ := ih2 _ (by simpa [chk] using h)
            refine ⟨((0, true) :: c) :: φ, ?_, ?_⟩
            · rw [hr]; simp [encCNF, encClause, encLit_eq', tick, term]
            · simp only [cnfB, List.all_cons, Bool.and_eq_true]
              refine ⟨?_, hφ⟩
              simpa [clauseB, litB] using hs
          · obtain ⟨c, φ, hr, hs, hφ⟩ := ih2 _ (by simpa [chk] using h)
            refine ⟨(0, true) :: c, φ, ?_, ?_, hφ⟩
            · rw [hr]; simp [encClause, encLit_eq', tick, term]
            · simpa [clauseB, litB, Bool.or_assoc] using hs
          · obtain ⟨c, φ, hr, hs, hφ⟩ := ih2 _ (by simpa [chk] using h)
            refine ⟨0, true, c, φ, ?_, ?_, hφ⟩
            · rw [hr]; simp [tick, term]
            · simpa [litB, Bool.or_assoc] using hs
      | false :: true :: r, hx =>
          obtain ⟨-, ih2, -⟩ := chk_sound w n r (by simp at hx; omega)
          refine ⟨fun h => ?_, fun cs h => ?_, fun v cs h => ?_⟩
          · obtain ⟨c, φ, hr, hs, hφ⟩ := ih2 _ (by simpa [chk] using h)
            refine ⟨((0, false) :: c) :: φ, ?_, ?_⟩
            · rw [hr]; simp [encCNF, encClause, encLit_eq', tick, term]
            · simp only [cnfB, List.all_cons, Bool.and_eq_true]
              refine ⟨?_, hφ⟩
              simpa [clauseB, litB] using hs
          · obtain ⟨c, φ, hr, hs, hφ⟩ := ih2 _ (by simpa [chk] using h)
            refine ⟨(0, false) :: c, φ, ?_, ?_, hφ⟩
            · rw [hr]; simp [encClause, encLit_eq', tick, term]
            · simpa [clauseB, litB, Bool.or_assoc] using hs
          · obtain ⟨c, φ, hr, hs, hφ⟩ := ih2 _ (by simpa [chk] using h)
            refine ⟨0, false, c, φ, ?_, ?_, hφ⟩
            · rw [hr]; simp [tick, term]
            · simpa [litB, Bool.or_assoc] using hs
      | false :: false :: r, hx =>
          obtain ⟨ih1, -, -⟩ := chk_sound w n r (by simp at hx; omega)
          refine ⟨fun h => by simp [chk] at h, fun cs h => ?_, fun v cs h => by simp [chk] at h⟩
          have h' : cs = true ∧ chk w r false 0 false true = true := by simpa [chk] using h
          obtain ⟨φ, hr, hφ⟩ := ih1 h'.2
          refine ⟨[], φ, ?_, ?_, hφ⟩
          · rw [hr]; simp [encClause]
          · simp [h'.1]

theorem chk_iff (w x : List Bool) :
    chk w x false 0 false true = true ↔ ∃ φ : CNF, encCNF φ = x ∧ cnfHolds (asg w) φ := by
  constructor
  · intro h
    obtain ⟨φ, hx, hφ⟩ := (chk_sound w x.length x le_rfl).1 h
    exact ⟨φ, hx.symm, (cnfB_iff w φ).1 hφ⟩
  · rintro ⟨φ, rfl, hφ⟩
    rw [chk_encCNF]
    exact (cnfB_iff w φ).2 hφ

theorem len_le_sum {α : Type} {L : List α} {f : α → List Bool} {a : α} (h : a ∈ L) :
    (f a).length ≤ (L.flatMap f).length := by
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨a, h, rfl⟩)

theorem var_lt_len {φ : CNF} {c : Clause} {l : Lit} (hc : c ∈ φ) (hl : l ∈ c) :
    l.1 < (encCNF φ).length := by
  have h1 : (encLit l).length ≤ (encClause c).length := by
    have := len_le_sum (f := encLit) hl
    simp only [encClause, List.length_append]; omega
  have h2 : (encClause c).length ≤ (encCNF φ).length := len_le_sum hc
  have h3 : (encLit l).length = 2 * l.1 + 2 := by
    rw [encLit_eq']
    simp [tick, term, List.length_flatten]
    cases l.2 <;> simp <;> ring
  grind

theorem asg_range (a : Var → Bool) (n v : ℕ) (hv : v < n) :
    asg ((List.range n).map a) v = a v := by
  simp [asg, List.getD_eq_getElem?_getD, hv]

theorem sat_iff_chk (x : List Bool) :
    SATLang x ↔ ∃ w : List Bool, w.length ≤ x.length ∧ chk w x false 0 false true = true := by
  constructor
  · rintro ⟨φ, rfl, a, ha⟩
    refine ⟨(List.range (encCNF φ).length).map a, by simp, (chk_iff _ _).2 ⟨φ, rfl, ?_⟩⟩
    intro c hc
    obtain ⟨l, hl, hlh⟩ := ha c hc
    exact ⟨l, hl, by
      simp only [litHolds] at hlh ⊢
      rw [asg_range a _ _ (var_lt_len hc hl)]; exact hlh⟩
  · rintro ⟨w, -, h⟩
    obtain ⟨φ, hx, hφ⟩ := (chk_iff w x).1 h
    exact ⟨φ, hx, asg w, hφ⟩

end B0001.SatNP
