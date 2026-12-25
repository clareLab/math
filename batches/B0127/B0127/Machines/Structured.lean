module

public import B0127.Machines.Counter
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0127.Machines

inductive Prog where
  | inc (r : ℕ)
  | dec (r : ℕ)
  | seq (p q : Prog)
  | loop (r : ℕ) (p : Prog)

inductive Eval : Prog → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | inc (r : ℕ) (v : ℕ → ℕ) : Eval (.inc r) v (Function.update v r (v r + 1))
  | dec (r : ℕ) (v : ℕ → ℕ) : Eval (.dec r) v (Function.update v r (v r - 1))
  | seq {p q : Prog} {u v w : ℕ → ℕ} : Eval p u v → Eval q v w → Eval (.seq p q) u w
  | loopZero {r : ℕ} {p : Prog} {v : ℕ → ℕ} : v r = 0 → Eval (.loop r p) v v
  | loopStep {r : ℕ} {p : Prog} {u v w : ℕ → ℕ} :
      u r ≠ 0 → Eval p u v → Eval (.loop r p) v w → Eval (.loop r p) u w

namespace Prog

def size : Prog → ℕ
  | .inc _ => 1
  | .dec _ => 1
  | .seq p q => p.size + q.size
  | .loop _ p => p.size + 4

def compile : Prog → ℕ → ℕ → Program
  | .inc r, _, x => [.inc r x]
  | .dec r, _, x => [.dec r x x]
  | .seq p q, e, x => p.compile e (e + p.size) ++ q.compile (e + p.size) x
  | .loop r p, e, x => [.dec r (e + 1) x, .inc r (e + 2)] ++ p.compile (e + 2) (e + 2 + p.size) ++
      [.inc r (e + 3 + p.size), .dec r e e]

def maxReg : Prog → ℕ
  | .inc r => r
  | .dec r => r
  | .seq p q => max p.maxReg q.maxReg
  | .loop r p => max r p.maxReg

theorem length_compile : ∀ (p : Prog) (e x : ℕ), (p.compile e x).length = p.size
  | .inc _, _, _ => rfl
  | .dec _, _, _ => rfl
  | .seq p q, e, x => by
    simp [compile, size, length_compile p, length_compile q]
  | .loop r p, e, x => by
    simp [compile, size, length_compile p]

theorem size_pos : ∀ p : Prog, 0 < p.size
  | .inc _ => Nat.one_pos
  | .dec _ => Nat.one_pos
  | .seq p _ => Nat.add_pos_left (size_pos p) _
  | .loop _ _ => by simp [size]

end Prog

def Contains (P : Program) (e : ℕ) (c : Program) : Prop :=
  ∀ k (hk : k < c.length), P[e - 1 + k]? = some c[k]

theorem Contains.append_left {P : Program} {e : ℕ} {c d : Program} (h : Contains P e (c ++ d)) :
    Contains P e c := fun k hk => by
  rw [h k (by simp; omega), List.getElem_append_left hk]

theorem Contains.append_right {P : Program} {e : ℕ} {c d : Program} (he : 1 ≤ e)
    (h : Contains P e (c ++ d)) : Contains P (e + c.length) d := fun k hk => by
  have := h (c.length + k) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simp only [Nat.add_sub_cancel_left] at this
  rw [← this]
  congr 1
  omega

theorem Contains.get {P : Program} {e : ℕ} {c : Program} (h : Contains P e c) {k : ℕ}
    (hk : k < c.length) : P[e - 1 + k]? = some c[k] := h k hk

def stepT (P : Program) (c : Config) : Config := (step P c).getD c

theorem stepT_of_step {P : Program} {c d : Config} (h : Step P c d) : stepT P c = d := by
  rw [stepT, Step] at *
  rw [h]
  rfl

theorem step_of_instr {P : Program} {q : ℕ} {i : Instr} (h : P[q]? = some i) (m : ℕ → ℕ) :
    Step P (q + 1, m) (i.apply m) := by
  rw [Step, step_succ, h]
  rfl

theorem reflTransGen_iterate {P : Program} {c d : Config} (h : Relation.ReflTransGen (Step P) c d) :
    ∃ n, (stepT P)^[n] c = d := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [Function.iterate_succ_apply, stepT_of_step hs, hn]⟩

theorem update_pred_of_eq_zero (v : ℕ → ℕ) (r : ℕ) (h : v r = 0) :
    Function.update v r (v r - 1) = v := by
  rw [h, Nat.zero_sub, ← h, Function.update_eq_self]

theorem update_succ_pred (v : ℕ → ℕ) (r : ℕ) :
    Function.update (Function.update v r (v r + 1)) r
      (Function.update v r (v r + 1) r - 1) = v := by
  rw [Function.update_self, Function.update_idem, Nat.add_sub_cancel, Function.update_eq_self]

theorem update_pred_succ (v : ℕ → ℕ) (r : ℕ) (h : v r ≠ 0) :
    Function.update (Function.update v r (v r - 1)) r
      (Function.update v r (v r - 1) r + 1) = v := by
  rw [Function.update_self, Function.update_idem, Nat.sub_add_cancel (Nat.pos_of_ne_zero h),
    Function.update_eq_self]

theorem Contains.step {P : Program} {e : ℕ} {c : Program} (he : 1 ≤ e) (h : Contains P e c)
    {k : ℕ} (hk : k < c.length) (m : ℕ → ℕ) : Step P (e + k, m) (c[k].apply m) := by
  obtain ⟨q, hq⟩ : ∃ q, e + k = q + 1 := ⟨e + k - 1, by omega⟩
  rw [hq]
  exact step_of_instr (by rw [show q = e - 1 + k by omega]; exact h k hk) m

theorem Eval.forward {P : Program} {p : Prog} {u v : ℕ → ℕ} (h : Eval p u v) :
    ∀ {e x : ℕ}, 1 ≤ e → Contains P e (p.compile e x) →
      Relation.ReflTransGen (Step P) (e, u) (x, v) := by
  induction h with
  | inc r v =>
    intro e x he hc
    have hs := hc.step he (k := 0) (by simp [Prog.compile]) v
    simp only [Prog.compile, Nat.add_zero, List.getElem_cons_zero, Instr.apply] at hs
    exact Relation.ReflTransGen.single hs
  | dec r v =>
    intro e x he hc
    have hs := hc.step he (k := 0) (by simp [Prog.compile]) v
    simp only [Prog.compile, Nat.add_zero, List.getElem_cons_zero, Instr.apply] at hs
    by_cases hv : v r = 0
    · simp only [hv, ↓reduceIte] at hs
      rw [update_pred_of_eq_zero v r hv]
      exact Relation.ReflTransGen.single hs
    · simp only [hv, ↓reduceIte] at hs
      exact Relation.ReflTransGen.single hs
  | @seq p q u v w _ _ ihp ihq =>
    intro e x he hc
    have hp := hc.append_left
    have hq := hc.append_right he
    rw [Prog.length_compile] at hq
    exact (ihp he hp).trans (ihq (by omega) hq)
  | @loopZero r p v hv =>
    intro e x he hc
    have hs := hc.step he (k := 0) (by simp [Prog.compile]) v
    simp only [Prog.compile, Nat.add_zero, List.cons_append, List.getElem_cons_zero,
      Instr.apply] at hs
    simp only [hv, ↓reduceIte] at hs
    exact Relation.ReflTransGen.single hs
  | @loopStep r p u v w hu _ _ ihp ihl =>
    intro e x he hc
    have hlen : (Prog.loop r p).size = p.size + 4 := rfl
    have hL := Prog.length_compile (.loop r p) e x
    have hs0 := hc.step he (k := 0) (by omega) u
    simp only [Prog.compile, Nat.add_zero, List.cons_append, List.getElem_cons_zero,
      Instr.apply] at hs0
    simp only [hu, ↓reduceIte] at hs0
    have hs1 := hc.step he (k := 1) (by omega) (Function.update u r (u r - 1))
    simp only [Prog.compile, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero,
      Instr.apply] at hs1
    rw [update_pred_succ u r hu] at hs1
    have hbody : Contains P (e + 2) (p.compile (e + 2) (e + 2 + p.size)) := by
      have k₁ := (hc.append_left (c := [.dec r (e + 1) x, .inc r (e + 2)] ++
        p.compile (e + 2) (e + 2 + p.size))).append_right he
      simpa using k₁
    have hrun := ihp (by omega) hbody
    have htail : Contains P (e + 2 + p.size) [.inc r (e + 3 + p.size), .dec r e e] := by
      have k₂ := hc.append_right (c := [.dec r (e + 1) x, .inc r (e + 2)] ++
        p.compile (e + 2) (e + 2 + p.size)) he
      have hl : e + ([Instr.dec r (e + 1) x, .inc r (e + 2)] ++
          p.compile (e + 2) (e + 2 + p.size)).length = e + 2 + p.size := by
        simp only [List.length_append, List.length_cons, List.length_nil, Prog.length_compile]
        omega
      rwa [hl] at k₂
    have hs2 := htail.step (by omega) (k := 0) (by simp) v
    have hs3 := htail.step (by omega) (k := 1) (by simp) (Function.update v r (v r + 1))
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, Instr.apply] at hs2 hs3
    simp only [Function.update_self, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Function.update_idem, Function.update_eq_self] at hs3
    rw [show e + 2 + p.size + 1 = e + 3 + p.size by omega] at hs3
    have k₀ := ihl he hc
    exact Relation.ReflTransGen.head hs0 (Relation.ReflTransGen.head hs1 (hrun.trans
      (Relation.ReflTransGen.head hs2 (Relation.ReflTransGen.head hs3 k₀))))

theorem stepT_iterate_add (P : Program) (m n : ℕ) (c : Config) :
    (stepT P)^[m + n] c = (stepT P)^[m] ((stepT P)^[n] c) := Function.iterate_add_apply _ _ _ _

theorem Prog.backward : ∀ (p : Prog) {P : Program} {e x : ℕ}, 1 ≤ e →
    Contains P e (p.compile e x) → (x < e ∨ e + p.size ≤ x) → ∀ (n : ℕ) (u : ℕ → ℕ),
    ¬ (e ≤ ((stepT P)^[n] (e, u)).1 ∧ ((stepT P)^[n] (e, u)).1 < e + p.size) →
    ∃ k ≤ n, ∃ v, (stepT P)^[k] (e, u) = (x, v) ∧ Eval p u v
  | .inc r, P, e, x, he, hc, _, n, u, hn => by
    rcases n with _ | n
    · exact absurd ⟨le_refl e, by simp [size]⟩ hn
    have hs := hc.step he (k := 0) (by simp [compile]) u
    simp only [compile, Nat.add_zero, List.getElem_cons_zero, Instr.apply] at hs
    exact ⟨1, by omega, _, stepT_of_step hs, Eval.inc r u⟩
  | .dec r, P, e, x, he, hc, _, n, u, hn => by
    rcases n with _ | n
    · exact absurd ⟨le_refl e, by simp [size]⟩ hn
    have hs := hc.step he (k := 0) (by simp [compile]) u
    simp only [compile, Nat.add_zero, List.getElem_cons_zero, Instr.apply] at hs
    refine ⟨1, by omega, Function.update u r (u r - 1), ?_, Eval.dec r u⟩
    by_cases hv : u r = 0
    · simp only [hv, ↓reduceIte] at hs
      rw [update_pred_of_eq_zero u r hv]
      exact stepT_of_step hs
    · simp only [hv, ↓reduceIte] at hs
      exact stepT_of_step hs
  | .seq p q, P, e, x, he, hc, hx, n, u, hn => by
    have hp := hc.append_left
    have hq := hc.append_right he
    rw [length_compile] at hq
    have hsz : (Prog.seq p q).size = p.size + q.size := rfl
    obtain ⟨k₁, hk₁, v₁, hv₁, ev₁⟩ := p.backward he hp (Or.inr (le_refl _)) n u (fun h =>
      hn ⟨h.1, by omega⟩)
    obtain ⟨k₂, hk₂, v₂, hv₂, ev₂⟩ := q.backward (e := e + p.size) (by omega) hq
      (by omega) (n - k₁) v₁ (by
        rw [← hv₁, ← stepT_iterate_add, Nat.sub_add_cancel hk₁]
        exact fun h => hn ⟨by omega, by omega⟩)
    exact ⟨k₂ + k₁, by omega, v₂, by rw [stepT_iterate_add, hv₁, hv₂], Eval.seq ev₁ ev₂⟩
  | .loop r p, P, e, x, he, hc, hx, n, u, hn => by
    have hsz : (Prog.loop r p).size = p.size + 4 := rfl
    have hL := length_compile (.loop r p) e x
    induction n using Nat.strong_induction_on generalizing u with
    | _ n ih =>
    have hs0 := hc.step he (k := 0) (by omega) u
    simp only [compile, Nat.add_zero, List.cons_append, List.getElem_cons_zero,
      Instr.apply] at hs0
    rcases n with _ | n
    · exact absurd ⟨le_refl e, show e < e + (p.size + 4) by omega⟩ hn
    by_cases hu : u r = 0
    · simp only [hu, ↓reduceIte] at hs0
      exact ⟨1, by omega, u, stepT_of_step hs0, Eval.loopZero hu⟩
    simp only [hu, ↓reduceIte] at hs0
    have hs1 := hc.step he (k := 1) (by omega) (Function.update u r (u r - 1))
    simp only [compile, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero,
      Instr.apply] at hs1
    rw [update_pred_succ u r hu] at hs1
    have t2 : (stepT P)^[2] (e, u) = (e + 2, u) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, stepT_iterate_add]
      simp only [Function.iterate_one]
      rw [stepT_of_step hs0, stepT_of_step hs1]
    rcases n with _ | n
    · simp only [Nat.zero_add, Function.iterate_one, stepT_of_step hs0] at hn
      exact absurd ⟨Nat.le_succ e, show e + 1 < e + (p.size + 4) by omega⟩ hn
    have hbody : Contains P (e + 2) (p.compile (e + 2) (e + 2 + p.size)) := by
      have k₁ := (hc.append_left (c := [.dec r (e + 1) x, .inc r (e + 2)] ++
        p.compile (e + 2) (e + 2 + p.size))).append_right he
      simpa using k₁
    have hn2 : (stepT P)^[n] (e + 2, u) = (stepT P)^[n + 1 + 1] (e, u) := by
      rw [← t2, ← stepT_iterate_add]
    obtain ⟨k₁, hk₁, v₁, hv₁, ev₁⟩ := p.backward (by omega) hbody (Or.inr (le_refl _)) n u (by
      rw [hn2]
      exact fun h => hn ⟨by omega, by omega⟩)
    have htail : Contains P (e + 2 + p.size) [.inc r (e + 3 + p.size), .dec r e e] := by
      have k₂ := hc.append_right (c := [.dec r (e + 1) x, .inc r (e + 2)] ++
        p.compile (e + 2) (e + 2 + p.size)) he
      have hl : e + ([Instr.dec r (e + 1) x, .inc r (e + 2)] ++
          p.compile (e + 2) (e + 2 + p.size)).length = e + 2 + p.size := by
        simp only [List.length_append, List.length_cons, List.length_nil, length_compile]
        omega
      rwa [hl] at k₂
    have hs2 := htail.step (by omega) (k := 0) (by simp) v₁
    have hs3 := htail.step (by omega) (k := 1) (by simp) (Function.update v₁ r (v₁ r + 1))
    simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, Instr.apply] at hs2 hs3
    simp only [Function.update_self, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Function.update_idem, Function.update_eq_self] at hs3
    rw [show e + 2 + p.size + 1 = e + 3 + p.size by omega] at hs3
    have tk : (stepT P)^[k₁ + 2] (e, u) = (e + 2 + p.size, v₁) := by
      rw [stepT_iterate_add, t2, hv₁]
    have tk4 : (stepT P)^[2 + (k₁ + 2)] (e, u) = (e, v₁) := by
      rw [stepT_iterate_add, tk, show (2 : ℕ) = 1 + 1 from rfl, stepT_iterate_add]
      simp only [Function.iterate_one]
      rw [stepT_of_step hs2, stepT_of_step hs3]
    have hgt : 2 + (k₁ + 2) < n + 1 + 1 := by
      by_contra hle
      have h₃ : k₁ + 2 + 1 = n + 1 + 1 ∨ k₁ + 2 = n + 1 + 1 ∨ 2 + (k₁ + 2) = n + 1 + 1 := by
        omega
      rcases h₃ with h₃ | h₃ | h₃
      · rw [← h₃, show k₁ + 2 + 1 = 1 + (k₁ + 2) by omega, stepT_iterate_add, tk,
          Function.iterate_one, stepT_of_step hs2] at hn
        exact hn ⟨by omega, by omega⟩
      · rw [← h₃, tk] at hn
        exact hn ⟨by omega, by omega⟩
      · rw [← h₃, tk4] at hn
        exact hn ⟨le_refl e, by omega⟩
    obtain ⟨k', hk', w, hw, ew⟩ := ih (n + 1 + 1 - (2 + (k₁ + 2))) (by omega) v₁ (by
      rw [← tk4, ← stepT_iterate_add, Nat.sub_add_cancel (le_of_lt hgt)]
      exact hn)
    exact ⟨k' + (2 + (k₁ + 2)), by omega, w, by rw [stepT_iterate_add, tk4, hw],
      Eval.loopStep hu ev₁ ew⟩

theorem contains_self (P : Program) : Contains P 1 P := fun k hk => by
  simp [List.getElem?_eq_getElem hk]

theorem halts_compile_iff (p : Prog) (u : ℕ → ℕ) :
    Halts (p.compile 1 0) (1, u) ↔ ∃ v, Eval p u v := by
  constructor
  · rintro ⟨d, hd, hs⟩
    obtain ⟨n, hn⟩ := reflTransGen_iterate hd
    obtain ⟨k, -, v, -, ev⟩ := p.backward le_rfl (contains_self _) (Or.inl Nat.zero_lt_one) n u
      (by
        rw [hn]
        rintro ⟨h₁, h₂⟩
        obtain ⟨q, m⟩ := d
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have : 1 ≤ q := h₁; omega⟩
        obtain ⟨d', hd'⟩ := step_isSome (P := p.compile 1 0) (q := q') m
          (by rw [Prog.length_compile]; have : q' + 1 < 1 + p.size := h₂; omega)
        rw [Step] at hd'
        rw [hd'] at hs
        exact absurd hs (Option.some_ne_none _))
    exact ⟨v, ev⟩
  · rintro ⟨v, ev⟩
    exact ⟨(0, v), ev.forward le_rfl (contains_self _), step_zero _ _⟩

theorem wellFormed_compile : ∀ (p : Prog) (e x N K : ℕ), p.maxReg < K → x ≤ N →
    e + p.size ≤ N + 1 → 1 ≤ e → ∀ i ∈ p.compile e x, i.WellFormed K N
  | .inc r, e, x, N, K, hK, hx, _, _, i, hi => by
    simp only [Prog.compile, List.mem_singleton] at hi
    subst hi
    exact ⟨hK, hx⟩
  | .dec r, e, x, N, K, hK, hx, _, _, i, hi => by
    simp only [Prog.compile, List.mem_singleton] at hi
    subst hi
    exact ⟨hK, hx, hx⟩
  | .seq p q, e, x, N, K, hK, hx, hN, he, i, hi => by
    have hsz : (Prog.seq p q).size = p.size + q.size := rfl
    have hm : (Prog.seq p q).maxReg = max p.maxReg q.maxReg := rfl
    rcases List.mem_append.mp hi with hi | hi
    · exact wellFormed_compile p e (e + p.size) N K (by omega)
        (by have := Prog.size_pos q; omega) (by omega) he i hi
    · exact wellFormed_compile q (e + p.size) x N K (by omega) hx (by omega) (by omega) i hi
  | .loop r p, e, x, N, K, hK, hx, hN, he, i, hi => by
    have hsz : (Prog.loop r p).size = p.size + 4 := rfl
    have hm : (Prog.loop r p).maxReg = max r p.maxReg := rfl
    simp only [Prog.compile, List.cons_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, false_or] at hi
    rcases hi with rfl | rfl | hi | rfl | rfl
    · exact ⟨by omega, by omega, hx⟩
    · exact ⟨by omega, by omega⟩
    · exact wellFormed_compile p (e + 2) (e + 2 + p.size) N K (by omega) (by omega) (by omega)
        (by omega) i hi
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩

theorem wellFormed_compile_top (p : Prog) : WellFormed (p.compile 1 0) (p.maxReg + 1) :=
  fun i hi => wellFormed_compile p 1 0 _ _ (Nat.lt_succ_self _) (Nat.zero_le _)
    (by rw [Prog.length_compile]; omega) le_rfl i hi

end B0127.Machines
