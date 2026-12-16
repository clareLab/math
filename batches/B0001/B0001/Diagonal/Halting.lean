import Mathlib
import B0001.Statements.Halting
import B0001.Machine.Compile
import B0001.Machine.Bridge

namespace B0001.Halting

open Turing Computability B0001.Statements.PNP B0001.Statements.Halting B0001.Univ

theorem hw_prog {f : Word → Bool}
    (M : TM2Computable (encodingList Bool).encode encodingBoolBool.encode f) :
    ∃ P : Prog, ∀ x : Word, ∃ t : ℕ, HaltsWithin P (x.map bitCode) t [bitCode (f x)] := by
  obtain ⟨P, c, -, hP⟩ := compileSpec M.tm Bool Bool bitCode bitCode bitCode_injective
    bitCode_injective M.inputAlphabet M.outputAlphabet
  exact ⟨P, fun x => ⟨c * ((M.outputsFun x).steps + x.length + 1),
    hP x [f x] (M.outputsFun x).steps ⟨⟨M.outputsFun x, le_rfl⟩⟩⟩⟩

def hw_relI (L : ℕ) : Instr → Instr
  | .halt => .jump L
  | .jump m => .jump (min m L)
  | .push k s m => .push k s (min m L)
  | .pop k e tbl => .pop k (min e L) (tbl.map fun m => min m L)

def hw_tail (L : ℕ) : Prog := [.pop 1 (L + 1) [L + 1, L + 2], .halt, .jump (L + 2)]

def hw_flip (P : Prog) : Prog := P.map (hw_relI P.length) ++ hw_tail P.length

theorem hw_getD_lt (P : Prog) {n : ℕ} (h : n < P.length) :
    (hw_flip P).getD n .halt = hw_relI P.length (P.getD n .halt) := by
  unfold hw_flip
  grind

theorem hw_getD_tail (P : Prog) (i : ℕ) :
    (hw_flip P).getD (P.length + i) .halt = (hw_tail P.length).getD i .halt := by
  unfold hw_flip
  grind

theorem hw_getD_pop (P : Prog) :
    (hw_flip P).getD P.length .halt = .pop 1 (P.length + 1) [P.length + 1, P.length + 2] :=
  hw_getD_tail P 0

theorem hw_getD_halt (P : Prog) : (hw_flip P).getD (P.length + 1) .halt = .halt :=
  hw_getD_tail P 1

theorem hw_getD_loop (P : Prog) :
    (hw_flip P).getD (P.length + 2) .halt = .jump (P.length + 2) :=
  hw_getD_tail P 2

theorem hw_getD_map (L : ℕ) : ∀ (tbl : List ℕ) (a : ℕ),
    (tbl.map fun m => min m L).getD a 0 = min (tbl.getD a 0) L
  | [], _ => (Nat.zero_min L).symm
  | _ :: _, 0 => rfl
  | _ :: tbl, a + 1 => hw_getD_map L tbl a

def hw_pc (L : ℕ) : Option ℕ → ℕ
  | none => L
  | some n => min n L

def hw_cfg (L : ℕ) (c : Cfg) : Cfg := ⟨some (hw_pc L c.pc), c.stk⟩

theorem hw_cfg_in {L n : ℕ} (stk : ℕ → List ℕ) (h : n < L) :
    hw_cfg L ⟨some n, stk⟩ = ⟨some n, stk⟩ := by
  show (⟨some (min n L), stk⟩ : Cfg) = ⟨some n, stk⟩
  rw [Nat.min_eq_left h.le]

theorem hw_cfg_out {L : ℕ} {c : Cfg} (h : ∀ n, c.pc = some n → L ≤ n) :
    hw_cfg L c = ⟨some L, c.stk⟩ := by
  obtain ⟨pc, stk⟩ := c
  cases pc with
  | none => rfl
  | some n =>
      show (⟨some (min n L), stk⟩ : Cfg) = ⟨some L, stk⟩
      rw [Nat.min_eq_right (h n rfl)]

theorem hw_cfg_init (L : ℕ) (e : List ℕ) : hw_cfg L (init e) = init e := by rfl

theorem hw_step_sim (P : Prog) {n : ℕ} (stk : ℕ → List ℕ) (h : n < P.length) :
    step (hw_flip P) ⟨some n, stk⟩ = hw_cfg P.length (step P ⟨some n, stk⟩) := by
  have hQ := hw_getD_lt P h
  cases hI : P.getD n .halt with
  | halt =>
      rw [hI] at hQ
      simp only [hw_relI] at hQ
      rw [uc_step_halt hI]
      exact uc_step_jump hQ
  | jump m =>
      rw [hI] at hQ
      simp only [hw_relI] at hQ
      rw [uc_step_jump hI]
      exact uc_step_jump hQ
  | push k s m =>
      rw [hI] at hQ
      simp only [hw_relI] at hQ
      rw [uc_step_push hI]
      exact uc_step_push hQ
  | pop k e tbl =>
      rw [hI] at hQ
      simp only [hw_relI] at hQ
      cases hs : stk k with
      | nil =>
          rw [uc_step_pop_nil hI hs]
          exact uc_step_pop_nil hQ hs
      | cons a r =>
          rw [uc_step_pop_cons hI hs, uc_step_pop_cons hQ hs, hw_getD_map]
          rfl

theorem hw_step_out (P : Prog) {c : Cfg} (h : ∀ n, c.pc = some n → P.length ≤ n) :
    step P c = ⟨none, c.stk⟩ := by
  obtain ⟨pc, stk⟩ := c
  cases pc with
  | none => rfl
  | some n => exact uc_step_halt (List.getD_eq_default _ _ (h n rfl))

theorem hw_iter_none (P : Prog) (stk : ℕ → List ℕ) (t : ℕ) :
    (step P)^[t] ⟨none, stk⟩ = ⟨none, stk⟩ :=
  Function.iterate_fixed (show step P ⟨none, stk⟩ = ⟨none, stk⟩ from rfl) t

theorem hw_reach_gen (P : Prog) : ∀ (t : ℕ) (c : Cfg), ((step P)^[t] c).pc = none →
    ∃ t', (step (hw_flip P))^[t'] (hw_cfg P.length c) =
      ⟨some P.length, ((step P)^[t] c).stk⟩ := by
  intro t
  induction t with
  | zero =>
      intro c hc
      have hc' : c.pc = none := hc
      have hout : ∀ n, c.pc = some n → P.length ≤ n := by simp_all
      refine ⟨0, ?_⟩
      show hw_cfg P.length c = ⟨some P.length, c.stk⟩
      exact hw_cfg_out hout
  | succ t ih =>
      intro c hc
      rw [Function.iterate_succ_apply] at hc ⊢
      by_cases hin : ∀ n, c.pc = some n → P.length ≤ n
      · refine ⟨0, ?_⟩
        rw [hw_step_out P hin, hw_iter_none]
        show hw_cfg P.length c = ⟨some P.length, c.stk⟩
        exact hw_cfg_out hin
      · obtain ⟨n, hn, hlt⟩ : ∃ n, c.pc = some n ∧ n < P.length := by simp_all
        obtain ⟨pc, stk⟩ := c
        simp only at hn
        subst hn
        obtain ⟨t', ht'⟩ := ih (step P ⟨some n, stk⟩) hc
        refine ⟨t' + 1, ?_⟩
        rw [Function.iterate_succ_apply, hw_cfg_in stk hlt, hw_step_sim P stk hlt]
        exact ht'

theorem hw_reach (P : Prog) (e : List ℕ) {t : ℕ} (h : (runFor P e t).pc = none) :
    ∃ t', (step (hw_flip P))^[t'] (init e) = ⟨some P.length, (runFor P e t).stk⟩ := by
  obtain ⟨t', ht'⟩ := hw_reach_gen P t (init e) h
  aesop

theorem hw_tail_halts (P : Prog) {stk : ℕ → List ℕ} {r : List ℕ} (h : stk 1 = 0 :: r) :
    (step (hw_flip P))^[2] ⟨some P.length, stk⟩ = ⟨none, Function.update stk 1 r⟩ := by
  show step (hw_flip P) (step (hw_flip P) ⟨some P.length, stk⟩) = _
  rw [uc_step_pop_cons (hw_getD_pop P) h]
  show step (hw_flip P) ⟨some (P.length + 1), Function.update stk 1 r⟩ = _
  exact uc_step_halt (hw_getD_halt P)

theorem hw_tail_loops (P : Prog) {stk : ℕ → List ℕ} {r : List ℕ} (h : stk 1 = 1 :: r) (t : ℕ) :
    (step (hw_flip P))^[t + 1] ⟨some P.length, stk⟩ =
      ⟨some (P.length + 2), Function.update stk 1 r⟩ := by
  induction t with
  | zero => exact uc_step_pop_cons (hw_getD_pop P) h
  | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      exact uc_step_jump (hw_getD_loop P)

theorem hw_flip_halts {P : Prog} {e : List ℕ} {t : ℕ} (h : HaltsWithin P e t [0]) :
    ∃ (t' : ℕ) (o : List ℕ), HaltsWithin (hw_flip P) e t' o := by
  obtain ⟨t', ht'⟩ := hw_reach P e h.1
  have h3 : runFor (hw_flip P) e (2 + t') = ⟨none, Function.update (runFor P e t).stk 1 []⟩ :=
    uc_iter_trans ht' (hw_tail_halts P (stk := (runFor P e t).stk) h.2)
  exact ⟨2 + t', _, congrArg Cfg.pc h3, rfl⟩

theorem hw_flip_loops {P : Prog} {e : List ℕ} {t : ℕ} (h : HaltsWithin P e t [1]) :
    ¬ ∃ (t' : ℕ) (o : List ℕ), HaltsWithin (hw_flip P) e t' o := by
  rintro ⟨s, o, hs, -⟩
  obtain ⟨t', ht'⟩ := hw_reach P e h.1
  have h3 : runFor (hw_flip P) e (s + 1 + t') =
      ⟨some (P.length + 2), Function.update (runFor P e t).stk 1 []⟩ :=
    uc_iter_trans ht' (hw_tail_loops P (stk := (runFor P e t).stk) h.2 s)
  have h4 : (runFor (hw_flip P) e (s + 1 + t')).pc = none := by
    rw [runFor_halted (hw_flip P) e hs (s + 1 + t') (by omega)]
    exact hs
  exact Option.some_ne_none _ ((congrArg Cfg.pc h3).symm.trans h4)

theorem hw_halts_code (D : Prog) (x : Word) :
    Halts (toWord D) x ↔ ∃ (t : ℕ) (o : List ℕ), HaltsWithin D (x.map bitCode) t o := by
  have e : ∀ (t : ℕ) (o : List ℕ),
      B0001.Statements.Stack.HaltsWithin (B0001.Statements.Stack.ofWord (toWord D))
        (x.map B0001.Statements.Stack.bitCode) t o ↔ HaltsWithin D (x.map bitCode) t o := by
    intro t o
    have h := stackBridge (toWord D) (x.map bitCode) t o
    rw [ofWord_toWord] at h
    exact h
  constructor
  · rintro ⟨t, o, h⟩
    exact ⟨t, o, (e t o).1 h⟩
  · rintro ⟨t, o, h⟩
    exact ⟨t, o, (e t o).2 h⟩

theorem hw_flip_iff {f : Word → Bool} {P : Prog}
    (hP : ∀ x : Word, ∃ t : ℕ, HaltsWithin P (x.map bitCode) t [bitCode (f x)]) (x : Word) :
    Halts (toWord (hw_flip P)) x ↔ f x = false := by
  obtain ⟨t, ht⟩ := hP x
  cases hfx : f x with
  | false =>
      rw [hfx] at ht
      exact ⟨fun _ => rfl, fun _ => (hw_halts_code (hw_flip P) x).2 (hw_flip_halts ht)⟩
  | true =>
      rw [hfx] at ht
      exact ⟨fun hh => absurd ((hw_halts_code (hw_flip P) x).1 hh) (hw_flip_loops ht),
        fun hh => Bool.noConfusion hh⟩

theorem haltingUndecidable : B0001.Statements.Halting.HaltingUndecidable := by
  rintro ⟨f, ⟨M⟩, hf⟩
  obtain ⟨P, hP⟩ := hw_prog M
  have h := (hf (toWord (hw_flip P))).trans (hw_flip_iff hP (toWord (hw_flip P)))
  grind

end B0001.Halting
