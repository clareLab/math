module

public import B0001.TM2.Block

@[expose] public section

noncomputable section

namespace B0001.TM2Block

open Turing

variable {K : Type} [DecidableEq K]

abbrev u (m : ℕ) : List Bool := List.replicate m true

theorem upd_apply' (S : ∀ k, List (BΓ K k)) (a : K) (l : List Bool) (k : K) :
    Function.update S a l k = if k = a then l else S k := by grind

macro "stk_eq" : tactic =>
  `(tactic| (funext k; simp only [upd_apply']; split_ifs <;> subst_vars <;> (try simp_all)))

theorem RunsLe.stk {σ : Type} {F : Block K σ} {v v' : σ} {S S₁ S₂ : ∀ k, List (BΓ K k)} {B : ℕ}
    (h : RunsLe F v S v' S₁ B) (e : S₁ = S₂) : RunsLe F v S v' S₂ B := e ▸ h

abbrev popTest (a : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .pop a (fun _ o => o) (.branch (fun s => s.isSome) (.goto fun _ => ()) .halt)

theorem popTest_some (a : K) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (b : Bool) (l : List Bool)
    (h : S a = b :: l) :
    TM2.stepAux (popTest a) v S = ⟨some (), some b, Function.update S a l⟩ := by simp_all

theorem popTest_none (a : K) (v : Option Bool) (S : ∀ k, List (BΓ K k)) (h : S a = []) :
    TM2.stepAux (popTest a) v S = ⟨none, none, S⟩ := by simp_all

abbrev push1 (b : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .push b (fun _ => true) (.load (fun _ => none) .halt)

abbrev push2 (b c : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .push b (fun _ => true) (.push c (fun _ => true) (.load (fun _ => none) .halt))

abbrev push3 (o c : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .push o (fun _ => true) (.push o (fun _ => true) (.push c (fun _ => true)
    (.load (fun _ => none) .halt)))

theorem stepAux_push1 (b : K) (v : Option Bool) (S : ∀ k, List (BΓ K k)) :
    TM2.stepAux (push1 b) v S = ⟨none, none, Function.update S b (true :: S b)⟩ := by rfl

theorem stepAux_push2 (b c : K) (hbc : b ≠ c) (v : Option Bool) (S : ∀ k, List (BΓ K k)) :
    TM2.stepAux (push2 b c) v S =
      ⟨none, none, Function.update (Function.update S b (true :: S b)) c (true :: S c)⟩ := by
  simp [TM2.stepAux, Function.update_of_ne (Ne.symm hbc)]

theorem stepAux_push3 (o c : K) (hoc : o ≠ c) (v : Option Bool) (S : ∀ k, List (BΓ K k)) :
    TM2.stepAux (push3 o c) v S =
      ⟨none, none,
        Function.update (Function.update S o (true :: true :: S o)) c (true :: S c)⟩ := by
  simp [TM2.stepAux, Function.update_of_ne (Ne.symm hoc)]

abbrev mv (a b : K) : Block K (Option Bool) := loop (popTest a) (blk (push1 b))

theorem runs_mv {a b : K} (hab : a ≠ b) : ∀ (m : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ K k)),
    S a = u m →
    RunsLe (mv a b) v S none (Function.update (Function.update S a []) b (u m ++ S b)) (2 * m + 1)
  | 0, v, S, h => by
      have e : Function.update (Function.update S a []) b (u 0 ++ S b) = S := by stk_eq
      rw [e]; exact (RunsLe.exit (popTest_none a v S h)).mono (by omega)
  | m + 1, v, S, h => by
      have h1 := popTest_some a v S true (u m) (by simpa [List.replicate_succ] using h)
      have hb := stepAux_push1 b (some true) (Function.update S a (u m))
      have ih := runs_mv hab m none
        (Function.update (Function.update S a (u m)) b (true :: Function.update S a (u m) b))
        (by simp [upd_apply', hab])
      have r := RunsLe.iter h1 (RunsLe.blk hb) ih
      refine (r.stk ?_).mono (by omega)
      stk_eq
      all_goals simp [List.replicate_succ']

abbrev clr (a : K) : Block K (Option Bool) := loop (popTest a) (blk (.load (fun _ => none) .halt))

theorem runs_clr (a : K) : ∀ (l : List Bool) (v : Option Bool) (S : ∀ k, List (BΓ K k)), S a = l →
    RunsLe (clr a) v S none (Function.update S a []) (2 * l.length + 1)
  | [], v, S, h => by
      have e : Function.update S a [] = S := by rw [← h, Function.update_eq_self]
      rw [e]; exact (RunsLe.exit (popTest_none a v S h)).mono (by omega)
  | b :: l, v, S, h => by
      have h1 := popTest_some a v S b l h
      have hb : TM2.stepAux (TM2.Stmt.load (fun _ => none) TM2.Stmt.halt :
          TM2.Stmt (BΓ K) Unit (Option Bool)) (some b) (Function.update S a l) =
          ⟨none, none, Function.update S a l⟩ := rfl
      have ih := runs_clr a l none (Function.update S a l) (by simp)
      have r := RunsLe.iter h1 (RunsLe.blk hb) ih
      aesop

abbrev cp (a b t : K) : Block K (Option Bool) := seq (loop (popTest a) (blk (push2 b t))) (mv t a)

theorem runs_cp1 {a b t : K} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    ∀ (m : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ K k)), S a = u m →
    RunsLe (loop (popTest a) (blk (push2 b t))) v S none
      (Function.update (Function.update (Function.update S a []) b (u m ++ S b)) t (u m ++ S t))
      (2 * m + 1)
  | 0, v, S, h => by
      have e : Function.update (Function.update (Function.update S a []) b (u 0 ++ S b)) t
          (u 0 ++ S t) = S := by stk_eq
      rw [e]; exact (RunsLe.exit (popTest_none a v S h)).mono (by omega)
  | m + 1, v, S, h => by
      have h1 := popTest_some a v S true (u m) (by simpa [List.replicate_succ] using h)
      have hb := stepAux_push2 b t hbt (some true) (Function.update S a (u m))
      have ih := runs_cp1 hab hat hbt m none
        (Function.update (Function.update (Function.update S a (u m)) b
          (true :: Function.update S a (u m) b)) t (true :: Function.update S a (u m) t))
        (by simp [upd_apply', hab, hat])
      have r := RunsLe.iter h1 (RunsLe.blk hb) ih
      refine (r.stk ?_).mono (by omega)
      stk_eq
      all_goals simp [List.replicate_succ']

theorem runs_cp {a b t : K} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (m : ℕ) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)) (h : S a = u m) (ht : S t = []) :
    RunsLe (cp a b t) v S none (Function.update S b (u m ++ S b)) (4 * m + 2) := by
  have r1 := runs_cp1 hab hat hbt m v S h
  have r2 := runs_mv (Ne.symm hat) m none
    (Function.update (Function.update (Function.update S a []) b (u m ++ S b)) t (u m ++ S t))
    (by simp [ht])
  have r := r1.seq r2
  refine (r.stk ?_).mono (by omega)
  stk_eq

def pushU (a : K) : ℕ → TM2.Stmt (BΓ K) Unit (Option Bool)
  | 0 => .load (fun _ => none) .halt
  | c + 1 => .push a (fun _ => true) (pushU a c)

theorem stepAux_pushU (a : K) : ∀ (c : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ K k)),
    TM2.stepAux (pushU a c) v S = ⟨none, none, Function.update S a (u c ++ S a)⟩
  | 0, v, S => by simp [pushU, TM2.stepAux]
  | c + 1, v, S => by
      simp only [pushU, TM2.stepAux]
      rw [stepAux_pushU a c]
      congr 1
      stk_eq
      all_goals simp [List.replicate_succ']

def pushBits (o : K) : List Bool → TM2.Stmt (BΓ K) Unit (Option Bool)
  | [] => .load (fun _ => none) .halt
  | b :: bs => .push o (fun _ => b) (pushBits o bs)

theorem stepAux_pushBits (o : K) : ∀ (bs : List Bool) (v : Option Bool) (S : ∀ k, List (BΓ K k)),
    TM2.stepAux (pushBits o bs) v S = ⟨none, none, Function.update S o (bs.reverse ++ S o)⟩
  | [], v, S => by simp [pushBits, TM2.stepAux]
  | b :: bs, v, S => by
      simp only [pushBits, TM2.stepAux]
      rw [stepAux_pushBits o bs]
      simp

abbrev ticks (a o t : K) : Block K (Option Bool) :=
  seq (loop (popTest a) (blk (push3 o t))) (mv t a)

theorem runs_ticks1 {a o t : K} (hao : a ≠ o) (hat : a ≠ t) (hot : o ≠ t) :
    ∀ (m : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ K k)), S a = u m →
    RunsLe (loop (popTest a) (blk (push3 o t))) v S none
      (Function.update (Function.update (Function.update S a []) o (u (2 * m) ++ S o)) t
        (u m ++ S t)) (2 * m + 1)
  | 0, v, S, h => by
      have e : Function.update (Function.update (Function.update S a []) o (u (2 * 0) ++ S o)) t
          (u 0 ++ S t) = S := by stk_eq
      rw [e]; exact (RunsLe.exit (popTest_none a v S h)).mono (by omega)
  | m + 1, v, S, h => by
      have h1 := popTest_some a v S true (u m) (by simpa [List.replicate_succ] using h)
      have hb := stepAux_push3 o t hot (some true) (Function.update S a (u m))
      have ih := runs_ticks1 hao hat hot m none
        (Function.update (Function.update (Function.update S a (u m)) o
          (true :: true :: Function.update S a (u m) o)) t (true :: Function.update S a (u m) t))
        (by simp [upd_apply', hao, hat])
      have r := RunsLe.iter h1 (RunsLe.blk hb) ih
      refine (r.stk ?_).mono (by omega)
      stk_eq
      all_goals simp [List.replicate_succ', show 2 * (m + 1) = 2 * m + 1 + 1 by ring]

theorem runs_ticks {a o t : K} (hao : a ≠ o) (hat : a ≠ t) (hot : o ≠ t) (m : ℕ) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)) (h : S a = u m) (ht : S t = []) :
    RunsLe (ticks a o t) v S none (Function.update S o (u (2 * m) ++ S o)) (4 * m + 2) := by
  have r1 := runs_ticks1 hao hat hot m v S h
  have r2 := runs_mv (Ne.symm hat) m none
    (Function.update (Function.update (Function.update S a []) o (u (2 * m) ++ S o)) t (u m ++ S t))
    (by simp [ht])
  have r := r1.seq r2
  refine (r.stk ?_).mono (by omega)
  stk_eq

end B0001.TM2Block
