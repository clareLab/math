import Mathlib
import B0001.Statements.Halting
import B0001.Machine.Compile
import B0001.Search.Ctl
import B0001.Reductions.ConcatKt

noncomputable section

namespace B0001.Halting

open Turing Computability B0001.TM2Block B0001.Univ B0001.Concat

theorem bw_pow_le (A d : ℕ) : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → A * (L + 1) ^ d ≤ 2 ^ L := by
  refine ⟨2 * (A * (2 * d + 1) ^ d), fun L hL => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = L / (2 * d + 1) := ⟨_, rfl⟩
  have hm := Nat.div_add_mod L (2 * d + 1)
  have hr := Nat.mod_lt L (show 0 < 2 * d + 1 by omega)
  rw [← hq] at hm
  have e1 : (2 * d + 1) * (q + 1) = (2 * d + 1) * q + (2 * d + 1) := by ring
  have e2 : (2 * d + 1) * q = q * d + q * d + q := by ring
  have h1 : L + 1 ≤ (2 * d + 1) * (q + 1) := by omega
  have h2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have h3 : q * d + q * d ≤ L := by omega
  have h4 : (L + 1) ^ d ≤ (2 * d + 1) ^ d * 2 ^ (q * d) := by
    calc (L + 1) ^ d ≤ ((2 * d + 1) * 2 ^ q) ^ d :=
          Nat.pow_le_pow_left (h1.trans (Nat.mul_le_mul_left _ h2)) d
      _ = (2 * d + 1) ^ d * 2 ^ (q * d) := by rw [mul_pow, ← pow_mul]
  have h5 : A * (2 * d + 1) ^ d ≤ 2 ^ (A * (2 * d + 1) ^ d) := Nat.lt_two_pow_self.le
  calc A * (L + 1) ^ d ≤ A * ((2 * d + 1) ^ d * 2 ^ (q * d)) := Nat.mul_le_mul_left A h4
    _ = A * (2 * d + 1) ^ d * 2 ^ (q * d) := by ring
    _ ≤ 2 ^ (A * (2 * d + 1) ^ d) * 2 ^ (q * d) := Nat.mul_le_mul_right _ h5
    _ = 2 ^ (A * (2 * d + 1) ^ d + q * d) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem bw_fit (C : ℕ) : ∃ N₀ : ℕ, ∀ n L : ℕ, N₀ ≤ n → 2 ^ L ≤ 2 * n →
    2048 * (L * (L + 8) + 2 * C + 3) ^ 2 ≤ n := by
  obtain ⟨L₀, h₀⟩ := bw_pow_le (2 * (2048 * (2 * C + 11) ^ 2)) 4
  have key : ∀ L : ℕ, 2048 * (L * (L + 8) + 2 * C + 3) ^ 2 ≤
      2048 * (2 * C + 11) ^ 2 * (L + 1) ^ 4 := by grind
  refine ⟨2048 * (2 * C + 11) ^ 2 * (L₀ + 1) ^ 4, fun n L hn hL => ?_⟩
  rcases Nat.lt_or_ge L L₀ with h | h
  · calc 2048 * (L * (L + 8) + 2 * C + 3) ^ 2
        ≤ 2048 * (2 * C + 11) ^ 2 * (L + 1) ^ 4 := key L
      _ ≤ 2048 * (2 * C + 11) ^ 2 * (L₀ + 1) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
      _ ≤ n := hn
  grind

def bw_fold (m : ℕ) (l : List Bool) : ℕ := l.foldl (fun a b => a * 2 + (if b then 1 else 0)) m

def bw_val (x : List Bool) : ℕ := bw_fold 0 x

def bw_unary (x : List Bool) : List Bool := List.replicate (bw_val x) true

theorem bw_val_snoc (x : List Bool) (b : Bool) :
    bw_val (x ++ [b]) = bw_val x * 2 + (if b then 1 else 0) := by
  simp [bw_val, bw_fold, List.foldl_append]

theorem bw_bin : ∀ n : ℕ, 0 < n → ∃ x : List Bool, bw_val x = n ∧ 2 ^ x.length ≤ 2 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge n 2 with h | h
      · have h1 : n = 1 := by omega
        subst h1
        exact ⟨[true], by simp [bw_val, bw_fold], by simp⟩
      · obtain ⟨x, hv, hl⟩ := ih (n / 2) (by omega) (by omega)
        have hb : (if decide (n % 2 = 1) = true then 1 else 0) = n % 2 := by grind
        refine ⟨x ++ [decide (n % 2 = 1)], ?_, ?_⟩
        · rw [bw_val_snoc, hv, hb]
          omega
        grind

inductive bw_K
  | inp
  | out
  | acc
  | tmp
  deriving DecidableEq

instance : Fintype bw_K :=
  ⟨{.inp, .out, .acc, .tmp}, fun k => by cases k <;> simp⟩

def bw_S (l o : List Bool) (a t : ℕ) : ∀ k : bw_K, List (BΓ bw_K k)
  | .inp => l
  | .out => o
  | .acc => u a
  | .tmp => u t

def bw_bit : TM2.Stmt (BΓ bw_K) Unit (Option Bool) :=
  .branch (fun s => s == some true) (push1 bw_K.tmp) (.load (fun _ => none) .halt)

def bw_round : Block bw_K (Option Bool) :=
  seq (blk bw_bit) (seq (Search.SC.scale bw_K.acc bw_K.tmp 2) (mv bw_K.tmp bw_K.acc))

def bw_conv : Block bw_K (Option Bool) :=
  seq (loop (popTest bw_K.inp) bw_round) (mv bw_K.acc bw_K.out)

theorem bw_bit_true (S : ∀ k, List (BΓ bw_K k)) :
    TM2.stepAux bw_bit (some true) S =
      ⟨none, none, Function.update S bw_K.tmp (true :: S bw_K.tmp)⟩ := by rfl

theorem bw_bit_false (S : ∀ k, List (BΓ bw_K k)) :
    TM2.stepAux bw_bit (some false) S = ⟨none, none, S⟩ := by rfl

theorem bw_round_run (b : Bool) (l : List Bool) (m : ℕ) (S : ∀ k, List (BΓ bw_K k))
    (hi : S bw_K.inp = l) (ho : S bw_K.out = []) (ha : S bw_K.acc = u m) (ht : S bw_K.tmp = []) :
    ∃ B, RunsLe bw_round (some b) S none (bw_S l [] (m * 2 + (if b then 1 else 0)) 0) B := by
  cases b
  · have r1 : RunsLe (blk bw_bit) (some false) S none S 1 := RunsLe.blk (bw_bit_false S)
    have r2 := Search.SC.runs_scale (a := bw_K.acc) (b := bw_K.tmp) (by decide) 2 m none S ha
    have r3 := runs_mv (a := bw_K.tmp) (b := bw_K.acc) (by decide) (m * 2) none
      (Function.update (Function.update S bw_K.acc []) bw_K.tmp (u (m * 2) ++ S bw_K.tmp))
      (by simp [ht])
    refine ⟨_, (r1.seq (r2.seq r3)).stk ?_⟩
    funext k
    cases k <;> simp [bw_S, hi, ho, ht]
  · have r1 : RunsLe (blk bw_bit) (some true) S none
        (Function.update S bw_K.tmp (true :: S bw_K.tmp)) 1 := RunsLe.blk (bw_bit_true S)
    have r2 := Search.SC.runs_scale (a := bw_K.acc) (b := bw_K.tmp) (by decide) 2 m none
      (Function.update S bw_K.tmp (true :: S bw_K.tmp)) (by simp [ha])
    have r3 := runs_mv (a := bw_K.tmp) (b := bw_K.acc) (by decide) (m * 2 + 1) none
      (Function.update (Function.update (Function.update S bw_K.tmp (true :: S bw_K.tmp))
        bw_K.acc []) bw_K.tmp
        (u (m * 2) ++ Function.update S bw_K.tmp (true :: S bw_K.tmp) bw_K.tmp))
      (by simp [ht, List.replicate_succ'])
    refine ⟨_, (r1.seq (r2.seq r3)).stk ?_⟩
    funext k
    cases k <;> simp [bw_S, hi, ho, ht]

theorem bw_loop_run : ∀ (l : List Bool) (m : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ bw_K k)),
    S bw_K.inp = l → S bw_K.out = [] → S bw_K.acc = u m → S bw_K.tmp = [] →
    ∃ B, RunsLe (loop (popTest bw_K.inp) bw_round) v S none (bw_S [] [] (bw_fold m l) 0) B
  | [], m, v, S, hi, ho, ha, ht => by
      refine ⟨1, (RunsLe.exit (popTest_none bw_K.inp v S hi)).stk ?_⟩
      funext k
      cases k <;> simp [bw_S, bw_fold, hi, ho, ha, ht]
  | b :: l, m, v, S, hi, ho, ha, ht => by
      have h1 := popTest_some bw_K.inp v S b l hi
      obtain ⟨B₁, hb⟩ := bw_round_run b l m (Function.update S bw_K.inp l) (by simp)
        (by simp [ho]) (by simp [ha]) (by simp [ht])
      obtain ⟨B₂, ih⟩ := bw_loop_run l (m * 2 + (if b then 1 else 0)) none
        (bw_S l [] (m * 2 + (if b then 1 else 0)) 0) rfl rfl rfl rfl
      exact ⟨_, RunsLe.iter h1 hb ih⟩

theorem bw_conv_run (x : List Bool) :
    ∃ B, RunsLe bw_conv none (fun k => if k = bw_K.inp then x else []) none
      (fun k => if k = bw_K.out then bw_unary x else []) B := by
  obtain ⟨B₁, h1⟩ := bw_loop_run x 0 none (fun k => if k = bw_K.inp then x else [])
    (by simp) (by simp) (by simp) (by simp)
  have h2 := runs_mv (a := bw_K.acc) (b := bw_K.out) (by decide) (bw_fold 0 x) none
    (bw_S [] [] (bw_fold 0 x) 0) rfl
  refine ⟨_, (h1.seq h2).stk ?_⟩
  funext k
  cases k <;> simp [bw_S, bw_unary, bw_val]

def bw_tm {K : Type} [DecidableEq K] [Fintype K] (D : Block K (Option Bool)) (kin kout : K)
    (f : List Bool → List Bool)
    (h : ∀ x : List Bool, ∃ B, RunsLe D none (fun k => if k = kin then x else []) none
      (fun k => if k = kout then f x else []) B) :
    TM2Computable (encodingList Bool).encode (encodingList Bool).encode f where
  tm := toTM D kin kout none
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  outputsFun := fun x => by
    have ho := toTM_outputs D kin kout none x (f x) _ (h x).choose_spec
    have e1 : List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode x) = x := by aesop
    have e2 : List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode (f x)) = f x := by aesop
    refine ⟨ho.choose, ?_⟩
    show (flip bind (TM2.step D.code))^[ho.choose]
        (some (initList (toTM D kin kout none) (List.map (Equiv.refl Bool).invFun
          ((encodingList Bool).encode x)))) =
      some (haltList (toTM D kin kout none) (List.map (Equiv.refl Bool).invFun
          ((encodingList Bool).encode (f x))))
    grind

def bw_convTM : TM2Computable (encodingList Bool).encode (encodingList Bool).encode bw_unary :=
  bw_tm bw_conv bw_K.inp bw_K.out bw_unary bw_conv_run

section Comp

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ}

def bw_comp (M₁ : TM2Computable ea eb f) (M₂ : TM2Computable eb ec g) (d : βΓ) :
    TM2Computable ea ec (g ∘ f) where
  tm := TMComp.compTM M₁.tm M₂.tm (fun x => M₂.inputAlphabet.symm (M₁.outputAlphabet x))
    (M₂.inputAlphabet.symm d)
  inputAlphabet := M₁.inputAlphabet
  outputAlphabet := M₂.outputAlphabet
  outputsFun := fun a =>
    let h₁ := M₁.outputsFun a
    let h₂ := M₂.outputsFun (f a)
    { steps := h₂.steps + (((eb (f a)).length + 1) + (((eb (f a)).length + 1) + h₁.steps))
      evals_in_steps := by
        have e := TMComp.comp_run M₁.tm M₂.tm
          (fun x => M₂.inputAlphabet.symm (M₁.outputAlphabet x)) (M₂.inputAlphabet.symm d)
          (List.map M₁.inputAlphabet.invFun (ea a)) (List.map M₁.outputAlphabet.invFun (eb (f a)))
          (List.map M₂.inputAlphabet.invFun (eb (f a)))
          (List.map M₂.outputAlphabet.invFun (ec (g (f a))))
          (by simp [List.map_map, Function.comp_def]) h₁.steps h₂.steps
          h₁.evals_in_steps h₂.evals_in_steps
        aesop }

end Comp

theorem bw_compile {f : List Bool → List Bool}
    (M : TM2Computable (encodingList Bool).encode (encodingList Bool).encode f) :
    ∃ P : Prog, ∀ x : List Bool, ∃ t : ℕ,
      HaltsWithin P (x.map bitCode) t ((f x).map bitCode) := by
  obtain ⟨P, c, -, hP⟩ := compileSpec M.tm Bool Bool bitCode bitCode bitCode_injective
    bitCode_injective M.inputAlphabet M.outputAlphabet
  exact ⟨P, fun x => ⟨_, hP x (f x) (M.outputsFun x).steps ⟨⟨M.outputsFun x, le_refl _⟩⟩⟩⟩

def bw_push : ℕ → List Bool → Prog
  | _, [] => []
  | i, b :: w => Instr.push 1 (bitCode b) (i + 1) :: bw_push (i + 1) w

theorem bw_push_length : ∀ (w : List Bool) (i : ℕ), (bw_push i w).length = w.length
  | [], _ => rfl
  | _ :: w, i => by simp [bw_push, bw_push_length w (i + 1)]

theorem bw_push_getD : ∀ (w : List Bool) (i j : ℕ), j < w.length →
    (bw_push i w).getD j .halt = .push 1 (bitCode (w.getD j false)) (i + j + 1)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | b :: w, i, j + 1, h => by
      have ih := bw_push_getD w (i + 1) j (Nat.lt_of_succ_lt_succ h)
      simp only [bw_push, List.getD_cons_succ]
      grind

theorem bw_push_lt (w : List Bool) (i : ℕ) : la_PushLt 2 (bw_push i w) := by
  intro m k a n h
  rcases Nat.lt_or_ge m w.length with hm | hm
  · rw [bw_push_getD w i m hm] at h
    cases h
    cases w.getD m false <;> decide
  · rw [List.getD_eq_default _ _ (by rw [bw_push_length]; exact hm)] at h
    cases h

theorem bw_push_size : ∀ (w : List Bool) (i : ℕ),
    (toWord (bw_push i w)).length ≤ w.length * (i + w.length + 8)
  | [], _ => by simp [bw_push, toWord]
  | b :: w, i => by
      have ih := bw_push_size w (i + 1)
      have hb : bitCode b ≤ 1 := by cases b <;> decide
      have e : (w.length + 1) * (i + (w.length + 1) + 8) =
          w.length * (i + 1 + w.length + 8) + (i + w.length + 9) := by ring
      rw [bw_push, la_toWord_cons, List.length_append, List.length_cons, e]
      simp only [wInstr, List.length_append, la_wNum_len]
      omega

theorem bw_push_iter (P : Prog) : ∀ (w : List Bool) (i : ℕ) (S : ℕ → List ℕ),
    (∀ j, j < w.length →
      P.getD (i + j) .halt = .push 1 (bitCode (w.getD j false)) (i + j + 1)) →
    (step P)^[w.length] ⟨some i, S⟩ =
      ⟨some (i + w.length), Function.update S 1 ((w.map bitCode).reverse ++ S 1)⟩
  | [], i, S, _ => by simp
  | b :: w, i, S, h => by
      have h0 : P.getD i .halt = .push 1 (bitCode b) (i + 1) := h 0 (Nat.succ_pos _)
      have ih := bw_push_iter P w (i + 1) (Function.update S 1 (bitCode b :: S 1)) (fun j hj => by
        have hj' := h (j + 1) (Nat.succ_lt_succ hj)
        grind)
      have e1 : i + 1 + w.length = i + (w.length + 1) := by omega
      rw [List.length_cons, Function.iterate_succ_apply, uc_step_push h0, ih, e1,
        Function.update_idem, Function.update_self]
      simp

theorem bw_push_run (w : List Bool) :
    (runFor (bw_push 0 w) [] (w.length + 1)).pc = none ∧
      (runFor (bw_push 0 w) [] (w.length + 1)).stk 1 = (w.map bitCode).reverse := by
  have key : ∀ j, j < w.length → (bw_push 0 w).getD (0 + j) .halt =
      .push 1 (bitCode (w.getD j false)) (0 + j + 1) := by
    intro j hj
    have h := bw_push_getD w 0 j hj
    simp_all
  have e : runFor (bw_push 0 w) [] w.length = ⟨some (0 + w.length),
      Function.update (init []).stk 1 ((w.map bitCode).reverse ++ (init []).stk 1)⟩ :=
    bw_push_iter (bw_push 0 w) w 0 (init []).stk key
  have hh : (bw_push 0 w).getD (0 + w.length) .halt = .halt :=
    List.getD_eq_default _ _ (by rw [bw_push_length]; omega)
  rw [runFor_succ, e, uc_step_halt hh]
  exact ⟨rfl, by simp [init]⟩

theorem bw_norm_bits (x : List Bool) :
    ((x.reverse.map bitCode).reverse).map la_norm = x.map bitCode := by aesop

theorem bw_step_len (P : Prog) (c : Cfg) :
    ((step P c).stk 1).length ≤ (c.stk 1).length + 1 ∧
      ((step P c).pc = none → c.pc ≠ none → (step P c).stk = c.stk) := by
  obtain ⟨pc, stk⟩ := c
  cases pc with
  | none => exact ⟨Nat.le_succ _, fun _ h => absurd rfl h⟩
  | some n =>
      cases hI : P.getD n .halt with
      | halt =>
          rw [uc_step_halt hI]
          exact ⟨Nat.le_succ _, fun _ _ => rfl⟩
      | jump m =>
          rw [uc_step_jump hI]
          exact ⟨Nat.le_succ _, fun h _ => by simp at h⟩
      | push k s m =>
          rw [uc_step_push hI]
          grind
      | pop k e tbl =>
          cases hs : stk k with
          | nil =>
              rw [uc_step_pop_nil hI hs]
              exact ⟨Nat.le_succ _, fun h _ => by simp at h⟩
          | cons a r =>
              rw [uc_step_pop_cons hI hs]
              grind

theorem bw_run_len (P : Prog) (e : List ℕ) : ∀ t : ℕ,
    ((runFor P e t).stk 1).length ≤ t ∧
      ((runFor P e t).pc = none → ((runFor P e t).stk 1).length + 1 ≤ t)
  | 0 => ⟨by simp [runFor, init], fun h => by simp [runFor, init] at h⟩
  | t + 1 => by
      obtain ⟨ih1, ih2⟩ := bw_run_len P e t
      obtain ⟨hs1, hs2⟩ := bw_step_len P (runFor P e t)
      rw [runFor_succ]
      grind

theorem busyBeaverDominates : B0001.Statements.Halting.BusyBeaverDominates := by
  intro g hg
  obtain ⟨F, ⟨MF⟩, hF⟩ := hg
  obtain ⟨P, hP⟩ := bw_compile (bw_comp bw_convTM MF false)
  obtain ⟨N₀, hN₀⟩ := bw_fit (toWord P).length
  refine ⟨N₀ + 1, fun n hn => ?_⟩
  obtain ⟨x, hx, hl⟩ := bw_bin n (by omega)
  obtain ⟨t, ht⟩ := hP x
  have hG : (F ∘ bw_unary) x = List.replicate (g n) true := by aesop
  rw [hG] at ht
  obtain ⟨T, hT⟩ : ∃ T, T = (toWord P).length + 2 := ⟨_, rfl⟩
  have hP₂ : la_PushLt T P := by
    have h := la_pushLt_ofWord (toWord P) (T := T) (by omega)
    rwa [ofWord_toWord] at h
  obtain ⟨N, hrun⟩ : ∃ N, HaltsWithin (la_seqQ (bw_push 0 x.reverse) P T) [] N
      ((List.replicate (g n) true).map bitCode) :=
    ⟨_, la_seq_run (P₁ := bw_push 0 x.reverse) (P₂ := P) (T := T) (by omega)
      (fun m k a j h => lt_of_lt_of_le (bw_push_lt x.reverse 0 m k a j h) (by omega)) hP₂
      (e := []) (fun a ha => absurd ha List.not_mem_nil) (f₁ := x.reverse.length + 1) (f₂ := t)
      (bw_push_run x.reverse).1
      (by rw [(bw_push_run x.reverse).2, bw_norm_bits]; exact ht)⟩
  refine ⟨toWord (la_seqQ (bw_push 0 x.reverse) P T), ?_, ?_, ?_⟩
  · have hs := la_seq_size (toWord (bw_push 0 x.reverse)) (toWord P) T
    rw [ofWord_toWord, ofWord_toWord] at hs
    have hp := bw_push_size x.reverse 0
    rw [List.length_reverse, Nat.zero_add] at hp
    have h1 : (toWord (bw_push 0 x.reverse)).length + (toWord P).length + T + 1 ≤
        x.length * (x.length + 8) + 2 * (toWord P).length + 3 := by omega
    exact hs.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)).trans
      (hN₀ n x.length (by omega) hl))
  · have h := (haltsWithin_iff (toWord (la_seqQ (bw_push 0 x.reverse) P T)) [] N
      ((List.replicate (g n) true).map bitCode)).2 (by rw [ofWord_toWord]; exact hrun)
    exact ⟨N, _, h⟩
  · rintro ⟨o, ho⟩
    have ho' := (haltsWithin_iff _ _ _ _).1 ho
    rw [ofWord_toWord] at ho'
    have h1 := (bw_run_len (la_seqQ (bw_push 0 x.reverse) P T) [] (g n)).2 ho'.1
    have h2 := (hrun.mono (le_max_left N (g n))).2
    rw [runFor_halted _ [] ho'.1 _ (le_max_right N (g n))] at h2
    simp_all

end B0001.Halting

end
