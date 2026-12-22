import B0001.Search.OracleSpec
import B0001.Search.Spec
import B0001.TM2.RegisterProg

noncomputable section

namespace B0001.Search

open Turing Computability B0001.TM2Block

inductive SK
  | inp
  | out
  | cnt
  | qk
  | bs
  | cc
  | c0
  | tm
  | pl
  | ph
  | an
  deriving DecidableEq

instance : Fintype SK :=
  ⟨{.inp, .out, .cnt, .qk, .bs, .cc, .c0, .tm, .pl, .ph, .an}, fun k => by cases k <;> simp⟩

namespace SC

section Gen

variable {K : Type} [DecidableEq K]

abbrev onesTest (a : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .pop a (fun _ o => o) (.branch (fun s => s.getD false) (.goto fun _ => ())
    (.load (fun _ => none) .halt))

abbrev popOnes (a b : K) : Block K (Option Bool) := loop (onesTest a) (blk (push1 b))

theorem runs_popOnes {a b : K} (hab : a ≠ b) : ∀ (l : List Bool) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)), S a = l →
    RunsLe (popOnes a b) v S none
      (Function.update (Function.update S a (onesR l).2) b (u (onesR l).1 ++ S b))
      (2 * (onesR l).1 + 1)
  | [], v, S, h => by
      have e : TM2.stepAux (onesTest a) v S = ⟨none, none, Function.update S a []⟩ := by
        simp [TM2.stepAux, h]
      refine ((RunsLe.exit (body := blk (push1 b)) e).stk ?_).mono (by omega)
      simp only [onesR]
      stk_eq
  | true :: l, v, S, h => by
      have e : TM2.stepAux (onesTest a) v S = ⟨some (), some true, Function.update S a l⟩ := by
        simp [TM2.stepAux, h]
      have hb := stepAux_push1 b (some true) (Function.update S a l)
      have ih := runs_popOnes hab l none
        (Function.update (Function.update S a l) b (true :: Function.update S a l b))
        (by simp [upd_apply', hab])
      refine ((RunsLe.iter e (RunsLe.blk hb) ih).stk ?_).mono (by simp only [onesR]; omega)
      simp only [onesR]
      stk_eq
      all_goals simp [List.replicate_succ']
  | false :: l, v, S, h => by
      have e : TM2.stepAux (onesTest a) v S = ⟨none, none, Function.update S a l⟩ := by
        simp [TM2.stepAux, h]
      refine ((RunsLe.exit (body := blk (push1 b)) e).stk ?_).mono (by omega)
      simp only [onesR]
      stk_eq

abbrev dup (a b c : K) : Block K (Option Bool) :=
  loop (popTest a) (blk (.push b (fun v => v.getD false) (.push c (fun v => v.getD false)
    (.load (fun _ => none) .halt))))

theorem runs_dup {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ (l : List Bool) (v : Option Bool) (S : ∀ k, List (BΓ K k)), S a = l →
    RunsLe (dup a b c) v S none (Function.update (Function.update (Function.update S a [])
      b (l.reverse ++ S b)) c (l.reverse ++ S c)) (2 * l.length + 1)
  | [], v, S, h => by
      refine (RunsLe.exit (popTest_none a v S h)).stk ?_
      stk_eq
  | x :: l, v, S, h => by
      have h1 := popTest_some a v S x l h
      have hb : TM2.stepAux (TM2.Stmt.push b (fun v => v.getD false) (.push c
          (fun v => v.getD false) (.load (fun _ => none) .halt)) :
          TM2.Stmt (BΓ K) Unit (Option Bool)) (some x) (Function.update S a l) =
          ⟨none, none, Function.update (Function.update (Function.update S a l) b (x :: S b)) c
            (x :: S c)⟩ := by
        simp [TM2.stepAux, Function.update_of_ne (Ne.symm hab), Function.update_of_ne (Ne.symm hac),
          Function.update_of_ne (Ne.symm hbc)]
      have ih := runs_dup hab hac hbc l none
        (Function.update (Function.update (Function.update S a l) b (x :: S b)) c (x :: S c))
        (by simp [hab, hac])
      refine ((RunsLe.iter h1 (RunsLe.blk hb) ih).stk ?_).mono
        (by simp only [List.length_cons]; omega)
      stk_eq

abbrev scale (a b : K) (c : ℕ) : Block K (Option Bool) := loop (popTest a) (blk (pushU b c))

theorem runs_scale {a b : K} (hab : a ≠ b) (c : ℕ) : ∀ (m : ℕ) (v : Option Bool)
    (S : ∀ k, List (BΓ K k)), S a = u m →
    RunsLe (scale a b c) v S none (Function.update (Function.update S a []) b (u (m * c) ++ S b))
      (2 * m + 1)
  | 0, v, S, h => by
      refine ((RunsLe.exit (popTest_none a v S h)).stk ?_).mono (by omega)
      stk_eq
  | m + 1, v, S, h => by
      have h1 := popTest_some a v S true (u m) (by simpa [List.replicate_succ] using h)
      have hb := stepAux_pushU b c (some true) (Function.update S a (u m))
      have ih := runs_scale hab c m none
        (Function.update (Function.update S a (u m)) b (u c ++ Function.update S a (u m) b))
        (by simp [upd_apply', hab])
      have hu : u (m * c) ++ (u c ++ S b) = u ((m + 1) * c) ++ S b := by
        rw [← List.append_assoc, List.replicate_append_replicate, add_one_mul]
      refine ((RunsLe.iter h1 (RunsLe.blk hb) ih).stk ?_).mono (by omega)
      rw [← hu]
      stk_eq

abbrev peekB (a : K) : Block K (Option Bool) := blk (.peek a (fun _ o => o) .halt)

theorem runs_peekB (a : K) (v : Option Bool) (S : ∀ k, List (BΓ K k)) :
    RunsLe (peekB a) v S (S a).head? S 1 := RunsLe.blk rfl

abbrev setB (a : K) (y : Bool) : Block K (Option Bool) :=
  blk (.pop a (fun _ _ => none) (.push a (fun _ => y) .halt))

theorem runs_setB (a : K) (y : Bool) (v : Option Bool) (S : ∀ k, List (BΓ K k)) :
    RunsLe (setB a y) v S none (Function.update S a (y :: (S a).tail)) 1 :=
  RunsLe.blk (by simp [TM2.stepAux])

abbrev cpBits (a b t : K) : Block K (Option Bool) := seq (mvBits a t) (dup t b a)

theorem runs_cpBits {a b t : K} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (l : List Bool)
    (v : Option Bool) (S : ∀ k, List (BΓ K k)) (ha : S a = l) (ht : S t = []) :
    RunsLe (cpBits a b t) v S none (Function.update S b (l ++ S b)) (4 * l.length + 2) := by
  have h1 := runs_mvBits hat l v S ha
  have h2 := runs_dup (a := t) (b := b) (c := a) (Ne.symm hbt) (Ne.symm hat) (Ne.symm hab)
    l.reverse none
    (Function.update (Function.update S a []) t (l.reverse ++ S t)) (by simp [ht])
  refine ((h1.seq h2).stk ?_).mono (by simp only [List.length_reverse]; omega)
  stk_eq

end Gen

def isLen : SPh → Bool
  | .len => true
  | _ => false

def isBit : SPh → Bool
  | .bit => true
  | _ => false

abbrev unitW (x : SK) (o : ℕ) (b : Bool) : Block SK (Option Bool) :=
  seq (ticks .cc x .tm) (blk (pushBits x (u (2 * o) ++ [b, !b, false, false])))

abbrev askQ (o : ℕ) : Block SK (Option Bool) := seq (cpBits .bs .qk .tm) (unitW .qk o true)

abbrev askC (o₀ o₁ : ℕ) : Block SK (Option Bool) := seq (peekB .ph) (br (askQ o₀) (askQ o₁))

abbrev lenYes (o₀ : ℕ) : Block SK (Option Bool) :=
  seq (unitW .bs o₀ true) (seq (clr .cc) (seq (cp .c0 .cc .tm) (setB .pl false)))

abbrev lenNo (w : ℕ) : Block SK (Option Bool) := blk (pushU .cc w)

abbrev empYes : Block SK (Option Bool) := clr .cnt

abbrev empNo (o₀ : ℕ) : Block SK (Option Bool) := seq (unitW .bs o₀ false) (setB .ph true)

abbrev bitA (o₁ w : ℕ) (a : Bool) : Block SK (Option Bool) :=
  seq (unitW .bs o₁ a) (seq (blk (pushBits .an [a])) (seq (blk (pushU .cc w)) (setB .ph false)))

abbrev useC (o₀ o₁ w : ℕ) : Block SK (Option Bool) :=
  br (seq (peekB .pl) (br (seq (peekB .ph) (br (empNo o₀) (bitA o₁ w false))) (lenNo w)))
    (seq (peekB .pl) (br (seq (peekB .ph) (br empYes (bitA o₁ w true))) (lenYes o₀)))

abbrev preC (w : ℕ) : Block SK (Option Bool) :=
  seq (mvBits .inp .bs) (seq (popOnes .bs .tm) (seq (popOnes .bs .c0) (seq (scale .tm .cnt 3)
    (seq (blk (pushU .cnt 2)) (seq (scale .c0 .cc w) (seq (cp .cc .c0 .tm)
      (seq (blk (pushBits .pl [true])) (blk (pushBits .ph [false])))))))))

abbrev postC : Block SK (Option Bool) :=
  seq (clr .bs) (seq (clr .cc) (seq (clr .c0) (seq (clr .pl) (seq (clr .ph) (mvBits .an .out)))))

end SC

def ctl (o₀ o₁ w : ℕ) : Oracle.Ctrl SK where
  pre := SC.preC w
  ask := SC.askC o₀ o₁
  use := SC.useC o₀ o₁ w
  post := SC.postC
  kin := .inp
  kout := .out
  qk := .qk
  ck := .cnt

namespace SC

def headS (e : List Bool) (c₀ r : ℕ) (s : SSt) : ∀ k : SK, List (BΓ SK k)
  | .cnt => u r
  | .cc => u s.cc
  | .c0 => u c₀
  | .bs => (e ++ s.us).reverse
  | .pl => [isLen s.ph]
  | .ph => [isBit s.ph]
  | .an => s.an.reverse
  | _ => []

def stepA (c₀ o₀ o₁ w : ℕ) (s : SSt) (a : Bool) : Option SSt :=
  match s.ph with
  | .len => if a then some ⟨unitCode (s.cc + o₀) true, c₀, .emp, []⟩
      else some ⟨s.us, s.cc + w, .len, s.an⟩
  | .emp => if a then none else some ⟨s.us ++ unitCode (s.cc + o₀) false, s.cc, .bit, s.an⟩
  | .bit => some ⟨s.us ++ unitCode (s.cc + o₁) a, s.cc + w, .emp, s.an ++ [a]⟩

def qry (e : List Bool) (o₀ o₁ : ℕ) (s : SSt) : List Bool :=
  e ++ s.us ++ unitCode (s.cc + (if isBit s.ph then o₁ else o₀)) true

def nextS (e : List Bool) (c₀ r : ℕ) (s : SSt) : Option SSt → ∀ k : SK, List (BΓ SK k)
  | some s' => headS e c₀ r s'
  | none => headS e c₀ 0 s

theorem sStep_eq (d : List Bool → Bool) (e : List Bool) (c₀ o₀ o₁ w : ℕ) (s : SSt)
    (hg : s.ph = .len → s.us = [] ∧ s.an = []) :
    sStep d e c₀ o₀ o₁ w s = stepA c₀ o₀ o₁ w s (d (qry e o₀ o₁ s)) := by
  obtain ⟨us, cc, ph, an⟩ := s
  cases ph
  · have hg' : us = [] ∧ an = [] := hg rfl
    obtain ⟨rfl, rfl⟩ := hg'
    simp [sStep, stepA, qry, isBit]
  · simp [sStep, stepA, qry, isBit]
  · simp [sStep, stepA, qry, isBit]

theorem tm2_eq (b : Bool) : Cmd.tm2 b = [b, !b] := by cases b <;> rfl

theorem unitCode_rev (v : ℕ) (b : Bool) :
    (unitCode v b).reverse = [false, false, !b, b] ++ List.replicate (2 * v) true := by
  simp [unitCode, Cmd.clauseBits, Cmd.litBits, tm2_eq]

theorem unitCode_length (v : ℕ) (b : Bool) : (unitCode v b).length = 2 * v + 4 := by
  simp [unitCode, Cmd.clauseBits, Cmd.litBits, tm2_eq]

theorem push_unit (c o : ℕ) (b : Bool) (Y : List Bool) :
    (u (2 * o) ++ [b, !b, false, false]).reverse ++ (u (2 * c) ++ Y) =
      (unitCode (c + o) b).reverse ++ Y := by
  have h : List.replicate (2 * (c + o)) true = u (2 * o) ++ u (2 * c) := by
    rw [List.replicate_append_replicate]; congr 1; ring
  rw [unitCode_rev, h]
  simp only [List.reverse_append, List.reverse_replicate, List.append_assoc, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]

theorem onesR_le : ∀ l : List Bool, (onesR l).1 + (onesR l).2.length ≤ l.length
  | [] => by simp [onesR]
  | true :: l => by have := onesR_le l; simp only [onesR, List.length_cons]; omega
  | false :: l => by simp [onesR]

theorem parse_le (z : List Bool) :
    (parse z).1.length + (parse z).2.1 + (parse z).2.2 ≤ z.length := by
  have h1 := onesR_le z.reverse
  have h2 := onesR_le (onesR z.reverse).2
  simp only [List.length_reverse] at h1
  simp only [parse, List.length_reverse]
  omega

theorem qry_len (e : List Bool) (o₀ o₁ : ℕ) (s : SSt) :
    (qry e o₀ o₁ s).length ≤ e.length + s.us.length + 2 * (s.cc + o₀ + o₁) + 4 := by
  unfold qry
  split_ifs <;> simp only [List.length_append, unitCode_length] <;> omega

theorem runs_unitW (x : SK) (hx : x ≠ .cc) (hxt : x ≠ .tm) (o : ℕ) (b : Bool) (v : Option Bool)
    (S : ∀ k, List (BΓ SK k)) (c : ℕ) (hc : S .cc = u c) (htm : S .tm = []) :
    RunsLe (unitW x o b) v S none (Function.update S x ((unitCode (c + o) b).reverse ++ S x))
      (4 * c + 3) := by
  have h1 := runs_ticks (a := SK.cc) (o := x) (t := SK.tm) (Ne.symm hx) (by decide) hxt c v S hc htm
  have h2 := RunsLe.blk (stepAux_pushBits x (u (2 * o) ++ [b, !b, false, false]) none
    (Function.update S x (u (2 * c) ++ S x)))
  refine ((h1.seq h2).stk ?_).mono (by omega)
  rw [Function.update_self, Function.update_idem, push_unit]

theorem runs_pushCC (w : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ SK k)) (c : ℕ)
    (h : S .cc = u c) :
    RunsLe (blk (pushU SK.cc w)) v S none (Function.update S .cc (u (c + w))) 1 := by
  refine (RunsLe.blk (stepAux_pushU SK.cc w v S)).stk ?_
  rw [h, List.replicate_append_replicate, Nat.add_comm]

theorem runs_askQ (o : ℕ) (e : List Bool) (c₀ r : ℕ) (s : SSt) (v : Option Bool) :
    RunsLe (askQ o) v (headS e c₀ r s) none
      (Function.update (headS e c₀ r s) .qk (e ++ s.us ++ unitCode (s.cc + o) true).reverse)
      (4 * (e.length + s.us.length) + 4 * s.cc + 5) := by
  have h1 := runs_cpBits (a := SK.bs) (b := SK.qk) (t := SK.tm) (by decide) (by decide)
    (by decide) (e ++ s.us).reverse v (headS e c₀ r s) rfl rfl
  have h2 := runs_unitW SK.qk (by decide) (by decide) o true none
    (Function.update (headS e c₀ r s) .qk ((e ++ s.us).reverse ++ headS e c₀ r s .qk)) s.cc
    (by simp [headS]) (by simp [headS])
  refine ((h1.seq h2).stk ?_).mono
    (by simp only [List.length_reverse, List.length_append]; omega)
  rw [Function.update_self, Function.update_idem]
  simp [headS]

theorem runs_askC (o₀ o₁ : ℕ) (e : List Bool) (c₀ r : ℕ) (s : SSt) (b : Bool) :
    RunsLe (askC o₀ o₁) (some b) (headS e c₀ r s) none
      (Function.update (headS e c₀ r s) .qk (qry e o₀ o₁ s).reverse)
      (4 * (e.length + s.us.length) + 4 * s.cc + 7) := by
  cases hb : isBit s.ph
  · have h0 : RunsLe (peekB SK.ph) (some b) (headS e c₀ r s) (some false) (headS e c₀ r s) 1 := by
      have := runs_peekB SK.ph (some b) (headS e c₀ r s)
      simpa [headS, hb] using this
    refine RunsLe.mono (RunsLe.stk (RunsLe.seq h0
      (RunsLe.brF (runs_askQ o₀ e c₀ r s (some false)))) ?_) (by omega)
    simp [qry, hb]
  · have h0 : RunsLe (peekB SK.ph) (some b) (headS e c₀ r s) (some true) (headS e c₀ r s) 1 := by
      have := runs_peekB SK.ph (some b) (headS e c₀ r s)
      simpa [headS, hb] using this
    refine RunsLe.mono (RunsLe.stk (RunsLe.seq h0
      (RunsLe.brT (runs_askQ o₁ e c₀ r s (some true)))) ?_) (by omega)
    simp [qry, hb]

theorem runs_useC (o₀ o₁ w : ℕ) (e : List Bool) (c₀ r : ℕ) (s : SSt) (a : Bool)
    (hg : s.ph = .len → s.us = [] ∧ s.an = []) :
    RunsLe (useC o₀ o₁ w) (some a) (headS e c₀ r s) none
      (nextS e c₀ r s (stepA c₀ o₀ o₁ w s a)) (6 * s.cc + 4 * c₀ + 2 * r + 11) := by
  obtain ⟨us, cc, ph, an⟩ := s
  show RunsLe (useC o₀ o₁ w) (some a) (headS e c₀ r ⟨us, cc, ph, an⟩) none
    (nextS e c₀ r ⟨us, cc, ph, an⟩ (stepA c₀ o₀ o₁ w ⟨us, cc, ph, an⟩ a))
    (6 * cc + 4 * c₀ + 2 * r + 11)
  cases ph with
  | len =>
    have hg' : us = [] ∧ an = [] := hg rfl
    obtain ⟨rfl, rfl⟩ := hg'
    cases a with
    | false =>
      have hp : RunsLe (peekB SK.pl) (some false) (headS e c₀ r ⟨[], cc, .len, []⟩) (some true)
          (headS e c₀ r ⟨[], cc, .len, []⟩) 1 := runs_peekB _ _ _
      refine RunsLe.mono (RunsLe.stk (RunsLe.brF (RunsLe.seq hp (RunsLe.brT
        (runs_pushCC w (some true) _ cc (by simp [headS]))))) ?_) (by omega)
      funext k; cases k <;> simp [headS, nextS, stepA, isLen, isBit]
    | true =>
      have hp : RunsLe (peekB SK.pl) (some true) (headS e c₀ r ⟨[], cc, .len, []⟩) (some true)
          (headS e c₀ r ⟨[], cc, .len, []⟩) 1 := runs_peekB _ _ _
      refine RunsLe.mono (RunsLe.stk (RunsLe.brT (RunsLe.seq hp (RunsLe.brT
        (RunsLe.seq (runs_unitW SK.bs (by decide) (by decide) o₀ true (some true) _ cc
          (by simp [headS]) (by simp [headS]))
        (RunsLe.seq (runs_clr SK.cc (u cc) none _ (by simp [headS]))
        (RunsLe.seq (runs_cp (a := SK.c0) (b := SK.cc) (t := SK.tm) (by decide) (by decide)
          (by decide) c₀ none _ (by simp [headS]) (by simp [headS]))
        (runs_setB SK.pl false none _))))))) ?_)
        (by simp only [List.length_replicate]; omega)
      funext k; cases k <;> simp [headS, nextS, stepA, isLen, isBit]
  | emp =>
    have hp : ∀ x : Bool, RunsLe (peekB SK.pl) (some x) (headS e c₀ r ⟨us, cc, .emp, an⟩)
        (some false) (headS e c₀ r ⟨us, cc, .emp, an⟩) 1 := fun x => runs_peekB _ _ _
    have hq : RunsLe (peekB SK.ph) (some false) (headS e c₀ r ⟨us, cc, .emp, an⟩)
        (some false) (headS e c₀ r ⟨us, cc, .emp, an⟩) 1 := runs_peekB _ _ _
    cases a with
    | false =>
      refine RunsLe.mono (RunsLe.stk (RunsLe.brF (RunsLe.seq (hp false) (RunsLe.brF
        (RunsLe.seq hq (RunsLe.brF
        (RunsLe.seq (runs_unitW SK.bs (by decide) (by decide) o₀ false (some false) _ cc
          (by simp [headS]) (by simp [headS]))
        (runs_setB SK.ph true none _))))))) ?_) (by omega)
      funext k; cases k <;> simp [headS, nextS, stepA, isLen, isBit]
    | true =>
      refine RunsLe.mono (RunsLe.stk (RunsLe.brT (RunsLe.seq (hp true) (RunsLe.brF
        (RunsLe.seq hq (RunsLe.brF (runs_clr SK.cnt (u r) (some false) _
          (by simp [headS]))))))) ?_) (by simp only [List.length_replicate]; omega)
      funext k; cases k <;> simp [headS, nextS, stepA, isLen, isBit]
  | bit =>
    have hp : ∀ x : Bool, RunsLe (peekB SK.pl) (some x) (headS e c₀ r ⟨us, cc, .bit, an⟩)
        (some false) (headS e c₀ r ⟨us, cc, .bit, an⟩) 1 := fun x => runs_peekB _ _ _
    have hq : RunsLe (peekB SK.ph) (some false) (headS e c₀ r ⟨us, cc, .bit, an⟩)
        (some true) (headS e c₀ r ⟨us, cc, .bit, an⟩) 1 := runs_peekB _ _ _
    have hb : ∀ a : Bool, RunsLe (bitA o₁ w a) (some true) (headS e c₀ r ⟨us, cc, .bit, an⟩) none
        (headS e c₀ r ⟨us ++ unitCode (cc + o₁) a, cc + w, .emp, an ++ [a]⟩) (4 * cc + 6) := by
      intro a
      refine RunsLe.mono (RunsLe.stk
        (RunsLe.seq (runs_unitW SK.bs (by decide) (by decide) o₁ a (some true) _ cc
          (by simp [headS]) (by simp [headS]))
        (RunsLe.seq (RunsLe.blk (stepAux_pushBits SK.an [a] none _))
        (RunsLe.seq (runs_pushCC w none _ cc (by simp [headS]))
        (runs_setB SK.ph false none _)))) ?_) (by omega)
      funext k; cases k <;> simp [headS, isLen, isBit]
    cases a with
    | false =>
      refine RunsLe.mono (RunsLe.stk (RunsLe.brF (RunsLe.seq (hp false) (RunsLe.brF
        (RunsLe.seq hq (RunsLe.brT (hb false)))))) ?_) (by omega)
      simp [nextS, stepA]
    | true =>
      refine RunsLe.mono (RunsLe.stk (RunsLe.brT (RunsLe.seq (hp true) (RunsLe.brF
        (RunsLe.seq hq (RunsLe.brT (hb true)))))) ?_) (by omega)
      simp [nextS, stepA]

theorem roundLe_mono {C : Oracle.Ctrl SK} {d : List Bool → Bool} {T : ℕ → ℕ}
    {S S' : ∀ k : SK, List (BΓ SK k)} {B B' : ℕ} (h : Oracle.RoundLe C d T S S' B)
    (hB : B ≤ B') : Oracle.RoundLe C d T S S' B' := by
  obtain ⟨b, c, S₁, q, t₁, t₂, h1, h2, h3, h4, h5⟩ := h
  exact ⟨b, c, S₁, q, t₁, t₂, h1, h2, h3, h4, le_trans h5 hB⟩

theorem round_step (d : List Bool → Bool) (T : ℕ → ℕ) (o₀ o₁ w : ℕ) (e : List Bool) (c₀ r : ℕ)
    (s : SSt) (hg : s.ph = .len → s.us = [] ∧ s.an = []) :
    Oracle.RoundLe (ctl o₀ o₁ w) d T (headS e c₀ (r + 1) s)
      (nextS e c₀ r s (sStep d e c₀ o₀ o₁ w s))
      (4 * (e.length + s.us.length) + 4 * s.cc + 7 + (6 * s.cc + 4 * c₀ + 2 * r + 11) +
        (qry e o₀ o₁ s).length + T (qry e o₀ o₁ s).length + 3) := by
  refine ⟨true, u r, Function.update (headS e c₀ r s) .qk (qry e o₀ o₁ s).reverse,
    qry e o₀ o₁ s, 4 * (e.length + s.us.length) + 4 * s.cc + 7, 6 * s.cc + 4 * c₀ + 2 * r + 11,
    rfl, ?_, ?_, ?_, le_refl _⟩
  · have e1 : Function.update (headS e c₀ (r + 1) s) (ctl o₀ o₁ w).ck (u r) = headS e c₀ r s := by
      funext k; cases k <;> simp [headS, ctl]
    rw [e1]
    exact runs_askC o₀ o₁ e c₀ r s true
  · simp [ctl]
  · have e2 : Function.update (Function.update (headS e c₀ r s) SK.qk (qry e o₀ o₁ s).reverse)
        (ctl o₀ o₁ w).qk [] = headS e c₀ r s := by
      funext k; cases k <;> simp [headS, ctl]
    rw [e2, sStep_eq d e c₀ o₀ o₁ w s hg]
    exact runs_useC o₀ o₁ w e c₀ r s _ hg

theorem pre_runs (o₀ o₁ w : ℕ) (z e : List Bool) (n Q : ℕ) (hp : parse z = (e, n, Q)) :
    RunsLe (ctl o₀ o₁ w).pre none (Oracle.inS (ctl o₀ o₁ w) z) none
      (headS e (n * w) (3 * Q + 2) ⟨[], n * w, .len, []⟩)
      (2 * z.length + 4 * Q + 4 * n + 4 * (n * w) + 10) := by
  simp only [parse, Prod.mk.injEq] at hp
  obtain ⟨he, hn, hQ⟩ := hp
  have he' : (onesR (onesR z.reverse).2).2 = e.reverse := by rw [← he, List.reverse_reverse]
  show RunsLe (preC w) none (Oracle.inS (ctl o₀ o₁ w) z) none _ _
  refine RunsLe.mono (RunsLe.stk
    (RunsLe.seq (runs_mvBits (a := SK.inp) (b := SK.bs) (by decide) z none _
      (by simp [Oracle.inS, ctl]))
    (RunsLe.seq (runs_popOnes (a := SK.bs) (b := SK.tm) (by decide) z.reverse none _
      (by simp [Oracle.inS, ctl]))
    (RunsLe.seq (runs_popOnes (a := SK.bs) (b := SK.c0) (by decide) (onesR z.reverse).2 none _
      (by simp))
    (RunsLe.seq (runs_scale (a := SK.tm) (b := SK.cnt) (by decide) 3 Q none _
      (by simp [Oracle.inS, ctl, hQ]))
    (RunsLe.seq (RunsLe.blk (stepAux_pushU SK.cnt 2 none _))
    (RunsLe.seq (runs_scale (a := SK.c0) (b := SK.cc) (by decide) w n none _
      (by simp [Oracle.inS, ctl, hn]))
    (RunsLe.seq (runs_cp (a := SK.cc) (b := SK.c0) (t := SK.tm) (by decide) (by decide)
      (by decide) (n * w) none _ (by simp [Oracle.inS, ctl]) (by simp [Oracle.inS, ctl]))
    (RunsLe.seq (RunsLe.blk (stepAux_pushBits SK.pl [true] none _))
    (RunsLe.blk (stepAux_pushBits SK.ph [false] none _)))))))))) ?_) ?_
  · have hc : 2 + Q * 3 = 3 * Q + 2 := by ring
    funext k; cases k <;> simp [headS, Oracle.inS, ctl, isLen, isBit, he', hc]
  · omega

theorem post_runs (o₀ o₁ w : ℕ) (e : List Bool) (c₀ : ℕ) (s : SSt) :
    RunsLe (ctl o₀ o₁ w).post none (headS e c₀ 0 s) none (Oracle.outS (ctl o₀ o₁ w) s.an)
      (2 * (e.length + s.us.length) + 2 * s.cc + 2 * c₀ + 2 * s.an.length + 10) := by
  show RunsLe postC none _ none _ _
  refine RunsLe.mono (RunsLe.stk
    (RunsLe.seq (runs_clr SK.bs (e ++ s.us).reverse none _ (by simp [headS]))
    (RunsLe.seq (runs_clr SK.cc (u s.cc) none _ (by simp [headS]))
    (RunsLe.seq (runs_clr SK.c0 (u c₀) none _ (by simp [headS]))
    (RunsLe.seq (runs_clr SK.pl [isLen s.ph] none _ (by simp [headS]))
    (RunsLe.seq (runs_clr SK.ph [isBit s.ph] none _ (by simp [headS]))
    (runs_mvBits (a := SK.an) (b := SK.out) (by decide) s.an.reverse none _
      (by simp [headS]))))))) ?_) ?_
  · funext k; cases k <;> simp [headS, Oracle.outS, ctl]
  · simp only [List.length_reverse, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega

abbrev Good (c₀ : ℕ) (s : SSt) : Prop := c₀ ≤ s.cc ∧ (s.ph = .len → s.us = [] ∧ s.an = [])

theorem stepA_some (c₀ o₀ o₁ w : ℕ) (s s' : SSt) (a : Bool) (hg : Good c₀ s)
    (h : stepA c₀ o₀ o₁ w s a = some s') :
    Good c₀ s' ∧ s'.cc ≤ s.cc + w ∧ s'.us.length ≤ s.us.length + (2 * (s.cc + o₀ + o₁) + 4) ∧
      s'.an.length ≤ s.an.length + 1 := by
  obtain ⟨us, cc, ph, an⟩ := s
  have hc : c₀ ≤ cc := hg.1
  have hl : ph = .len → us = [] ∧ an = [] := hg.2
  have hU : ∀ v b, (unitCode v b).length = 2 * v + 4 := unitCode_length
  cases ph <;> cases a <;> simp only [stepA, Bool.false_eq_true, if_false, if_true,
    Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact ⟨⟨show c₀ ≤ cc + w by omega, fun _ => hl rfl⟩, show cc + w ≤ cc + w by omega,
      show us.length ≤ us.length + (2 * (cc + o₀ + o₁) + 4) by omega,
      show an.length ≤ an.length + 1 by omega⟩
  · exact ⟨⟨show c₀ ≤ c₀ by omega, fun h => by simp at h⟩, show c₀ ≤ cc + w by omega,
      show (unitCode (cc + o₀) true).length ≤ us.length + (2 * (cc + o₀ + o₁) + 4) by
        rw [hU]; omega,
      show 0 ≤ an.length + 1 by omega⟩
  · exact ⟨⟨show c₀ ≤ cc by omega, fun h => by simp at h⟩, show cc ≤ cc + w by omega,
      show (us ++ unitCode (cc + o₀) false).length ≤ us.length + (2 * (cc + o₀ + o₁) + 4) by
        rw [List.length_append, hU]; omega,
      show an.length ≤ an.length + 1 by omega⟩
  · exact ⟨⟨show c₀ ≤ cc + w by omega, fun h => by simp at h⟩,
      show cc + w ≤ cc + w by omega,
      show (us ++ unitCode (cc + o₁) false).length ≤ us.length + (2 * (cc + o₀ + o₁) + 4) by
        rw [List.length_append, hU]; omega,
      show (an ++ [false]).length ≤ an.length + 1 by simp⟩
  · exact ⟨⟨show c₀ ≤ cc + w by omega, fun h => by simp at h⟩,
      show cc + w ≤ cc + w by omega,
      show (us ++ unitCode (cc + o₁) true).length ≤ us.length + (2 * (cc + o₀ + o₁) + 4) by
        rw [List.length_append, hU]; omega,
      show (an ++ [true]).length ≤ an.length + 1 by simp⟩

theorem trace_runs (d : List Bool → Bool) (T : ℕ → ℕ) (hT : ∀ x y, x ≤ y → T x ≤ T y)
    (o₀ o₁ w : ℕ) (e : List Bool) (c₀ CM M UM R : ℕ) (hM : 2 * (CM + o₀ + o₁) + 4 ≤ M) :
    ∀ (r : ℕ) (s : SSt), Good c₀ s → s.cc + r * w ≤ CM → s.us.length + r * M ≤ UM →
      s.an.length + r ≤ R →
      ∃ (N : ℕ) (S : ℕ → ∀ k : SK, List (BΓ SK k)), N ≤ r ∧ S 0 = headS e c₀ r s ∧
        (∀ i < N, Oracle.RoundLe (ctl o₀ o₁ w) d T (S i) (S (i + 1))
          (16 * (e.length + UM + CM + R + o₀ + o₁) + 64 +
            T (e.length + UM + 2 * (CM + o₀ + o₁) + 4))) ∧
        S N = headS e c₀ 0 (sSteps d e c₀ o₀ o₁ w r s) ∧
        (sSteps d e c₀ o₀ o₁ w r s).cc ≤ CM ∧ (sSteps d e c₀ o₀ o₁ w r s).us.length ≤ UM ∧
        (sSteps d e c₀ o₀ o₁ w r s).an.length ≤ R := by
  intro r
  induction r with
  | zero =>
    intro s _ hcc hus han
    refine ⟨0, fun _ => headS e c₀ 0 s, le_refl _, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      rfl, ?_, ?_, ?_⟩ <;> simp only [sSteps] <;> omega
  | succ r ih =>
    intro s hg hcc hus han
    have hrw : (r + 1) * w = r * w + w := by ring
    have hrM : (r + 1) * M = r * M + M := by ring
    have hq := qry_len e o₀ o₁ s
    have hTq := hT (qry e o₀ o₁ s).length (e.length + UM + 2 * (CM + o₀ + o₁) + 4) (by omega)
    have hR := roundLe_mono (round_step d T o₀ o₁ w e c₀ r s hg.2)
      (B' := 16 * (e.length + UM + CM + R + o₀ + o₁) + 64 +
        T (e.length + UM + 2 * (CM + o₀ + o₁) + 4)) (by have := hg.1; omega)
    cases hs : sStep d e c₀ o₀ o₁ w s with
    | none =>
      have hsteps : sSteps d e c₀ o₀ o₁ w (r + 1) s = s := by simp only [sSteps, hs]
      rw [hs] at hR
      refine ⟨1, fun i => match i with | 0 => headS e c₀ (r + 1) s | _ + 1 => headS e c₀ 0 s,
        by omega, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        obtain rfl : i = 0 := by omega
        exact hR
      · show headS e c₀ 0 s = _
        rw [hsteps]
      · rw [hsteps]; omega
      · rw [hsteps]; omega
      · rw [hsteps]; omega
    | some s' =>
      have hs' := hs
      rw [sStep_eq d e c₀ o₀ o₁ w s hg.2] at hs'
      obtain ⟨hg', hc', hu', ha'⟩ := stepA_some c₀ o₀ o₁ w s s' _ hg hs'
      rw [hs] at hR
      obtain ⟨N, S, hN, hS0, hRs, hSN, h1, h2, h3⟩ := ih s' hg' (by omega) (by omega) (by omega)
      have hsteps : sSteps d e c₀ o₀ o₁ w (r + 1) s = sSteps d e c₀ o₀ o₁ w r s' := by
        simp only [sSteps, hs]
      refine ⟨N + 1, fun i => match i with | 0 => headS e c₀ (r + 1) s | j + 1 => S j,
        by omega, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          show Oracle.RoundLe _ _ _ _ (S 0) _
          rw [hS0]; exact hR
        | succ j => exact hRs j (by omega)
      · show S N = _
        rw [hSN, hsteps]
      · rw [hsteps]; exact h1
      · rw [hsteps]; exact h2
      · rw [hsteps]; exact h3

theorem clock_le (Tp : Polynomial ℕ) (L eL n Q w o₀ o₁ N usF ccF anF c₀ R CM M UM : ℕ)
    (hL : eL + n + Q ≤ L) (hc₀ : c₀ = n * w) (hR : R = 3 * Q + 2) (hCM : CM = c₀ + R * w)
    (hM : M = 2 * (CM + o₀ + o₁) + 4) (hUM : UM = R * M) (hN : N ≤ R) (hcc : ccF ≤ CM)
    (hus : usF ≤ UM) (han : anF ≤ R) :
    (2 * L + 4 * Q + 4 * n + 4 * c₀ + 10) +
      N * (16 * (eL + UM + CM + R + o₀ + o₁) + 64 + Tp.eval (eL + UM + 2 * (CM + o₀ + o₁) + 4)) +
      1 + (2 * (eL + usF) + 2 * ccF + 2 * c₀ + 2 * anF + 10) ≤
    128 * ((w + o₀ + o₁ + 1) * (L + 1) ^ 2) + 32 +
      3 * (L + 1) * (1024 * ((w + o₀ + o₁ + 1) * (L + 1) ^ 2) + 64 +
        Tp.eval (57 * ((w + o₀ + o₁ + 1) * (L + 1) ^ 2))) := by
  obtain ⟨W, hW⟩ : ∃ W, W = w + o₀ + o₁ + 1 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = W * (L + 1) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = W * (L + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hW, ← hY]
  have hYZ : Y = (L + 1) * Z := by rw [hY, hZ]; ring
  have hW1 : 1 ≤ W := by omega
  have hZ1 : L + 1 ≤ Z := by rw [hZ]; exact Nat.le_mul_of_pos_left (L + 1) hW1
  have hWZ : W ≤ Z := by rw [hZ]; exact Nat.le_mul_of_pos_right W (by omega)
  have hZY : Z ≤ Y := by rw [hYZ]; exact Nat.le_mul_of_pos_left Z (by omega)
  have hc₀Z : c₀ ≤ Z := by
    rw [hc₀, hZ, Nat.mul_comm W]; exact Nat.mul_le_mul (by omega) (by omega)
  have hRw : R * w ≤ 3 * Z := by
    rw [hZ, show 3 * (W * (L + 1)) = (3 * (L + 1)) * W by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hCMZ : CM ≤ 4 * Z := by omega
  have hMZ : M ≤ 14 * Z := by omega
  have hUMY : UM ≤ 42 * Y := by
    rw [hUM, hYZ, show 42 * ((L + 1) * Z) = (3 * (L + 1)) * (14 * Z) by ring]
    exact Nat.mul_le_mul (by omega) hMZ
  have hQM : eL + UM + 2 * (CM + o₀ + o₁) + 4 ≤ 57 * Y := by omega
  have hT := B0001.TMComp.eval_mono_nat Tp hQM
  have hrB : 16 * (eL + UM + CM + R + o₀ + o₁) + 64 + Tp.eval (eL + UM + 2 * (CM + o₀ + o₁) + 4) ≤
      1024 * Y + 64 + Tp.eval (57 * Y) := by omega
  have hNB := Nat.mul_le_mul (show N ≤ 3 * (L + 1) by omega) hrB
  generalize N * (16 * (eL + UM + CM + R + o₀ + o₁) + 64 +
    Tp.eval (eL + UM + 2 * (CM + o₀ + o₁) + 4)) = A at hNB ⊢
  generalize 3 * (L + 1) * (1024 * Y + 64 + Tp.eval (57 * Y)) = A' at hNB ⊢
  omega

end SC

open SC in
theorem srch_hyp {d : List Bool → Bool}
    (Md : TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode d)
    (o₀ o₁ w : ℕ) :
    ∃ P : Polynomial ℕ, ∀ z : List Bool,
      ∃ (N t₀ tF : ℕ) (S : ℕ → ∀ k : SK, List (BΓ SK k)) (B : ℕ → ℕ),
        RunsLe (ctl o₀ o₁ w).pre none (Oracle.inS (ctl o₀ o₁ w) z) none (S 0) t₀ ∧
        (∀ i < N, Oracle.RoundLe (ctl o₀ o₁ w) d (fun n => Md.time.eval n) (S i) (S (i + 1))
          (B i)) ∧
        S N (ctl o₀ o₁ w).ck = [] ∧
        RunsLe (ctl o₀ o₁ w).post none (S N) none
          (Oracle.outS (ctl o₀ o₁ w) (srchF d o₀ o₁ w z)) tF ∧
        t₀ + (∑ i ∈ Finset.range N, B i) + 1 + tF ≤ P.eval z.length := by
  refine ⟨Polynomial.C 128 * (Polynomial.C (w + o₀ + o₁ + 1) * (Polynomial.X + 1) ^ 2) +
    Polynomial.C 32 + Polynomial.C 3 * (Polynomial.X + 1) *
      (Polynomial.C 1024 * (Polynomial.C (w + o₀ + o₁ + 1) * (Polynomial.X + 1) ^ 2) +
        Polynomial.C 64 + Md.time.comp
          (Polynomial.C 57 * (Polynomial.C (w + o₀ + o₁ + 1) * (Polynomial.X + 1) ^ 2))),
    fun z => ?_⟩
  obtain ⟨e, n, Q, hp⟩ : ∃ e n Q, parse z = (e, n, Q) := ⟨_, _, _, rfl⟩
  have hlen := parse_le z
  rw [hp] at hlen
  have hsrch : srchF d o₀ o₁ w z =
      (sSteps d e (n * w) o₀ o₁ w (3 * Q + 2) ⟨[], n * w, .len, []⟩).an := by
    simp only [srchF, hp]
  obtain ⟨N, S, hN, hS0, hR, hSN, hcF, huF, haF⟩ :=
    trace_runs d (fun n => Md.time.eval n) (fun x y h => B0001.TMComp.eval_mono_nat Md.time h)
      o₀ o₁ w e (n * w) (n * w + (3 * Q + 2) * w)
      (2 * (n * w + (3 * Q + 2) * w + o₀ + o₁) + 4)
      ((3 * Q + 2) * (2 * (n * w + (3 * Q + 2) * w + o₀ + o₁) + 4)) (3 * Q + 2) le_rfl
      (3 * Q + 2) ⟨[], n * w, .len, []⟩ ⟨le_rfl, fun _ => ⟨rfl, rfl⟩⟩ le_rfl (by simp) (by simp)
  refine ⟨N, 2 * z.length + 4 * Q + 4 * n + 4 * (n * w) + 10,
    2 * (e.length + (sSteps d e (n * w) o₀ o₁ w (3 * Q + 2) ⟨[], n * w, .len, []⟩).us.length) +
      2 * (sSteps d e (n * w) o₀ o₁ w (3 * Q + 2) ⟨[], n * w, .len, []⟩).cc + 2 * (n * w) +
      2 * (sSteps d e (n * w) o₀ o₁ w (3 * Q + 2) ⟨[], n * w, .len, []⟩).an.length + 10,
    S, fun _ => 16 * (e.length + (3 * Q + 2) * (2 * (n * w + (3 * Q + 2) * w + o₀ + o₁) + 4) +
        (n * w + (3 * Q + 2) * w) + (3 * Q + 2) + o₀ + o₁) + 64 +
      Md.time.eval (e.length + (3 * Q + 2) * (2 * (n * w + (3 * Q + 2) * w + o₀ + o₁) + 4) +
        2 * (n * w + (3 * Q + 2) * w + o₀ + o₁) + 4), ?_, hR, ?_, ?_, ?_⟩
  · rw [hS0]; exact pre_runs o₀ o₁ w z e n Q hp
  · rw [hSN]; try rfl
  · rw [hSN, hsrch]; exact post_runs o₀ o₁ w e (n * w) _
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    exact clock_le Md.time z.length e.length n Q w o₀ o₁ N _ _ _ (n * w) (3 * Q + 2)
      (n * w + (3 * Q + 2) * w) (2 * (n * w + (3 * Q + 2) * w + o₀ + o₁) + 4)
      ((3 * Q + 2) * (2 * (n * w + (3 * Q + 2) * w + o₀ + o₁) + 4)) hlen rfl rfl rfl rfl rfl hN
      hcF huF haF

end B0001.Search
