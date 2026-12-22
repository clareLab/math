import B0001.Machine.Spec
import B0001.TM2.RegisterProg

noncomputable section

namespace B0001.Univ

open Turing B0001.TM2Block

def ui_hf : UK := UK.ms 0
def ui_X : UK := UK.ms 1
def ui_Y : UK := UK.ms 2

structure ui_R where
  ex : List Bool
  fl : List Bool
  re : List Bool
  st : List Bool
  sk : List Bool
  sv : List Bool
  sf : List Bool
  lb : List Bool
  tg : List Bool
  fa : List Bool
  fb : List Bool
  fc : List Bool
  hf : List Bool
  bX : List Bool
  bY : List Bool

inductive ui_Fd
  | ex | fl | re | st | sk | sv | sf | lb | tg | fa | fb | fc | hf | bX | bY

def ui_Fd.key : ui_Fd → UK
  | .ex => UK.ext | .fl => UK.clock | .re => UK.res | .st => UK.st | .sk => UK.sk
  | .sv => UK.sv | .sf => UK.sflag | .lb => UK.lbl | .tg => UK.ftag | .fa => UK.fa
  | .fb => UK.fb | .fc => UK.fc | .hf => ui_hf | .bX => ui_X | .bY => ui_Y

def ui_R.get (r : ui_R) : ui_Fd → List Bool
  | .ex => r.ex | .fl => r.fl | .re => r.re | .st => r.st | .sk => r.sk
  | .sv => r.sv | .sf => r.sf | .lb => r.lb | .tg => r.tg | .fa => r.fa
  | .fb => r.fb | .fc => r.fc | .hf => r.hf | .bX => r.bX | .bY => r.bY

def ui_R.set (r : ui_R) : ui_Fd → List Bool → ui_R
  | .ex, x => { r with ex := x } | .fl, x => { r with fl := x } | .re, x => { r with re := x }
  | .st, x => { r with st := x } | .sk, x => { r with sk := x } | .sv, x => { r with sv := x }
  | .sf, x => { r with sf := x } | .lb, x => { r with lb := x } | .tg, x => { r with tg := x }
  | .fa, x => { r with fa := x } | .fb, x => { r with fb := x } | .fc, x => { r with fc := x }
  | .hf, x => { r with hf := x } | .bX, x => { r with bX := x } | .bY, x => { r with bY := x }

def ui_toS (S0 : UK → List Bool) (r : ui_R) : UK → List Bool := fun j =>
  if j = UK.ext then r.ex else if j = UK.clock then r.fl else if j = UK.res then r.re
  else if j = UK.st then r.st else if j = UK.sk then r.sk else if j = UK.sv then r.sv
  else if j = UK.sflag then r.sf else if j = UK.lbl then r.lb else if j = UK.ftag then r.tg
  else if j = UK.fa then r.fa else if j = UK.fb then r.fb else if j = UK.fc then r.fc
  else if j = ui_hf then r.hf else if j = ui_X then r.bX else if j = ui_Y then r.bY else S0 j

theorem ui_get_key (S0 : UK → List Bool) (r : ui_R) (a : ui_Fd) :
    ui_toS S0 r a.key = r.get a := by
  cases a <;> rfl

@[simp] theorem ui_get_set (r : ui_R) (a : ui_Fd) (x : List Bool) : (r.set a x).get a = x := by
  cases a <;> rfl

@[simp] theorem ui_set_get (r : ui_R) (a : ui_Fd) : r.set a (r.get a) = r := by
  cases a <;> rfl

theorem ui_toS_set_ne (S0 : UK → List Bool) (r : ui_R) (a : ui_Fd) (x : List Bool) (j : UK)
    (h : j ≠ a.key) : ui_toS S0 (r.set a x) j = ui_toS S0 r j := by
  cases a <;> simp only [ui_Fd.key] at h <;> simp [ui_toS, ui_R.set, h]

theorem ui_upd_key (S0 : UK → List Bool) (r : ui_R) (a : ui_Fd) (x : List Bool) :
    Function.update (ui_toS S0 r) a.key x = ui_toS S0 (r.set a x) := by
  funext j
  by_cases h : j = a.key
  · subst h; rw [Function.update_self, ui_get_key, ui_get_set]
  · rw [Function.update_of_ne h, ui_toS_set_ne S0 r a x j h]

theorem ui_toS_frame (S0 : UK → List Bool) (r : ui_R) (j : UK) (h : ∀ a : ui_Fd, j ≠ a.key) :
    ui_toS S0 r j = S0 j := by
  have h1 := h .ex; have h2 := h .fl; have h3 := h .re; have h4 := h .st; have h5 := h .sk
  have h6 := h .sv; have h7 := h .sf; have h8 := h .lb; have h9 := h .tg; have h10 := h .fa
  have h11 := h .fb; have h12 := h .fc; have h13 := h .hf; have h14 := h .bX; have h15 := h .bY
  simp only [ui_Fd.key] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  simp only [ui_toS, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, if_false]

theorem ui_sfree_ne (j : UK) (h : SFree j) (a : ui_Fd) : j ≠ a.key := by
  intro e; subst e; cases a <;> revert h <;> decide

theorem ui_rfree_ne (j : UK) (h : RFree j) (a : ui_Fd) : j ≠ a.key := by
  intro e; subst e; cases a <;> revert h <;> decide

theorem ui_toS_sfree {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (r : ui_R) (j : UK)
    (h : SFree j) : ui_toS S0 r j = [] := by
  rw [ui_toS_frame S0 r j (ui_sfree_ne j h)]
  exact hS0 j ⟨by have := h.1; omega, by have := h.2; omega⟩

theorem ui_toS_rfree {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (r : ui_R) (j : UK)
    (h : RFree j) : ui_toS S0 r j = [] := by
  rw [ui_toS_frame S0 r j (ui_rfree_ne j h)]
  exact hS0 j ⟨by have := h.1; omega, by have := h.2; omega⟩

@[simp] theorem ui_g_clock (S0 : UK → List Bool) (r : ui_R) : ui_toS S0 r UK.clock = r.fl := rfl
@[simp] theorem ui_g_hf (S0 : UK → List Bool) (r : ui_R) : ui_toS S0 r ui_hf = r.hf := rfl
@[simp] theorem ui_g_X (S0 : UK → List Bool) (r : ui_R) : ui_toS S0 r ui_X = r.bX := rfl
@[simp] theorem ui_g_desc (S0 : UK → List Bool) (r : ui_R) : ui_toS S0 r UK.desc = S0 UK.desc :=
  rfl
@[simp] theorem ui_u_clock (S0 : UK → List Bool) (r : ui_R) (x : List Bool) :
    Function.update (ui_toS S0 r) UK.clock x = ui_toS S0 (r.set .fl x) := ui_upd_key S0 r .fl x
@[simp] theorem ui_u_X (S0 : UK → List Bool) (r : ui_R) (x : List Bool) :
    Function.update (ui_toS S0 r) ui_X x = ui_toS S0 (r.set .bX x) := ui_upd_key S0 r .bX x

abbrev ui_pb (a : UK) : Block UK (Option Bool) :=
  blk (.pop a (fun _ o => some (o.getD false)) .halt)

abbrev ui_nop : Block UK (Option Bool) := blk (.load (fun _ => none) .halt)

theorem ui_mvR {a b : ui_Fd} (hab : a.key ≠ b.key) (m : ℕ) (v : Option Bool)
    (S0 : UK → List Bool) (r : ui_R) (h : r.get a = u m) :
    RunsLe (mv a.key b.key) v (ui_toS S0 r) none (ui_toS S0 ((r.set a []).set b (u m ++ r.get b)))
      (2 * m + 1) := by
  have := runs_mv hab m v (ui_toS S0 r) (by rw [ui_get_key, h])
  rwa [ui_upd_key, ui_upd_key, ui_get_key] at this

theorem ui_clrR (a : ui_Fd) (v : Option Bool) (S0 : UK → List Bool) (r : ui_R) :
    RunsLe (clr a.key) v (ui_toS S0 r) none (ui_toS S0 (r.set a []))
      (2 * (r.get a).length + 1) := by
  have := runs_clr a.key (r.get a) v (ui_toS S0 r) (ui_get_key S0 r a)
  rwa [ui_upd_key] at this

theorem ui_push1R (a : ui_Fd) (v : Option Bool) (S0 : UK → List Bool) (r : ui_R) :
    RunsLe (blk (push1 a.key)) v (ui_toS S0 r) none (ui_toS S0 (r.set a (true :: r.get a))) 1 := by
  have := RunsLe.blk (stepAux_push1 a.key v (ui_toS S0 r))
  rwa [ui_get_key, ui_upd_key] at this

theorem ui_pushUR (a : ui_Fd) (c : ℕ) (v : Option Bool) (S0 : UK → List Bool) (r : ui_R) :
    RunsLe (blk (pushU a.key c)) v (ui_toS S0 r) none (ui_toS S0 (r.set a (u c ++ r.get a))) 1 := by
  have := RunsLe.blk (stepAux_pushU a.key c v (ui_toS S0 r))
  rwa [ui_get_key, ui_upd_key] at this

theorem ui_pushBitsR (a : ui_Fd) (bs : List Bool) (v : Option Bool) (S0 : UK → List Bool)
    (r : ui_R) :
    RunsLe (blk (pushBits a.key bs)) v (ui_toS S0 r) none
      (ui_toS S0 (r.set a (bs.reverse ++ r.get a))) 1 := by
  have := RunsLe.blk (stepAux_pushBits a.key bs v (ui_toS S0 r))
  rwa [ui_get_key, ui_upd_key] at this

theorem ui_mvBitsR {a b : ui_Fd} (hab : a.key ≠ b.key) (v : Option Bool) (S0 : UK → List Bool)
    (r : ui_R) :
    RunsLe (mvBits a.key b.key) v (ui_toS S0 r) none
      (ui_toS S0 ((r.set a []).set b ((r.get a).reverse ++ r.get b)))
      (2 * (r.get a).length + 1) := by
  have := runs_mvBits hab (r.get a) v (ui_toS S0 r) (ui_get_key S0 r a)
  rwa [ui_upd_key, ui_upd_key, ui_get_key] at this

theorem ui_pbR_some (a : ui_Fd) (v : Option Bool) (S0 : UK → List Bool) (r : ui_R) (b : Bool)
    (l : List Bool) (h : r.get a = b :: l) :
    RunsLe (ui_pb a.key) v (ui_toS S0 r) (some b) (ui_toS S0 (r.set a l)) 1 := by
  refine RunsLe.blk ?_
  simp only [TM2.stepAux, ui_get_key, h, List.head?_cons, Option.getD_some, List.tail_cons,
    ui_upd_key]

theorem ui_pbR_none (a : ui_Fd) (v : Option Bool) (S0 : UK → List Bool) (r : ui_R)
    (h : r.get a = []) :
    RunsLe (ui_pb a.key) v (ui_toS S0 r) (some false) (ui_toS S0 r) 1 := by
  refine RunsLe.blk ?_
  have e : Function.update (ui_toS S0 r) a.key [] = ui_toS S0 r := by
    rw [ui_upd_key, ← h, ui_set_get]
  simp only [TM2.stepAux, ui_get_key, h, List.head?_nil, Option.getD_none, List.tail_nil, e]

theorem ui_nopR (v : Option Bool) (S : UK → List Bool) : RunsLe ui_nop v S none S 1 :=
  RunsLe.blk rfl

theorem ui_popTest_some (a : ui_Fd) (v : Option Bool) (S0 : UK → List Bool) (r : ui_R) (b : Bool)
    (l : List Bool) (h : r.get a = b :: l) :
    TM2.stepAux (popTest a.key) v (ui_toS S0 r) = ⟨some (), some b, ui_toS S0 (r.set a l)⟩ := by
  rw [popTest_some a.key v (ui_toS S0 r) b l (by rw [ui_get_key, h]), ui_upd_key]

theorem ui_popTest_none (a : ui_Fd) (v : Option Bool) (S0 : UK → List Bool) (r : ui_R)
    (h : r.get a = []) :
    TM2.stepAux (popTest a.key) v (ui_toS S0 r) = ⟨none, none, ui_toS S0 r⟩ :=
  popTest_none a.key v (ui_toS S0 r) (by rw [ui_get_key, h])

theorem ui_pushR (St : Stacks) {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (r : ui_R)
    (s : ℕ → List ℕ) (k c : ℕ) (hst : StacksRep s r.st) (hsk : r.sk = u k) (hsv : r.sv = u c) :
    ∃ w, StacksRep (Function.update s k (c :: s k)) w ∧ w.length ≤ r.st.length + k + c + 3 ∧
      RunsLe St.push none (ui_toS S0 r) none (ui_toS S0 (((r.set .st w).set .sk []).set .sv []))
        (St.a * (r.st.length + k + c + 1) ^ St.d) := by
  obtain ⟨w, h1, h2, h3⟩ := St.push_spec (ui_toS S0 r) s k c hst (hS0 UK.aux (by decide)) hsk hsv
    (fun j hj => ui_toS_sfree hS0 r j hj)
  refine ⟨w, h1, h2, h3.stk ?_⟩
  funext j
  by_cases e1 : j = UK.st
  · subst e1; rfl
  by_cases e2 : j = UK.sk
  · subst e2; rfl
  by_cases e3 : j = UK.sv
  · subst e3; rfl
  rw [if_neg e1, if_neg (by tauto), ui_toS_set_ne S0 _ .sv _ j e3, ui_toS_set_ne S0 _ .sk _ j e2,
    ui_toS_set_ne S0 _ .st _ j e1]

theorem ui_popR (St : Stacks) {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (r : ui_R)
    (s : ℕ → List ℕ) (k : ℕ) (hst : StacksRep s r.st) (hsk : r.sk = u k) (hsv : r.sv = [])
    (hsf : r.sf = []) :
    ∃ w, StacksRep (Function.update s k (s k).tail) w ∧ w.length ≤ r.st.length + k + 1 ∧
      RunsLe St.pop none (ui_toS S0 r) none
        (ui_toS S0 ((((r.set .st w).set .sk []).set .sv (u ((s k).headD 0))).set .sf
          [!(s k).isEmpty]))
        (St.a * (r.st.length + k + 1) ^ St.d) := by
  obtain ⟨w, h1, h2, h3⟩ := St.pop_spec (ui_toS S0 r) s k hst (hS0 UK.aux (by decide)) hsk hsv hsf
    (fun j hj => ui_toS_sfree hS0 r j hj)
  refine ⟨w, h1, h2, h3.stk ?_⟩
  funext j
  by_cases e1 : j = UK.st
  · subst e1; rfl
  by_cases e2 : j = UK.sk
  · subst e2; rfl
  by_cases e3 : j = UK.sv
  · subst e3; rfl
  by_cases e4 : j = UK.sflag
  · subst e4; rfl
  rw [if_neg e1, if_neg e2, if_neg e3, if_neg e4, ui_toS_set_ne S0 _ .sf _ j e4,
    ui_toS_set_ne S0 _ .sv _ j e3, ui_toS_set_ne S0 _ .sk _ j e2, ui_toS_set_ne S0 _ .st _ j e1]

theorem ui_decodeInstrR (R : Decoder) {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = [])
    (r : ui_R) (p : List Bool) (n : ℕ) (hd : S0 UK.desc = p) (hl : r.lb = u n) (h1 : r.tg = [])
    (h2 : r.fa = []) (h3 : r.fb = []) (h4 : r.fc = []) :
    RunsLe R.decodeInstr none (ui_toS S0 r) none
      (ui_toS S0 ((((r.set .tg (u (fieldsOf (instrAt p n)).1)).set .fa
        (u (fieldsOf (instrAt p n)).2.1)).set .fb (u (fieldsOf (instrAt p n)).2.2.1)).set .fc
        (u (fieldsOf (instrAt p n)).2.2.2)))
      (R.a * (p.length + n + 1) ^ R.d) := by
  refine (R.decodeInstr_spec (ui_toS S0 r) p n hd hl h1 h2 h3 h4
    (fun j hj => ui_toS_rfree hS0 r j hj)).stk ?_
  funext j
  by_cases e1 : j = UK.ftag
  · subst e1; rfl
  by_cases e2 : j = UK.fa
  · subst e2; rfl
  by_cases e3 : j = UK.fb
  · subst e3; rfl
  by_cases e4 : j = UK.fc
  · subst e4; rfl
  rw [if_neg e1, if_neg e2, if_neg e3, if_neg e4, ui_toS_set_ne S0 _ .fc _ j e4,
    ui_toS_set_ne S0 _ .fb _ j e3, ui_toS_set_ne S0 _ .fa _ j e2, ui_toS_set_ne S0 _ .tg _ j e1]

theorem ui_lookupR (R : Decoder) {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (r : ui_R)
    (p : List Bool) (n c : ℕ) (hd : S0 UK.desc = p) (hl : r.lb = u n) (hsv : r.sv = u c)
    (hfc : r.fc = []) :
    RunsLe R.lookup none (ui_toS S0 r) none
      (ui_toS S0 (r.set .fc (u ((tblOf (instrAt p n)).getD c 0))))
      (R.a * (p.length + n + c + 1) ^ R.d) := by
  refine (R.lookup_spec (ui_toS S0 r) p n c hd hl hsv hfc
    (fun j hj => ui_toS_rfree hS0 r j hj)).stk ?_
  funext j
  by_cases e1 : j = UK.fc
  · subst e1; rfl
  rw [if_neg e1, ui_toS_set_ne S0 _ .fc _ j e1]

abbrev ui_cntT : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .peek ui_X (fun _ o => o) (.branch (fun s => s.getD false)
    (.pop ui_X (fun _ _ => none) (.goto fun _ => ())) (.load (fun _ => none) .halt))

abbrev ui_cnt : Block UK (Option Bool) := loop ui_cntT (blk (push1 UK.sv))

abbrev ui_init (St : Stacks) : Block UK (Option Bool) :=
  seq (mvBits UK.ext ui_X) (loop (popTest ui_X) (seq ui_cnt St.push))

abbrev ui_tF : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .peek ui_hf (fun _ o => o) (.branch (fun s => s.isSome) (.load (fun _ => none) .halt)
    (.pop UK.clock (fun _ o => o) (.branch (fun s => s.isSome)
      (.load (fun _ => none) (.goto fun _ => ())) .halt)))

abbrev ui_tH : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .peek ui_hf (fun _ o => o) (.branch (fun s => s.isSome) (.load (fun _ => none) .halt)
    (.goto fun _ => ()))

abbrev ui_doHalt : Block UK (Option Bool) := seq (blk (push1 ui_hf)) (clr UK.lbl)

abbrev ui_doJump : Block UK (Option Bool) := seq (clr UK.lbl) (mv UK.fa UK.lbl)

abbrev ui_doPush (St : Stacks) : Block UK (Option Bool) :=
  seq (mv UK.fa UK.sk) (seq (mv UK.fb UK.sv) (seq St.push (seq (clr UK.lbl) (mv UK.fc UK.lbl))))

abbrev ui_popE : Block UK (Option Bool) := seq (clr UK.lbl) (mv UK.fb UK.lbl)

abbrev ui_popS (R : Decoder) : Block UK (Option Bool) :=
  seq (clr UK.fb) (seq R.lookup (seq (clr UK.sv) (seq (clr UK.lbl) (mv UK.fc UK.lbl))))

abbrev ui_doPop (St : Stacks) (R : Decoder) : Block UK (Option Bool) :=
  seq (mv UK.fa UK.sk) (seq St.pop (seq (ui_pb UK.sflag) (br ui_popE (ui_popS R))))

abbrev ui_body (St : Stacks) (R : Decoder) : Block UK (Option Bool) :=
  seq R.decodeInstr (seq (ui_pb UK.ftag) (br ui_doHalt (seq (ui_pb UK.ftag)
    (br ui_doJump (seq (ui_pb UK.ftag) (br (ui_doPush St) (ui_doPop St R)))))))

theorem ui_rNum_le : ∀ r : List Bool, (rNum r).1 ≤ r.length
  | [] => by simp [rNum]
  | false :: r => by simp [rNum]
  | true :: r => by have := ui_rNum_le r; simp only [rNum, List.length_cons]; omega

theorem ui_rList_le (r : List Bool) : ∀ x ∈ (rList r).1, x ≤ r.length := by
  induction r using rList.induct with
  | case1 => simp [rList]
  | case2 r => simp [rList]
  | case3 r ih =>
      rw [rList]
      intro x hx
      have h1 := ui_rNum_le r
      have h2 := rNum_len r
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only [List.length_cons]; omega
      · have := ih x hx; simp only [List.length_cons]; omega

def ui_ib (B : ℕ) : Instr → Prop
  | .halt => True
  | .jump m => m ≤ B
  | .push k s m => k ≤ B ∧ s ≤ B ∧ m ≤ B
  | .pop k e tbl => k ≤ B ∧ e ≤ B ∧ ∀ x ∈ tbl, x ≤ B

theorem ui_ib_mono {B B' : ℕ} (h : B ≤ B') : ∀ i, ui_ib B i → ui_ib B' i
  | .halt, _ => trivial
  | .jump _, hi => le_trans hi h
  | .push _ _ _, ⟨h1, h2, h3⟩ => ⟨le_trans h1 h, le_trans h2 h, le_trans h3 h⟩
  | .pop _ _ _, ⟨h1, h2, h3⟩ => ⟨le_trans h1 h, le_trans h2 h, fun x hx => le_trans (h3 x hx) h⟩

theorem ui_rInstr_ib (r : List Bool) : ui_ib r.length (rInstr r).1 := by
  have h0 := rNum_len r
  have h1 := rNum_len (rNum r).2
  have h2 := rNum_len (rNum (rNum r).2).2
  have a1 := ui_rNum_le (rNum r).2
  have a2 := ui_rNum_le (rNum (rNum r).2).2
  have a3 := ui_rNum_le (rNum (rNum (rNum r).2).2).2
  have a4 := ui_rList_le (rNum (rNum (rNum r).2).2).2
  unfold rInstr
  split
  · simp only [ui_ib]; omega
  · simp only [ui_ib]; omega
  · simp only [ui_ib]
    exact ⟨by omega, by omega, fun x hx => by have := a4 x hx; omega⟩
  · simp only [ui_ib]

theorem ui_ofWord_ib (N : ℕ) :
    ∀ w : List Bool, w.length ≤ N → ∀ i ∈ ofWord w, ui_ib w.length i := by
  induction N with
  | zero =>
      intro w hw i hi
      rcases w with _ | ⟨b, r⟩
      · simp [ofWord] at hi
      · simp at hw
  | succ N ih =>
      intro w hw i hi
      rcases w with _ | ⟨b, r⟩
      · simp [ofWord] at hi
      · rw [ofWord_ne _ (List.cons_ne_nil b r)] at hi
        rcases List.mem_cons.1 hi with rfl | hi
        · exact ui_rInstr_ib _
        · have hl := rInstr_lt (b :: r) (List.cons_ne_nil b r)
          exact ui_ib_mono (le_of_lt hl) i (ih _ (by simp at hw hl ⊢; omega) i hi)

theorem ui_instrAt_ib (p : List Bool) (n : ℕ) : ui_ib p.length (instrAt p n) := by
  unfold instrAt
  rw [List.getD_eq_getElem?_getD]
  cases h : (ofWord p)[n]? with
  | none => simp [ui_ib]
  | some i => exact ui_ofWord_ib _ p le_rfl i (List.mem_of_getElem? h)

def ui_vb (B : ℕ) (c : Cfg) : Prop := (∀ n, c.pc = some n → n ≤ B) ∧ ∀ k, ∀ x ∈ c.stk k, x ≤ B

def ui_next (i : Instr) (s : ℕ → List ℕ) : Cfg :=
  match i with
  | .halt => ⟨none, s⟩
  | .jump m => ⟨some m, s⟩
  | .push k x m => ⟨some m, Function.update s k (x :: s k)⟩
  | .pop k e tbl =>
      match s k with
      | [] => ⟨some e, s⟩
      | x :: t => ⟨some (tbl.getD x 0), Function.update s k t⟩

theorem ui_step_some (P : Prog) (c : Cfg) (n : ℕ) (h : c.pc = some n) :
    step P c = ui_next (P.getD n .halt) c.stk := by
  obtain ⟨pc, s⟩ := c
  simp only at h
  subst h
  rfl

theorem ui_getD_le {B : ℕ} (tbl : List ℕ) (h : ∀ y ∈ tbl, y ≤ B) (x : ℕ) : tbl.getD x 0 ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : tbl[x]? with
  | none => simp
  | some y => exact h y (List.mem_of_getElem? hx)

theorem ui_vb_next (B : ℕ) (i : Instr) (s : ℕ → List ℕ) (hi : ui_ib B i)
    (hs : ∀ k, ∀ x ∈ s k, x ≤ B) : ui_vb B (ui_next i s) := by
  cases i with
  | halt => exact ⟨fun n h => by simp [ui_next] at h, hs⟩
  | jump m =>
      exact ⟨fun n h => by simp only [ui_next, Option.some.injEq] at h; subst h; exact hi, hs⟩
  | push k x m =>
      obtain ⟨h1, h2, h3⟩ := hi
      refine ⟨fun n h => by simp only [ui_next, Option.some.injEq] at h; omega, ?_⟩
      intro j y hy
      simp only [ui_next] at hy
      by_cases hj : j = k
      · subst hj
        rw [Function.update_self] at hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h2
        · exact hs _ y hy
      · rw [Function.update_of_ne hj] at hy; exact hs j y hy
  | pop k e tbl =>
      obtain ⟨h1, h2, h3⟩ := hi
      simp only [ui_next]
      cases hk : s k with
      | nil => exact ⟨fun n h => by simp only [Option.some.injEq] at h; omega, hs⟩
      | cons x t =>
          refine ⟨fun n h => ?_, ?_⟩
          · simp only [Option.some.injEq] at h
            subst h
            exact ui_getD_le tbl h3 x
          · intro j y hy
            dsimp only at hy
            by_cases hj : j = k
            · subst hj
              rw [Function.update_self] at hy
              exact hs _ y (by rw [hk]; exact List.mem_cons_of_mem _ hy)
            · rw [Function.update_of_ne hj] at hy; exact hs j y hy

theorem ui_vb_step (B : ℕ) (P : Prog) (hP : ∀ n, ui_ib B (P.getD n .halt)) (c : Cfg)
    (hc : ui_vb B c) : ui_vb B (step P c) := by
  cases h : c.pc with
  | none => rw [step_halted P c h]; exact hc
  | some n => rw [ui_step_some P c n h]; exact ui_vb_next B _ c.stk (hP n) hc.2

theorem ui_iter_halted (P : Prog) (c : Cfg) (h : c.pc = none) : ∀ g, (step P)^[g] c = c
  | 0 => rfl
  | g + 1 => by rw [Function.iterate_succ_apply, step_halted P c h, ui_iter_halted P c h g]

def ui_lblOf : Option ℕ → List Bool
  | some n => u n
  | none => []

def ui_hfOf : Option ℕ → List Bool
  | some _ => []
  | none => [true]

def ui_R0 : ui_R := ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

def ui_head (c : Cfg) (w : List Bool) (g : ℕ) : ui_R :=
  (((ui_R0.set .fl (u g)).set .st w).set .lb (ui_lblOf c.pc)).set .hf (ui_hfOf c.pc)

theorem ui_name {F : Block UK (Option Bool)} {v v' : Option Bool} {S0 : UK → List Bool}
    {r r' : ui_R} {B : ℕ} (h : RunsLe F v (ui_toS S0 r) v' (ui_toS S0 r') B) :
    ∃ r'', r'' = r' ∧ RunsLe F v (ui_toS S0 r) v' (ui_toS S0 r'') B := ⟨r', rfl, h⟩

theorem ui_set_eq (r : ui_R) (a : ui_Fd) (x : List Bool) (h : r.get a = x) : r.set a x = r := by
  rw [← h, ui_set_get]

theorem ui_pw {a x y d : ℕ} (h : x ≤ y) : a * x ^ d ≤ a * y ^ d :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

def ui_xs (l : List ℕ) : List Bool := l.flatMap fun m => false :: u m

theorem ui_xs_rev (e : List ℕ) : (ulist e).reverse = ui_xs e.reverse := by
  induction e with
  | nil => rfl
  | cons a e ih =>
      have h1 : ulist (a :: e) = wNum a ++ ulist e := by simp [ulist]
      rw [h1, List.reverse_append, ih, List.reverse_cons]
      simp [ui_xs, wNum, List.flatMap_append]

theorem ui_xs_ne (l : List ℕ) (t : List Bool) : ui_xs l ≠ true :: t := by
  cases l <;> simp [ui_xs]

def ui_s0 (acc : List ℕ) : ℕ → List ℕ := fun k => if k = 0 then acc else []

theorem ui_s0_push (acc : List ℕ) (m : ℕ) :
    Function.update (ui_s0 acc) 0 (m :: ui_s0 acc 0) = ui_s0 (m :: acc) := by
  funext k
  by_cases h : k = 0
  · subst h; simp [ui_s0]
  · simp [ui_s0, h]

theorem ui_s0_nil : StacksRep (ui_s0 []) [] :=
  ⟨0, fun j _ => by simp [ui_s0], by simp [encStacks]⟩

theorem ui_cntT_true (v : Option Bool) (S0 : UK → List Bool) (r : ui_R) (l : List Bool)
    (h : r.bX = true :: l) :
    TM2.stepAux ui_cntT v (ui_toS S0 r) = ⟨some (), none, ui_toS S0 (r.set .bX l)⟩ := by
  simp [TM2.stepAux, h]

theorem ui_cntT_stop (v : Option Bool) (S0 : UK → List Bool) (r : ui_R)
    (h : ∀ t, r.bX ≠ true :: t) :
    TM2.stepAux ui_cntT v (ui_toS S0 r) = ⟨none, none, ui_toS S0 r⟩ := by
  rcases hb : r.bX with _ | ⟨b, t⟩
  · simp [TM2.stepAux, hb]
  · cases b
    · simp [TM2.stepAux, hb]
    · exact absurd hb (h t)

theorem ui_cntR (S0 : UK → List Bool) : ∀ (m : ℕ) (rest : List Bool) (v : Option Bool) (r : ui_R),
    r.bX = u m ++ rest → (∀ t, rest ≠ true :: t) →
    RunsLe ui_cnt v (ui_toS S0 r) none (ui_toS S0 ((r.set .bX rest).set .sv (u m ++ r.sv)))
      (2 * m + 1)
  | 0, rest, v, r, h, hr => by
      have e : (r.set .bX rest).set .sv (u 0 ++ r.sv) = r := by
        simp only [List.replicate_zero, List.nil_append] at h ⊢
        rw [ui_set_eq r .bX rest h]
        exact ui_set_get r .sv
      rw [e]
      exact (RunsLe.exit (ui_cntT_stop v S0 r (by simpa using fun t => h ▸ hr t))).mono (by omega)
  | m + 1, rest, v, r, h, hr => by
      have h1 := ui_cntT_true v S0 r (u m ++ rest) (by rw [h]; simp [List.replicate_succ])
      have hb := ui_push1R .sv none S0 (r.set .bX (u m ++ rest))
      have ih := ui_cntR S0 m rest none
        ((r.set .bX (u m ++ rest)).set .sv (true :: (r.set .bX (u m ++ rest)).get .sv))
        (by simp [ui_R.get, ui_R.set]) hr
      refine ((RunsLe.iter h1 hb ih).stk ?_).mono (by omega)
      congr 1
      simp [ui_R.set, ui_R.get, List.replicate_succ']

theorem ui_initLoop (St : Stacks) {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) :
    ∀ (l acc : List ℕ) (v : Option Bool) (r : ui_R) (M : ℕ),
    r.bX = ui_xs l → r.sk = [] → r.sv = [] → StacksRep (ui_s0 acc) r.st →
    r.st.length + 4 * (ui_xs l).length ≤ M →
    ∃ w, StacksRep (ui_s0 (l.reverse ++ acc)) w ∧ w.length ≤ M ∧
      RunsLe (loop (popTest ui_X) (seq ui_cnt St.push)) v (ui_toS S0 r) none
        (ui_toS S0 ((r.set .bX []).set .st w))
        ((ui_xs l).length * (St.a * (M + 1) ^ St.d + 2 * M + 3) + 1)
  | [], acc, v, r, M, hX, _, _, hst, hM => by
      refine ⟨r.st, by simpa using hst, by simp [ui_xs] at hM; omega, ?_⟩
      have e : (r.set .bX []).set .st r.st = r := by
        rw [ui_set_eq r .bX [] (by simpa [ui_xs, ui_R.get] using hX)]
        exact ui_set_get r .st
      rw [e]
      exact (RunsLe.exit (ui_popTest_none .bX v S0 r (by simpa [ui_xs, ui_R.get] using hX))).mono
        (by simp [ui_xs])
  | m :: l, acc, v, r, M, hX, hsk, hsv, hst, hM => by
      have hlen : (ui_xs (m :: l)).length = m + 1 + (ui_xs l).length := by
        simp [ui_xs]; omega
      have h1 := ui_popTest_some .bX v S0 r false (u m ++ ui_xs l)
        (by show r.bX = _; rw [hX]; simp [ui_xs])
      obtain ⟨r1, hr1, h2⟩ := ui_name (ui_cntR S0 m (ui_xs l) (some false)
        (r.set .bX (u m ++ ui_xs l)) (by simp [ui_R.set]) (ui_xs_ne l))
      have hst1 : r1.st = r.st := by subst hr1; simp [ui_R.set]
      obtain ⟨w1, hw1, hl1, h3⟩ := ui_pushR St hS0 r1 (ui_s0 acc) 0 m
        (by rw [hst1]; exact hst) (by subst hr1; simp [ui_R.set, hsk])
        (by subst hr1; simp [ui_R.set, hsv])
      rw [hst1] at hl1 h3
      obtain ⟨w, hw, hwl, h4⟩ := ui_initLoop St hS0 l (m :: acc) none
        (((r1.set .st w1).set .sk []).set .sv []) M
        (by subst hr1; simp [ui_R.set]) (by simp [ui_R.set]) (by simp [ui_R.set])
        (by rw [← ui_s0_push]; simpa [ui_R.set] using hw1)
        (by simp only [ui_R.set]; omega)
      refine ⟨w, by simpa using hw, hwl, ((RunsLe.iter h1 (h2.seq h3) h4).stk ?_).mono ?_⟩
      · congr 1; subst hr1; simp [ui_R.set, hsk, hsv]
      · have hp : St.a * (r.st.length + 0 + m + 1) ^ St.d ≤ St.a * (M + 1) ^ St.d :=
          ui_pw (by omega)
        set K := St.a * (M + 1) ^ St.d + 2 * M + 3 with hK
        have hK2 : K ≤ (m + 1) * K := Nat.le_mul_of_pos_left K (by omega)
        rw [hlen, Nat.add_mul]
        omega

theorem ui_initR (St : Stacks) {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (e : List ℕ)
    (r : ui_R) (hex : r.ex = ulist e) (hX : r.bX = []) (hsk : r.sk = []) (hsv : r.sv = [])
    (hst : r.st = []) :
    ∃ w, StacksRep (init e).stk w ∧ w.length ≤ 4 * (ulist e).length ∧
      RunsLe (ui_init St) none (ui_toS S0 r) none (ui_toS S0 ((r.set .ex []).set .st w))
        (2 * (ulist e).length + 1 + ((ulist e).length *
          (St.a * (4 * (ulist e).length + 1) ^ St.d + 2 * (4 * (ulist e).length) + 3) + 1)) := by
  obtain ⟨r1, hr1, h1⟩ := ui_name (ui_mvBitsR (a := .ex) (b := .bX) (by decide) none S0 r)
  have hx : (ui_xs e.reverse).length = (ulist e).length := by
    rw [← ui_xs_rev, List.length_reverse]
  obtain ⟨w, hw, hwl, h2⟩ := ui_initLoop St hS0 e.reverse [] none r1 (4 * (ulist e).length)
    (by subst hr1; simp [ui_R.set, ui_R.get, hex, hX, ui_xs_rev])
    (by subst hr1; simp [ui_R.set, hsk]) (by subst hr1; simp [ui_R.set, hsv])
    (by subst hr1; simpa [ui_R.set, hst] using ui_s0_nil)
    (by subst hr1; simp [ui_R.set, hst, hx])
  have e1 : (init e).stk = ui_s0 e := rfl
  refine ⟨w, by rw [e1]; simpa using hw, hwl, ((h1.seq h2).stk ?_).mono ?_⟩
  · congr 1; subst hr1; simp [ui_R.set, hX]
  · subst hr1; simp [ui_R.get, hex, hx]

theorem ui_doHaltR (S0 : UK → List Bool) (r : ui_R) (n : ℕ) (v : Option Bool) (hlb : r.lb = u n) :
    RunsLe ui_doHalt v (ui_toS S0 r) none (ui_toS S0 ((r.set .hf (true :: r.hf)).set .lb []))
      (2 * n + 2) := by
  refine ((ui_push1R .hf v S0 r).seq (ui_clrR .lb none S0 _)).mono ?_
  simp [ui_R.get, ui_R.set, hlb]; omega

theorem ui_doJumpR (S0 : UK → List Bool) (r : ui_R) (n m : ℕ) (v : Option Bool)
    (hlb : r.lb = u n) (hfa : r.fa = u m) :
    RunsLe ui_doJump v (ui_toS S0 r) none (ui_toS S0 ((r.set .fa []).set .lb (u m)))
      (2 * n + 1 + (2 * m + 1)) := by
  have h1 := ui_clrR .lb v S0 r
  have h2 := ui_mvR (a := .fa) (b := .lb) (by decide) m none S0 (r.set .lb [])
    (by simpa [ui_R.get, ui_R.set] using hfa)
  refine ((h1.seq h2).stk ?_).mono ?_
  · congr 1; simp [ui_R.set, ui_R.get]
  · simp [ui_R.get, hlb]

theorem ui_popER (S0 : UK → List Bool) (r : ui_R) (n m : ℕ) (v : Option Bool)
    (hlb : r.lb = u n) (hfb : r.fb = u m) :
    RunsLe ui_popE v (ui_toS S0 r) none (ui_toS S0 ((r.set .fb []).set .lb (u m)))
      (2 * n + 1 + (2 * m + 1)) := by
  have h1 := ui_clrR .lb v S0 r
  have h2 := ui_mvR (a := .fb) (b := .lb) (by decide) m none S0 (r.set .lb [])
    (by simpa [ui_R.get, ui_R.set] using hfb)
  refine ((h1.seq h2).stk ?_).mono ?_
  · congr 1; simp [ui_R.set, ui_R.get]
  · simp [ui_R.get, hlb]

theorem ui_doPushR (St : Stacks) {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (r : ui_R)
    (s : ℕ → List ℕ) (k x m n : ℕ) (v : Option Bool) (hst : StacksRep s r.st) (hfa : r.fa = u k)
    (hfb : r.fb = u x) (hfc : r.fc = u m) (hsk : r.sk = []) (hsv : r.sv = []) (hlb : r.lb = u n) :
    ∃ w, StacksRep (Function.update s k (x :: s k)) w ∧ w.length ≤ r.st.length + k + x + 3 ∧
      RunsLe (ui_doPush St) v (ui_toS S0 r) none
        (ui_toS S0 (((((r.set .st w).set .fa []).set .fb []).set .fc []).set .lb (u m)))
        (2 * k + 1 + (2 * x + 1 + (St.a * (r.st.length + k + x + 1) ^ St.d +
          (2 * n + 1 + (2 * m + 1))))) := by
  obtain ⟨r1, hr1, h1⟩ := ui_name (ui_mvR (a := .fa) (b := .sk) (by decide) k v S0 r
    (by simpa [ui_R.get] using hfa))
  obtain ⟨r2, hr2, h2⟩ := ui_name (ui_mvR (a := .fb) (b := .sv) (by decide) x none S0 r1
    (by subst hr1; simpa [ui_R.get, ui_R.set] using hfb))
  have hst2 : r2.st = r.st := by subst hr1 hr2; rfl
  obtain ⟨w, hw, hwl, h3⟩ := ui_pushR St hS0 r2 s k x (by rw [hst2]; exact hst)
    (by subst hr1 hr2; simp [ui_R.get, ui_R.set, hsk])
    (by subst hr1 hr2; simp [ui_R.get, ui_R.set, hsv])
  rw [hst2] at hwl h3
  have h4 := ui_clrR .lb none S0 (((r2.set .st w).set .sk []).set .sv [])
  have h5 := ui_mvR (a := .fc) (b := .lb) (by decide) m none S0
    ((((r2.set .st w).set .sk []).set .sv []).set .lb [])
    (by subst hr1 hr2; simpa [ui_R.get, ui_R.set] using hfc)
  refine ⟨w, hw, hwl, ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).stk ?_).mono ?_⟩
  · congr 1; subst hr1 hr2; simp [ui_R.set, ui_R.get, hsk, hsv]
  · subst hr1 hr2; simp [ui_R.get, ui_R.set, hlb]

theorem ui_popSR (R : Decoder) {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (r : ui_R)
    (p : List Bool) (n e x : ℕ) (v : Option Bool) (hd : S0 UK.desc = p) (hlb : r.lb = u n)
    (hfb : r.fb = u e) (hsv : r.sv = u x) (hfc : r.fc = []) :
    RunsLe (ui_popS R) v (ui_toS S0 r) none
      (ui_toS S0 (((r.set .fb []).set .sv []).set .lb (u ((tblOf (instrAt p n)).getD x 0))))
      (2 * e + 1 + (R.a * (p.length + n + x + 1) ^ R.d + (2 * x + 1 + (2 * n + 1 +
        (2 * (tblOf (instrAt p n)).getD x 0 + 1))))) := by
  have h1 := ui_clrR .fb v S0 r
  have h2 := ui_lookupR R hS0 (r.set .fb []) p n x hd (by simpa [ui_R.set] using hlb)
    (by simpa [ui_R.set] using hsv) (by simpa [ui_R.set] using hfc)
  have h3 := ui_clrR .sv none S0 ((r.set .fb []).set .fc (u ((tblOf (instrAt p n)).getD x 0)))
  have h4 := ui_clrR .lb none S0
    (((r.set .fb []).set .fc (u ((tblOf (instrAt p n)).getD x 0))).set .sv [])
  have h5 := ui_mvR (a := .fc) (b := .lb) (by decide) ((tblOf (instrAt p n)).getD x 0) none S0
    ((((r.set .fb []).set .fc (u ((tblOf (instrAt p n)).getD x 0))).set .sv []).set .lb [])
    (by simp [ui_R.get, ui_R.set])
  refine ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).stk ?_).mono ?_
  · congr 1; simp [ui_R.set, ui_R.get, hfc]
  · simp [ui_R.get, ui_R.set, hlb, hfb, hsv]

theorem ui_next_pop_nil (k e : ℕ) (tbl : List ℕ) (s : ℕ → List ℕ) (h : s k = []) :
    ui_next (.pop k e tbl) s = ⟨some e, s⟩ := by
  simp [ui_next, h]

theorem ui_next_pop_cons (k e : ℕ) (tbl : List ℕ) (s : ℕ → List ℕ) (x : ℕ) (t : List ℕ)
    (h : s k = x :: t) :
    ui_next (.pop k e tbl) s = ⟨some (tbl.getD x 0), Function.update s k t⟩ := by
  simp [ui_next, h]

theorem ui_hfOf_pop (k e : ℕ) (tbl : List ℕ) (s : ℕ → List ℕ) :
    ui_hfOf (ui_next (.pop k e tbl) s).pc = [] := by
  cases h : s k with
  | nil => rw [ui_next_pop_nil k e tbl s h]; rfl
  | cons x t => rw [ui_next_pop_cons k e tbl s x t h]; rfl

theorem ui_doPopR (St : Stacks) (R : Decoder) {S0 : UK → List Bool}
    (hS0 : ∀ j, IFree j → S0 j = []) (r : ui_R) (s : ℕ → List ℕ) (p : List Bool)
    (n k e : ℕ) (tbl : List ℕ) (B : ℕ) (v : Option Bool) (hd : S0 UK.desc = p)
    (hi : instrAt p n = .pop k e tbl) (hst : StacksRep s r.st) (hfa : r.fa = u k)
    (hfb : r.fb = u e) (hfc : r.fc = []) (hsk : r.sk = []) (hsv : r.sv = []) (hsf : r.sf = [])
    (hlb : r.lb = u n) (hB : ∀ x ∈ s k, x ≤ B) (htb : ∀ y ∈ tbl, y ≤ B) :
    ∃ w, StacksRep (ui_next (.pop k e tbl) s).stk w ∧ w.length ≤ r.st.length + k + 1 ∧
      RunsLe (ui_doPop St R) v (ui_toS S0 r) none
        (ui_toS S0 ((((r.set .st w).set .fa []).set .fb []).set .lb
          (ui_lblOf (ui_next (.pop k e tbl) s).pc)))
        (St.a * (r.st.length + k + 1) ^ St.d + R.a * (p.length + n + B + 1) ^ R.d +
          2 * k + 2 * e + 2 * n + 4 * B + 8) := by
  obtain ⟨r1, hr1, h1⟩ := ui_name (ui_mvR (a := .fa) (b := .sk) (by decide) k v S0 r
    (by simpa [ui_R.get] using hfa))
  have hst1 : r1.st = r.st := by subst hr1; rfl
  obtain ⟨w, hw, hwl, h2⟩ := ui_popR St hS0 r1 s k (by rw [hst1]; exact hst)
    (by subst hr1; simp [ui_R.get, ui_R.set, hsk]) (by subst hr1; simp [ui_R.set, hsv])
    (by subst hr1; simp [ui_R.set, hsf])
  rw [hst1] at hwl h2
  obtain ⟨r2, hr2, h2⟩ := ui_name h2
  cases hk : s k with
  | nil =>
      rw [ui_next_pop_nil k e tbl s hk]
      have hw' : StacksRep s w := by
        rw [hk, List.tail_nil] at hw
        rwa [Function.update_eq_self_iff.2 hk.symm] at hw
      refine ⟨w, hw', hwl, ?_⟩
      have h3 := ui_pbR_some .sf none S0 r2 false [] (by subst hr2; simp [ui_R.get, ui_R.set, hk])
      have h4 := ui_popER S0 (r2.set .sf []) n e (some false)
        (by subst hr2 hr1; simpa [ui_R.set] using hlb)
        (by subst hr2 hr1; simpa [ui_R.set] using hfb)
      refine ((h1.seq (h2.seq (h3.seq (RunsLe.brF h4)))).stk ?_).mono ?_
      · congr 1; subst hr2 hr1; simp [ui_R.set, ui_R.get, ui_lblOf, hk, hsk, hsv, hsf]
      · have : R.a * (p.length + n + B + 1) ^ R.d ≥ 0 := Nat.zero_le _
        omega
  | cons x t =>
      rw [ui_next_pop_cons k e tbl s x t hk]
      have hx : x ≤ B := hB x (by rw [hk]; exact List.mem_cons_self)
      have hy : tbl.getD x 0 ≤ B := ui_getD_le tbl htb x
      refine ⟨w, by rw [hk, List.tail_cons] at hw; exact hw, hwl, ?_⟩
      have h3 := ui_pbR_some .sf none S0 r2 true [] (by subst hr2; simp [ui_R.get, ui_R.set, hk])
      have h4 := ui_popSR R hS0 (r2.set .sf []) p n e x (some true) hd
        (by subst hr2 hr1; simpa [ui_R.set] using hlb)
        (by subst hr2 hr1; simpa [ui_R.set] using hfb)
        (by subst hr2; simp [ui_R.set, hk]) (by subst hr2 hr1; simpa [ui_R.set] using hfc)
      rw [hi] at h4
      refine ((h1.seq (h2.seq (h3.seq (RunsLe.brT h4)))).stk ?_).mono ?_
      · congr 1; subst hr2 hr1; simp [ui_R.set, ui_R.get, ui_lblOf, hk, hsk, hsv, hsf, tblOf]
      · have hl : R.a * (p.length + n + x + 1) ^ R.d ≤ R.a * (p.length + n + B + 1) ^ R.d :=
          ui_pw (by omega)
        simp only [tblOf]
        omega

def ui_cbN (Sa Sd Ra Rd Z : ℕ) : ℕ := 2 * (Ra * (Z + 1) ^ Rd) + Sa * (Z + 1) ^ Sd + 12 * Z + 20

def ui_cb (St : Stacks) (R : Decoder) (Z : ℕ) : ℕ := ui_cbN St.a St.d R.a R.d Z

theorem ui_cb_mono (St : Stacks) (R : Decoder) {Z Z' : ℕ} (h : Z ≤ Z') :
    ui_cb St R Z ≤ ui_cb St R Z' := by
  unfold ui_cb ui_cbN
  have h1 : R.a * (Z + 1) ^ R.d ≤ R.a * (Z' + 1) ^ R.d := ui_pw (by omega)
  have h2 : St.a * (Z + 1) ^ St.d ≤ St.a * (Z' + 1) ^ St.d := ui_pw (by omega)
  omega

theorem ui_bodyR (St : Stacks) (R : Decoder) {S0 : UK → List Bool}
    (hS0 : ∀ j, IFree j → S0 j = []) (p : List Bool) (hd : S0 UK.desc = p) (B : ℕ)
    (hB : p.length ≤ B) (c : Cfg) (n : ℕ) (hc : c.pc = some n) (w : List Bool)
    (hw : StacksRep c.stk w) (hvb : ui_vb B c) (g : ℕ) :
    ∃ w', StacksRep (step (ofWord p) c).stk w' ∧ w'.length ≤ w.length + (2 * B + 3) ∧
      RunsLe (ui_body St R) none (ui_toS S0 (ui_head c w g)) none
        (ui_toS S0 (ui_head (step (ofWord p) c) w' g)) (ui_cb St R (w.length + 3 * B)) := by
  have hn : n ≤ B := hvb.1 n hc
  have hib : ui_ib B (instrAt p n) := ui_ib_mono hB _ (ui_instrAt_ib p n)
  have hstep : step (ofWord p) c = ui_next (instrAt p n) c.stk := ui_step_some (ofWord p) c n hc
  have hF := ui_decodeInstrR R hS0 (ui_head c w g) p n hd
    (by simp [ui_head, ui_R.set, ui_lblOf, hc]) (by simp [ui_head, ui_R.set, ui_R0])
    (by simp [ui_head, ui_R.set, ui_R0]) (by simp [ui_head, ui_R.set, ui_R0])
    (by simp [ui_head, ui_R.set, ui_R0])
  have hfe : R.a * (p.length + n + 1) ^ R.d ≤ R.a * (w.length + 3 * B + 1) ^ R.d :=
    ui_pw (by omega)
  rw [hstep]
  generalize hi : instrAt p n = i at hF hib
  cases i with
  | halt =>
      simp only [fieldsOf] at hF
      obtain ⟨r1, hr1, hF⟩ := ui_name hF
      have p1 := ui_pbR_none .tg none S0 r1 (by subst hr1; simp [ui_R.get, ui_R.set])
      have hH := ui_doHaltR S0 r1 n (some false)
        (by subst hr1; simp [ui_head, ui_R.set, ui_lblOf, hc])
      refine ⟨w, hw, by omega, ((hF.seq (p1.seq (RunsLe.brF hH))).stk ?_).mono ?_⟩
      · congr 1; subst hr1; simp [ui_head, ui_R.set, ui_R0, ui_lblOf, ui_hfOf, ui_next, hc]
      · unfold ui_cb ui_cbN; omega
  | jump m =>
      simp only [fieldsOf] at hF
      have hm : m ≤ B := hib
      obtain ⟨r1, hr1, hF⟩ := ui_name hF
      have p1 := ui_pbR_some .tg none S0 r1 true [] (by subst hr1; simp [ui_R.get, ui_R.set])
      have p2 := ui_pbR_none .tg (some true) S0 (r1.set .tg []) (by simp [ui_R.get, ui_R.set])
      have hJ := ui_doJumpR S0 (r1.set .tg []) n m (some false)
        (by subst hr1; simp [ui_head, ui_R.set, ui_lblOf, hc]) (by subst hr1; simp [ui_R.set])
      refine ⟨w, hw, by omega,
        ((hF.seq (p1.seq (RunsLe.brT (p2.seq (RunsLe.brF hJ))))).stk ?_).mono ?_⟩
      · congr 1; subst hr1; simp [ui_head, ui_R.set, ui_R0, ui_lblOf, ui_hfOf, ui_next, hc]
      · unfold ui_cb ui_cbN; omega
  | push k x m =>
      simp only [fieldsOf] at hF
      simp only [ui_ib] at hib
      obtain ⟨hk, hx, hm⟩ := hib
      obtain ⟨r1, hr1, hF⟩ := ui_name hF
      have p1 := ui_pbR_some .tg none S0 r1 true [true] (by subst hr1; rfl)
      have p2 := ui_pbR_some .tg (some true) S0 (r1.set .tg [true]) true []
        (by simp [ui_R.get, ui_R.set])
      have p3 := ui_pbR_none .tg (some true) S0 ((r1.set .tg [true]).set .tg [])
        (by simp [ui_R.get, ui_R.set])
      have hst' : ((r1.set .tg [true]).set .tg []).st = w := by
        subst hr1; simp [ui_head, ui_R.set]
      obtain ⟨w', hw', hwl, hP⟩ := ui_doPushR St hS0 ((r1.set .tg [true]).set .tg []) c.stk
        k x m n (some false) (by rw [hst']; exact hw) (by subst hr1; simp [ui_R.set])
        (by subst hr1; simp [ui_R.set]) (by subst hr1; simp [ui_R.set])
        (by subst hr1; simp [ui_head, ui_R.set, ui_R0])
        (by subst hr1; simp [ui_head, ui_R.set, ui_R0])
        (by subst hr1; simp [ui_head, ui_R.set, ui_lblOf, hc])
      rw [hst'] at hwl hP
      have hpu : St.a * (w.length + k + x + 1) ^ St.d ≤ St.a * (w.length + 3 * B + 1) ^ St.d :=
        ui_pw (by omega)
      refine ⟨w', hw', by omega, ((hF.seq (p1.seq (RunsLe.brT (p2.seq (RunsLe.brT
        (p3.seq (RunsLe.brF hP))))))).stk ?_).mono ?_⟩
      · congr 1; subst hr1; simp [ui_head, ui_R.set, ui_R0, ui_lblOf, ui_hfOf, ui_next, hc]
      · unfold ui_cb ui_cbN; omega
  | pop k e tbl =>
      simp only [fieldsOf] at hF
      simp only [ui_ib] at hib
      obtain ⟨hk, he, htb⟩ := hib
      obtain ⟨r1, hr1, hF⟩ := ui_name hF
      have p1 := ui_pbR_some .tg none S0 r1 true [true, true] (by subst hr1; rfl)
      have p2 := ui_pbR_some .tg (some true) S0 (r1.set .tg [true, true]) true [true]
        (by simp [ui_R.get, ui_R.set])
      have p3 := ui_pbR_some .tg (some true) S0 ((r1.set .tg [true, true]).set .tg [true]) true []
        (by simp [ui_R.get, ui_R.set])
      have hst' : (((r1.set .tg [true, true]).set .tg [true]).set .tg []).st = w := by
        subst hr1; simp [ui_head, ui_R.set]
      obtain ⟨w', hw', hwl, hP⟩ := ui_doPopR St R hS0
        (((r1.set .tg [true, true]).set .tg [true]).set .tg []) c.stk p n k e tbl B (some true)
        hd hi (by rw [hst']; exact hw) (by subst hr1; simp [ui_R.set])
        (by subst hr1; simp [ui_R.set]) (by subst hr1; simp [ui_R.set])
        (by subst hr1; simp [ui_head, ui_R.set, ui_R0])
        (by subst hr1; simp [ui_head, ui_R.set, ui_R0])
        (by subst hr1; simp [ui_head, ui_R.set, ui_R0])
        (by subst hr1; simp [ui_head, ui_R.set, ui_lblOf, hc])
        (fun y hy => hvb.2 k y hy) htb
      rw [hst'] at hwl hP
      have hpu : St.a * (w.length + k + 1) ^ St.d ≤ St.a * (w.length + 3 * B + 1) ^ St.d :=
        ui_pw (by omega)
      have hlu : R.a * (p.length + n + B + 1) ^ R.d ≤ R.a * (w.length + 3 * B + 1) ^ R.d :=
        ui_pw (by omega)
      refine ⟨w', hw', by omega, ((hF.seq (p1.seq (RunsLe.brT (p2.seq (RunsLe.brT
        (p3.seq (RunsLe.brT hP))))))).stk ?_).mono ?_⟩
      · congr 1; subst hr1
        simp only [ui_head]
        rw [ui_hfOf_pop]
        simp [ui_R.set, ui_R0, ui_hfOf, hc]
      · unfold ui_cb ui_cbN; omega

theorem ui_tF_halt (v : Option Bool) (S0 : UK → List Bool) (r : ui_R) (b : Bool) (l : List Bool)
    (h : r.hf = b :: l) : TM2.stepAux ui_tF v (ui_toS S0 r) = ⟨none, none, ui_toS S0 r⟩ := by
  simp [TM2.stepAux, h]

theorem ui_tF_out (v : Option Bool) (S0 : UK → List Bool) (r : ui_R) (h1 : r.hf = [])
    (h2 : r.fl = []) : TM2.stepAux ui_tF v (ui_toS S0 r) = ⟨none, none, ui_toS S0 r⟩ := by
  have e : r.set .fl [] = r := ui_set_eq r .fl [] h2
  simp [TM2.stepAux, h1, h2, e]

theorem ui_tF_go (v : Option Bool) (S0 : UK → List Bool) (r : ui_R) (l : List Bool)
    (h1 : r.hf = []) (h2 : r.fl = true :: l) :
    TM2.stepAux ui_tF v (ui_toS S0 r) = ⟨some (), none, ui_toS S0 (r.set .fl l)⟩ := by
  simp [TM2.stepAux, h1, h2]

theorem ui_tH_halt (v : Option Bool) (S0 : UK → List Bool) (r : ui_R) (b : Bool) (l : List Bool)
    (h : r.hf = b :: l) : TM2.stepAux ui_tH v (ui_toS S0 r) = ⟨none, none, ui_toS S0 r⟩ := by
  simp [TM2.stepAux, h]

theorem ui_tH_go (v : Option Bool) (S0 : UK → List Bool) (r : ui_R) (h : r.hf = []) :
    TM2.stepAux ui_tH v (ui_toS S0 r) = ⟨some (), none, ui_toS S0 r⟩ := by
  simp [TM2.stepAux, h]

theorem ui_head_hf_none (c : Cfg) (w : List Bool) (g : ℕ) (h : c.pc = none) :
    (ui_head c w g).hf = true :: [] := by
  simp [ui_head, ui_R.set, ui_hfOf, h]

theorem ui_head_hf_some (c : Cfg) (w : List Bool) (g n : ℕ) (h : c.pc = some n) :
    (ui_head c w g).hf = [] := by
  simp [ui_head, ui_R.set, ui_hfOf, h]

theorem ui_loopF (St : Stacks) (R : Decoder) {S0 : UK → List Bool}
    (hS0 : ∀ j, IFree j → S0 j = []) (p : List Bool) (hd : S0 UK.desc = p) (B Wm : ℕ)
    (hB : p.length ≤ B) :
    ∀ (g : ℕ) (c : Cfg) (w : List Bool), StacksRep c.stk w → ui_vb B c →
      w.length + g * (2 * B + 3) ≤ Wm →
      ∃ w' g', StacksRep ((step (ofWord p))^[g] c).stk w' ∧ w'.length ≤ Wm ∧ g' ≤ g ∧
        ui_vb B ((step (ofWord p))^[g] c) ∧
        RunsLe (loop ui_tF (ui_body St R)) none (ui_toS S0 (ui_head c w g)) none
          (ui_toS S0 (ui_head ((step (ofWord p))^[g] c) w' g'))
          (g * (ui_cb St R (Wm + 3 * B) + 1) + 1) := by
  intro g
  induction g with
  | zero =>
      intro c w hw hvb hW
      refine ⟨w, 0, hw, by omega, le_refl _, hvb, ?_⟩
      cases hpc : c.pc with
      | none =>
          exact (RunsLe.exit (ui_tF_halt none S0 _ true [] (ui_head_hf_none c w 0 hpc))).mono
            (by omega)
      | some n =>
          exact (RunsLe.exit (ui_tF_out none S0 _ (ui_head_hf_some c w 0 n hpc)
            (by simp [ui_head, ui_R.set]))).mono (by omega)
  | succ g ih =>
      intro c w hw hvb hW
      have e1 : (g + 1) * (2 * B + 3) = g * (2 * B + 3) + (2 * B + 3) := by ring
      cases hpc : c.pc with
      | none =>
          rw [ui_iter_halted (ofWord p) c hpc (g + 1)]
          refine ⟨w, g + 1, hw, by omega, le_refl _, hvb, ?_⟩
          exact (RunsLe.exit (ui_tF_halt none S0 _ true [] (ui_head_hf_none c w (g + 1) hpc))).mono
            (by omega)
      | some n =>
          obtain ⟨w1, hw1, hl1, hb⟩ := ui_bodyR St R hS0 p hd B hB c n hpc w hw hvb g
          have hvb1 := ui_vb_step B (ofWord p) (fun n => ui_ib_mono hB _ (ui_instrAt_ib p n)) c hvb
          obtain ⟨w', g', hw', hl', hg', hvb', hl⟩ :=
            ih (step (ofWord p) c) w1 hw1 hvb1 (by omega)
          rw [Function.iterate_succ_apply]
          refine ⟨w', g', hw', hl', by omega, hvb', ?_⟩
          have ht := ui_tF_go none S0 (ui_head c w (g + 1)) (u g)
            (ui_head_hf_some c w (g + 1) n hpc) (by simp [ui_head, ui_R.set, List.replicate_succ])
          have e : (ui_head c w (g + 1)).set .fl (u g) = ui_head c w g := by
            simp [ui_head, ui_R.set]
          rw [e] at ht
          have hb' := hb.mono (ui_cb_mono St R (show w.length + 3 * B ≤ Wm + 3 * B by omega))
          refine (RunsLe.iter ht hb' hl).mono ?_
          have e2 : (g + 1) * (ui_cb St R (Wm + 3 * B) + 1) =
              g * (ui_cb St R (Wm + 3 * B) + 1) + (ui_cb St R (Wm + 3 * B) + 1) := by ring
          omega

theorem ui_loopH (St : Stacks) (R : Decoder) {S0 : UK → List Bool}
    (hS0 : ∀ j, IFree j → S0 j = []) (p : List Bool) (hd : S0 UK.desc = p) (B Wm : ℕ)
    (hB : p.length ≤ B) :
    ∀ (f : ℕ) (c : Cfg) (w : List Bool), StacksRep c.stk w → ui_vb B c →
      w.length + f * (2 * B + 3) ≤ Wm → ((step (ofWord p))^[f] c).pc = none →
      ∃ w', StacksRep ((step (ofWord p))^[f] c).stk w' ∧ w'.length ≤ Wm ∧
        ui_vb B ((step (ofWord p))^[f] c) ∧
        RunsLe (loop ui_tH (ui_body St R)) none (ui_toS S0 (ui_head c w 0)) none
          (ui_toS S0 (ui_head ((step (ofWord p))^[f] c) w' 0))
          (f * (ui_cb St R (Wm + 3 * B) + 1) + 1) := by
  intro f
  induction f with
  | zero =>
      intro c w hw hvb hW hh
      refine ⟨w, hw, by omega, hvb, ?_⟩
      exact (RunsLe.exit (ui_tH_halt none S0 _ true [] (ui_head_hf_none c w 0 hh))).mono
        (by omega)
  | succ f ih =>
      intro c w hw hvb hW hh
      have e1 : (f + 1) * (2 * B + 3) = f * (2 * B + 3) + (2 * B + 3) := by ring
      cases hpc : c.pc with
      | none =>
          rw [ui_iter_halted (ofWord p) c hpc (f + 1)]
          refine ⟨w, hw, by omega, hvb, ?_⟩
          exact (RunsLe.exit (ui_tH_halt none S0 _ true [] (ui_head_hf_none c w 0 hpc))).mono
            (by omega)
      | some n =>
          obtain ⟨w1, hw1, hl1, hb⟩ := ui_bodyR St R hS0 p hd B hB c n hpc w hw hvb 0
          have hvb1 := ui_vb_step B (ofWord p) (fun n => ui_ib_mono hB _ (ui_instrAt_ib p n)) c hvb
          rw [Function.iterate_succ_apply] at hh
          obtain ⟨w', hw', hl', hvb', hl⟩ :=
            ih (step (ofWord p) c) w1 hw1 hvb1 (by omega) hh
          rw [Function.iterate_succ_apply]
          refine ⟨w', hw', hl', hvb', ?_⟩
          have ht := ui_tH_go none S0 (ui_head c w 0) (ui_head_hf_some c w 0 n hpc)
          have hb' := hb.mono (ui_cb_mono St R (show w.length + 3 * B ≤ Wm + 3 * B by omega))
          refine (RunsLe.iter ht hb' hl).mono ?_
          have e2 : (f + 1) * (ui_cb St R (Wm + 3 * B) + 1) =
              f * (ui_cb St R (Wm + 3 * B) + 1) + (ui_cb St R (Wm + 3 * B) + 1) := by ring
          omega

abbrev ui_rdBody (St : Stacks) : Block UK (Option Bool) :=
  seq (blk (pushU UK.sk 1)) (seq St.pop (seq (ui_pb UK.sflag)
    (br ui_nop (seq (mv UK.sv ui_X) (seq (blk (pushBits ui_X [false])) (blk (push1 ui_Y)))))))

abbrev ui_rd (St : Stacks) : Block UK (Option Bool) := loop (popTest ui_Y) (ui_rdBody St)

abbrev ui_exNo : Block UK (Option Bool) := seq (clr UK.lbl) (blk (pushBits UK.res [false]))

abbrev ui_exYes (St : Stacks) : Block UK (Option Bool) :=
  seq (blk (push1 ui_Y)) (seq (ui_rd St) (seq (mvBits ui_X UK.res) (blk (push1 UK.res))))

abbrev ui_fin (St : Stacks) : Block UK (Option Bool) :=
  seq (ui_pb ui_hf) (seq (br ui_exNo (ui_exYes St)) (seq (clr UK.st) (clr UK.clock)))

theorem ui_encSeg_len (l : List ℕ) : l.length + 1 ≤ (encSeg l).length := by
  induction l with
  | nil => simp [encSeg]
  | cons a l ih => simp [encSeg, encSym] at ih ⊢; omega

theorem ui_encStacks_len (s : ℕ → List ℕ) : ∀ (m k : ℕ), k < m →
    (encSeg (s k)).length ≤ (encStacks s m).length
  | 0, k, h => absurd h (Nat.not_lt_zero _)
  | m + 1, k, h => by
      have e : encStacks s (m + 1) = encStacks s m ++ encSeg (s m) := by
        simp [encStacks, List.range_succ, List.flatMap_append]
      rw [e, List.length_append]
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · have := ui_encStacks_len s m k h; omega
      · subst h; omega

theorem ui_rep_len {s : ℕ → List ℕ} {w : List Bool} (h : StacksRep s w) (k : ℕ) :
    (s k).length ≤ w.length := by
  obtain ⟨m, hm, rfl⟩ := h
  by_cases hk : k < m
  · have h1 := ui_encStacks_len s m k hk
    have h2 := ui_encSeg_len (s k)
    omega
  · rw [hm k (by omega)]; simp

theorem ui_ulist_len (B : ℕ) :
    ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) → (ulist l).length ≤ l.length * (B + 1)
  | [], _ => by simp [ulist]
  | x :: l, h => by
      have ih := ui_ulist_len B l (fun y hy => h y (by simp [hy]))
      have hx := h x (by simp)
      have e : (ulist (x :: l)).length = x + 1 + (ulist l).length := by
        simp [ulist, wNum]; omega
      rw [e, List.length_cons, Nat.add_mul, one_mul]
      omega

theorem ui_ulist_cons_rev (x : ℕ) (l : List ℕ) :
    (ulist (x :: l)).reverse = (ulist l).reverse ++ false :: u x := by
  simp [ulist, wNum, List.reverse_replicate]

theorem ui_rdR (St : Stacks) {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (B : ℕ) :
    ∀ (l : List ℕ) (s : ℕ → List ℕ) (acc : List Bool) (v : Option Bool) (r : ui_R) (M : ℕ),
    s 1 = l → StacksRep s r.st → r.bX = acc → r.bY = [true] → r.sk = [] → r.sv = [] →
    r.sf = [] → (∀ x ∈ l, x ≤ B) → r.st.length + 2 * (l.length + 1) ≤ M →
    ∃ w, StacksRep (Function.update s 1 []) w ∧ w.length ≤ M ∧
      RunsLe (ui_rd St) v (ui_toS S0 r) none
        (ui_toS S0 (((r.set .bX ((ulist l).reverse ++ acc)).set .bY []).set .st w))
        ((l.length + 1) * (St.a * (M + 2) ^ St.d + 2 * B + 8) + 1)
  | [], s, acc, v, r, M, hs, hst, hX, hY, hsk, hsv, hsf, _, hM => by
      simp only [List.length_nil] at hM ⊢
      have h1 := ui_popTest_some .bY v S0 r true [] hY
      obtain ⟨r1, hr1, h2⟩ := ui_name (ui_pushUR .sk 1 (some true) S0 (r.set .bY []))
      have hst1 : r1.st = r.st := by subst hr1; rfl
      obtain ⟨w, hw, hwl, h3⟩ := ui_popR St hS0 r1 s 1 (by rw [hst1]; exact hst)
        (by subst hr1; simp [ui_R.get, ui_R.set, hsk]) (by subst hr1; simp [ui_R.set, hsv])
        (by subst hr1; simp [ui_R.set, hsf])
      rw [hst1] at hwl h3
      obtain ⟨r2, hr2, h3⟩ := ui_name h3
      have h4 := ui_pbR_some .sf none S0 r2 false [] (by subst hr2; simp [ui_R.get, ui_R.set, hs])
      have h5 := ui_nopR (some false) (ui_toS S0 (r2.set .sf []))
      have h6 := ui_popTest_none .bY none S0 (r2.set .sf [])
        (by subst hr2 hr1; simp [ui_R.get, ui_R.set])
      refine ⟨w, by rw [hs, List.tail_nil] at hw; exact hw, by omega,
        ((RunsLe.iter h1 (h2.seq (h3.seq (h4.seq (RunsLe.brF h5)))) (RunsLe.exit h6)).stk ?_).mono
          ?_⟩
      · congr 1; subst hr2 hr1; simp [ui_R.set, ui_R.get, hs, hsk, hsv, hsf, hX, ulist]
      · have hp : St.a * (r.st.length + 1 + 1) ^ St.d ≤ St.a * (M + 2) ^ St.d := ui_pw (by omega)
        omega
  | x :: l, s, acc, v, r, M, hs, hst, hX, hY, hsk, hsv, hsf, hB, hM => by
      simp only [List.length_cons] at hM ⊢
      have hxB : x ≤ B := hB x (by simp)
      have h1 := ui_popTest_some .bY v S0 r true [] hY
      obtain ⟨r1, hr1, h2⟩ := ui_name (ui_pushUR .sk 1 (some true) S0 (r.set .bY []))
      have hst1 : r1.st = r.st := by subst hr1; rfl
      obtain ⟨w1, hw1, hwl1, h3⟩ := ui_popR St hS0 r1 s 1 (by rw [hst1]; exact hst)
        (by subst hr1; simp [ui_R.get, ui_R.set, hsk]) (by subst hr1; simp [ui_R.set, hsv])
        (by subst hr1; simp [ui_R.set, hsf])
      rw [hst1] at hwl1 h3
      obtain ⟨r2, hr2, h3⟩ := ui_name h3
      have h4 := ui_pbR_some .sf none S0 r2 true [] (by subst hr2; simp [ui_R.get, ui_R.set, hs])
      obtain ⟨r3, hr3, h5⟩ := ui_name (ui_mvR (a := .sv) (b := .bX) (by decide) x (some true) S0
        (r2.set .sf []) (by subst hr2; simp [ui_R.get, ui_R.set, hs]))
      obtain ⟨r4, hr4, h6⟩ := ui_name (ui_pushBitsR .bX [false] none S0 r3)
      obtain ⟨r5, hr5, h7⟩ := ui_name (ui_push1R .bY none S0 r4)
      have hst5 : r5.st = w1 := by subst hr5 hr4 hr3 hr2; simp [ui_R.set, ui_R.get]
      obtain ⟨w, hw, hwl, h8⟩ := ui_rdR St hS0 B l (Function.update s 1 l) (false :: (u x ++ acc))
        none r5 M (by simp) (by rw [hst5]; rw [hs, List.tail_cons] at hw1; exact hw1)
        (by subst hr5 hr4 hr3 hr2 hr1; simp [ui_R.set, ui_R.get, hX])
        (by subst hr5 hr4 hr3 hr2 hr1; simp [ui_R.set, ui_R.get])
        (by subst hr5 hr4 hr3 hr2 hr1; simp [ui_R.set, ui_R.get])
        (by subst hr5 hr4 hr3 hr2 hr1; simp [ui_R.set, ui_R.get])
        (by subst hr5 hr4 hr3 hr2 hr1; simp [ui_R.set, ui_R.get])
        (fun y hy => hB y (by simp [hy]))
        (by rw [hst5]; omega)
      refine ⟨w, by rwa [Function.update_idem] at hw, hwl,
        ((RunsLe.iter h1 (h2.seq (h3.seq (h4.seq (RunsLe.brT (h5.seq (h6.seq h7)))))) h8).stk
          ?_).mono ?_⟩
      · congr 1; subst hr5 hr4 hr3 hr2 hr1
        simp [ui_R.set, ui_R.get, hsk, hsv, hsf, ui_ulist_cons_rev]
      · have hp : St.a * (r.st.length + 1 + 1) ^ St.d ≤ St.a * (M + 2) ^ St.d := ui_pw (by omega)
        set K := St.a * (M + 2) ^ St.d + 2 * B + 8 with hK
        have e2 : (l.length + 1 + 1) * K = (l.length + 1) * K + K := by ring
        omega

def ui_xcN (Sa Sd W B g : ℕ) : ℕ :=
  (W + 1) * (Sa * (3 * W + 4) ^ Sd + 2 * B + 8) + 2 * (W * (B + 1)) + 2 * (3 * W + 2) + 2 * g +
    2 * B + 16

theorem ui_finR (St : Stacks) {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (c : Cfg)
    (w : List Bool) (g B : ℕ) (hw : StacksRep c.stk w) (hvb : ui_vb B c) :
    RunsLe (ui_fin St) none (ui_toS S0 (ui_head c w g)) none
      (ui_toS S0 (ui_R0.set .re (resBits c))) (ui_xcN St.a St.d w.length B g) := by
  cases hpc : c.pc with
  | some n =>
      have hn := hvb.1 n hpc
      have h1 := ui_pbR_none .hf none S0 (ui_head c w g) (ui_head_hf_some c w g n hpc)
      obtain ⟨r1, hr1, h2⟩ := ui_name (ui_clrR .lb (some false) S0 (ui_head c w g))
      obtain ⟨r2, hr2, h3⟩ := ui_name (ui_pushBitsR .re [false] none S0 r1)
      obtain ⟨r3, hr3, h4⟩ := ui_name (ui_clrR .st none S0 r2)
      obtain ⟨r4, hr4, h5⟩ := ui_name (ui_clrR .fl none S0 r3)
      have e1 : ((ui_head c w g).get .lb).length = n := by
        simp [ui_head, ui_R.set, ui_R.get, ui_lblOf, hpc]
      have e2 : (r2.get .st).length = w.length := by
        subst hr2 hr1; simp [ui_head, ui_R.set, ui_R.get]
      have e3 : (r3.get .fl).length = g := by
        subst hr3 hr2 hr1; simp [ui_head, ui_R.set, ui_R.get]
      refine ((h1.seq ((RunsLe.brF (h2.seq h3)).seq (h4.seq h5))).stk ?_).mono ?_
      · congr 1; subst hr4 hr3 hr2 hr1
        simp [ui_head, ui_R.set, ui_R.get, ui_R0, resBits, hpc, ui_hfOf, ui_lblOf]
      · rw [e1, e2, e3]; unfold ui_xcN; omega
  | none =>
      have h1 := ui_pbR_some .hf none S0 (ui_head c w g) true [] (ui_head_hf_none c w g hpc)
      obtain ⟨r1, hr1, h2⟩ := ui_name (ui_push1R .bY (some true) S0 ((ui_head c w g).set .hf []))
      have hL : (c.stk 1).length ≤ w.length := ui_rep_len hw 1
      have hst1 : r1.st = w := by subst hr1; simp [ui_head, ui_R.set]
      obtain ⟨w', hw', hwl', h3⟩ := ui_rdR St hS0 B (c.stk 1) c.stk [] none r1
        (w.length + 2 * ((c.stk 1).length + 1)) rfl (by rw [hst1]; exact hw)
        (by subst hr1; simp [ui_head, ui_R.set, ui_R.get, ui_R0])
        (by subst hr1; simp [ui_head, ui_R.set, ui_R.get, ui_R0])
        (by subst hr1; simp [ui_head, ui_R.set, ui_R0])
        (by subst hr1; simp [ui_head, ui_R.set, ui_R0])
        (by subst hr1; simp [ui_head, ui_R.set, ui_R0])
        (fun x hx => hvb.2 1 x hx) (by simp [hst1])
      obtain ⟨r2, hr2, h3⟩ := ui_name h3
      obtain ⟨r3, hr3, h4⟩ := ui_name (ui_mvBitsR (a := .bX) (b := .re) (by decide) none S0 r2)
      obtain ⟨r4, hr4, h5⟩ := ui_name (ui_push1R .re none S0 r3)
      obtain ⟨r5, hr5, h6⟩ := ui_name (ui_clrR .st none S0 r4)
      obtain ⟨r6, hr6, h7⟩ := ui_name (ui_clrR .fl none S0 r5)
      have e4 : (r2.get .bX).length = (ulist (c.stk 1)).length := by
        subst hr2; simp [ui_R.set, ui_R.get]
      have e5 : (r4.get .st).length = w'.length := by
        subst hr4 hr3 hr2; simp [ui_R.set, ui_R.get]
      have e6 : (r5.get .fl).length = g := by
        subst hr5 hr4 hr3 hr2 hr1; simp [ui_head, ui_R.set, ui_R.get]
      refine ((h1.seq ((RunsLe.brT (h2.seq (h3.seq (h4.seq h5)))).seq (h6.seq h7))).stk ?_).mono
        ?_
      · congr 1; subst hr6 hr5 hr4 hr3 hr2 hr1
        simp [ui_head, ui_R.set, ui_R.get, ui_R0, resBits, hpc, ui_lblOf]
      · rw [e4, e5, e6]
        have hU := ui_ulist_len B (c.stk 1) (fun x hx => hvb.2 1 x hx)
        have hU2 : (c.stk 1).length * (B + 1) ≤ w.length * (B + 1) := Nat.mul_le_mul_right _ hL
        have hP : St.a * (w.length + 2 * ((c.stk 1).length + 1) + 2) ^ St.d ≤
            St.a * (3 * w.length + 4) ^ St.d := ui_pw (by omega)
        have hK : ((c.stk 1).length + 1) *
            (St.a * (w.length + 2 * ((c.stk 1).length + 1) + 2) ^ St.d + 2 * B + 8) ≤
            (w.length + 1) * (St.a * (3 * w.length + 4) ^ St.d + 2 * B + 8) :=
          Nat.mul_le_mul (by omega) (by omega)
        unfold ui_xcN
        omega

theorem ui_toS_out {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (c : Cfg) :
    ui_toS S0 (ui_R0.set .re (resBits c)) = simOut S0 c := by
  funext j
  by_cases hk : ∃ a : ui_Fd, j = a.key
  · obtain ⟨a, rfl⟩ := hk
    rw [ui_get_key]
    cases a <;> first | rfl | exact (hS0 _ (by decide)).symm
  · simp only [not_exists] at hk
    rw [ui_toS_frame S0 _ j hk]
    have h1 := hk .ex
    have h2 := hk .fl
    have h3 := hk .re
    simp only [ui_Fd.key] at h1 h2 h3
    simp [simOut, h1, h2, h3]

theorem ui_toS_in {S0 : UK → List Bool} (hS0 : ∀ j, IFree j → S0 j = []) (x y : List Bool)
    (hx : S0 UK.ext = x) (hy : S0 UK.clock = y) (hr : S0 UK.res = []) :
    ui_toS S0 ((ui_R0.set .ex x).set .fl y) = S0 := by
  funext j
  by_cases hk : ∃ a : ui_Fd, j = a.key
  · obtain ⟨a, rfl⟩ := hk
    rw [ui_get_key]
    cases a
    · exact hx.symm
    · exact hy.symm
    · exact hr.symm
    all_goals exact (hS0 _ (by decide)).symm
  · simp only [not_exists] at hk
    exact ui_toS_frame S0 _ j hk

theorem ui_mem_ulist_le (e : List ℕ) : ∀ x ∈ e, x ≤ (ulist e).length := by
  induction e with
  | nil => simp
  | cons a e ih =>
      intro x hx
      have h1 : (ulist (a :: e)).length = a + 1 + (ulist e).length := by
        simp [ulist, wNum]; omega
      rw [h1]
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := ih x hx; omega

theorem ui_vb_init (e : List ℕ) (B : ℕ) (hB : (ulist e).length ≤ B) : ui_vb B (init e) := by
  refine ⟨fun n h => ?_, fun k x hx => ?_⟩
  · simp only [init, Option.some.injEq] at h; omega
  · simp only [init] at hx
    split_ifs at hx with hk
    · exact le_trans (ui_mem_ulist_le e x hx) hB
    · simp at hx

theorem ui_clock (Sa Sd Ra Rd P U f W g : ℕ) (hW : W ≤ 4 * U + f * (2 * (P + U) + 3))
    (hg : g ≤ f) :
    2 * U + 1 + (U * (Sa * (4 * U + 1) ^ Sd + 2 * (4 * U) + 3) + 1) +
      (f * (ui_cbN Sa Sd Ra Rd (4 * U + f * (2 * (P + U) + 3) + 3 * (P + U)) + 1) + 1 +
        ui_xcN Sa Sd W (P + U) g) ≤
    (2 * Ra + 4 * Sa + 128) * 32 ^ (Sd + Rd + 3) * (P + U + f + 1) ^ (2 * (Sd + Rd + 3)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = P + U + f + 1 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Sd + Rd + 3 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = N ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 32 * Q := ⟨_, rfl⟩
  rw [← hN, ← hE]
  have hN1 : 1 ≤ N := by omega
  have hNQ : N ≤ Q := by rw [hQ]; nlinarith
  have hT1 : 1 ≤ T := by omega
  have hfB : f * (2 * (P + U) + 3) ≤ 5 * Q := by
    have h1 : f * (2 * (P + U) + 3) ≤ N * (5 * N) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : N * (5 * N) = 5 * Q := by rw [hQ]; ring
    omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 4 * U + f * (2 * (P + U) + 3) + 3 * (P + U) := ⟨_, rfl⟩
  rw [← hZ]
  have hZT : Z + 1 ≤ T := by omega
  have hUT : 4 * U + 1 ≤ T := by omega
  have hWT : 3 * W + 4 ≤ T := by omega
  have hpow : ∀ k, k ≤ E → T ^ k ≤ T ^ E := fun k hk => Nat.pow_le_pow_right hT1 hk
  have q0 : 1 ≤ T ^ E := Nat.one_le_pow _ _ (by omega)
  have q1 : T * T ^ Sd ≤ T ^ E := by rw [← pow_succ']; exact hpow _ (by omega)
  have q2 : T * T ^ Rd ≤ T ^ E := by rw [← pow_succ']; exact hpow _ (by omega)
  have q3 : T * T ≤ T ^ E := by rw [← pow_two]; exact hpow _ (by omega)
  have q4 : T ≤ T ^ E := Nat.le_self_pow (by omega) T
  have p1 : Sa * (4 * U + 1) ^ Sd ≤ Sa * T ^ Sd := ui_pw hUT
  have p2 : Ra * (Z + 1) ^ Rd ≤ Ra * T ^ Rd := ui_pw hZT
  have p3 : Sa * (Z + 1) ^ Sd ≤ Sa * T ^ Sd := ui_pw hZT
  have p4 : Sa * (3 * W + 4) ^ Sd ≤ Sa * T ^ Sd := ui_pw hWT
  have cI : 2 * U + 1 + (U * (Sa * (4 * U + 1) ^ Sd + 2 * (4 * U) + 3) + 1) ≤
      Sa * T ^ E + 15 * T ^ E := by
    have a1 : U * (Sa * (4 * U + 1) ^ Sd + 2 * (4 * U) + 3) ≤ T * (Sa * T ^ Sd + 8 * T + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    have a2 : T * (Sa * T ^ Sd + 8 * T + 3) = Sa * (T * T ^ Sd) + 8 * (T * T) + 3 * T := by ring
    have a3 : Sa * (T * T ^ Sd) ≤ Sa * T ^ E := Nat.mul_le_mul_left _ q1
    omega
  have cL : f * (ui_cbN Sa Sd Ra Rd Z + 1) + 1 ≤ 2 * (Ra * T ^ E) + Sa * T ^ E + 34 * T ^ E := by
    have b1 : ui_cbN Sa Sd Ra Rd Z + 1 ≤ 2 * (Ra * T ^ Rd) + Sa * T ^ Sd + 12 * T + 21 := by
      unfold ui_cbN; omega
    have b2 : f * (ui_cbN Sa Sd Ra Rd Z + 1) ≤
        T * (2 * (Ra * T ^ Rd) + Sa * T ^ Sd + 12 * T + 21) := Nat.mul_le_mul (by omega) b1
    have b3 : T * (2 * (Ra * T ^ Rd) + Sa * T ^ Sd + 12 * T + 21) =
        2 * (Ra * (T * T ^ Rd)) + Sa * (T * T ^ Sd) + 12 * (T * T) + 21 * T := by ring
    have b4 : Ra * (T * T ^ Rd) ≤ Ra * T ^ E := Nat.mul_le_mul_left _ q2
    have b5 : Sa * (T * T ^ Sd) ≤ Sa * T ^ E := Nat.mul_le_mul_left _ q1
    omega
  have cX : ui_xcN Sa Sd W (P + U) g ≤ Sa * T ^ E + 34 * T ^ E := by
    unfold ui_xcN
    have c1 : (W + 1) * (Sa * (3 * W + 4) ^ Sd + 2 * (P + U) + 8) ≤
        T * (Sa * T ^ Sd + 2 * T + 8) := Nat.mul_le_mul (by omega) (by omega)
    have c2 : T * (Sa * T ^ Sd + 2 * T + 8) = Sa * (T * T ^ Sd) + 2 * (T * T) + 8 * T := by ring
    have c3 : W * (P + U + 1) ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
    have c4 : Sa * (T * T ^ Sd) ≤ Sa * T ^ E := Nat.mul_le_mul_left _ q1
    omega
  have key : (2 * Ra + 4 * Sa + 128) * 32 ^ E * N ^ (2 * E) =
      2 * (Ra * T ^ E) + 4 * (Sa * T ^ E) + 128 * T ^ E := by
    rw [hT, hQ, mul_pow, ← pow_mul]; ring
  rw [key]
  omega

abbrev ui_F (St : Stacks) (R : Decoder) : Block UK (Option Bool) :=
  seq (ui_init St) (seq (loop ui_tF (ui_body St R)) (ui_fin St))

abbrev ui_H (St : Stacks) (R : Decoder) : Block UK (Option Bool) :=
  seq (ui_init St) (seq (loop ui_tH (ui_body St R)) (ui_fin St))

theorem ui_F_spec (St : Stacks) (R : Decoder) (S : UK → List Bool) (p : List Bool) (e : List ℕ)
    (f : ℕ) (hd : S UK.desc = p) (hx : S UK.ext = ulist e) (hf : S UK.clock = u f)
    (hr : S UK.res = []) (hS : ∀ j, IFree j → S j = []) :
    RunsLe (ui_F St R) none S none (simOut S (runFor (ofWord p) e f))
      ((2 * R.a + 4 * St.a + 128) * 32 ^ (St.d + R.d + 3) *
        (p.length + (ulist e).length + f + 1) ^ (2 * (St.d + R.d + 3))) := by
  have hin := ui_toS_in hS (ulist e) (u f) hx hf hr
  obtain ⟨w0, hw0, hl0, h1⟩ := ui_initR St hS e ((ui_R0.set .ex (ulist e)).set .fl (u f))
    (by simp [ui_R.set]) (by simp [ui_R.set, ui_R0]) (by simp [ui_R.set, ui_R0])
    (by simp [ui_R.set, ui_R0]) (by simp [ui_R.set, ui_R0])
  have e1 : (((ui_R0.set .ex (ulist e)).set .fl (u f)).set .ex []).set .st w0 =
      ui_head (init e) w0 f := by
    simp [ui_head, ui_R.set, ui_R0, init, ui_lblOf, ui_hfOf]
  rw [e1] at h1
  obtain ⟨w', g', hw', hl', hg', hvb', h2⟩ := ui_loopF St R hS p hd (p.length + (ulist e).length)
    (4 * (ulist e).length + f * (2 * (p.length + (ulist e).length) + 3)) (by omega) f (init e) w0
    hw0 (ui_vb_init e _ (by omega)) (by omega)
  have h3 := ui_finR St hS ((step (ofWord p))^[f] (init e)) w' g' (p.length + (ulist e).length)
    hw' hvb'
  have hrun := h1.seq (h2.seq h3)
  rw [hin, ui_toS_out hS] at hrun
  unfold ui_cb at hrun
  exact hrun.mono (ui_clock St.a St.d R.a R.d p.length (ulist e).length f w'.length g' hl' hg')

theorem ui_H_spec (St : Stacks) (R : Decoder) (S : UK → List Bool) (p : List Bool) (e : List ℕ)
    (f : ℕ) (hd : S UK.desc = p) (hx : S UK.ext = ulist e) (hf : S UK.clock = [])
    (hr : S UK.res = []) (hS : ∀ j, IFree j → S j = []) (hh : (runFor (ofWord p) e f).pc = none) :
    RunsLe (ui_H St R) none S none (simOut S (runFor (ofWord p) e f))
      ((2 * R.a + 4 * St.a + 128) * 32 ^ (St.d + R.d + 3) *
        (p.length + (ulist e).length + f + 1) ^ (2 * (St.d + R.d + 3))) := by
  have hin := ui_toS_in hS (ulist e) [] hx hf hr
  obtain ⟨w0, hw0, hl0, h1⟩ := ui_initR St hS e ((ui_R0.set .ex (ulist e)).set .fl [])
    (by simp [ui_R.set]) (by simp [ui_R.set, ui_R0]) (by simp [ui_R.set, ui_R0])
    (by simp [ui_R.set, ui_R0]) (by simp [ui_R.set, ui_R0])
  have e1 : (((ui_R0.set .ex (ulist e)).set .fl []).set .ex []).set .st w0 =
      ui_head (init e) w0 0 := by
    simp [ui_head, ui_R.set, ui_R0, init, ui_lblOf, ui_hfOf]
  rw [e1] at h1
  obtain ⟨w', hw', hl', hvb', h2⟩ := ui_loopH St R hS p hd (p.length + (ulist e).length)
    (4 * (ulist e).length + f * (2 * (p.length + (ulist e).length) + 3)) (by omega) f (init e) w0
    hw0 (ui_vb_init e _ (by omega)) (by omega) hh
  have h3 := ui_finR St hS ((step (ofWord p))^[f] (init e)) w' 0 (p.length + (ulist e).length)
    hw' hvb'
  have hrun := h1.seq (h2.seq h3)
  rw [hin, ui_toS_out hS] at hrun
  unfold ui_cb at hrun
  exact hrun.mono (ui_clock St.a St.d R.a R.d p.length (ulist e).length f w'.length 0 hl'
    (Nat.zero_le f))

def mkSimulator (S : Stacks) (R : Decoder) : Simulator where
  F := ui_F S R
  H := ui_H S R
  a := (2 * R.a + 4 * S.a + 128) * 32 ^ (S.d + R.d + 3)
  d := 2 * (S.d + R.d + 3)
  F_spec := fun S0 p e f hd hx hf hr hS => ui_F_spec S R S0 p e f hd hx hf hr hS
  H_spec := fun S0 p e f hd hx hf hr hS hh => ui_H_spec S R S0 p e f hd hx hf hr hS hh

end B0001.Univ
