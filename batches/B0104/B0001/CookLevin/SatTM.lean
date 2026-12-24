module

public import B0001.CookLevin.SatNP
public import B0001.TM2.Proj

@[expose] public section

noncomputable section

namespace B0001.SatTM

open Turing Computability StateTransition B0001.SatNP

inductive SK
  | inp
  | xr
  | x
  | wr
  | w
  | wa
  | out
  deriving DecidableEq

instance : Fintype SK :=
  ⟨{.inp, .xr, .x, .wr, .w, .wa, .out}, fun k => by cases k <;> simp⟩

abbrev SΓ : SK → Type
  | .inp => Bool ⊕ Bool
  | .xr => Bool
  | .x => Bool
  | .wr => Bool
  | .w => Bool
  | .wa => Bool
  | .out => Bool

inductive SL
  | splitX
  | splitW
  | revX
  | revW
  | p0
  | p0b
  | p1
  | p1b
  | rest
  | clX
  | clW
  | clA
  | fin
  deriving DecidableEq

instance : Fintype SL :=
  ⟨{.splitX, .splitW, .revX, .revW, .p0, .p0b, .p1, .p1b, .rest, .clX, .clW, .clA, .fin},
    fun l => by cases l <;> simp⟩

abbrev Sσ : Type := Option (Bool ⊕ Bool) × Bool × Bool × Bool × Bool

def symBit : Option (Bool ⊕ Bool) → Bool
  | some (.inl b) => b
  | some (.inr b) => b
  | none => false

def isL : Option (Bool ⊕ Bool) → Bool
  | some (.inl _) => true
  | _ => false

def tickS (next : SL) : TM2.Stmt SΓ SL Sσ :=
  .pop .w (fun s o => (o.map Sum.inl, s.2))
    (.branch (fun s => s.1.isSome)
      (.push .wa (fun s => symBit s.1)
        (.load (fun s => (none, false, s.2.2.1, false, false)) (.goto fun _ => next)))
      (.load (fun s => (none, false, s.2.2.1, false, false)) (.goto fun _ => next)))

def litS : TM2.Stmt SΓ SL Sσ :=
  .peek .w (fun s o => (o.map Sum.inl, s.2))
    (.load (fun s => (none, false, s.2.2.1 || (symBit s.1 == s.2.1), false, false))
      (.goto fun _ => .rest))

def rejS : TM2.Stmt SΓ SL Sσ :=
  .load (fun _ => (none, false, false, false, false)) (.goto fun _ => .clX)

def satProg : SL → TM2.Stmt SΓ SL Sσ
  | .splitX => .pop .inp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.branch (fun s => isL s.1)
          (.push .xr (fun s => symBit s.1) (.goto fun _ => .splitX))
          (.push .wr (fun s => symBit s.1) (.goto fun _ => .splitW)))
        (.goto fun _ => .revX))
  | .splitW => .pop .inp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .wr (fun s => symBit s.1) (.goto fun _ => .splitW))
        (.goto fun _ => .revX))
  | .revX => .pop .xr (fun s o => (o.map Sum.inl, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .x (fun s => symBit s.1) (.goto fun _ => .revX))
        (.goto fun _ => .revW))
  | .revW => .pop .wr (fun s o => (o.map Sum.inl, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .w (fun s => symBit s.1) (.goto fun _ => .revW))
        (.load (fun _ => (none, false, false, true, false)) (.goto fun _ => .p0)))
  | .p0 => .pop .x (fun s o => (o.map Sum.inl, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun s => (none, symBit s.1, s.2.2)) (.goto fun _ => .p0b))
        (.load (fun s => (none, false, false, false, s.2.2.2.1)) (.goto fun _ => .clX)))
  | .p0b => .pop .x (fun s o => (o.map Sum.inl, s.2))
      (.branch (fun s => s.1.isSome)
        (.branch (fun s => s.2.1 && symBit s.1) (tickS .p1)
          (.branch (fun s => s.2.1 != symBit s.1) litS
            (.branch (fun s => s.2.2.1)
              (.load (fun _ => (none, false, false, true, false)) (.goto fun _ => .p0))
              rejS)))
        rejS)
  | .p1 => .pop .x (fun s o => (o.map Sum.inl, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun s => (none, symBit s.1, s.2.2)) (.goto fun _ => .p1b))
        rejS)
  | .p1b => .pop .x (fun s o => (o.map Sum.inl, s.2))
      (.branch (fun s => s.1.isSome)
        (.branch (fun s => s.2.1 && symBit s.1) (tickS .p1)
          (.branch (fun s => s.2.1 != symBit s.1) litS rejS))
        rejS)
  | .rest => .pop .wa (fun s o => (o.map Sum.inl, s.2))
      (.branch (fun s => s.1.isSome)
        (.push .w (fun s => symBit s.1) (.load (fun s => (none, s.2)) (.goto fun _ => .rest)))
        (.goto fun _ => .p0))
  | .clX => .pop .x (fun s o => (o.map Sum.inl, s.2))
      (.branch (fun s => s.1.isSome) (.goto fun _ => .clX) (.goto fun _ => .clW))
  | .clW => .pop .w (fun s o => (o.map Sum.inl, s.2))
      (.branch (fun s => s.1.isSome) (.goto fun _ => .clW) (.goto fun _ => .clA))
  | .clA => .pop .wa (fun s o => (o.map Sum.inl, s.2))
      (.branch (fun s => s.1.isSome) (.goto fun _ => .clA) (.goto fun _ => .fin))
  | .fin => .push .out (fun s => s.2.2.2.2)
      (.load (fun _ => (none, false, false, false, false)) .halt)

abbrev satTM : FinTM2 where
  K := SK
  k₀ := .inp
  k₁ := .out
  Γ := SΓ
  Λ := SL
  main := .splitX
  σ := Sσ
  initialState := (none, false, false, false, false)
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := satProg

def sstk (i : List (Bool ⊕ Bool)) (xr x wr w wa out : List Bool) : ∀ k : SK, List (SΓ k)
  | .inp => i
  | .xr => xr
  | .x => x
  | .wr => wr
  | .w => w
  | .wa => wa
  | .out => out

abbrev stp : Option (TM2.Cfg SΓ SL Sσ) → Option (TM2.Cfg SΓ SL Sσ) := flip bind (TM2.step satProg)

abbrev C (l : SL) (s : Sσ) (i : List (Bool ⊕ Bool)) (xr x wr w wa out : List Bool) :
    Option (TM2.Cfg SΓ SL Sσ) :=
  some ⟨some l, s, sstk i xr x wr w wa out⟩

macro "stepc" : tactic =>
  `(tactic| exact congrArg some (Proj.cfg_ext rfl rfl (fun k => by cases k <;> rfl)))

theorem splitW_loop : ∀ (W : List Bool) (s : Sσ) (xr wr : List Bool),
    stp^[W.length + 1] (C .splitW s (W.map Sum.inr) xr [] wr [] [] []) =
      C .revX (none, s.2) [] xr [] (W.reverse ++ wr) [] [] []
  | [], s, xr, wr => by stepc
  | b :: W, s, xr, wr => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : stp (C .splitW s ((b :: W).map Sum.inr) xr [] wr [] [] []) =
          C .splitW (some (.inr b), s.2) (W.map Sum.inr) xr [] (b :: wr) [] [] [] := by stepc
      rw [h, splitW_loop W _ xr (b :: wr)]
      simp

theorem splitX_loop : ∀ (X W : List Bool) (s : Sσ) (xr : List Bool),
    stp^[X.length + W.length + 1]
        (C .splitX s (X.map Sum.inl ++ W.map Sum.inr) xr [] [] [] [] []) =
      C .revX (none, s.2) [] (X.reverse ++ xr) [] W.reverse [] [] []
  | [], [], s, xr => by stepc
  | [], b :: W, s, xr => by
      rw [List.length_nil, Nat.zero_add, List.length_cons, Function.iterate_succ_apply]
      have h : stp (C .splitX s (([] : List Bool).map Sum.inl ++ (b :: W).map Sum.inr) xr [] []
          [] [] []) = C .splitW (some (.inr b), s.2) (W.map Sum.inr) xr [] [b] [] [] [] := by
        stepc
      rw [h, splitW_loop W _ xr [b]]
      simp
  | a :: X, W, s, xr => by
      rw [List.length_cons, show X.length + 1 + W.length + 1 = (X.length + W.length + 1) + 1 by
        omega, Function.iterate_succ_apply]
      have h : stp (C .splitX s ((a :: X).map Sum.inl ++ W.map Sum.inr) xr [] [] [] [] []) =
          C .splitX (some (.inl a), s.2) (X.map Sum.inl ++ W.map Sum.inr) (a :: xr) [] [] [] []
            [] := by stepc
      rw [h, splitX_loop X W _ (a :: xr)]
      simp

theorem revX_loop : ∀ (XR x : List Bool) (s : Sσ) (wr : List Bool),
    stp^[XR.length + 1] (C .revX s [] XR x wr [] [] []) =
      C .revW (none, s.2) [] [] (XR.reverse ++ x) wr [] [] []
  | [], x, s, wr => by stepc
  | b :: XR, x, s, wr => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : stp (C .revX s [] (b :: XR) x wr [] [] []) =
          C .revX (some (.inl b), s.2) [] XR (b :: x) wr [] [] [] := by stepc
      rw [h, revX_loop XR (b :: x) _ wr]
      simp

theorem revW_loop : ∀ (WR w : List Bool) (s : Sσ) (x : List Bool),
    stp^[WR.length + 1] (C .revW s [] [] x WR w [] []) =
      C .p0 (none, false, false, true, false) [] [] x [] (WR.reverse ++ w) [] []
  | [], w, s, x => by stepc
  | b :: WR, w, s, x => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : stp (C .revW s [] [] x (b :: WR) w [] []) =
          C .revW (some (.inl b), s.2) [] [] x WR (b :: w) [] [] := by stepc
      rw [h, revW_loop WR (b :: w) _ x]
      simp

theorem rest_loop : ∀ (A W : List Bool) (s : Sσ) (x : List Bool),
    stp^[A.length + 1] (C .rest s [] [] x [] W A []) =
      C .p0 (none, s.2) [] [] x [] (A.reverse ++ W) [] []
  | [], W, s, x => by stepc
  | e :: A, W, s, x => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : stp (C .rest s [] [] x [] W (e :: A) []) =
          C .rest (none, s.2) [] [] x [] (e :: W) A [] := by stepc
      rw [h, rest_loop A (e :: W) _ x]
      simp

theorem clX_loop : ∀ (X W A : List Bool) (s : Sσ),
    stp^[X.length + 1] (C .clX s [] [] X [] W A []) = C .clW (none, s.2) [] [] [] [] W A []
  | [], W, A, s => by stepc
  | b :: X, W, A, s => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : stp (C .clX s [] [] (b :: X) [] W A []) =
          C .clX (some (.inl b), s.2) [] [] X [] W A [] := by stepc
      rw [h, clX_loop X W A _]

theorem clW_loop : ∀ (W A : List Bool) (s : Sσ),
    stp^[W.length + 1] (C .clW s [] [] [] [] W A []) = C .clA (none, s.2) [] [] [] [] [] A []
  | [], A, s => by stepc
  | b :: W, A, s => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : stp (C .clW s [] [] [] [] (b :: W) A []) =
          C .clW (some (.inl b), s.2) [] [] [] [] W A [] := by stepc
      rw [h, clW_loop W A _]

theorem clA_loop : ∀ (A : List Bool) (s : Sσ),
    stp^[A.length + 1] (C .clA s [] [] [] [] [] A []) = C .fin (none, s.2) [] [] [] [] [] [] []
  | [], s => by stepc
  | b :: A, s => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : stp (C .clA s [] [] [] [] [] (b :: A) []) =
          C .clA (some (.inl b), s.2) [] [] [] [] [] A [] := by stepc
      rw [h, clA_loop A _]

theorem fin_step (s : Sσ) :
    stp (C .fin s [] [] [] [] [] [] []) =
      some ⟨none, (none, false, false, false, false), sstk [] [] [] [] [] [] [s.2.2.2.2]⟩ := by
  stepc

section Steps

variable {cs atB res b1' : Bool} {r W A : List Bool}

theorem p0_some {b : Bool} :
    stp (C .p0 (none, b1', cs, atB, res) [] [] (b :: r) [] W A []) =
      C .p0b (none, b, cs, atB, res) [] [] r [] W A [] := by stepc

theorem p0_nil : stp (C .p0 (none, b1', cs, atB, res) [] [] [] [] W A []) =
    C .clX (none, false, false, false, atB) [] [] [] [] W A [] := by stepc

theorem p1_some {b : Bool} :
    stp (C .p1 (none, b1', cs, atB, res) [] [] (b :: r) [] W A []) =
      C .p1b (none, b, cs, atB, res) [] [] r [] W A [] := by stepc

theorem p1_nil : stp (C .p1 (none, b1', cs, atB, res) [] [] [] [] W A []) =
    C .clX (none, false, false, false, false) [] [] [] [] W A [] := by stepc

theorem p0b_nil : stp (C .p0b (none, b1', cs, atB, res) [] [] [] [] W A []) =
    C .clX (none, false, false, false, false) [] [] [] [] W A [] := by stepc

theorem p1b_nil : stp (C .p1b (none, b1', cs, atB, res) [] [] [] [] W A []) =
    C .clX (none, false, false, false, false) [] [] [] [] W A [] := by stepc

theorem p0b_tick {e : Bool} :
    stp (C .p0b (none, true, cs, atB, res) [] [] (true :: r) [] (e :: W) A []) =
      C .p1 (none, false, cs, false, false) [] [] r [] W (e :: A) [] := by stepc

theorem p0b_tick_nil :
    stp (C .p0b (none, true, cs, atB, res) [] [] (true :: r) [] [] A []) =
      C .p1 (none, false, cs, false, false) [] [] r [] [] A [] := by stepc

theorem p1b_tick {e : Bool} :
    stp (C .p1b (none, true, cs, atB, res) [] [] (true :: r) [] (e :: W) A []) =
      C .p1 (none, false, cs, false, false) [] [] r [] W (e :: A) [] := by stepc

theorem p1b_tick_nil :
    stp (C .p1b (none, true, cs, atB, res) [] [] (true :: r) [] [] A []) =
      C .p1 (none, false, cs, false, false) [] [] r [] [] A [] := by stepc

theorem p0b_pos :
    stp (C .p0b (none, true, cs, atB, res) [] [] (false :: r) [] W A []) =
      C .rest (none, false, cs || (symBit (W.head?.map Sum.inl) == true), false, false)
        [] [] r [] W A [] := by stepc

theorem p0b_neg :
    stp (C .p0b (none, false, cs, atB, res) [] [] (true :: r) [] W A []) =
      C .rest (none, false, cs || (symBit (W.head?.map Sum.inl) == false), false, false)
        [] [] r [] W A [] := by stepc

theorem p1b_pos :
    stp (C .p1b (none, true, cs, atB, res) [] [] (false :: r) [] W A []) =
      C .rest (none, false, cs || (symBit (W.head?.map Sum.inl) == true), false, false)
        [] [] r [] W A [] := by stepc

theorem p1b_neg :
    stp (C .p1b (none, false, cs, atB, res) [] [] (true :: r) [] W A []) =
      C .rest (none, false, cs || (symBit (W.head?.map Sum.inl) == false), false, false)
        [] [] r [] W A [] := by stepc

theorem p0b_end :
    stp (C .p0b (none, false, true, atB, res) [] [] (false :: r) [] W A []) =
      C .p0 (none, false, false, true, false) [] [] r [] W A [] := by stepc

theorem p0b_rej :
    stp (C .p0b (none, false, false, atB, res) [] [] (false :: r) [] W A []) =
      C .clX (none, false, false, false, false) [] [] r [] W A [] := by stepc

theorem p1b_end :
    stp (C .p1b (none, false, cs, atB, res) [] [] (false :: r) [] W A []) =
      C .clX (none, false, false, false, false) [] [] r [] W A [] := by stepc

end Steps

def pcfg (w r : List Bool) (inT : Bool) (v : ℕ) (cs atB : Bool) : Option (TM2.Cfg SΓ SL Sσ) :=
  C (cond inT .p1 .p0) (none, false, cs, atB, false) [] [] r []
    (w.drop (min v w.length)) (w.take (min v w.length)).reverse []

theorem symBit_map (o : Option Bool) : symBit (o.map Sum.inl) = o.getD false := by
  cases o <;> rfl

theorem symBit_head (w : List Bool) (v : ℕ) :
    symBit ((w.drop (min v w.length)).head?.map Sum.inl) = asg w v := by
  rw [symBit_map, List.head?_drop, asg, List.getD_eq_getElem?_getD]
  grind

theorem drop_tick_cons {w : List Bool} {v : ℕ} {e : Bool} {W : List Bool}
    (h : w.drop (min v w.length) = e :: W) :
    w.drop (min (v + 1) w.length) = W ∧
      (w.take (min (v + 1) w.length)).reverse = e :: (w.take (min v w.length)).reverse := by
  have hlt : min v w.length < w.length := by grind
  have hv : v < w.length := by omega
  rw [min_eq_left hv.le] at h ⊢
  rw [min_eq_left (show v + 1 ≤ w.length by omega)]
  rw [List.drop_eq_getElem_cons hv] at h
  obtain ⟨he, hW⟩ := List.cons.inj h
  aesop

theorem drop_tick_nil {w : List Bool} {v : ℕ} (h : w.drop (min v w.length) = []) :
    min (v + 1) w.length = min v w.length := by
  have := List.drop_eq_nil_iff.1 h
  omega

theorem wlen (w : List Bool) (m : ℕ) :
    (w.drop m).length + (w.take m).reverse.length = w.length := by grind

theorem restore (w : List Bool) (m : ℕ) : (w.take m).reverse.reverse ++ w.drop m = w := by simp

theorem iter2 (t : ℕ) (x : Option (TM2.Cfg SΓ SL Sσ)) :
    stp^[t + 2] x = stp^[t] (stp (stp x)) := by rfl

theorem parse_run (w : List Bool) : ∀ (n : ℕ) (r : List Bool), r.length ≤ n →
    ∀ (inT : Bool) (v : ℕ) (cs atB : Bool), (inT = false → v = 0) →
    ∃ t, t ≤ 3 * r.length + v + 3 ∧ ∃ X W A : List Bool,
      X.length ≤ r.length ∧ W.length + A.length = w.length ∧
      stp^[t] (pcfg w r inT v cs atB) =
        C .clX (none, false, false, false, chk w r inT v cs atB) [] [] X [] W A [] := by
  intro n
  induction n with
  | zero =>
      intro r hr inT v cs atB _
      have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr0
      refine ⟨1, by omega, [], _, _, le_refl _, wlen w (min v w.length), ?_⟩
      cases inT
      · exact p0_nil
      · exact p1_nil
  | succ n ih =>
      intro r hr inT v cs atB hv
      match r, hr with
      | [], _ =>
          refine ⟨1, by omega, [], _, _, le_refl _, wlen w (min v w.length), ?_⟩
          cases inT
          · exact p0_nil
          · exact p1_nil
      | [b], _ =>
          refine ⟨2, by simp, [], _, _, by simp, wlen w (min v w.length), ?_⟩
          rw [show (2 : ℕ) = 0 + 2 from rfl, iter2]
          cases inT
          · rw [show stp (pcfg w [b] false v cs atB) = _ from p0_some]; exact p0b_nil
          · rw [show stp (pcfg w [b] true v cs atB) = _ from p1_some]; exact p1b_nil
      | b1 :: b2 :: r', hr =>
          have hr' : r'.length ≤ n := by simp at hr; omega
          have hlen : (b1 :: b2 :: r').length = r'.length + 2 := by simp
          rw [hlen]
          have hm : min v w.length ≤ v := min_le_left _ _
          cases b1 <;> cases b2
          · cases inT
            · have hv0 : v = 0 := hv rfl
              subst hv0
              cases cs
              · refine ⟨2, by omega, r', _, _, by omega, wlen w (min 0 w.length), ?_⟩
                rw [show (2 : ℕ) = 0 + 2 from rfl, iter2]
                rw [show stp (pcfg w (false :: false :: r') false 0 false atB) = _ from p0_some]
                exact p0b_rej
              · obtain ⟨t, ht, X, W, A, hX, hWA, hrun⟩ :=
                  ih r' hr' false 0 false true (fun _ => rfl)
                refine ⟨t + 2, by omega, X, W, A, by omega, hWA, ?_⟩
                rw [iter2]
                rw [show stp (pcfg w (false :: false :: r') false 0 true atB) = _ from p0_some]
                rw [p0b_end]
                have e : C .p0 (none, false, false, true, false) [] [] r' []
                    (w.drop (min 0 w.length)) (w.take (min 0 w.length)).reverse [] =
                    pcfg w r' false 0 false true := rfl
                rw [e, hrun]
                rfl
            · refine ⟨2, by omega, r', _, _, by omega, wlen w (min v w.length), ?_⟩
              rw [show (2 : ℕ) = 0 + 2 from rfl, iter2]
              rw [show stp (pcfg w (false :: false :: r') true v cs atB) = _ from p1_some]
              exact p1b_end
          · obtain ⟨t, ht, X, W, A, hX, hWA, hrun⟩ :=
              ih r' hr' false 0 (cs || !asg w v) false (fun _ => rfl)
            refine ⟨t + ((w.take (min v w.length)).reverse.length + 1) + 2, ?_, X, W, A,
              by omega, hWA, ?_⟩
            · simp only [List.length_reverse, List.length_take]; omega
            · rw [iter2, Function.iterate_add_apply]
              have h1 : stp (stp (pcfg w (false :: true :: r') inT v cs atB)) =
                  C .rest (none, false, cs || !asg w v, false, false) [] [] r' []
                    (w.drop (min v w.length)) (w.take (min v w.length)).reverse [] := by
                cases inT
                · rw [show stp (pcfg w (false :: true :: r') false v cs atB) = _ from p0_some,
                    p0b_neg, symBit_head, beq_false]
                · rw [show stp (pcfg w (false :: true :: r') true v cs atB) = _ from p1_some,
                    p1b_neg, symBit_head, beq_false]
              rw [h1, rest_loop, restore]
              have e : C .p0 (none, false, cs || !asg w v, false, false) [] [] r' [] w [] [] =
                  pcfg w r' false 0 (cs || !asg w v) false := by rfl
              rw [e, hrun]
              cases inT <;> rfl
          · obtain ⟨t, ht, X, W, A, hX, hWA, hrun⟩ :=
              ih r' hr' false 0 (cs || asg w v) false (fun _ => rfl)
            refine ⟨t + ((w.take (min v w.length)).reverse.length + 1) + 2, ?_, X, W, A,
              by omega, hWA, ?_⟩
            · simp only [List.length_reverse, List.length_take]; omega
            · rw [iter2, Function.iterate_add_apply]
              have h1 : stp (stp (pcfg w (true :: false :: r') inT v cs atB)) =
                  C .rest (none, false, cs || asg w v, false, false) [] [] r' []
                    (w.drop (min v w.length)) (w.take (min v w.length)).reverse [] := by
                cases inT
                · rw [show stp (pcfg w (true :: false :: r') false v cs atB) = _ from p0_some,
                    p0b_pos, symBit_head, beq_true]
                · rw [show stp (pcfg w (true :: false :: r') true v cs atB) = _ from p1_some,
                    p1b_pos, symBit_head, beq_true]
              rw [h1, rest_loop, restore]
              have e : C .p0 (none, false, cs || asg w v, false, false) [] [] r' [] w [] [] =
                  pcfg w r' false 0 (cs || asg w v) false := by rfl
              rw [e, hrun]
              cases inT <;> rfl
          · obtain ⟨t, ht, X, W, A, hX, hWA, hrun⟩ :=
              ih r' hr' true (v + 1) cs false (fun h => by simp at h)
            refine ⟨t + 2, by omega, X, W, A, by omega, hWA, ?_⟩
            rw [iter2]
            have h1 : stp (stp (pcfg w (true :: true :: r') inT v cs atB)) =
                pcfg w r' true (v + 1) cs false := by
              cases hd : w.drop (min v w.length) with
              | nil =>
                  have hmin := drop_tick_nil hd
                  have e : pcfg w r' true (v + 1) cs false =
                      C .p1 (none, false, cs, false, false) [] [] r' [] []
                        (w.take (min v w.length)).reverse [] := by
                    simp only [pcfg, cond_true, hmin, hd]
                  rw [e]
                  cases inT
                  · rw [show stp (pcfg w (true :: true :: r') false v cs atB) = _ from p0_some,
                      hd]
                    exact p0b_tick_nil
                  · rw [show stp (pcfg w (true :: true :: r') true v cs atB) = _ from p1_some,
                      hd]
                    exact p1b_tick_nil
              | cons e W' =>
                  obtain ⟨hdrop, htake⟩ := drop_tick_cons hd
                  have e' : pcfg w r' true (v + 1) cs false =
                      C .p1 (none, false, cs, false, false) [] [] r' [] W'
                        (e :: (w.take (min v w.length)).reverse) [] := by
                    simp only [pcfg, cond_true, hdrop, htake]
                  rw [e']
                  cases inT
                  · rw [show stp (pcfg w (true :: true :: r') false v cs atB) = _ from p0_some,
                      hd]
                    exact p0b_tick
                  · rw [show stp (pcfg w (true :: true :: r') true v cs atB) = _ from p1_some,
                      hd]
                    exact p1b_tick
            rw [h1, hrun]
            rfl

theorem iter_trans {a b : ℕ} {x y z : Option (TM2.Cfg SΓ SL Sσ)} (h₁ : stp^[a] x = y)
    (h₂ : stp^[b] y = z) : stp^[b + a] x = z := by
  rw [Function.iterate_add_apply, h₁, h₂]

theorem sat_run (x w : List Bool) :
    ∃ T, T ≤ 6 * (x.length + w.length) + 10 ∧
      stp^[T] (C .splitX (none, false, false, false, false)
          (x.map Sum.inl ++ w.map Sum.inr) [] [] [] [] [] []) =
        some ⟨none, (none, false, false, false, false),
          sstk [] [] [] [] [] [] [chk w x false 0 false true]⟩ := by
  obtain ⟨t, ht, X, W, A, hX, hWA, hrun⟩ :=
    parse_run w x.length x le_rfl false 0 false true (fun _ => rfl)
  have h1 := splitX_loop x w (none, false, false, false, false) []
  have h2 := revX_loop (x.reverse ++ []) [] (none, false, false, false, false) w.reverse
  have h3 := revW_loop w.reverse [] (none, false, false, false, false)
    ((x.reverse ++ []).reverse ++ [])
  have e3 : C .p0 (none, false, false, true, false) [] [] ((x.reverse ++ []).reverse ++ []) []
      (w.reverse.reverse ++ []) [] [] = pcfg w x false 0 false true := by aesop
  rw [e3] at h3
  have h5 := clX_loop X W A (none, false, false, false, chk w x false 0 false true)
  have h6 := clW_loop W A (none, false, false, false, chk w x false 0 false true)
  have h7 := clA_loop A (none, false, false, false, chk w x false 0 false true)
  have h8 := fin_step (none, false, false, false, chk w x false 0 false true)
  have h8' : stp^[1] (C .fin (none, false, false, false, chk w x false 0 false true)
      [] [] [] [] [] [] []) = _ := h8
  have hfull := iter_trans h1 (iter_trans h2 (iter_trans h3 (iter_trans hrun
    (iter_trans h5 (iter_trans h6 (iter_trans h7 h8'))))))
  grind

def satVerifier :
    TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
      encodingBoolBool.encode
        (fun p : List Bool × List Bool => chk p.2 p.1 false 0 false true) where
  tm := satTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 6 * Polynomial.X + 10
  outputsFun := fun ⟨x, w⟩ => by
    have hin : List.map (Equiv.refl (Bool ⊕ Bool)).invFun
        ((encodingProd (encodingList Bool) (encodingList Bool)).encode (x, w)) =
        x.map Sum.inl ++ w.map Sum.inr := by aesop
    have hout : List.map (Equiv.refl Bool).invFun
        (encodingBoolBool.encode (chk w x false 0 false true)) =
        [chk w x false 0 false true] := by rfl
    have hi : initList satTM (x.map Sum.inl ++ w.map Sum.inr) =
        ⟨some .splitX, (none, false, false, false, false),
          sstk (x.map Sum.inl ++ w.map Sum.inr) [] [] [] [] [] []⟩ :=
      Proj.cfg_ext rfl rfl (fun k => by cases k <;> rfl)
    have hh : haltList satTM [chk w x false 0 false true] =
        ⟨none, (none, false, false, false, false),
          sstk [] [] [] [] [] [] [chk w x false 0 false true]⟩ :=
      Proj.cfg_ext rfl rfl (fun k => by cases k <;> rfl)
    refine ⟨⟨(sat_run x w).choose, ?_⟩, ?_⟩
    · show stp^[(sat_run x w).choose] (some (initList satTM
          (List.map (Equiv.refl (Bool ⊕ Bool)).invFun
            ((encodingProd (encodingList Bool) (encodingList Bool)).encode (x, w))))) =
        some (haltList satTM (List.map (Equiv.refl Bool).invFun
          (encodingBoolBool.encode (chk w x false 0 false true))))
      rw [hin, hout, hi, hh]
      exact (sat_run x w).choose_spec.2
    · have h := (sat_run x w).choose_spec.1
      aesop

theorem satInNP : B0001.Statements.PNP.InNP B0001.Statements.PNP.SATLang :=
  ⟨fun p => chk p.2 p.1 false 0 false true, Polynomial.X, ⟨satVerifier⟩,
    fun x => by simpa using sat_iff_chk x⟩

end B0001.SatTM
