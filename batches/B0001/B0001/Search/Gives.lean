import B0001.CookLevin.SatTM
import B0001.Statements.Search
import B0001.Search.CodeDecider

noncomputable section

namespace B0001.Search.Gives

open Turing Computability StateTransition B0001.Statements.PNP B0001.Statements.Logic B0001.SatNP

inductive TgK
  | inp
  | aux
  | out
  deriving DecidableEq

instance : Fintype TgK :=
  ⟨{.inp, .aux, .out}, fun k => by cases k <;> simp⟩

abbrev TgΓ : TgK → Type := fun _ => Bool ⊕ Bool

inductive TgL
  | scanY
  | scanA
  | cmp
  | flC
  | flT
  deriving DecidableEq

instance : Fintype TgL :=
  ⟨{.scanY, .scanA, .cmp, .flC, .flT}, fun l => by cases l <;> simp⟩

abbrev Tgσ : Type := Option (Bool ⊕ Bool)

def gval (s : Tgσ) : Bool ⊕ Bool := s.getD (.inl false)

def gIsL : Tgσ → Bool
  | some (.inl _) => true
  | _ => false

def gBit : Tgσ → Bool
  | some (.inl b) => b
  | some (.inr b) => b
  | none => false

def tgProg : TgL → TM2.Stmt TgΓ TgL Tgσ
  | .scanY => .pop .inp (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.branch gIsL
          (.push .aux gval (.load (fun _ => none) (.goto fun _ => .scanY)))
          (.branch gBit
            (.load (fun _ => none) (.goto fun _ => .scanA))
            (.push .aux (fun _ => .inl true) (.load (fun _ => none) (.goto fun _ => .cmp)))))
        (.push .aux (fun _ => .inl true) (.goto fun _ => .flT)))
  | .scanA => .pop .inp (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .aux gval (.load (fun _ => none) (.goto fun _ => .scanA)))
        (.goto fun _ => .flC))
  | .cmp => .pop .inp (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.pop .aux (fun _ _ => none) (.goto fun _ => .cmp))
        (.goto fun _ => .flT))
  | .flC => .pop .aux (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .out gval (.load (fun _ => none) (.goto fun _ => .flC)))
        .halt)
  | .flT => .pop .aux (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .out (fun _ => .inl true) (.load (fun _ => none) (.goto fun _ => .flT)))
        .halt)

abbrev tgTM : FinTM2 where
  K := TgK
  k₀ := .inp
  k₁ := .out
  Γ := TgΓ
  Λ := TgL
  main := .scanY
  σ := Tgσ
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := tgProg

def tgstk (i a o : List (Bool ⊕ Bool)) : ∀ k : TgK, List (TgΓ k)
  | .inp => i
  | .aux => a
  | .out => o

abbrev tgs : Option (TM2.Cfg TgΓ TgL Tgσ) → Option (TM2.Cfg TgΓ TgL Tgσ) :=
  flip bind (TM2.step tgProg)

abbrev TgC (l : TgL) (i a o : List (Bool ⊕ Bool)) : Option (TM2.Cfg TgΓ TgL Tgσ) :=
  some ⟨some l, none, tgstk i a o⟩

theorem scanY_loop : ∀ (y : List Bool) (rest a : List (Bool ⊕ Bool)),
    tgs^[y.length] (TgC .scanY (y.map Sum.inl ++ rest) a []) =
      TgC .scanY rest ((y.map Sum.inl).reverse ++ a) []
  | [], rest, a => rfl
  | b :: y, rest, a => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : tgs (TgC .scanY ((b :: y).map Sum.inl ++ rest) a []) =
          TgC .scanY (y.map Sum.inl ++ rest) (.inl b :: a) [] := by stepc
      rw [h, scanY_loop y rest (.inl b :: a)]
      simp

theorem scanA_loop : ∀ (w : List Bool) (a : List (Bool ⊕ Bool)),
    tgs^[w.length + 1] (TgC .scanA (w.map Sum.inr) a []) =
      TgC .flC [] ((w.map Sum.inr).reverse ++ a) []
  | [], a => by stepc
  | b :: w, a => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : tgs (TgC .scanA ((b :: w).map Sum.inr) a []) =
          TgC .scanA (w.map Sum.inr) (.inr b :: a) [] := by stepc
      rw [h, scanA_loop w (.inr b :: a)]
      simp

theorem cmp_loop : ∀ (r : List Bool) (a : List (Bool ⊕ Bool)),
    tgs^[r.length + 1] (TgC .cmp (r.map Sum.inr) a []) = TgC .flT [] (a.drop r.length) []
  | [], a => by stepc
  | b :: r, a => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : tgs (TgC .cmp ((b :: r).map Sum.inr) a []) =
          TgC .cmp (r.map Sum.inr) a.tail [] := by stepc
      rw [h, cmp_loop r a.tail, List.drop_tail]

theorem flC_loop : ∀ (a o : List (Bool ⊕ Bool)),
    tgs^[a.length + 1] (TgC .flC [] a o) = some ⟨none, none, tgstk [] [] (a.reverse ++ o)⟩
  | [], o => by stepc
  | e :: a, o => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : tgs (TgC .flC [] (e :: a) o) = TgC .flC [] a (e :: o) := by stepc
      rw [h, flC_loop a (e :: o)]
      simp

theorem flT_loop : ∀ (a o : List (Bool ⊕ Bool)),
    tgs^[a.length + 1] (TgC .flT [] a o) =
      some ⟨none, none, tgstk [] [] (List.replicate a.length (.inl true) ++ o)⟩
  | [], o => by stepc
  | e :: a, o => by
      rw [List.length_cons, Function.iterate_succ_apply]
      have h : tgs (TgC .flT [] (e :: a) o) = TgC .flT [] a (.inl true :: o) := by stepc
      rw [h, flT_loop a (.inl true :: o), List.replicate_succ', List.append_assoc]
      rfl

theorem g_trans {a b : ℕ} {x y z : Option (TM2.Cfg TgΓ TgL Tgσ)} (h₁ : tgs^[a] x = y)
    (h₂ : tgs^[b] y = z) : tgs^[b + a] x = z := by
  rw [Function.iterate_add_apply, h₁, h₂]

def gPre : List Bool × List Bool → List Bool × List Bool
  | (y, true :: a) => (y, a)
  | (y, false :: r) => (List.replicate (y.length + 1 - r.length) true, [])
  | (y, []) => (List.replicate (y.length + 1) true, [])

theorem g_run (y w : List Bool) : ∃ t, t ≤ 2 * (y.length + w.length) + 3 ∧
    tgs^[t] (TgC .scanY (y.map Sum.inl ++ w.map Sum.inr) [] []) =
      some ⟨none, none,
        tgstk [] [] ((gPre (y, w)).1.map Sum.inl ++ (gPre (y, w)).2.map Sum.inr)⟩ := by
  have h1 := scanY_loop y (w.map Sum.inr) []
  cases w with
  | nil =>
      have h2 : tgs^[1] (TgC .scanY (([] : List Bool).map Sum.inr) ((y.map Sum.inl).reverse ++ [])
          []) = TgC .flT [] (.inl true :: ((y.map Sum.inl).reverse ++ [])) [] := by stepc
      have h4 := flT_loop (.inl true :: ((y.map Sum.inl).reverse ++ [])) []
      have hfull := g_trans h1 (g_trans h2 h4)
      refine ⟨_, ?_, hfull.trans ?_⟩
      · grind
      · simp [gPre, List.map_replicate]
  | cons b r =>
      cases b with
      | true =>
          have h2 : tgs^[1] (TgC .scanY ((true :: r).map Sum.inr) ((y.map Sum.inl).reverse ++ [])
              []) = TgC .scanA (r.map Sum.inr) ((y.map Sum.inl).reverse ++ []) [] := by stepc
          have h3 := scanA_loop r ((y.map Sum.inl).reverse ++ [])
          have h4 := flC_loop ((r.map Sum.inr).reverse ++ ((y.map Sum.inl).reverse ++ [])) []
          have hfull := g_trans h1 (g_trans h2 (g_trans h3 h4))
          refine ⟨_, ?_, hfull.trans ?_⟩
          · grind
          · simp [gPre]
      | false =>
          have h2 : tgs^[1] (TgC .scanY ((false :: r).map Sum.inr) ((y.map Sum.inl).reverse ++ [])
              []) = TgC .cmp (r.map Sum.inr) (.inl true :: ((y.map Sum.inl).reverse ++ [])) [] := by
            stepc
          have h3 := cmp_loop r (.inl true :: ((y.map Sum.inl).reverse ++ []))
          have h4 := flT_loop ((.inl true :: ((y.map Sum.inl).reverse ++ [])).drop r.length) []
          have hfull := g_trans h1 (g_trans h2 (g_trans h3 h4))
          refine ⟨_, ?_, hfull.trans ?_⟩
          · grind
          · simp [gPre, List.map_replicate]

def gPoly :
    TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
      (encodingProd (encodingList Bool) (encodingList Bool)).encode gPre where
  tm := tgTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 3
  outputsFun := fun ⟨y, w⟩ => by
    have hin : List.map (Equiv.refl (Bool ⊕ Bool)).invFun
        ((encodingProd (encodingList Bool) (encodingList Bool)).encode (y, w)) =
        y.map Sum.inl ++ w.map Sum.inr := by aesop
    have hout : List.map (Equiv.refl (Bool ⊕ Bool)).invFun
        ((encodingProd (encodingList Bool) (encodingList Bool)).encode (gPre (y, w))) =
        (gPre (y, w)).1.map Sum.inl ++ (gPre (y, w)).2.map Sum.inr := by aesop
    have hi : initList tgTM (y.map Sum.inl ++ w.map Sum.inr) =
        ⟨some .scanY, none, tgstk (y.map Sum.inl ++ w.map Sum.inr) [] []⟩ :=
      Proj.cfg_ext rfl rfl (fun k => by cases k <;> rfl)
    have hh : haltList tgTM ((gPre (y, w)).1.map Sum.inl ++ (gPre (y, w)).2.map Sum.inr) =
        ⟨none, none,
          tgstk [] [] ((gPre (y, w)).1.map Sum.inl ++ (gPre (y, w)).2.map Sum.inr)⟩ :=
      Proj.cfg_ext rfl rfl (fun k => by cases k <;> rfl)
    refine ⟨⟨(g_run y w).choose, ?_⟩, ?_⟩
    · show tgs^[(g_run y w).choose] (some (initList tgTM (List.map (Equiv.refl (Bool ⊕ Bool)).invFun
          ((encodingProd (encodingList Bool) (encodingList Bool)).encode (y, w))))) =
        some (haltList tgTM (List.map (Equiv.refl (Bool ⊕ Bool)).invFun
          ((encodingProd (encodingList Bool) (encodingList Bool)).encode (gPre (y, w)))))
      rw [hin, hout, hi, hh]
      exact (g_run y w).choose_spec.2
    · have h := (g_run y w).choose_spec.1
      aesop

theorem chk_rep (w : List Bool) : ∀ (k : ℕ) (inT : Bool) (v : ℕ) (cs atB : Bool),
    chk w (List.replicate (k + 1) true) inT v cs atB = false
  | 0, inT, v, cs, atB => by simp [chk]
  | 1, inT, v, cs, atB => by simp [chk]
  | k + 2, inT, v, cs, atB => by
      rw [List.replicate_succ, List.replicate_succ]
      simp only [chk]
      exact chk_rep w k true (v + 1) cs false

theorem chk_rep_iff (w : List Bool) (k : ℕ) :
    chk w (List.replicate k true) false 0 false true = true ↔ k = 0 := by
  cases k with
  | zero => simp [chk]
  | succ k => simp [chk_rep]

def gV : List Bool × List Bool → Bool :=
  (fun p : List Bool × List Bool => chk p.2 p.1 false 0 false true) ∘ gPre

theorem gV_true (y a : List Bool) : gV (y, true :: a) = chk a y false 0 false true := rfl

theorem gV_false (y r : List Bool) : gV (y, false :: r) = true ↔ y.length + 1 ≤ r.length := by
  show chk [] (List.replicate (y.length + 1 - r.length) true) false 0 false true = true ↔ _
  rw [chk_rep_iff]
  omega

theorem gV_nil (y : List Bool) : gV (y, []) = false :=
  chk_rep [] y.length false 0 false true

def gVerifier :
    TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
      encodingBoolBool.encode gV :=
  TMComp.compPoly gPoly SatTM.satVerifier (Sum.inl false)

end B0001.Search.Gives

namespace B0001.Search

open B0001.Statements.PNP B0001.Statements.Logic B0001.HeadBit B0001.SatNP B0001.Search.Gives

theorem searchGivesCode : ShortestWitnessSearch → CodeDecider := by
  intro hU
  obtain ⟨F, hF, hW, hS⟩ := hU gV (Polynomial.X + 2) ⟨gVerifier⟩
  refine ⟨F, hF, fun φ => ?_⟩
  have hp : ∀ n : ℕ, (Polynomial.X + 2 : Polynomial ℕ).eval n = n + 2 := fun n => by simp
  by_cases hs : Sat φ
  · obtain ⟨a, ha, hc⟩ := (sat_iff_chk (encCNF φ)).1 ⟨φ, rfl, hs⟩
    have hacc : gV (encCNF φ, true :: a) = true := hc
    have hlen : (true :: a).length ≤ (Polynomial.X + 2 : Polynomial ℕ).eval (encCNF φ).length := by
      grind
    have h1 := hS (encCNF φ) (true :: a) hlen hacc
    have h2 := (hW (encCNF φ) ⟨true :: a, hlen, hacc⟩).2
    refine ⟨fun _ => hs, fun _ => ?_⟩
    cases hFy : F (encCNF φ) with
    | nil =>
        rw [hFy, gV_nil] at h2
        simp at h2
    | cons b r =>
        cases b with
        | true => rfl
        | false =>
            rw [hFy] at h1 h2
            have h3 := (gV_false _ _).1 h2
            grind
  · have hpad : gV (encCNF φ, false :: List.replicate ((encCNF φ).length + 1) false) = true := by
      rw [gV_false, List.length_replicate]
    have hlen : (false :: List.replicate ((encCNF φ).length + 1) false).length ≤
        (Polynomial.X + 2 : Polynomial ℕ).eval (encCNF φ).length := by simp
    have h2 := (hW (encCNF φ) ⟨_, hlen, hpad⟩).2
    refine ⟨fun h => ?_, fun h => absurd h hs⟩
    cases hFy : F (encCNF φ) with
    | nil =>
        simp_all
    | cons b r =>
        cases b with
        | false =>
            simp_all
        | true =>
            rw [hFy, gV_true, chk_encCNF, cnfB_iff] at h2
            exact absurd ⟨_, h2⟩ hs

end B0001.Search
