module

public import B0001.TM2.Comp

@[expose] public section

noncomputable section

namespace B0001.Proj

open Turing Computability StateTransition

inductive PK
  | inp
  | aux
  | out
  deriving DecidableEq

instance : Fintype PK :=
  ⟨{.inp, .aux, .out}, fun k => by cases k <;> simp⟩

abbrev PΓ : PK → Type
  | .inp => Bool ⊕ Bool
  | .aux => Bool
  | .out => Bool

abbrev Pσ : Type := Option (Bool ⊕ Bool)

def leftOr (s : Pσ) : Bool :=
  match s with
  | some (.inl b) => b
  | _ => false

def isLeft (s : Pσ) : Bool :=
  match s with
  | some (.inl _) => true
  | _ => false

def projProg : Bool → TM2.Stmt PΓ Bool Pσ
  | false => .pop .inp (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.branch isLeft
          (.push .aux leftOr (.load (fun _ => none) (.goto fun _ => false)))
          (.load (fun _ => none) (.goto fun _ => false)))
        (.goto fun _ => true))
  | true => .pop .aux (fun _ o => o.map Sum.inl)
      (.branch (fun s => s.isSome)
        (.push .out leftOr (.load (fun _ => none) (.goto fun _ => true)))
        .halt)

abbrev projTM : FinTM2 where
  K := PK
  k₀ := .inp
  k₁ := .out
  Γ := PΓ
  Λ := Bool
  main := false
  σ := Pσ
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := projProg

def pstk (i : List (Bool ⊕ Bool)) (a o : List Bool) : ∀ k : PK, List (PΓ k)
  | .inp => i
  | .aux => a
  | .out => o

theorem cfg_ext {K : Type} {Γ : K → Type} {Λ σ : Type} {c c' : TM2.Cfg Γ Λ σ}
    (hl : c.l = c'.l) (hv : c.var = c'.var) (hs : ∀ k, c.stk k = c'.stk k) : c = c' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  aesop

theorem scan_inl (s : Pσ) (b : Bool) (i : List (Bool ⊕ Bool)) (a o : List Bool) :
    flip bind (TM2.step projProg) (some ⟨some false, s, pstk (.inl b :: i) a o⟩) =
      some ⟨some false, none, pstk i (b :: a) o⟩ :=
  congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))

theorem scan_inr (s : Pσ) (b : Bool) (i : List (Bool ⊕ Bool)) (a o : List Bool) :
    flip bind (TM2.step projProg) (some ⟨some false, s, pstk (.inr b :: i) a o⟩) =
      some ⟨some false, none, pstk i a o⟩ :=
  congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))

theorem scan_nil (s : Pσ) (a o : List Bool) :
    flip bind (TM2.step projProg) (some ⟨some false, s, pstk [] a o⟩) =
      some ⟨some true, none, pstk [] a o⟩ :=
  congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))

theorem flush_cons (s : Pσ) (b : Bool) (a o : List Bool) :
    flip bind (TM2.step projProg) (some ⟨some true, s, pstk [] (b :: a) o⟩) =
      some ⟨some true, none, pstk [] a (b :: o)⟩ :=
  congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))

theorem flush_nil (s : Pσ) (o : List Bool) :
    flip bind (TM2.step projProg) (some ⟨some true, s, pstk [] [] o⟩) =
      some ⟨none, none, pstk [] [] o⟩ :=
  congrArg some (cfg_ext rfl rfl (fun k => by cases k <;> rfl))

theorem scan_loop : ∀ (L : List (Bool ⊕ Bool)) (s : Pσ) (a o : List Bool),
    (flip bind (TM2.step projProg))^[L.length + 1] (some ⟨some false, s, pstk L a o⟩) =
      some ⟨some true, none, pstk [] ((L.filterMap Sum.getLeft?).reverse ++ a) o⟩
  | [], s, a, o => by
      rw [List.length_nil, Function.iterate_one, scan_nil]; rfl
  | .inl b :: L, s, a, o => by
      rw [List.length_cons, Function.iterate_succ_apply, scan_inl, scan_loop L none (b :: a) o]
      simp
  | .inr b :: L, s, a, o => by
      rw [List.length_cons, Function.iterate_succ_apply, scan_inr, scan_loop L none a o]
      rfl

theorem flush_loop : ∀ (a : List Bool) (s : Pσ) (o : List Bool),
    (flip bind (TM2.step projProg))^[a.length + 1] (some ⟨some true, s, pstk [] a o⟩) =
      some ⟨none, none, pstk [] [] (a.reverse ++ o)⟩
  | [], s, o => by
      rw [List.length_nil, Function.iterate_one, flush_nil]; rfl
  | b :: a, s, o => by
      rw [List.length_cons, Function.iterate_succ_apply, flush_cons, flush_loop a none (b :: o)]
      simp

theorem proj_run (x w : List Bool) :
    (flip bind (TM2.step projProg))^[(x.reverse.length + 1) +
        ((x.map Sum.inl ++ w.map Sum.inr).length + 1)]
      (some ⟨some false, none, pstk (x.map Sum.inl ++ w.map Sum.inr) [] []⟩) =
      some ⟨none, none, pstk [] [] x⟩ := by
  rw [Function.iterate_add_apply, scan_loop]
  have hf : ((x.map Sum.inl ++ w.map Sum.inr).filterMap Sum.getLeft?).reverse ++ [] =
      x.reverse := by
    simp [List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [hf, flush_loop]
  simp

def projPoly :
    TM2ComputableInPolyTime (encodingProd (encodingList Bool) (encodingList Bool)).encode
      (encodingList Bool).encode (Prod.fst : List Bool × List Bool → List Bool) where
  tm := projTM
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 2 * Polynomial.X + 2
  outputsFun := fun ⟨x, w⟩ => by
    have hin : List.map (Equiv.refl (Bool ⊕ Bool)).invFun
        ((encodingProd (encodingList Bool) (encodingList Bool)).encode (x, w)) =
        x.map Sum.inl ++ w.map Sum.inr := by aesop
    have hout : List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode x) = x := by aesop
    have hi : initList projTM (x.map Sum.inl ++ w.map Sum.inr) =
        ⟨some false, none, pstk (x.map Sum.inl ++ w.map Sum.inr) [] []⟩ :=
      cfg_ext rfl rfl (fun k => by cases k <;> rfl)
    have hh : haltList projTM x = ⟨none, none, pstk [] [] x⟩ :=
      cfg_ext rfl rfl (fun k => by cases k <;> rfl)
    refine ⟨⟨(x.reverse.length + 1) + ((x.map Sum.inl ++ w.map Sum.inr).length + 1), ?_⟩, ?_⟩
    · show (flip bind (TM2.step projProg))^[_]
        (some (initList projTM (List.map (Equiv.refl (Bool ⊕ Bool)).invFun
          ((encodingProd (encodingList Bool) (encodingList Bool)).encode (x, w))))) =
        some (haltList projTM (List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode x)))
      rw [hin, hout, hi, hh]
      exact proj_run x w
    · simp [encodingProd, encodingList]
      omega

end B0001.Proj
