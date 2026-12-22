import B0001.CookLevin.Theorem

noncomputable section

namespace B0001.HeadBit

open Turing Computability B0001.Statements.PNP B0001.Statements.Logic

def CodeDecider : Prop :=
  ∃ A : Word → Word, PolyTimeFun A ∧ ∀ φ : CNF, ((A (encCNF φ)).headD false = true ↔ Sat φ)

def CodeDeciderIff : Prop :=
  CodeDecider ↔ PEqNP

theorem satNPHard_code (L : Lang) (hL : InNP L) :
    ∃ ψ : Word → CNF, PolyTimeFun (fun x => encCNF (ψ x)) ∧ ∀ x, L x ↔ Sat (ψ x) := by
  obtain ⟨V, p, ⟨M⟩, hLV⟩ := hL
  obtain ⟨P, hP⟩ := CL.genP_cost M p (CL.pb_initW M) (CL.pb_initR M) (CL.pb_initO M)
    (CL.pb_boundaryP M) (CL.pb_transP M) (CL.pb_finalP M)
  exact ⟨fun x => CL.rename (CL.ν M.tm (CL.HH M p x)) (CL.theTab M p x),
    ⟨TM2Block.Cmd.progPoly (CL.genP M p) (CL.WF_genP M p) _
      (CL.genP_out M p (CL.out_initX M) (CL.out_initW M) (CL.out_initR M) (CL.out_initO M)
        (CL.out_boundaryP M) (CL.out_transP M) (CL.out_finalP M)) P hP⟩,
    fun x => (hLV x).trans ((CL.reduction_iff M p x).trans (CL.satLang_enc _))⟩

def headProg : Bool → TM2.Stmt (fun _ : Unit => Bool) Bool (Option Bool × Option Bool)
  | false => .pop () (fun _ o => (o, none)) (.goto fun _ => true)
  | true => .pop () (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome) (.goto fun _ => true)
        (.push () (fun s => s.1.getD false) (.load (fun _ => (none, none)) .halt)))

abbrev headTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  σ := Option Bool × Option Bool
  initialState := (none, none)
  m := headProg

theorem headProg_loop (b : Option Bool) (l : List Bool) (v : Option Bool) :
    (flip bind (TM2.step headProg))^[l.length + 1] (some ⟨some true, (b, v), fun _ => l⟩) =
      some ⟨none, (none, none), fun _ => [b.getD false]⟩ := by
  induction l generalizing v with
  | nil =>
      rfl
  | cons x xs ih =>
      aesop

theorem headTM_run (a : List Bool) :
    (flip bind (TM2.step headProg))^[a.tail.length + 1 + 1]
        (some ⟨some false, (none, none), fun _ => a⟩) =
      some ⟨none, (none, none), fun _ => [a.headD false]⟩ := by
  rw [Function.iterate_succ_apply]
  have h1 : flip bind (TM2.step headProg) (some ⟨some false, (none, none), fun _ => a⟩) =
      some ⟨some true, (a.head?, none), fun _ => a.tail⟩ := by rfl
  rw [h1, headProg_loop]
  cases a <;> rfl

def headPoly : TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode
    (fun y : Word => y.headD false) where
  tm := headTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 2
  outputsFun := fun a => by
    have e1 : List.map (Equiv.refl Bool).invFun ((encodingList Bool).encode a) = a := by aesop
    have e2 : List.map (Equiv.refl Bool).invFun (encodingBoolBool.encode (a.headD false)) =
        [a.headD false] := by rfl
    rw [e1, e2]
    refine ⟨⟨a.tail.length + 1 + 1, ?_⟩, ?_⟩
    · have hi : initList headTM a = ⟨some false, (none, none), fun _ => a⟩ := by rfl
      have hh : haltList headTM [a.headD false] =
          ⟨none, (none, none), fun _ => [a.headD false]⟩ := by rfl
      rw [hi, Option.map_some, hh]
      exact headTM_run a
    · simp [encodingList]
      omega

theorem pEqNP_of_codeDecider : CodeDecider → PEqNP := by
  rintro ⟨A, ⟨MA⟩, hA⟩ L hL
  obtain ⟨ψ, ⟨Mg⟩, hψ⟩ := satNPHard_code L hL
  exact ⟨fun x => (A (encCNF (ψ x))).headD false,
    ⟨TMComp.compPoly (TMComp.compPoly Mg MA false) headPoly false⟩,
    fun x => (hA (ψ x)).trans (hψ x).symm⟩

def wordOfBool {d : Word → Bool}
    (M : TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode d) :
    TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode
      (fun x => [d x]) where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := M.time
  outputsFun := M.outputsFun

theorem codeDecider_of_pEqNP (h : PEqNP) : CodeDecider := by
  obtain ⟨d, ⟨Md⟩, hd⟩ := h SATLang satInNP
  exact ⟨fun x => [d x], ⟨wordOfBool Md⟩, fun φ => (hd (encCNF φ)).trans (CL.satLang_enc φ)⟩

theorem codeDeciderIff : CodeDeciderIff :=
  ⟨pEqNP_of_codeDecider, codeDecider_of_pEqNP⟩

end B0001.HeadBit
