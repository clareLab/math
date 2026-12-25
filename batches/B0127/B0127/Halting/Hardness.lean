module

public import B0127.Coding.GamePrimrec
public import B0127.Coding.GameStructure
public import B0127.Halting.Perfect
public import B0127.Halting.Reduction
public import B0127.Halting.Separation

@[expose] public section

namespace B0127

open B0060 B0060.Statements Statements HaltingGameValue

universe u

theorem exists_code_of_isCoRE {S : ℕ → Prop} (hS : IsCoRE S) :
    ∃ c : Nat.Partrec.Code, ∀ n, ((Nat.Partrec.Code.curry c n).eval 0).Dom ↔ ¬ S n := by
  let F : ℕ →. ℕ := fun m =>
    (Part.assert (¬ S (Nat.unpair m).1) fun _ => Part.some ()).map fun _ => 0
  have hF : Partrec F :=
    ((hS : Partrec fun n => Part.assert (¬ S n) fun _ => Part.some ()).comp
      (Computable.fst.comp Computable.unpair)).map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hF)
  refine ⟨c, fun n => ?_⟩
  rw [Nat.Partrec.Code.eval_curry, hc]
  simp [F, Nat.unpair_pair, Part.dom_iff_mem]

theorem solvable_qa_of_finDim {I : ConstraintSystem} (h : SolvableIn finDimModel.{u} I) :
    SolvableIn qaModel.{u} I := by
  obtain ⟨𝒜, i, h𝒜, p, hp⟩ := h
  exact ⟨𝒜, i, finDimModel.qaModel h𝒜, p, hp⟩

theorem coRE_hardness (orac : Bool) :
    IsCoREHardOn StructCode.IsBinaryFive (HasGadgetCode finDimModel.{u} orac) ∧
      IsCoREHardOn StructCode.IsBinaryFive (HasGadgetCode qaModel.{u} orac) := by
  obtain ⟨g, hg, hred⟩ := exists_halting_reduction
  have key : ∀ (Q : Model.{u}) (c : Nat.Partrec.Code),
      GadgetCharFor Q (GameData.system (g c)) (GameData.constEnum (g c)) →
      (HaltsOnEmptyInput c → SolvableIn Q (GameData.system (g c))) →
      (SolvableIn Q (GameData.system (g c)) → SolvableIn qaModel.{u} (GameData.system (g c))) →
      (HasGadgetCode Q orac (GameData.structCode (g c)) ↔ ¬ HaltsOnEmptyInput c) := by
    intro Q c R h1 h2
    have hsol : SolvableIn Q (GameData.system (g c)) ↔ HaltsOnEmptyInput c := by
      refine ⟨fun hs => ?_, h1⟩
      by_contra hc
      have h3 := three_quarters_le_syncValue (h2 hs)
      have h4 := MIPRE.syncValue_le_quantumValue (g c).syncGame
      have h5 : MIPRE.quantumValue (g c).syncGame.toGame ≤ 1 / 2 := (hred c).2 hc
      linarith
    rw [GameData.hasGadgetCode_structCode_iff, ← hsol, solvableIn_iff_not_hasGadget R orac,
      not_not]
  have hfin : ∀ c, HaltsOnEmptyInput c → SolvableIn finDimModel.{u} (GameData.system (g c)) :=
    fun c hc => by
      obtain ⟨S, hS⟩ := (hred c).1 hc
      exact solvableIn_finDimModel_of_value_eq_one S hS
  have hard : ∀ Q : Model.{u},
      (∀ c, GadgetCharFor Q (GameData.system (g c)) (GameData.constEnum (g c))) →
      (∀ c, HaltsOnEmptyInput c → SolvableIn Q (GameData.system (g c))) →
      (∀ c, SolvableIn Q (GameData.system (g c)) →
        SolvableIn qaModel.{u} (GameData.system (g c))) →
      IsCoREHardOn StructCode.IsBinaryFive (HasGadgetCode Q orac) := by
    intro Q hR h1 h2 S hS
    obtain ⟨c, hc⟩ := exists_code_of_isCoRE hS
    refine ⟨fun n => GameData.structCode (g (Nat.Partrec.Code.curry c n)),
      GameData.primrec_structCode.to_comp.comp (hg.comp
        (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp),
      fun n => ⟨GameData.structCode_isBinaryFive _, ?_⟩⟩
    rw [key Q _ (hR _) (h1 _) (h2 _)]
    exact (not_iff_comm.mp (hc n).symm).symm
  exact ⟨hard finDimModel.{u} (fun c => (BI.gadgetCharStatement.{u} _ _).1) hfin
      fun c => solvable_qa_of_finDim,
    hard qaModel.{u} (fun c => gadgetCharFor_qa _ _) (fun c hc => solvable_qa_of_finDim (hfin c hc))
      fun c h => h⟩

end B0127
