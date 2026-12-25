module

public import B0127.Complexity.Enumerable
public import B0127.Complexity.FinDimComplete
public import B0127.Complexity.FinDimSound
public import B0127.Halting.Hardness

@[expose] public section

namespace B0127

open B0060.Statements Statements Primrec

universe u

namespace Statements.StructCode

variable (c : StructCode)

theorem exists_finDimTest_of_not_hasGadget {orac : Bool}
    (hG : ¬ HasGadget finDimModel.{u} orac c.toStruct) :
    ∃ X : FinDimCert, c.finDimTest orac X = true := by
  obtain ⟨N, Z, g₀, g₀', hZ, hZ0, hrel, hg₀, hg₀', hC⟩ :=
    c.exists_real_of_not_hasGadget_finDim.{u} hG
  obtain ⟨r₀, c₀, hrc⟩ : ∃ r₀ c₀, signedEval Z (commPoly g₀ g₀') r₀ c₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hC (Matrix.ext h)
  have hN : 1 ≤ N := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
  obtain ⟨m, l, r, P, w, hlr, hP0, hPt, hPrel, hPw⟩ := c.exists_modular hZ hZ0 hrel hrc
  exact c.exists_finDimTest_of_modular hN hg₀ hg₀' hlr hP0 hPt hPrel hPw

end Statements.StructCode

theorem primrec_finDimSearch (orac : Bool) : Primrec fun x : StructCode × ℕ =>
    ((Encodable.decode x.2 : Option FinDimCert).map fun X => x.1.finDimTest orac X).getD false :=
  option_getD.comp (option_map (Primrec.decode.comp snd)
    ((StructCode.primrec_finDimTest orac).comp (Primrec.pair (fst.comp fst) snd)).to₂)
    (const false)

theorem isCoRE_finDimModel (orac : Bool) : IsCoRE (HasGadgetCode finDimModel.{u} orac) := by
  refine rePred_of_primrec (primrec_finDimSearch orac) fun c => ?_
  constructor
  · intro h
    obtain ⟨X, hX⟩ := c.exists_finDimTest_of_not_hasGadget.{u} h
    refine ⟨Encodable.encode X, ?_⟩
    show ((Encodable.decode (Encodable.encode X) : Option FinDimCert).map
      fun X => c.finDimTest orac X).getD false = true
    rw [Encodable.encodek]
    exact hX
  · rintro ⟨k, hk⟩
    change ((Encodable.decode k : Option FinDimCert).map
      fun X => c.finDimTest orac X).getD false = true at hk
    cases hd : (Encodable.decode k : Option FinDimCert) with
    | none =>
      rw [hd] at hk
      exact absurd hk Bool.false_ne_true
    | some X =>
      rw [hd] at hk
      exact c.not_hasGadget_finDim_of_test.{u} hk

theorem fin_dim_complexity :
    ∀ orac : Bool, IsCoRE (HasGadgetCode finDimModel.{u} orac) ∧
    IsCoREHardOn StructCode.IsBinaryFive (HasGadgetCode finDimModel.{u} orac) ∧
    IsCoREHardOn StructCode.IsBinaryFive (HasGadgetCode qaModel.{u} orac) := fun orac =>
  ⟨isCoRE_finDimModel orac, (coRE_hardness orac).1, (coRE_hardness orac).2⟩

end B0127
