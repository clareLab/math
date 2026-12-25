module

public import B0127.Groups.XorGameEquiv
public import B0127.Groups.XorGamePrimrec
public import B0127.Coding.GameStructure
public import B0127.Complexity.UpperBounds
public import B0127.Halting.Separation
public import B0127.Gadget.QaModel

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements Statements HaltingGameValue

universe u

def HasTripleFamily (𝒜 : Type*) [Ring 𝒜] [StarRing 𝒜] (T : TripleList) : Prop :=
  ∃ X : ℕ → 𝒜, (∀ n, IsSelfAdjoint (X n)) ∧ (∀ n, X n * X n = 1) ∧
    ∀ t ∈ T, CommutingTriple (X t.1) (X t.2.1) (X t.2.2.1) (sgnOf t.2.2.2)

def LettersBelow (m : ℕ) (T : TripleList) : Prop :=
  ∀ t ∈ T, t.1 < m ∧ t.2.1 < m ∧ t.2.2.1 < m

def TripleReduction (S : ℕ → Prop) : Prop :=
  ∃ F : ℕ → ℕ × TripleList, Primrec F ∧ ∀ n, LettersBelow (F n).1 (F n).2 ∧
    (S n → ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] [Nontrivial 𝒜], ¬ HasTripleFamily 𝒜 (F n).2) ∧
    (¬ S n → ∃ (𝒜 : Type u) (_ : CStarAlgebra 𝒜), qaModel 𝒜 ∧ HasTripleFamily 𝒜 (F n).2)

theorem GameData.structCode_arityAtMostTwo (g : GameData) :
    (GameData.structCode g).ArityAtMostTwo :=
  binaryCode_arityAtMostTwo _ _ _ _ _ _

theorem hasGadgetCode_xorGame_iff {m : ℕ} {T : TripleList} (hm : LettersBelow m T) {P : Prop}
    (h₁ : P → ∀ (𝒜 : Type u) [CStarAlgebra 𝒜] [Nontrivial 𝒜], ¬ HasTripleFamily 𝒜 T)
    (h₂ : ¬ P → ∃ (𝒜 : Type u) (_ : CStarAlgebra 𝒜), qaModel 𝒜 ∧ HasTripleFamily 𝒜 T)
    (orac : Bool) :
    (HasGadgetCode qaModel.{u} orac (GameData.structCode (xorGame m T)) ↔ P) ∧
      (HasGadgetCode faithfulTraceModel.{u} orac (GameData.structCode (xorGame m T)) ↔ P) ∧
      (HasGadgetCode traceModel.{u} orac (GameData.structCode (xorGame m T)) ↔ P) ∧
      (HasGadgetCode cstarModel.{u} orac (GameData.structCode (xorGame m T)) ↔ P) := by
  have key : ∀ Q : Model.{u}, (∀ (𝒜 : Type u) [CStarAlgebra 𝒜], Q 𝒜 → Nontrivial 𝒜) →
      (∀ (𝒜 : Type u) [CStarAlgebra 𝒜], qaModel 𝒜 → Q 𝒜) →
      GadgetCharFor Q (GameData.system (xorGame m T)) (GameData.constEnum (xorGame m T)) →
      (HasGadgetCode Q orac (GameData.structCode (xorGame m T)) ↔ P) := by
    intro Q hQ hqa R
    rw [GameData.hasGadgetCode_structCode_iff, ← not_iff_not, ← solvableIn_iff_not_hasGadget R orac]
    constructor
    · rintro ⟨𝒜, _, h𝒜, p, hp⟩ hP
      have := hQ 𝒜 h𝒜
      exact h₁ hP 𝒜 (exists_tripleOK_of_isSolution hm hp)
    · intro hP
      obtain ⟨𝒜, _, h𝒜, X, hsa, hsq, hT⟩ := h₂ hP
      exact ⟨𝒜, inferInstance, hqa 𝒜 h𝒜, _, isSolution_xorGame hsa hsq hT⟩
  have hc := key cstarModel.{u} (fun _ _ h => h) (fun _ _ h => h.1)
    (BI.gadgetCharStatement.{u} _ _).2.2
  refine ⟨key qaModel.{u} (fun _ _ h => h.1) (fun _ _ h => h) (gadgetCharFor_qa _ _),
    key faithfulTraceModel.{u} (fun _ _ h => h.1) (fun _ _ h => qaModel.faithfulTraceModel h)
      (BI.gadgetCharStatement.{u} _ _).2.1, ?_, hc⟩
  rw [GameData.hasGadgetCode_structCode_iff, trace_gadget_iff.1,
    ← GameData.hasGadgetCode_structCode_iff]
  exact hc

theorem re_hardness_of_tripleReduction (h : ∀ S : ℕ → Prop, REPred S → TripleReduction.{u} S) :
    (∀ orac : Bool,
      IsREHardOn StructCode.IsBinaryFive (HasGadgetCode qaModel.{u} orac) ∧
        IsREHardOn StructCode.IsBinaryFive (HasGadgetCode faithfulTraceModel.{u} orac) ∧
        IsREHardOn StructCode.IsBinaryFive (HasGadgetCode traceModel.{u} orac) ∧
        IsREHardOn StructCode.IsBinaryFive (HasGadgetCode cstarModel.{u} orac)) ∧
      (REPred (HasGadgetCode cstarModel.{u} true) ∧
        IsREHardOn StructCode.IsBinaryFive (HasGadgetCode cstarModel.{u} true)) ∧
      REPred (fun c => c.ArityAtMostTwo ∧ HasGadgetCode cstarModel.{u} false c) ∧
        IsREHardOn StructCode.IsBinaryFive
          (fun c => c.ArityAtMostTwo ∧ HasGadgetCode cstarModel.{u} false c) := by
  have hard : ∀ (orac : Bool) (S : ℕ → Prop), REPred S → ∃ f : ℕ → StructCode, Computable f ∧
      ∀ n, StructCode.IsBinaryFive (f n) ∧ (f n).ArityAtMostTwo ∧
        (HasGadgetCode qaModel.{u} orac (f n) ↔ S n) ∧
        (HasGadgetCode faithfulTraceModel.{u} orac (f n) ↔ S n) ∧
        (HasGadgetCode traceModel.{u} orac (f n) ↔ S n) ∧
        (HasGadgetCode cstarModel.{u} orac (f n) ↔ S n) := by
    intro orac S hS
    obtain ⟨F, hF, hFn⟩ := h S hS
    exact ⟨fun n => GameData.structCode (xorGame (F n).1 (F n).2),
      (GameData.primrec_structCode.comp (primrec_xorGame.comp hF)).to_comp, fun n =>
        ⟨GameData.structCode_isBinaryFive _, GameData.structCode_arityAtMostTwo _,
          hasGadgetCode_xorGame_iff (hFn n).1 (hFn n).2.1 (hFn n).2.2 orac⟩⟩
  have ub := upper_bounds.{u}
  refine ⟨fun orac => ⟨fun S hS => ?_, fun S hS => ?_, fun S hS => ?_, fun S hS => ?_⟩,
    ⟨ub.2.1, fun S hS => ?_⟩, ub.2.2, fun S hS => ?_⟩
  · obtain ⟨f, hf, hn⟩ := hard orac S hS
    exact ⟨f, hf, fun n => ⟨(hn n).1, (hn n).2.2.1.symm⟩⟩
  · obtain ⟨f, hf, hn⟩ := hard orac S hS
    exact ⟨f, hf, fun n => ⟨(hn n).1, (hn n).2.2.2.1.symm⟩⟩
  · obtain ⟨f, hf, hn⟩ := hard orac S hS
    exact ⟨f, hf, fun n => ⟨(hn n).1, (hn n).2.2.2.2.1.symm⟩⟩
  · obtain ⟨f, hf, hn⟩ := hard orac S hS
    exact ⟨f, hf, fun n => ⟨(hn n).1, (hn n).2.2.2.2.2.symm⟩⟩
  · obtain ⟨f, hf, hn⟩ := hard true S hS
    exact ⟨f, hf, fun n => ⟨(hn n).1, (hn n).2.2.2.2.2.symm⟩⟩
  · obtain ⟨f, hf, hn⟩ := hard false S hS
    exact ⟨f, hf, fun n => ⟨(hn n).1, ⟨fun h => ⟨(hn n).2.1, (hn n).2.2.2.2.2.mpr h⟩,
      fun h => (hn n).2.2.2.2.2.mp h.2⟩⟩⟩

end B0127.Groups
