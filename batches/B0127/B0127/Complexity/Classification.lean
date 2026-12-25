module

public import B0060.Separation.Direct
public import B0127.Complexity.FinDimUpper
public import B0127.Complexity.UpperBounds
public import B0127.Groups.REHardness
public import Mathlib.Computability.Halting

@[expose] public section

namespace B0127

open B0060 B0060.Statements Statements

universe u

theorem rePred_comp {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop} {f : α → β}
    (hp : REPred p) (hf : Computable f) : REPred fun a => p (f a) := by
  have h : Partrec fun b => Part.assert (p b) fun _ => Part.some () := hp
  exact h.comp hf

theorem not_forall_isCoRE_rePred : ¬ ∀ S : ℕ → Prop, IsCoRE S → REPred S := by
  intro h
  have hS : IsCoRE fun n =>
      ¬ (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom :=
    (rePred_comp (ComputablePred.halting_problem_re 0) (Computable.ofNat _)).of_eq
      fun _ => not_not.symm
  refine ComputablePred.halting_problem_not_re 0 ((rePred_comp (h _ hS) Computable.encode).of_eq
    fun c => ?_)
  simp only [Denumerable.ofNat_encode]

theorem not_forall_rePred_isCoRE : ¬ ∀ S : ℕ → Prop, REPred S → IsCoRE S := by
  intro h
  have hS : REPred fun n => (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom :=
    rePred_comp (p := fun c : Nat.Partrec.Code => (c.eval 0).Dom)
      (ComputablePred.halting_problem_re 0) (Computable.ofNat _)
  refine ComputablePred.halting_problem_not_re 0 ((rePred_comp (h _ hS) Computable.encode).of_eq
    fun c => ?_)
  simp only [Denumerable.ofNat_encode]

theorem not_isCoREHardOn_of_rePred {P : StructCode → Prop} (hP : REPred P)
    (C : StructCode → Prop) : ¬ IsCoREHardOn C P := fun h =>
  not_forall_isCoRE_rePred fun S hS => by
    obtain ⟨f, hf, hfS⟩ := h S hS
    exact (rePred_comp hP hf).of_eq fun n => (hfS n).2.symm

theorem not_isREHardOn_of_isCoRE {P : StructCode → Prop} (hP : IsCoRE P)
    (C : StructCode → Prop) : ¬ IsREHardOn C P := fun h =>
  not_forall_rePred_isCoRE fun S hS => by
    obtain ⟨f, hf, hfS⟩ := h S hS
    exact (rePred_comp hP hf).of_eq fun n => not_congr (hfS n).2.symm

theorem gadget_complexity : Statements.GadgetComplexity.{u} := by
  have htr : ∀ orac, HasGadgetCode traceModel.{u} orac = HasGadgetCode cstarModel.{u} orac :=
    fun _ => funext fun _ => propext trace_gadget_iff.1
  obtain ⟨hup, hre, hre'⟩ := upper_bounds.{u}
  obtain ⟨hhard, -, -, hhard'⟩ := re_hardness.{u}
  have hfin := fin_dim_complexity.{u}
  refine ⟨fun orac => ⟨⟨(hfin orac).1,
      fun h => not_isCoREHardOn_of_rePred h _ (hfin orac).2.1, (hfin orac).2.1,
      fun C => not_isREHardOn_of_isCoRE (hfin orac).1 C⟩,
    ⟨(hup orac).2.2.2, (hfin orac).2.2, (hhard orac).1,
      fun h => not_isCoREHardOn_of_rePred h _ (hfin orac).2.2,
      fun h => not_isREHardOn_of_isCoRE h _ (hhard orac).1⟩, ?_⟩, ?_⟩
  · rintro Q (rfl | rfl | rfl)
    exacts [⟨(hup orac).1, (hhard orac).2.1,
        fun h => not_isREHardOn_of_isCoRE h _ (hhard orac).2.1⟩,
      ⟨(hup orac).2.1, (hhard orac).2.2.1,
        fun h => not_isREHardOn_of_isCoRE h _ (hhard orac).2.2.1⟩,
      ⟨(hup orac).2.2.1, (hhard orac).2.2.2,
        fun h => not_isREHardOn_of_isCoRE h _ (hhard orac).2.2.2⟩]
  · have key : ∀ P : StructCode → Prop, P = HasGadgetCode cstarModel.{u} true ∨
        P = (fun c => c.ArityAtMostTwo ∧ HasGadgetCode cstarModel.{u} false c) →
        REPred P ∧ ¬ IsCoRE P ∧ IsREHardOn StructCode.IsBinaryFive P ∧
          ∀ C, ¬ IsCoREHardOn C P := by
      rintro P (rfl | rfl)
      · exact ⟨hre, fun h => not_isREHardOn_of_isCoRE h _ (hhard true).2.2.2, (hhard true).2.2.2,
          fun C => not_isCoREHardOn_of_rePred hre C⟩
      · exact ⟨hre', fun h => not_isREHardOn_of_isCoRE h _ hhard', hhard',
          fun C => not_isCoREHardOn_of_rePred hre' C⟩
    rintro Q (rfl | rfl) P hP
    · simp only [htr] at hP
      exact key P hP
    · exact key P hP

end B0127
