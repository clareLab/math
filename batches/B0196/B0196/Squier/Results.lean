module

public import B0196.Squier.Bijective
public import B0196.Iterated.DiagramGroups
public import B0196.Planar.Results

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements CategoryTheory
open Identification (Block blockWord word baseBlock Rigid)

universe u v

noncomputable section

namespace Squier

theorem empty_straight {α : Type*} {G : α → Type*} [∀ s, Group (G s)] (a : List α)
    (p : pictureProduct (emptyPresentation α) G .planar a) :
    ∃ l, straightHom (emptyPresentation α) G a .planar l = p := by
  obtain ⟨f, rfl⟩ := comparison_surjective (G := G) (fun r => PEmpty.elim r) a p
  obtain ⟨-, l, hl⟩ := empty_hom_eq f
  have e := eq_of_heq hl
  subst e
  exact ⟨l, Subtype.ext (comparisonHom_loopHom _ l).symm⟩

theorem letter_rigid : Rigid (emptyPresentation Letter) Letter.x Letter.z [Letter.y] := by
  have hb : ∀ C : Block (emptyPresentation Letter) [Letter.y], C.1 = [Letter.y] :=
    fun C => reachable_empty C.2
  refine ⟨fun r => PEmpty.elim r, by simp, by simp, by simp, by simp, fun r => PEmpty.elim r,
    fun r => PEmpty.elim r, fun B r => r.1.elim, fun B s h => ?_, fun B s h => ?_⟩
  · cases B with
    | nil => simp [blockWord] at h
    | cons C M => exact ⟨C, M, rfl, hb C⟩
  · rcases List.eq_nil_or_concat B with rfl | ⟨L, C, rfl⟩
    · simp [blockWord] at h
    · exact ⟨L, C, by simp [List.concat_eq_append], hb C⟩

variable (A : Type v) [Group A]

def letterInterpretation :
    Diagram.Interpretation (emptyPresentation Letter) (letterGroups A)
      (Planar.Sequences (letterGroups A)) where
  table r := PEmpty.elim r
  action s := match s with
    | .x => 1
    | .y => Planar.valueAction (letterGroups A)
    | .z => 1

def letterSequences : Planar.Sequences (letterGroups A) ≃
    (ℕ → (Fin [Letter.y].length → Planar.Sequences (letterGroups A))) :=
  (Planar.sequenceEquiv (letterGroups A)).trans
    (Equiv.arrowCongr (Equiv.refl ℕ) (Equiv.funUnique (Fin 1) _).symm)

theorem letterInterpretation_injective :
    Function.Injective (((letterInterpretation A).diagramAction [Letter.y]).comp
      (pictureProduct (emptyPresentation Letter) (letterGroups A) .planar [Letter.y]).subtype) := by
  intro p q hpq
  obtain ⟨l, rfl⟩ := empty_straight [Letter.y] p
  obtain ⟨l', rfl⟩ := empty_straight [Letter.y] q
  have h1 : ((letterInterpretation A).evaluate (straight (letterGroups A)
      (emptyPresentation Letter) [Letter.y] l)).symm =
      ((letterInterpretation A).evaluate (straight (letterGroups A)
        (emptyPresentation Letter) [Letter.y] l')).symm := by
    rw [← Diagram.Interpretation.diagramAction_of, ← Diagram.Interpretation.diagramAction_of]
    exact hpq
  have h2 : (Planar.valueAction (letterGroups A) (l ⟨0, by simp⟩)).symm =
      (Planar.valueAction (letterGroups A) (l' ⟨0, by simp⟩)).symm := by
    refine Equiv.ext fun t => ?_
    have k := congrArg (fun σ => σ.symm (fun _ => t) ⟨0, by simp⟩) h1
    simp only [Equiv.symm_symm] at k
    rw [(letterInterpretation A).evaluate_straight l (fun _ => t) ⟨0, by simp⟩,
      (letterInterpretation A).evaluate_straight l' (fun _ => t) ⟨0, by simp⟩] at k
    exact k
  have h3 : l = l' := by
    funext i
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by simpa using hi
    exact Planar.valueAction_injective (by simpa using congrArg Equiv.symm h2)
  rw [h3]

theorem letter_wreathHom_injective :
    Function.Injective (Identification.wreathHom (x := Letter.x) (z := Letter.z)
      (Q := emptyPresentation Letter) (v := [Letter.y]) (G := letterGroups A)
      (fun r => PEmpty.elim r)) := by
  refine Identification.wreathHom_injective Letter.x Letter.z (letterSequences A)
    (letterInterpretation A) _ (letterInterpretation_injective A)
    (x₀ := fun _ _ => none) (x₁ := fun _ _ => some 1) ?_
  intro h
  have := congrFun (congrFun h ⟨0, by simp⟩) 0
  simp at this

theorem letter_comparison_bijective :
    Function.Bijective (comparison (G := letterGroups A)
      (Identification.nonempty_sides (emptyPresentation Letter) Letter.x Letter.z [Letter.y]
        letter_rigid.nonempty_sides) ([Letter.x] ++ [Letter.z])) :=
  comparison_bijective letter_rigid (comparison_bijective_empty [Letter.y])
    (letter_wreathHom_injective A)

theorem iterated_comparison_bijective : ∀ n : ℕ,
    Function.Bijective (comparison (G := fun _ => PUnit.{1}) (iteratedPresentation_nonempty n)
      (iteratedWord n))
  | 0 => comparison_bijective_empty [IteratedLetter.y]
  | n + 1 => by
    obtain ⟨M, hM⟩ := iterated_faithful n
    have hpos := iteratedWord_length_pos n
    have hx : (fun _ _ => false : Fin (iteratedWord n).length → ℕ → Bool) ≠ fun _ _ => true := by
      intro h
      have := congrFun (congrFun h ⟨0, hpos⟩) 0
      simp at this
    exact comparison_bijective (iterated_rigid n) (iterated_comparison_bijective n)
      (Identification.wreathHom_injective (IteratedLetter.x (n + 1)) (IteratedLetter.z (n + 1))
        (sequenceSplit _ hpos) M (iterated_rigid n).nonempty_sides hM hx)

end Squier

theorem squier_groupoid_comparison : SquierGroupoidComparison.{u, v} := by
  refine ⟨fun α P G _ w hP => ?_, fun A _ c hc => ?_, fun A _ => ?_, fun n _ c hc => ?_,
    fun n _ => ?_⟩
  · obtain ⟨c, hc, hs⟩ := Squier.exists_comparison (G := G) hP w
    exact ⟨c, hc, hs, fun c' hc' => Squier.comparison_unique hc' hc⟩
  · have e := Squier.comparison_unique hc (Squier.isSquierComparison (G := letterGroups A)
      (Identification.nonempty_sides (emptyPresentation Letter) Letter.x Letter.z [Letter.y]
        Squier.letter_rigid.nonempty_sides) [Letter.x, Letter.z])
    rw [e]
    exact Squier.letter_comparison_bijective A
  · exact ⟨(MulEquiv.ofBijective _ (Squier.letter_comparison_bijective A)).trans
      (letterGroupsEquiv A)⟩
  · have e := Squier.comparison_unique hc (Squier.isSquierComparison (G := fun _ => PUnit.{1})
      (iteratedPresentation_nonempty n) (iteratedWord n))
    rw [e]
    exact Squier.iterated_comparison_bijective n
  · exact ⟨(MulEquiv.ofBijective _ (Squier.iterated_comparison_bijective n)).trans
      (iterated_equiv n).some⟩

end

end B0196
