module

public import B0023.Lower

@[expose] public section

namespace B0023
open Finset Statements

variable {I X Z H : Type} [Fintype I] {k : ℕ}

theorem of_scheme [Fintype H] (C : Scheme I H k) (test : Z → H → Prop) :
    Nonempty (Compression I test k) := by
  classical
  let excluded (s : Sample I Z) (i : I) := univ.filter fun x => ∃ z ∈ s i, ¬ test z x
  have possible {s : Sample I Z} (h : ∃ a, Agrees test s a) : Possible (excluded s) := by
    obtain ⟨a, yes⟩ := h
    intro i
    refine ⟨a i, fun e => ?_⟩
    obtain ⟨z, hz, no⟩ := (mem_filter.mp e).2
    exact no (yes i z hz)
  let pick (s : Sample I Z) (i : I) (x : H) : Finset Z :=
    if e : ∃ z ∈ s i, ¬ test z x then {e.choose} else ∅
  let keepSet (s : Sample I Z) (i : I) := (C.keep (excluded s) i).biUnion (pick s i)
  refine ⟨⟨keepSet, fun s => C.answer (excluded s), ?_, ?_, ?_, ?_⟩⟩
  · intro s _ i z hz
    obtain ⟨x, _, hit⟩ := mem_biUnion.mp hz
    unfold pick at hit
    split at hit
    · rename_i e
      exact (mem_singleton.mp hit).symm ▸ e.choose_spec.1
    contradiction
  · intro s h i z hz
    by_contra no
    exact C.spec.correct _ (possible h) i (mem_filter.mpr ⟨mem_univ _, z, hz, no⟩)
  · intro s t h kept sub
    apply C.spec.stays _ _ (possible h)
    · intro i x hx
      have e : ∃ z ∈ s i, ¬ test z x :=
        (mem_filter.mp (C.spec.subset _ (possible h) i hx)).2
      have hit : e.choose ∈ keepSet s i :=
        mem_biUnion.mpr ⟨x, hx, by simp [pick, dite_eq_left e]⟩
      exact mem_filter.mpr ⟨mem_univ _, _, kept i hit, e.choose_spec.2⟩
    · intro i x hx
      obtain ⟨z, hz, no⟩ := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, z, sub i hz, no⟩
  · intro s h
    refine le_trans ?_ (C.bound _ (possible h))
    apply sum_le_sum
    intro i _
    have hcard (x) (_ : x ∈ C.keep (excluded s) i) : (pick s i x).card ≤ 1 := by
      unfold pick
      split <;> simp
    simpa only [Nat.mul_one] using card_biUnion_le_card_mul _ _ 1 hcard

variable [DecidableEq X] [Nonempty X] [DecidableEq Z] {e : X → Z} {test : Z → H → Prop}

theorem of_hollowStar (hstar : HollowStar test e) (C : Compression I test k) :
    Nonempty (Scheme I X k) := by
  classical
  choose miss fails using hstar.not_realizable
  have inj : Function.Injective e := by
    intro x y eq
    by_contra ne
    obtain ⟨a, yes⟩ := hstar.realizable_erase x
    have same : miss a = x := by_contradiction fun h => fails a (yes _ h)
    have no := fails a
    rw [same, eq] at no
    exact no (yes _ (Ne.symm ne))
  let sample (s : Sample I X) : Sample I Z := fun i => (s i).image e
  have realizable {s : Sample I X} (h : Possible s) : ∃ a, Agrees test (sample s) a := by
    choose absent absent_ok using h
    choose a yes using fun i => hstar.realizable_erase (absent i)
    refine ⟨a, fun i z hz => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact yes _ _ (fun eq => absent_ok i (eq ▸ hx))
  let keep (s : Sample I X) (i : I) := (C.keep (sample s) i).image (Function.invFun e)
  refine ⟨⟨keep, fun s i => miss (C.out (sample s) i), ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro s h i x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (C.subset _ (realizable h) i hz)
    rwa [Function.leftInverse_invFun inj a]
  · intro s h i hit
    exact fails _ (C.correct _ (realizable h) i _ (mem_image_of_mem e hit))
  · intro s t h kept sub
    have same : C.out (sample s) = C.out (sample t) := by
      refine C.stays _ _ (realizable h) ?_ (fun i => image_mono e (sub i))
      intro i z hz
      obtain ⟨x, _, rfl⟩ := mem_image.mp (C.subset _ (realizable h) i hz)
      have found := kept i (mem_image_of_mem (Function.invFun e) hz)
      rw [Function.leftInverse_invFun inj x] at found
      exact mem_image_of_mem e found
    rw [same]
  · intro s h
    exact (sum_le_sum (fun i _ => card_image_le (s := C.keep (sample s) i)
      (f := Function.invFun e))).trans (C.bound _ (realizable h))

end B0023
