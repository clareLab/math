module

public import B0058.Nilspace.Basic

@[expose] public section

namespace B0058

open Function Finset

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_cube_of_downward_closed (H : Finset ι → Prop)
    (hH : ∀ S T, T ⊆ S → H S → H T) (f : (ι → Fin 2) → X)
    (hf : ∀ T, H T → f ∘ faceProj T ∈ N.cubeOn ι) :
    ∃ c ∈ N.cubeOn ι, ∀ v, H (support v) → c v = f v := by
  classical
  suffices key : ∀ m (H : Finset ι → Prop), (univ.filter fun T => ¬ H T).card = m →
      (∀ S T, T ⊆ S → H S → H T) → ∀ f : (ι → Fin 2) → X,
      (∀ T, H T → f ∘ faceProj T ∈ N.cubeOn ι) →
      ∃ c ∈ N.cubeOn ι, ∀ v, H (support v) → c v = f v from key _ H rfl hH f hf
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih => ?_
  intro H hm hH f hf
  by_cases hall : ∀ T, H T
  · refine ⟨f, ?_, fun _ _ => rfl⟩
    have := hf univ (hall univ)
    simpa [Function.comp_def, faceProj_univ] using this
  simp only [not_forall] at hall
  have hex : ∃ n, ∃ T : Finset ι, ¬ H T ∧ T.card = n := ⟨_, hall.choose, hall.choose_spec, rfl⟩
  obtain ⟨T₀, hT₀, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ S : Finset ι, S ⊂ T₀ → H S := by
    intro S hS
    by_contra hS'
    have h1 := Nat.find_min' hex ⟨S, hS', rfl⟩
    have h2 := Finset.card_lt_card hS
    omega
  have hcorner : N.IsCorner (fun w : T₀ → Fin 2 => f (faceMap T₀ 0 w)) := by
    intro j
    have hsub : T₀.erase j ⊂ T₀ := Finset.erase_ssubset j.2
    have h := comp_mem_cubeOn (hf _ (hmin _ hsub)) (IsDiscreteCubeMorphism.faceMap T₀ 0)
    convert h using 1
    funext w
    simp only [Function.comp_apply]
    congr 1
    funext i
    by_cases hi : i ∈ T₀
    · by_cases hij : i = j
      · subst hij
        simp [faceMap, faceProj]
      · have hij' : (⟨i, hi⟩ : T₀) ≠ j := fun h => hij (congrArg Subtype.val h)
        simp [faceMap, faceProj, hi, hij, Function.update_of_ne hij']
    · simp [faceMap, faceProj, hi]
  obtain ⟨d, hd, hdl⟩ := exists_completion hcorner
  set f' := Function.update f (faceMap T₀ 0 1) (d 1) with hf'
  have hproj : ∀ T, H T → f' ∘ faceProj T = f ∘ faceProj T := by
    intro T hT
    funext v
    simp only [Function.comp_apply, hf']
    rw [Function.update_of_ne]
    intro h
    apply hT₀
    refine hH T T₀ (fun i hi => ?_) hT
    have := congrFun h i
    by_contra hiT
    simp [faceProj, faceMap, hi, hiT] at this
  have hT₀cube : f' ∘ faceProj T₀ ∈ N.cubeOn ι := by
    have h := comp_mem_cubeOn hd (IsDiscreteCubeMorphism.reindex (Subtype.val : T₀ → ι))
    convert h using 1
    funext v
    show f' (faceProj T₀ v) = d (fun j : T₀ => v j)
    rw [hf', faceProj_eq_faceMap]
    by_cases hv : (fun j : T₀ => v j) = 1
    · rw [hv, Function.update_self]
    · rw [Function.update_of_ne (fun h => hv (faceMap_injective T₀ 0 h)), hdl _ hv]
  set H' : Finset ι → Prop := fun S => H S ∨ S = T₀ with hH'
  have hcard' : (univ.filter fun T => ¬ H' T).card < m := by
    have hsub : (univ.filter fun T => ¬ H' T) = (univ.filter fun T => ¬ H T).erase T₀ := by
      ext S
      simp only [hH', mem_filter, mem_univ, true_and, mem_erase, not_or]
      tauto
    rw [hsub, Finset.card_erase_of_mem (by simpa using hT₀), hm]
    have : 0 < m := by
      rw [← hm]
      exact Finset.card_pos.2 ⟨T₀, by simpa using hT₀⟩
    omega
  have hH'' : ∀ S T, T ⊆ S → H' S → H' T := by
    rintro S T hTS (hS | hS)
    · exact Or.inl (hH S T hTS hS)
    · rw [hS] at hTS
      by_cases hT : T = T₀
      · exact Or.inr hT
      · exact Or.inl (hmin T (Finset.ssubset_iff_subset_ne.2 ⟨hTS, hT⟩))
  have hf'' : ∀ T, H' T → f' ∘ faceProj T ∈ N.cubeOn ι := by
    rintro T (hT | hT)
    · rw [hproj T hT]
      exact hf T hT
    · rw [hT]
      exact hT₀cube
  obtain ⟨c, hc, hcf⟩ := ih _ (by convert hcard') H' rfl hH'' f' hf''
  refine ⟨c, hc, fun v hv => ?_⟩
  rw [hcf v (Or.inl hv), hf', Function.update_of_ne]
  rintro rfl
  rw [support_faceMap_one] at hv
  exact hT₀ hv

end Nilspace

end B0058
