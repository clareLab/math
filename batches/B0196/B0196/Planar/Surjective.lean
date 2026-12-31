module

public import B0196.Planar.Coordinates

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

namespace Planar

noncomputable section

variable {G : Letter → Type*} [∀ s, Group (G s)]

theorem coordinateHom_mem_range (k : ℕ) (a : G .y) : coordinateHom G k a ∈ (wreathHom G).range :=
  ⟨_, wreathHom_single k a⟩

theorem shiftLoop_mem_range : shiftLoop G ∈ (wreathHom G).range :=
  ⟨_, wreathHom_shift⟩

theorem yLabel_eq_one {n : ℕ} (F : ℕ → G .y) (hF : ∀ j, 1 ≤ j → j ≤ n → F j = 1)
    (i : Fin (word n).length) : yLabel G ((word n).get i) (F i) = 1 := by
  have hw := get_word n i
  generalize (word n).get i = s at hw ⊢
  cases s with
  | x => rfl
  | y =>
    obtain ⟨h1, h2⟩ := bounds_of_wordLetter hw.symm
    exact hF i h1 h2
  | z => rfl

theorem labelLoop_eq_one {n : ℕ} (F : ℕ → G .y) (hF : ∀ j, 1 ≤ j → j ≤ n → F j = 1) :
    labelLoop G n F = 1 := by
  have h : labelling n F = 1 := funext (yLabel_eq_one F hF)
  rw [labelLoop_apply, h]
  exact loop_identity n

theorem labelLoop_mem_range (n : ℕ) (F : ℕ → G .y) : labelLoop G n F ∈ (wreathHom G).range := by
  have key : ∀ T : Finset ℕ, (∀ j ∈ T, 1 ≤ j ∧ j ≤ n) →
      labelLoop G n (fun j => if j ∈ T then F j else 1) ∈ (wreathHom G).range := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [labelLoop_eq_one _ (fun j _ _ => by simp)]
      exact one_mem _
    | @insert t T ht ih =>
      intro hT
      have e : (fun j => if j ∈ insert t T then F j else 1) =
          Pi.mulSingle t (F t) * (fun j => if j ∈ T then F j else 1) := by
        funext j
        by_cases hj : j = t
        · subst hj
          simp [ht]
        · simp [hj]
      obtain ⟨h1, h2⟩ := hT t (Finset.mem_insert_self t T)
      rw [e, map_mul, labelLoop_mulSingle h1 h2]
      exact mul_mem (coordinateHom_mem_range _ _)
        (ih (fun j hj => hT j (Finset.mem_insert_of_mem hj)))
  let F₁ : ℕ → G .y := fun j => if j ∈ Finset.Icc 1 n then F j else 1
  have h₁ := key (Finset.Icc 1 n) (fun j hj => Finset.mem_Icc.mp hj)
  have h₂ : labelLoop G n (F₁⁻¹ * F) = 1 := by
    refine labelLoop_eq_one _ (fun j hj1 hj2 => ?_)
    simp [F₁, Finset.mem_Icc, hj1, hj2]
  have e : F = F₁ * (F₁⁻¹ * F) := by rw [mul_inv_cancel_left]
  rw [e, map_mul, h₂, mul_one]
  exact h₁

def yValue : (s : Letter) → G s → G .y
  | .x => fun _ => 1
  | .y => id
  | .z => fun _ => 1

theorem yLabel_yValue [Subsingleton (G .x)] [Subsingleton (G .z)] :
    ∀ (s : Letter) (g : G s), yLabel G s (yValue s g) = g
  | .x, _ => Subsingleton.elim _ _
  | .y, _ => rfl
  | .z, _ => Subsingleton.elim _ _

theorem exists_labelling [Subsingleton (G .x)] [Subsingleton (G .z)] (n : ℕ)
    (l : ∀ i : Fin (word n).length, G ((word n).get i)) : ∃ F, labelling n F = l := by
  let F : ℕ → G .y := fun j =>
    if h : j < (word n).length then yValue _ (l ⟨j, h⟩) else 1
  refine ⟨F, funext fun i => ?_⟩
  have hF : F i = yValue ((word n).get i) (l i) := dite_eq_left i.isLt
  change yLabel G ((word n).get i) (F i) = l i
  rw [hF, yLabel_yValue]

theorem loop_recast_mem_range [Subsingleton (G .x)] [Subsingleton (G .z)] :
    ∀ {a c : List Letter} (Δ : Diagram wreathLetterPresentation G a c), Δ.Readable .planar →
      ∀ (n : ℕ) (h : a = word n), ∃ (m : ℕ) (h' : c = word m),
        loop (recast Δ h h') ∈ (wreathHom G).range := by
  intro a c Δ hΔ
  induction hΔ with
  | permutation Δ σ hp hg =>
    intro n h
    subst h
    obtain ⟨hb, l, hl⟩ := straight_isomorphic Δ σ hp hg
    subst hb
    refine ⟨n, rfl, ?_⟩
    rw [recast_rfl, ← loop_equivalent hl.equivalent, recast_rfl]
    obtain ⟨F, rfl⟩ := exists_labelling n l
    exact labelLoop_mem_range n F
  | elementary Δ he =>
    intro n h
    obtain ⟨p, s, r, rfl, rfl, hc, hr, hl, hedge⟩ := he
    have hiso := elementary_isomorphic p s r Δ hc hr hl hedge
    rcases step_cases h with ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨m, rfl, rfl, rfl, rfl⟩
    · refine ⟨n + 1, leftStep_target n, ?_⟩
      have e : loop (recast Δ h (leftStep_target n)) = loop (leftStep G n) :=
        (loop_equivalent (Equivalent.recast hiso.equivalent h (leftStep_target n))).symm
      rw [e, loop_leftStep]
      exact one_mem _
    · refine ⟨m, leftStepInv_target m, ?_⟩
      have e : loop (recast Δ h (leftStepInv_target m)) = loop (leftStepInv G m) :=
        (loop_equivalent (Equivalent.recast hiso.equivalent h (leftStepInv_target m))).symm
      rw [e, loop_leftStepInv]
      exact one_mem _
    · refine ⟨n + 1, rightStep_target n, ?_⟩
      have e : loop (recast Δ h (rightStep_target n)) = loop (rightStep G n) :=
        (loop_equivalent (Equivalent.recast hiso.equivalent h (rightStep_target n))).symm
      rw [e, loop_rightStep_eq]
      exact inv_mem shiftLoop_mem_range
    · refine ⟨m, rightStepInv_target m, ?_⟩
      have e : loop (recast Δ h (rightStepInv_target m)) = loop (rightStepInv G m) :=
        (loop_equivalent (Equivalent.recast hiso.equivalent h (rightStepInv_target m))).symm
      rw [e, loop_rightStepInv, loop_rightStep_eq, inv_inv]
      exact shiftLoop_mem_range
  | composite Δ₁ Δ₂ Δ _ _ hc ih₁ ih₂ =>
    intro n h
    obtain ⟨m', h', hm'⟩ := ih₁ n h
    obtain ⟨m, h'', hm⟩ := ih₂ m' h'
    refine ⟨m, h'', ?_⟩
    have e : loop (recast Δ h h'') = loop (recast Δ₁ h h') * loop (recast Δ₂ h' h'') := by
      rw [← loop_comp, recast_comp]
      exact loop_equivalent (Equivalent.recast hc.equivalent.symm h h'')
    rw [e]
    exact mul_mem hm' hm

theorem range_wreathHom [Subsingleton (G .x)] [Subsingleton (G .z)] :
    (wreathHom G).range = pictureProduct wreathLetterPresentation G .planar (word 0) := by
  apply le_antisymm
  · rw [MonoidHom.range_eq_map, ← restrictedWreath.closure_single_shift, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨g, hg | hg, rfl⟩
    · obtain ⟨a, rfl⟩ := hg
      rw [wreathHom_single_one, coordinateHom_apply, labelLoop_apply]
      exact loop_mem (readable_straight _ _ _)
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      rw [wreathHom_shift]
      exact loop_mem (readable_rightStepInv 0)
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨Λ, hΛ, rfl⟩
    obtain ⟨m, h', hm⟩ := loop_recast_mem_range Λ hΛ 0 rfl
    have hm0 : m = 0 := by
      have := congrArg List.length h'
      rw [length_word, length_word] at this
      omega
    subst hm0
    have e : loop (recast Λ rfl h') = PresentedGroup.of Λ := loop_zero Λ
    rw [e] at hm
    exact hm

end

end Planar

end B0196
