module

public import B0058.Structure.Group

@[expose] public section

namespace B0058

open Function

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {m : ℕ} {hk : N.IsStep (m + 1)}

def squareMap (x x₁ x₂ w : X) (t : Fin 2 → Fin 2) : X :=
  if t 0 = 1 then (if t 1 = 1 then w else x₁) else (if t 1 = 1 then x₂ else x)

namespace StructureGroup

theorem eq_of_square {τ₁ τ₂ : N.StructureGroup m hk} {x w : X}
    (hH : arrow (α := Fin m) (fun _ : Fin 2 → Fin 2 => x) (squareMap x (τ₁.1 x) (τ₂.1 x) w)
      ∈ N.cubeOn (Fin m ⊕ Fin 2)) : w = τ₂.1 (τ₁.1 x) := by
  classical
  set x₁ := τ₁.1 x with hx₁
  set x₂ := τ₂.1 x with hx₂
  have hΨ : (fun u : Fin m ⊕ Unit → Fin 2 => if ∀ a, u (Sum.inl a) = 1 then x
      else if u (Sum.inr ()) = 1 then x₁ else x) ∈ N.cubeOn (Fin m ⊕ Unit) := by
    refine mem_of_rel (s := m) (by simp) (const_mem_cubeOn x) (fun u => ?_)
    split_ifs
    · exact Rel.refl _ _
    · exact (τ₁.rel_apply x).symm
    · exact Rel.refl _ _
  have hφ : IsDiscreteCubeMorphism (fun v : Fin m ⊕ Fin 2 → Fin 2 =>
      Sum.elim (fun a => v (Sum.inl a)) (fun _ : Unit => v (Sum.inr 0))) :=
    IsDiscreteCubeMorphism.of_forall fun i => by
      rcases i with a | u
      · exact Or.inr ⟨Sum.inl a, fun x => x, fun _ => rfl⟩
      · exact Or.inr ⟨Sum.inr 0, fun x => x, fun _ => rfl⟩
  have hG₁ : arrow (α := Fin m) (fun t : Fin 2 → Fin 2 => if t 0 = 1 then x₁ else x)
      (fun _ => x) ∈ N.cubeOn (Fin m ⊕ Fin 2) := by
    convert comp_mem_cubeOn hΨ hφ using 1
    funext v
    by_cases h1 : ∀ a, v (Sum.inl a) = 1
    · simp [arrow, h1]
    · simp [arrow, h1]
      exact ite_eq_ite_of_iff Iff.rfl
  have hG₂ := arrow_trans hG₁ hH
  have hψ : IsDiscreteCubeMorphism (fun v : Fin (m + 1) ⊕ Unit → Fin 2 =>
      Sum.elim (fun j : Fin m => v (Sum.inl j.castSucc))
        (fun t : Fin 2 => if t = 0 then v (Sum.inr ()) else v (Sum.inl (Fin.last m)))) :=
    IsDiscreteCubeMorphism.of_forall fun i => by
      rcases i with j | t
      · exact Or.inr ⟨Sum.inl j.castSucc, fun x => x, fun _ => rfl⟩
      · rcases fin_two_cases t with rfl | rfl
        · exact Or.inr ⟨Sum.inr (), fun x => x, fun _ => rfl⟩
        · exact Or.inr ⟨Sum.inl (Fin.last m), fun x => x, fun _ => rfl⟩
  have hpar : N.IsParallel (m + 1) x x₂ x₁ w := by
    unfold IsParallel
    convert comp_mem_cubeOn hG₂ hψ using 1
    funext v
    by_cases hA : ∀ j : Fin m, v (Sum.inl j.castSucc) = 1 <;>
      rcases fin_two_cases (v (Sum.inl (Fin.last m))) with h2 | h2 <;>
      rcases fin_two_cases (v (Sum.inr ())) with h3 | h3 <;>
      simp [arrow, pointArrow_unit, squareMap, Fin.forall_fin_succ', hA, h2, h3]
  have h' := τ₂.2 x x₁
  exact hpar.unique hk h'

theorem exists_square (τ₁ τ₂ : N.StructureGroup m hk) (x : X) :
    ∃ w, arrow (α := Fin m) (fun _ : Fin 2 → Fin 2 => x) (squareMap x (τ₁.1 x) (τ₂.1 x) w)
      ∈ N.cubeOn (Fin m ⊕ Fin 2) := by
  classical
  have hcorner : N.IsCorner (arrow (α := Fin m) (fun _ : Fin 2 → Fin 2 => x)
      (squareMap x (τ₁.1 x) (τ₂.1 x) x)) := by
    intro i
    rcases i with a | t
    · convert const_mem_cubeOn (N := N) (ι := Fin m ⊕ Fin 2) x using 1
      funext v
      have : ¬ ∀ b, Function.update v (Sum.inl a) 0 (Sum.inl b) = 1 := fun h' => by
        simpa using h' a
      rw [arrow_of_not this]
    · have key : ∀ y : X, N.Rel m x y → ∀ t' : Fin 2,
          (fun v : Fin m ⊕ Fin 2 → Fin 2 => if (∀ a, v (Sum.inl a) = 1) ∧ v (Sum.inr t') = 1
            then y else x) ∈ N.cubeOn (Fin m ⊕ Fin 2) := by
        intro y hy t'
        rw [rel_iff_of_card (α := Fin m ⊕ Unit) (by simp)] at hy
        have hφ : IsDiscreteCubeMorphism (fun v : Fin m ⊕ Fin 2 → Fin 2 =>
            Sum.elim (fun a => v (Sum.inl a)) (fun _ : Unit => v (Sum.inr t'))) :=
          IsDiscreteCubeMorphism.of_forall fun i => by
            rcases i with a | u
            · exact Or.inr ⟨Sum.inl a, fun x => x, fun _ => rfl⟩
            · exact Or.inr ⟨Sum.inr t', fun x => x, fun _ => rfl⟩
        convert comp_mem_cubeOn hy hφ using 1
        funext v
        simp only [Function.comp_apply, pointArrow]
        refine ite_eq_ite_of_iff ?_
        constructor
        · rintro ⟨h1, h2⟩ i
          rcases i with a | u
          · exact h1 a
          · exact h2
        · intro h
          exact ⟨fun a => h (Sum.inl a), h (Sum.inr ())⟩
      rcases fin_two_cases t with rfl | rfl
      · convert key (τ₂.1 x) (τ₂.rel_apply x) 1 using 1
        funext v
        by_cases h1 : ∀ a, v (Sum.inl a) = 1 <;>
          rcases fin_two_cases (v (Sum.inr 1)) with h2 | h2 <;>
          simp [arrow, squareMap, h1, h2]
      · convert key (τ₁.1 x) (τ₁.rel_apply x) 0 using 1
        funext v
        by_cases h1 : ∀ a, v (Sum.inl a) = 1 <;>
          rcases fin_two_cases (v (Sum.inr 0)) with h2 | h2 <;>
          simp [arrow, squareMap, h1, h2]
  obtain ⟨c, hc, hcl⟩ := exists_completion hcorner
  refine ⟨c 1, ?_⟩
  convert hc using 1
  funext v
  by_cases hv : v = 1
  · subst hv
    simp [arrow, squareMap]
  · rw [hcl v hv]
    have hv' : ¬ ((∀ a, v (Sum.inl a) = 1) ∧ v (Sum.inr 0) = 1 ∧ v (Sum.inr 1) = 1) := by
      rintro ⟨h1, h2, h3⟩
      apply hv
      funext i
      rcases i with a | t
      · exact h1 a
      · rcases fin_two_cases t with rfl | rfl
        · exact h2
        · exact h3
    simp only [arrow, squareMap]
    split_ifs <;> first
      | rfl
      | exact absurd ⟨by assumption, by assumption, by assumption⟩ hv'

theorem comm_apply (τ₁ τ₂ : N.StructureGroup m hk) (x : X) :
    τ₂.1 (τ₁.1 x) = τ₁.1 (τ₂.1 x) := by
  obtain ⟨w, hw⟩ := exists_square τ₁ τ₂ x
  have h1 := eq_of_square hw
  have hσ : IsDiscreteCubeMorphism (fun v : Fin m ⊕ Fin 2 → Fin 2 =>
      Sum.elim (fun a => v (Sum.inl a)) (fun t => v (Sum.inr (Fin.rev t)))) :=
    IsDiscreteCubeMorphism.of_forall fun i => by
      rcases i with a | t
      · exact Or.inr ⟨Sum.inl a, fun x => x, fun _ => rfl⟩
      · exact Or.inr ⟨Sum.inr (Fin.rev t), fun x => x, fun _ => rfl⟩
  have hw' : arrow (α := Fin m) (fun _ : Fin 2 → Fin 2 => x) (squareMap x (τ₂.1 x) (τ₁.1 x) w)
      ∈ N.cubeOn (Fin m ⊕ Fin 2) := by
    convert comp_mem_cubeOn hw hσ using 1
    funext v
    by_cases h1 : ∀ a, v (Sum.inl a) = 1 <;>
      rcases fin_two_cases (v (Sum.inr 0)) with h2 | h2 <;>
      rcases fin_two_cases (v (Sum.inr 1)) with h3 | h3 <;>
      simp [arrow, squareMap, h1, h2, h3]
  have h2 := eq_of_square hw'
  rw [← h1, ← h2]

instance : Add (N.StructureGroup m hk) :=
  ⟨fun τ τ' => ⟨τ.1 ∘ τ'.1, isTranslation_comp τ τ'⟩⟩

instance : Zero (N.StructureGroup m hk) :=
  ⟨⟨fun x => x, isTranslation_id⟩⟩

noncomputable instance : Neg (N.StructureGroup m hk) :=
  ⟨fun τ => ⟨surjInv τ.surjective_apply, isTranslation_surjInv τ⟩⟩

theorem apply_neg_apply (τ : N.StructureGroup m hk) (x : X) : τ.1 ((-τ).1 x) = x :=
  surjInv_eq τ.surjective_apply x

theorem neg_apply_apply (τ : N.StructureGroup m hk) (x : X) : (-τ).1 (τ.1 x) = x :=
  τ.injective_apply (apply_neg_apply τ (τ.1 x))

noncomputable instance : AddCommGroup (N.StructureGroup m hk) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  neg_add_cancel τ := ext fun x => neg_apply_apply τ x
  add_comm τ τ' := ext fun x => (comm_apply τ' τ x)
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : AddAction (N.StructureGroup m hk) X where
  vadd τ x := τ.1 x
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

theorem rel_vadd (τ : N.StructureGroup m hk) (x : X) : N.Rel m x (τ +ᵥ x) :=
  τ.rel_apply x

theorem eq_of_vadd_eq {τ τ' : N.StructureGroup m hk} {x : X} (h : τ +ᵥ x = τ' +ᵥ x) : τ = τ' :=
  eq_of_apply_eq h

theorem exists_vadd_eq {x y : X} (h : N.Rel m x y) : ∃ τ : N.StructureGroup m hk, τ +ᵥ x = y :=
  exists_eq h

end StructureGroup

open Classical in
variable (hk) in
noncomputable def difference (x y : X) : N.StructureGroup m hk :=
  if h : N.Rel m x y then Classical.choose (StructureGroup.exists_vadd_eq (hk := hk) h) else 0

theorem difference_vadd {x y : X} (h : N.Rel m x y) : difference hk x y +ᵥ x = y := by
  unfold difference
  rw [dite_eq_left h]
  exact Classical.choose_spec (StructureGroup.exists_vadd_eq (hk := hk) h)

theorem difference_eq {x y : X} {τ : N.StructureGroup m hk} (h : τ +ᵥ x = y) :
    difference hk x y = τ :=
  StructureGroup.eq_of_vadd_eq ((difference_vadd (h ▸ StructureGroup.rel_vadd τ x)).trans h.symm)

end Nilspace

end B0058
