module

public import B0075.Nilspace.Tricube

@[expose] public section

namespace B0075

open Function

theorem tricubeCoord_eq_two_iff (e x : Fin 2) : tricubeCoord e x = 2 ↔ e = 1 ∧ x = 1 := by
  rcases fin_two_cases e with rfl | rfl <;> rcases fin_two_cases x with rfl | rfl <;> simp

theorem not_tricubeCoord_eq_zero_iff (e x : Fin 2) :
    ¬ tricubeCoord e x = 0 ↔ (if e = 1 then 1 else x) = 1 := by
  rcases fin_two_cases e with rfl | rfl <;> rcases fin_two_cases x with rfl | rfl <;> simp

theorem tricubeCoord_self_eq_two_iff (x : Fin 2) : tricubeCoord x x = 2 ↔ x = 1 := by
  rcases fin_two_cases x with rfl | rfl <;> simp

theorem not_tricubeCoord_self_eq_zero_iff (x : Fin 2) : ¬ tricubeCoord x x = 0 ↔ x = 1 := by
  rcases fin_two_cases x with rfl | rfl <;> simp

theorem tricubeCoord_self_ne_one (x : Fin 2) : ¬ tricubeCoord x x = 1 := by
  rcases fin_two_cases x with rfl | rfl <;> simp

theorem tricubeCoord_one_eq_one_iff (x : Fin 2) : tricubeCoord 1 x = 1 ↔ x = 0 := by
  rcases fin_two_cases x with rfl | rfl <;> simp

theorem tricubeCoord_one_ne_zero (x : Fin 2) : ¬ tricubeCoord 1 x = 0 := by
  rcases fin_two_cases x with rfl | rfl <;> simp

theorem ite_tricubeCoord_zero (x : Fin 2) :
    (if tricubeCoord 0 x = 0 then 0 else 1 : Fin 2) = x := by
  rcases fin_two_cases x with rfl | rfl <;> simp

theorem ite_tricubeCoord_self (x : Fin 2) :
    (if tricubeCoord x x = 0 then 0 else 1 : Fin 2) = x := by
  rcases fin_two_cases x with rfl | rfl <;> simp

theorem ite_eq_zero_self (x : Fin 2) : (if x = 0 then 0 else 1 : Fin 2) = x := by
  rcases fin_two_cases x with rfl | rfl <;> simp

theorem IsCubeMorphism.sumElim {α β : Type*} [Fintype α] [Fintype β]
    (g : α → Fin 2 → Fin 2) :
    IsCubeMorphism (fun v : α ⊕ β → Fin 2 =>
      Sum.elim (fun a => g a (v (Sum.inl a))) (fun b => v (Sum.inr b))) := by
  refine IsCubeMorphism.of_forall fun i => ?_
  rcases i with a | b
  · exact Or.inr ⟨Sum.inl a, g a, fun _ => rfl⟩
  · exact Or.inr ⟨Sum.inr b, fun x => x, fun _ => rfl⟩

namespace Nilspace

variable {X : Type*} {N : Nilspace X} {α β : Type*}

def arrow [Fintype α] (f₀ f₁ : (β → Fin 2) → X) (v : α ⊕ β → Fin 2) : X :=
  if ∀ a, v (Sum.inl a) = 1 then f₁ (fun b => v (Sum.inr b)) else f₀ (fun b => v (Sum.inr b))

theorem arrow_of_not [Fintype α] {f₀ f₁ : (β → Fin 2) → X} {v : α ⊕ β → Fin 2}
    (h : ¬ ∀ a, v (Sum.inl a) = 1) : arrow f₀ f₁ v = f₀ (fun b => v (Sum.inr b)) := by
  simp only [arrow, h, ite_false]

theorem sumElim_eq_of_forall {v : α ⊕ β → Fin 2} (h : ∀ a, v (Sum.inl a) = 1) :
    Sum.elim (fun _ => 1) (fun b => v (Sum.inr b)) = v := by
  funext i
  rcases i with a | b
  · exact (h a).symm
  · rfl

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem tricube_mem_block (Φ : (α → Fin 3) → (β → Fin 2) → X)
    (hΦ : ∀ ε : α → Fin 2, (fun v : α ⊕ β → Fin 2 =>
      Φ (fun a => tricubeCoord (ε a) (v (Sum.inl a))) (fun b => v (Sum.inr b))) ∈
        N.cubeOn (α ⊕ β)) :
    (fun v : α ⊕ β → Fin 2 => Φ (fun a => tricubeCoord (v (Sum.inl a)) (v (Sum.inl a)))
      (fun b => v (Sum.inr b))) ∈ N.cubeOn (α ⊕ β) := by
  have key := tricube_mem_of_fixed (N := N) (fun i : α ⊕ β => i.isRight = true)
    (fun t => Φ (fun a => t (Sum.inl a)) (fun b => if t (Sum.inr b) = 0 then 0 else 1))
    (fun ε hε => by
      convert hΦ (fun a => ε (Sum.inl a)) using 1
      funext v
      have hb : ∀ b, ε (Sum.inr b) = 0 := fun b => hε _ rfl
      simp only [hb, ite_tricubeCoord_zero])
  convert key using 1
  funext v
  simp only [Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, ite_false, ite_true,
    ite_tricubeCoord_zero]

theorem arrow_trans {f₀ f₁ f₂ : (β → Fin 2) → X}
    (h₀₁ : arrow (α := α) f₀ f₁ ∈ N.cubeOn (α ⊕ β))
    (h₁₂ : arrow (α := α) f₁ f₂ ∈ N.cubeOn (α ⊕ β)) :
    arrow (α := α) f₀ f₂ ∈ N.cubeOn (α ⊕ β) := by
  have key := tricube_mem_block (N := N) (fun (τ : α → Fin 3) y =>
    if ∀ a, τ a = 2 then f₂ y else if ∀ a, ¬ τ a = 0 then f₁ y else f₀ y) (fun ε => by
    by_cases hε : ∀ a, ε a = 1
    · convert h₁₂ using 1
      funext v
      simp only [arrow, hε, tricubeCoord_eq_two_iff, true_and, tricubeCoord_one_ne_zero,
        not_false_eq_true, implies_true, ite_true]
    · obtain ⟨a₀, ha₀⟩ := not_forall.1 hε
      have h0 : ε a₀ = 0 := (fin_two_cases _).resolve_right ha₀
      have h := comp_mem_cubeOn h₀₁
        (IsCubeMorphism.sumElim (β := β) fun a x => if ε a = 1 then 1 else x)
      convert h using 1
      funext v
      have hn : ¬ ∀ a, tricubeCoord (ε a) (v (Sum.inl a)) = 2 := fun h => by
        have := h a₀
        rw [h0, tricubeCoord_eq_two_iff] at this
        exact zero_ne_one this.1
      simp only [Function.comp_apply, arrow, hn, ite_false, Sum.elim_inl, Sum.elim_inr,
        not_tricubeCoord_eq_zero_iff]
      exact ite_eq_ite_of_iff Iff.rfl)
  convert key using 1
  funext v
  simp only [arrow, tricubeCoord_self_eq_two_iff, not_tricubeCoord_self_eq_zero_iff]
  split_ifs <;> rfl

theorem arrow_mem_of_eqOn {c c' : (α ⊕ β → Fin 2) → X} (hc : c ∈ N.cubeOn (α ⊕ β))
    (hc' : c' ∈ N.cubeOn (α ⊕ β)) (h : ∀ v, (¬ ∀ a, v (Sum.inl a) = 1) → c v = c' v) :
    arrow (α := α) (fun y => c (Sum.elim (fun _ => 1) y)) (fun y => c' (Sum.elim (fun _ => 1) y))
      ∈ N.cubeOn (α ⊕ β) := by
  have key := tricube_mem_block (N := N) (fun (τ : α → Fin 3) y =>
    if ∀ a, τ a = 2 then c' (Sum.elim (fun _ => 1) y)
    else c (Sum.elim (fun a => if τ a = 1 then 0 else 1) y)) (fun ε => by
    by_cases hε : ∀ a, ε a = 1
    · convert hc' using 1
      funext v
      simp only [hε, tricubeCoord_eq_two_iff, true_and, tricubeCoord_one_eq_one_iff,
        ite_eq_zero_self]
      split_ifs with hv
      · rw [sumElim_eq_of_forall hv]
      · rw [← h v hv]
        congr 1
        funext i
        rcases i with a | b <;> rfl
    · obtain ⟨a₀, ha₀⟩ := not_forall.1 hε
      have h0 : ε a₀ = 0 := (fin_two_cases _).resolve_right ha₀
      have h := comp_mem_cubeOn hc
        (IsCubeMorphism.sumElim (β := β) fun a x =>
          if tricubeCoord (ε a) x = 1 then 0 else 1)
      convert h using 1
      funext v
      have hn : ¬ ∀ a, tricubeCoord (ε a) (v (Sum.inl a)) = 2 := fun h => by
        have := h a₀
        rw [h0, tricubeCoord_eq_two_iff] at this
        exact zero_ne_one this.1
      simp only [Function.comp_apply, hn, ite_false])
  convert key using 1
  funext v
  simp only [arrow, tricubeCoord_self_eq_two_iff, tricubeCoord_self_ne_one, ite_false]

theorem update_mem_of_arrow {c : (α ⊕ β → Fin 2) → X} {f : (β → Fin 2) → X}
    (hc : c ∈ N.cubeOn (α ⊕ β))
    (hf : arrow (α := α) (fun y => c (Sum.elim (fun _ => 1) y)) f ∈ N.cubeOn (α ⊕ β)) :
    (fun v => if ∀ a, v (Sum.inl a) = 1 then f (fun b => v (Sum.inr b)) else c v)
      ∈ N.cubeOn (α ⊕ β) := by
  have key := tricube_mem_block (N := N) (fun (τ : α → Fin 3) y =>
    if ∀ a, τ a = 2 then f y
    else c (Sum.elim (fun a => if τ a = 0 then 0 else 1) y)) (fun ε => by
    by_cases hε : ∀ a, ε a = 1
    · convert hf using 1
      funext v
      simp only [arrow, hε, tricubeCoord_eq_two_iff, true_and, tricubeCoord_one_ne_zero, ite_false]
    · obtain ⟨a₀, ha₀⟩ := not_forall.1 hε
      have h0 : ε a₀ = 0 := (fin_two_cases _).resolve_right ha₀
      have h := comp_mem_cubeOn hc
        (IsCubeMorphism.sumElim (β := β) fun a x =>
          if tricubeCoord (ε a) x = 0 then 0 else 1)
      convert h using 1
      funext v
      have hn : ¬ ∀ a, tricubeCoord (ε a) (v (Sum.inl a)) = 2 := fun h => by
        have := h a₀
        rw [h0, tricubeCoord_eq_two_iff] at this
        exact zero_ne_one this.1
      simp only [Function.comp_apply, hn, ite_false])
  convert key using 1
  funext v
  simp only [tricubeCoord_self_eq_two_iff, ite_tricubeCoord_self]
  split_ifs
  · rfl
  · congr 1
    funext i
    rcases i with a | b <;> rfl

theorem arrow_symm [Nonempty α] {f₀ f₁ : (β → Fin 2) → X}
    (h : arrow (α := α) f₀ f₁ ∈ N.cubeOn (α ⊕ β)) : arrow (α := α) f₁ f₀ ∈ N.cubeOn (α ⊕ β) := by
  have h' := comp_mem_cubeOn h (IsCubeMorphism.sumElim (β := β) fun _ _ => 0)
  have key := arrow_mem_of_eqOn h h' (fun v hv => by simp [arrow, hv])
  convert key using 2
  · funext y
    simp [arrow]
  · funext y
    simp [arrow]

end Nilspace

end B0075
