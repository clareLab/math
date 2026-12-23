module

public import B0075.Nilspace.Factor

@[expose] public section

namespace B0075

open Function

theorem forall_unit_iff {p : Unit → Prop} : (∀ a, p a) ↔ p () :=
  ⟨fun h => h (), fun h _ => h⟩

namespace Nilspace

variable {X : Type*} {N : Nilspace X}

variable (N) in
def IsParallel (k : ℕ) (x y x' y' : X) : Prop :=
  arrow (α := Fin k) (pointArrow (α := Unit) x x') (pointArrow (α := Unit) y y')
    ∈ N.cubeOn (Fin k ⊕ Unit)

theorem pointArrow_unit (x y : X) (t : Unit → Fin 2) :
    pointArrow (α := Unit) x y t = if t () = 1 then y else x :=
  ite_eq_ite_of_iff forall_unit_iff

theorem IsParallel.unique {k : ℕ} (hk : N.IsStep k) {x y x' y₁ y₂ : X}
    (h₁ : N.IsParallel k x y x' y₁) (h₂ : N.IsParallel k x y x' y₂) : y₁ = y₂ := by
  have h := hk.eq_of_card_eq (by simp) h₁ h₂ (fun v hv => by
    have hv' : ¬ ((∀ a, v (Sum.inl a) = 1) ∧ v (Sum.inr ()) = 1) := by
      rintro ⟨h1, h2⟩
      apply hv
      funext i
      rcases i with a | u
      · exact h1 a
      · exact h2
    simp only [arrow, pointArrow_unit]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hv'
    all_goals rfl)
  have := congrFun h 1
  simpa [arrow, pointArrow_unit] using this

theorem isParallel_self (k : ℕ) (x x' : X) : N.IsParallel k x x x' x' := by
  have h := comp_mem_cubeOn (mem_cubeOn_of_card_le_one (N := N) (by simp)
    (pointArrow (α := Unit) x x')) (IsCubeMorphism.reindex (Sum.inr : Unit → Fin k ⊕ Unit))
  unfold IsParallel
  convert h using 1
  funext v
  simp only [arrow, Function.comp_apply]
  split_ifs <;> rfl

theorem IsParallel.rel_left {m : ℕ} {x y x' y' : X} (h : N.IsParallel (m + 1) x y x' y') :
    N.Rel m x y := by
  rw [rel_iff_of_card (Fintype.card_fin _)]
  have hφ : IsCubeMorphism
      (fun w : Fin (m + 1) → Fin 2 => Sum.elim w (fun _ : Unit => 0)) :=
    IsCubeMorphism.of_forall fun i => by
      rcases i with a | u
      · exact Or.inr ⟨a, fun x => x, fun _ => rfl⟩
      · exact Or.inl ⟨0, fun _ => rfl⟩
  convert comp_mem_cubeOn h hφ using 1
  funext w
  by_cases h1 : ∀ a, w a = 1 <;> simp [arrow, pointArrow, h1]

theorem IsParallel.compose {k : ℕ} {x y w x' y' w' : X} (h : N.IsParallel k x y x' y')
    (h' : N.IsParallel k y w y' w') : N.IsParallel k x w x' w' :=
  arrow_trans h h'

theorem IsParallel.reverse {m : ℕ} {x y x' y' : X} (h : N.IsParallel (m + 1) x y x' y') :
    N.IsParallel (m + 1) y x y' x' :=
  arrow_symm h

theorem IsParallel.symm {k : ℕ} {x y x' y' : X} (h : N.IsParallel k x y x' y') :
    N.IsParallel k x' y' x y := by
  have hφ : IsCubeMorphism (fun v : Fin k ⊕ Unit → Fin 2 =>
      Sum.elim (fun a => v (Sum.inl a)) (fun u => Fin.rev (v (Sum.inr u)))) :=
    IsCubeMorphism.of_forall fun i => by
      rcases i with a | u
      · exact Or.inr ⟨Sum.inl a, fun x => x, fun _ => rfl⟩
      · exact Or.inr ⟨Sum.inr u, Fin.rev, fun _ => rfl⟩
  unfold IsParallel
  convert comp_mem_cubeOn h hφ using 1
  funext v
  by_cases h1 : ∀ a, v (Sum.inl a) = 1 <;> rcases fin_two_cases (v (Sum.inr ())) with h2 | h2 <;>
    simp [arrow, pointArrow, h1, h2]

theorem isParallel_iff_swap {k : ℕ} {x y x' y' : X} : N.IsParallel k x y x' y' ↔
    arrow (α := Unit) (pointArrow (α := Fin k) x y) (pointArrow (α := Fin k) x' y')
      ∈ N.cubeOn (Unit ⊕ Fin k) := by
  rw [IsParallel, ← mem_cubeOn_equiv (Equiv.sumComm (Fin k) Unit).symm]
  constructor <;> intro h <;> convert h using 1 <;> funext v <;>
    by_cases h1 : ∀ a, v (Sum.inr a) = 1 <;> rcases fin_two_cases (v (Sum.inl ())) with h2 | h2 <;>
    simp [arrow, pointArrow, h1, h2]

theorem IsParallel.trans {k : ℕ} {x y x' y' x'' y'' : X} (h : N.IsParallel k x y x' y')
    (h' : N.IsParallel k x' y' x'' y'') : N.IsParallel k x y x'' y'' :=
  isParallel_iff_swap.2 (arrow_trans (isParallel_iff_swap.1 h) (isParallel_iff_swap.1 h'))

theorem IsParallel.refl {m : ℕ} {x y : X} (h : N.Rel m x y) : N.IsParallel (m + 1) x y x y := by
  rw [rel_iff_of_card (Fintype.card_fin _)] at h
  have h' := comp_mem_cubeOn h
    (IsCubeMorphism.reindex (Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Unit))
  unfold IsParallel
  convert h' using 1
  funext v
  by_cases h1 : ∀ a, v (Sum.inl a) = 1 <;> rcases fin_two_cases (v (Sum.inr ())) with h2 | h2 <;>
    simp [arrow, pointArrow, h1, h2]

theorem exists_isParallel {m : ℕ} {x y : X} (hxy : N.Rel m x y) (x' : X) :
    ∃ y', N.IsParallel (m + 1) x y x' y' := by
  classical
  have hcorner : N.IsCorner (arrow (α := Fin (m + 1)) (pointArrow (α := Unit) x x')
      (pointArrow (α := Unit) y x)) := by
    intro i
    rcases i with a | u
    · have h := comp_mem_cubeOn (mem_cubeOn_of_card_le_one (N := N) (by simp)
        (pointArrow (α := Unit) x x'))
        (IsCubeMorphism.reindex (Sum.inr : Unit → Fin (m + 1) ⊕ Unit))
      convert h using 1
      funext v
      have : ¬ ∀ b, Function.update v (Sum.inl a) 0 (Sum.inl b) = 1 := fun h' => by
        simpa using h' a
      rw [arrow_of_not this]
      simp only [Function.comp_apply]
      congr 1
    · rw [rel_iff_of_card (Fintype.card_fin _)] at hxy
      have h := comp_mem_cubeOn hxy
        (IsCubeMorphism.reindex (Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Unit))
      convert h using 1
      funext v
      by_cases h1 : ∀ b, v (Sum.inl b) = 1 <;> simp [arrow, pointArrow, h1]
  obtain ⟨c, hc, hcl⟩ := exists_completion hcorner
  refine ⟨c 1, ?_⟩
  unfold IsParallel
  convert hc using 1
  funext v
  by_cases hv : v = 1
  · subst hv
    simp [arrow, pointArrow_unit]
  · rw [hcl v hv]
    have hv' : ¬ ((∀ a, v (Sum.inl a) = 1) ∧ v (Sum.inr ()) = 1) := by
      rintro ⟨h1, h2⟩
      apply hv
      funext i
      rcases i with a | u
      · exact h1 a
      · exact h2
    simp only [arrow, pointArrow_unit]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hv'
    all_goals rfl

variable (N) in
def IsTranslation (k : ℕ) (τ : X → X) : Prop :=
  ∀ x x', N.IsParallel k x (τ x) x' (τ x')

variable (N) in
def StructureGroup (m : ℕ) (_ : N.IsStep (m + 1)) : Type _ :=
  {τ : X → X // N.IsTranslation (m + 1) τ}

namespace StructureGroup

variable {m : ℕ} {hk : N.IsStep (m + 1)}

theorem ext {τ τ' : N.StructureGroup m hk} (h : ∀ x, τ.1 x = τ'.1 x) : τ = τ' :=
  Subtype.ext (funext h)

theorem eq_of_apply_eq {τ τ' : N.StructureGroup m hk} {x : X} (h : τ.1 x = τ'.1 x) :
    τ = τ' :=
  ext fun x' => (τ.2 x x').unique hk (h ▸ τ'.2 x x')

theorem rel_apply (τ : N.StructureGroup m hk) (x : X) : N.Rel m x (τ.1 x) :=
  (τ.2 x x).rel_left

theorem injective_apply (τ : N.StructureGroup m hk) : Injective τ.1 := by
  intro a b h
  have h1 := (τ.2 a b).reverse
  rw [h] at h1
  exact (IsParallel.refl h1.rel_left).unique hk h1

theorem surjective_apply (τ : N.StructureGroup m hk) : Surjective τ.1 := by
  intro x'
  obtain ⟨y, hy⟩ := exists_isParallel (τ.rel_apply x').symm x'
  exact ⟨y, (τ.2 x' y).unique hk hy.reverse⟩

theorem isTranslation_comp (τ τ' : N.StructureGroup m hk) :
    N.IsTranslation (m + 1) (τ.1 ∘ τ'.1) :=
  fun x x' => (τ'.2 x x').compose (τ.2 (τ'.1 x) (τ'.1 x'))

theorem isTranslation_id : N.IsTranslation (m + 1) (fun x : X => x) :=
  fun x x' => isParallel_self _ x x'

theorem isTranslation_surjInv (τ : N.StructureGroup m hk) :
    N.IsTranslation (m + 1) (surjInv τ.surjective_apply) := by
  intro x x'
  have h := τ.2 (surjInv τ.surjective_apply x) (surjInv τ.surjective_apply x')
  rw [surjInv_eq τ.surjective_apply, surjInv_eq τ.surjective_apply] at h
  exact h.reverse

theorem exists_eq {x y : X} (h : N.Rel m x y) : ∃ τ : N.StructureGroup m hk, τ.1 x = y := by
  choose f hf using exists_isParallel h
  exact ⟨⟨f, fun x' x'' => (hf x').symm.trans (hf x'')⟩, (hf x).unique hk (IsParallel.refl h)⟩

end StructureGroup

end Nilspace

end B0075
