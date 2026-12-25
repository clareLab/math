module

public import B0063.Extension.Basic
public import B0063.Filtered.AdaptedBasis
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace B0063

open Finset Function B0058

namespace Nilspace

open B0058.Nilspace

variable {X : Type*} {N : Nilspace X}

variable (N) in
def IsTranslationOfHeight (i : ℕ) (α : X → X) : Prop :=
  ∀ (n : ℕ) (c : (Fin n → Fin 2) → X), c ∈ N.cube n →
    arrow (α := Fin i) c (fun y => α (c y)) ∈ N.cubeOn (Fin i ⊕ Fin n)

namespace IsTranslationOfHeight

variable {i : ℕ} {α : X → X}

theorem arrow_mem (hα : IsTranslationOfHeight N i α) {β : Type*} [Fintype β] [DecidableEq β]
    {c : (β → Fin 2) → X} (hc : c ∈ N.cubeOn β) :
    arrow (α := Fin i) c (fun y => α (c y)) ∈ N.cubeOn (Fin i ⊕ β) := by
  have hg' := mem_cubeOn_iff_equivFin.1 hc
  have h := hα _ _ hg'
  have hψ : IsDiscreteCubeMorphism (fun v : Fin i ⊕ β → Fin 2 =>
      Sum.elim (fun a => v (Sum.inl a)) (fun l => v (Sum.inr ((Fintype.equivFin β).symm l)))) :=
    IsDiscreteCubeMorphism.of_forall fun j => by
      rcases j with a | l
      · exact Or.inr ⟨Sum.inl a, fun x => x, fun _ => rfl⟩
      · exact Or.inr ⟨Sum.inr ((Fintype.equivFin β).symm l), fun x => x, fun _ => rfl⟩
  convert comp_mem_cubeOn h hψ using 1
  funext v
  simp [arrow, Function.comp_def]

theorem arrow_mem_of_card_le (hα : IsTranslationOfHeight N i α) {α' β : Type*} [Fintype α']
    [DecidableEq α'] [Fintype β] [DecidableEq β] (hα' : Fintype.card α' ≤ i)
    {c : (β → Fin 2) → X} (hc : c ∈ N.cubeOn β) :
    arrow (α := α') c (fun y => α (c y)) ∈ N.cubeOn (α' ⊕ β) := by
  set j : α' → Fin i := fun a => Fin.castLEEmb hα' (Fintype.equivFin α' a)
  have hj : Injective j := (Fin.castLEEmb hα').injective.comp (Fintype.equivFin α').injective
  have hψ : IsDiscreteCubeMorphism (fun v : α' ⊕ β → Fin 2 =>
      Sum.elim (Function.extend j (fun a => v (Sum.inl a)) 1) (fun b => v (Sum.inr b))) := by
    refine IsDiscreteCubeMorphism.of_forall fun l => ?_
    rcases l with l | b
    · by_cases h : ∃ a, j a = l
      · obtain ⟨a, rfl⟩ := h
        exact Or.inr ⟨Sum.inl a, fun x => x, fun v => by simp [hj.extend_apply]⟩
      · exact Or.inl ⟨1, fun v => by simp [Function.extend_apply' _ _ _ h]⟩
    · exact Or.inr ⟨Sum.inr b, fun x => x, fun _ => rfl⟩
  convert comp_mem_cubeOn (hα.arrow_mem hc) hψ using 1
  funext v
  have hcond : (∀ a, Function.extend j (fun a => v (Sum.inl a)) 1 a = 1) ↔
      ∀ a, v (Sum.inl a) = 1 := by
    have := extend_one_eq_one_iff hj (fun a => v (Sum.inl a))
    constructor
    · intro h a
      exact congrFun (this.1 (funext h)) a
    · intro h a
      exact congrFun (this.2 (funext h)) a
  simp only [arrow, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  exact ite_eq_ite_of_iff hcond.symm

theorem ite_mem (hα : IsTranslationOfHeight N i α) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : (ι → Fin 2) → X} (hc : c ∈ N.cubeOn ι) {S : Finset ι} (hS : S.card ≤ i) :
    (fun v => if ∀ j ∈ S, v j = 1 then α (c v) else c v) ∈ N.cubeOn ι := by
  classical
  have hc' : (fun u => c (u ∘ (Equiv.sumCompl (fun j => j ∈ S)).symm))
      ∈ N.cubeOn ({j // j ∈ S} ⊕ {j // ¬ j ∈ S}) :=
    (mem_cubeOn_equiv (Equiv.sumCompl (fun j => j ∈ S))).2 hc
  have hφ : IsDiscreteCubeMorphism (fun y : {j // ¬ j ∈ S} → Fin 2 =>
      (Sum.elim (fun _ => 1) y : {j // j ∈ S} ⊕ {j // ¬ j ∈ S} → Fin 2)) :=
    IsDiscreteCubeMorphism.of_forall fun j => by
      rcases j with a | b
      · exact Or.inl ⟨1, fun _ => rfl⟩
      · exact Or.inr ⟨b, fun x => x, fun _ => rfl⟩
  have hg := comp_mem_cubeOn hc' hφ
  have harrow := hα.arrow_mem_of_card_le (α' := {j // j ∈ S}) (by simpa using hS) hg
  have key := update_mem_of_arrow hc' harrow
  rw [← mem_cubeOn_equiv (Equiv.sumCompl (fun j => j ∈ S))]
  convert key using 1
  funext v
  have hcond : (∀ j ∈ S, (v ∘ (Equiv.sumCompl (fun j => j ∈ S)).symm) j = 1) ↔
      ∀ a : {j // j ∈ S}, v (Sum.inl a) = 1 := by
    constructor
    · intro h a
      have := h a.1 a.2
      simpa [Equiv.sumCompl_symm_apply_of_pos a.2] using this
    · intro h j hj
      simpa [Equiv.sumCompl_symm_apply_of_pos hj] using h ⟨j, hj⟩
  by_cases h : ∀ a : {j // j ∈ S}, v (Sum.inl a) = 1
  · rw [ite_eq_left (hcond.2 h), ite_eq_left h]
    simp only [Function.comp_apply]
    rw [sumElim_eq_of_forall h]
  · rw [ite_eq_right (fun h' => h (hcond.1 h')), ite_eq_right h]

theorem mem_cubeOn (hα : IsTranslationOfHeight N i α) {β : Type*} [Fintype β] [DecidableEq β]
    {c : (β → Fin 2) → X} (hc : c ∈ N.cubeOn β) : (fun y => α (c y)) ∈ N.cubeOn β := by
  have hφ : IsDiscreteCubeMorphism (fun y : β → Fin 2 =>
      (Sum.elim (fun _ => 1) y : Fin i ⊕ β → Fin 2)) :=
    IsDiscreteCubeMorphism.of_forall fun j => by
      rcases j with a | b
      · exact Or.inl ⟨1, fun _ => rfl⟩
      · exact Or.inr ⟨b, fun x => x, fun _ => rfl⟩
  convert comp_mem_cubeOn (hα.arrow_mem hc) hφ using 1
  funext y
  simp only [Function.comp_apply]
  rw [arrow_of_forall (fun a => rfl)]
  rfl

theorem mono (hα : IsTranslationOfHeight N i α) {j : ℕ} (hj : j ≤ i) :
    IsTranslationOfHeight N j α :=
  fun _ _ hc => hα.arrow_mem_of_card_le (by simpa using hj) (mem_cubeOn_fin.2 hc)

theorem comp (hα : IsTranslationOfHeight N i α) {β : X → X} (hβ : IsTranslationOfHeight N i β) :
    IsTranslationOfHeight N i (fun x => α (β x)) := fun n c hc =>
  arrow_trans (hβ n c hc) (hα.arrow_mem (hβ.mem_cubeOn (mem_cubeOn_fin.2 hc)))

end IsTranslationOfHeight

theorem isTranslationOfHeight_id (i : ℕ) : IsTranslationOfHeight N i (fun x => x) := by
  intro n c hc
  have := comp_mem_cubeOn (mem_cubeOn_fin.2 hc)
    (IsDiscreteCubeMorphism.reindex (Sum.inr : Fin n → Fin i ⊕ Fin n))
  convert this using 1
  funext v
  by_cases h : ∀ a, v (Sum.inl a) = 1
  · rw [arrow_of_forall h]
    rfl
  · rw [arrow_of_not h]
    rfl

theorem IsTranslationOfHeight.pow [Finite X] {i : ℕ} {σ : Equiv.Perm X}
    (hσ : IsTranslationOfHeight N i ⇑σ) : ∀ n : ℕ, IsTranslationOfHeight N i ⇑(σ ^ n)
  | 0 => by
    rw [pow_zero]
    exact isTranslationOfHeight_id i
  | n + 1 => by
    rw [pow_succ]
    exact (IsTranslationOfHeight.pow hσ n).comp hσ

theorem IsTranslationOfHeight.zpow [Finite X] {i : ℕ} {σ : Equiv.Perm X}
    (hσ : IsTranslationOfHeight N i ⇑σ) (n : ℤ) : IsTranslationOfHeight N i ⇑(σ ^ n) := by
  have hpos : 0 < orderOf σ := orderOf_pos σ
  rw [← zpow_mod_orderOf, ← Int.toNat_of_nonneg (Int.emod_nonneg n (by omega)), zpow_natCast]
  exact hσ.pow _

theorem IsTranslationOfHeight.eq_of_isStep {k : ℕ} (hk : N.IsStep k) {α : X → X}
    (hα : IsTranslationOfHeight N (k + 1) α) (x : X) : α x = x := by
  classical
  have h := hα 0 (fun _ => x) (N.cube_zero _)
  have h1 : pointArrow (α := Fin (k + 1)) x (α x) ∈ N.cubeOn (Fin (k + 1)) :=
    arrow_const_mem_iff.1 h
  have h2 : pointArrow (α := Fin (k + 1)) x x ∈ N.cubeOn (Fin (k + 1)) := by
    have := Nilspace.Rel.refl (N := N) k x
    exact this
  have := hk.eq_of_card_eq (by simp) h2 h1 (fun v hv => by
    have : ¬ ∀ a, v a = 1 := fun h' => hv (funext h')
    simp [pointArrow, this])
  have h3 := congrFun this 1
  simpa [pointArrow] using h3.symm

theorem isTranslationOfHeight_vadd {m : ℕ} {hk : N.IsStep (m + 1)} (τ : N.StructureGroup m hk) :
    IsTranslationOfHeight N (m + 1) (fun x => τ +ᵥ x) :=
  fun _ _ hc => StructureGroup.arrow_vadd_mem τ (mem_cubeOn_fin.2 hc)

end Nilspace

end B0063
