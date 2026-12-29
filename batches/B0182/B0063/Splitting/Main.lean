module

public import B0063.Translation.Lift
public import B0063.Translation.Orbit
public import B0063.Extension.Factor
public import B0063.Extension.Pullback
public import B0063.Filtered.Criterion

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

universe u v w

theorem IsDegreeLT.eq_of_lt_one {ι B : Type*} [Fintype ι] [AddCommGroup B]
    {f : (ι → Fin 2) → B} (hf : IsDegreeLT ι 1 f) (v w : ι → Fin 2) : f v = f w := by
  classical
  obtain ⟨a, ha, hfa⟩ := hf
  have key : ∀ v, f v = a ∅ := fun v => by
    rw [hfa]
    unfold monomialSum
    rw [Finset.sum_eq_single ∅ (fun S _ hS => by
      rw [ha S (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS))]
      simp) (by simp)]
    simp
  rw [key v, key w]

theorem exists_translation_of_top {Y A A₀ : Type*} [AddCommGroup A] [AddCommGroup A₀]
    [AddAction A₀ Y] {G : ℕ → AddSubgroup A} {hG : IsFiltration G} {NY : Nilspace Y}
    {P : Y → A} {m : ℕ}
    (hP : IsExtension A₀ (Nilspace.ofFiltration G hG) NY.toCubeStructure P (m + 1))
    (hGk : G (m + 2) = ⊥) {g : A} (hg : g ∈ G (m + 1)) :
    ∃ β : Equiv.Perm Y, Nilspace.IsTranslationOfHeight NY (m + 1) ⇑β ∧ ∀ y, P (β y) = P y + g := by
  classical
  have hY : NY.IsStep (m + 1) := hP.isStep (isStep_ofFiltration hG hGk) le_rfl
  rcases isEmpty_or_nonempty Y with hE | ⟨⟨y₀⟩⟩
  · exact ⟨1, isTranslationOfHeight_id _, fun y => isEmptyElim y⟩
  have hc : (Nilspace.ofFiltration G hG).Rel m (P y₀) (P y₀ + g) :=
    (rel_ofFiltration_iff hG).2 (by simpa using hg)
  obtain ⟨c', hc', hc'y, hc'1⟩ := hP.exists_lift_of_eq (by omega) (ι := Fin (m + 1)) (x := y₀) hc
    (fun v hv => by
      have : ¬ ∀ i, v i = 1 := fun h' => hv (funext h')
      simp [pointArrow, this])
  have hrel : NY.Rel m y₀ (c' 1) := by
    unfold Nilspace.Rel
    convert hc' using 1
    funext v
    by_cases hv : v = 1
    · subst hv
      simp [pointArrow]
    · have : ¬ ∀ i, v i = 1 := fun h' => hv (funext h')
      simp [pointArrow, this, hc'y v hv]
  obtain ⟨τ, hτ⟩ := StructureGroup.exists_vadd_eq (hk := hY) hrel
  have hτt := isTranslationOfHeight_vadd (N := NY) τ
  have hτ0 : P (τ +ᵥ y₀) = P y₀ + g := by
    rw [hτ, hc'1]
    simp [pointArrow]
  have hconst : ∀ y, P (τ +ᵥ y) - P y = P (τ +ᵥ y₀) - P y₀ := by
    intro y
    let c₀ : (Fin 1 → Fin 2) → Y := fun v => if v 0 = 1 then y else y₀
    have harr := hτt.arrow_mem (mem_cubeOn_of_card_le_one (by simp) c₀)
    have hHK := (mem_cubeOn_ofFiltration_iff hG).1 (hP.map_mem_cubeOn harr)
    have hdeg := hHK.isDegreeLT hG.antitone (k := m + 1) hGk
    have h0 : IsDegreeLT (Fin (m + 1) ⊕ Fin 1) (m + 1 + 1)
        (fun u => P (c₀ (fun b => u (Sum.inr b)))) :=
      ((IsDegreeLT.of_card_lt (r := 2) (by simp) (fun w => P (c₀ w))).comp
        (IsDiscreteCubeMorphism.reindex (Sum.inr : Fin 1 → Fin (m + 1) ⊕ Fin 1))).mono
        (by omega)
    have hdiff := hdeg.sub h0
    have hite := isDegreeLT_of_ite_block (α := Fin (m + 1)) (β := Fin 1)
      (h := fun w => P (τ +ᵥ c₀ w) - P (c₀ w)) (by
        convert hdiff using 1
        funext u
        by_cases hu : ∀ a, u (Sum.inl a) = 1
        · rw [ite_eq_left hu, arrow_of_forall hu]
        · rw [ite_eq_right hu, arrow_of_not hu, sub_self])
    rw [Fintype.card_fin, show m + 1 + 1 - (m + 1) = 1 by omega] at hite
    have := IsDegreeLT.eq_of_lt_one hite 1 0
    simpa [c₀] using this
  refine ⟨AddAction.toPerm τ, hτt, fun y => ?_⟩
  have h1 := hconst y
  rw [hτ0, add_sub_cancel_left] at h1
  show P (τ +ᵥ y) = P y + g
  rw [← h1, add_sub_cancel]

theorem exists_section_of_hasAdaptedBasis {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) {A : Type u} [AddCommGroup A] {G : ℕ → AddSubgroup A} (hG : HasAdaptedBasis p k G)
      {Y : Type v} [Finite Y] {A₀ : Type w} [AddCommGroup A₀] [AddAction A₀ Y],
      (∀ a : A₀, p • a = 0) → ∀ (NY : Nilspace Y), NY.IsHomogeneous p → ∀ (P : Y → A),
      IsExtension A₀ (Nilspace.ofFiltration G hG.isFiltration) NY.toCubeStructure P k → 1 ≤ k →
      ∃ s : A → Y, (Nilspace.ofFiltration G hG.isFiltration).toCubeStructure.IsMorphism
        NY.toCubeStructure s ∧ ∀ a, P (s a) = a := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A _ G hG Y _ A₀ _ _ hA₀ NY hY P hP hk
  classical
  have hstep : NY.IsStep k := hP.isStep (isStep_ofFiltration hG.isFiltration hG.eq_bot) le_rfl
  obtain ⟨n, e, ℓ, hℓ, he, h1, h2, h3⟩ := hG.exists_generators
  obtain ⟨y₀s, -, hy₀⟩ := hP.exists_lift 0 (fun _ => 0) (Nilspace.cube_zero _ _)
  have hW := isHomogeneous_ofFiltration hp hG.isFiltration hG.eq_bot hG.isHomogeneousFiltration
  have hβ : ∀ i, ∃ β : Equiv.Perm Y, Nilspace.IsTranslationOfHeight NY (ℓ i) ⇑β ∧
      ∀ y, P (β y) = P y + e i := by
    intro i
    rcases lt_trichotomy (ℓ i) k with hlt | heq | hgt
    · let _ := arrowAction (g := e i) hP
      have hℓi := hℓ i
      have ht : 1 ≤ k - ℓ i := by omega
      have hT := isExtension_arrowNilspace hP hk (hℓ i) hlt (he i)
      have hTstep := isStep_arrowNilspace hP hk (hℓ i) hlt (he i) hG.eq_bot
      have hTh := isHomogeneous_arrowNilspace hP hk (hℓ i) hlt (he i) hp hY hW hA₀
      let NT := arrowNilspace hP hk (hℓ i) hlt (he i)
      let _ := hT.factorAction
      have : Finite (ArrowSpace A₀ P (e i)) := Finite.of_surjective _ arrowClass_surjective
      have : Finite (NT.Factor (k - ℓ i)) :=
        Finite.of_surjective _ (factorMap_surjective NT (k - ℓ i))
      have hGq := hG.quotient (t := k - ℓ i) (by omega)
      have hF := (hT.factor ht).comp_isIsomorphism
        (NW' := Nilspace.ofFiltration _ hGq.isFiltration)
        (isIsomorphism_factorEquivQuotient hG.isFiltration (k - ℓ i))
      obtain ⟨s', hs', hs'P⟩ := ih (k - ℓ i) (by omega) hGq hA₀ (NT.factor (k - ℓ i))
        (Nilspace.IsHomogeneous.factor hp hTstep hTh _) _ hF ht
      let σ : (Nilspace.ofFiltration G hG.isFiltration).Factor (k - ℓ i) →
          NT.Factor (k - ℓ i) := fun q => s' (factorEquivQuotient hG.isFiltration _ q)
      have hσ :
          ((Nilspace.ofFiltration G hG.isFiltration).factor (k - ℓ i)).toCubeStructure.IsMorphism
          (NT.factor (k - ℓ i)).toCubeStructure σ := fun n c hc =>
        hs' n _ ((isIsomorphism_factorEquivQuotient hG.isFiltration (k - ℓ i)).1 n c hc)
      have hσP : ∀ q, hT.factorMapOf (σ q) = q := fun q =>
        (factorEquivQuotient hG.isFiltration (k - ℓ i)).injective (hs'P _)
      obtain ⟨s, hs, hsP⟩ := hT.exists_section_of_factor ht hσ hσP
      exact exists_translation_of_section hP hk (hℓ i) hlt (he i) hs hsP
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have := exists_translation_of_top hP hG.eq_bot (heq ▸ he i)
      rwa [heq]
    · have h0 : e i = 0 := by
        have := hG.isFiltration.antitone (show k + 1 ≤ ℓ i by omega) (he i)
        rw [hG.eq_bot] at this
        exact (AddSubgroup.mem_bot).1 this
      exact ⟨1, isTranslationOfHeight_id _, fun y => by simp [h0]⟩
  choose β hβt hβP using hβ
  exact exists_morphism_of_translations hstep hp hY hG.isFiltration e ℓ hℓ h1 h2 h3 P (y₀s 0)
    (hy₀ 0) β hβt hβP

theorem exists_lift_of_hasAdaptedBasis {p : ℕ} (hp : p.Prime) {A : Type u} [AddCommGroup A]
    [Finite A] {G : ℕ → AddSubgroup A} {m : ℕ} (hG : HasAdaptedBasis p (m + 1) G) {X : Type v}
    [Finite X] {N : Nilspace X} (hX : N.IsStep (m + 1)) (hXp : N.IsHomogeneous p)
    {b : A → N.Factor m}
    (hb : (Nilspace.ofFiltration G hG.isFiltration).toCubeStructure.IsMorphism
      (N.factor m).toCubeStructure b) :
    ∃ s : A → X, (Nilspace.ofFiltration G hG.isFiltration).toCubeStructure.IsMorphism
      N.toCubeStructure s ∧ ∀ a, N.factorMap m (s a) = b a := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hπ := isExtension_factorMap hX
  let _ := pullbackAction b hπ
  have hE := isExtension_pullback b hb hπ
  have : Finite (Pullback b (N.factorMap m)) := Subtype.finite
  have hA₀ : ∀ z : N.StructureGroup m hX, p • z = 0 :=
    nsmul_eq_zero_of_isWeaklyHomogeneousInDimension hX
      (isWeaklyHomogeneousInDimension_of_isHomogeneous hp.two_le hX hXp (m + 1))
  have hW := isHomogeneous_ofFiltration hp hG.isFiltration hG.eq_bot hG.isHomogeneousFiltration
  have hEh := isHomogeneous_pullbackNilspace (hb := hb) (hπ := hπ) (ht := by omega) hW hXp
  obtain ⟨σ, hσ, hσP⟩ := exists_section_of_hasAdaptedBasis hp (m + 1) hG hA₀
    (pullbackNilspace b hb hπ (by omega)) hEh (fun q => q.1.1) hE (by omega)
  refine ⟨fun a => (σ a).1.2, fun n c hc => (hσ n c hc).2, fun a => ?_⟩
  have h := (σ a).2
  rw [hσP a] at h
  exact h.symm

end B0063
