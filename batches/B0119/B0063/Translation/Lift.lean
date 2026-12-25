module

public import B0063.Translation.ArrowSpace
public import B0063.Translation.Power
public import B0063.Extension.Periodic
public import B0063.Filtered.Morphism

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

variable {Y A A₀ : Type*} [AddCommGroup A] [AddCommGroup A₀] [AddAction A₀ Y]
  {G : ℕ → AddSubgroup A} {hG : IsFiltration G} {NY : Nilspace Y} {P : Y → A} {k : ℕ} {g : A}
  (hP : IsExtension A₀ (Nilspace.ofFiltration G hG) NY.toCubeStructure P k)

theorem exists_periodic_lift_arrowNilspace (hk : 1 ≤ k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (hg : g ∈ G ℓ) {p : ℕ} (hp : p.Prime) (hY : NY.IsHomogeneous p)
    (hW : (Nilspace.ofFiltration G hG).IsHomogeneous p) {n : ℕ} {b : (Fin n → ℤ) → A}
    (hb : (Nilspace.ofFiltration G hG).IsPolynomialMap b) (hbp : IsPeriodic p b) :
    ∃ F : (Fin n → ℤ) → ArrowSpace A₀ P g, (arrowNilspace hP hk hℓ hℓk hg).IsPolynomialMap F ∧
      IsPeriodic p F ∧ ∀ x, arrowBase hP (F x) = b x := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let proj : (Fin (n + ℓ) → ℤ) →+ (Fin n → ℤ) :=
    AddMonoidHom.mk' (fun z i => z (Fin.castAdd ℓ i)) (fun _ _ => rfl)
  let B : (Fin (n + ℓ) → ℤ) → A := fun z => b (proj z) + (∏ j : Fin ℓ, z (Fin.natAdd n j)) • g
  have hprod : IsPolynomialLT (ℓ + 1)
      (fun z : Fin (n + ℓ) → ℤ => ∏ j : Fin ℓ, z (Fin.natAdd n j)) := by
    intro m x h
    simpa using IsDegreeLT.prod (univ : Finset (Fin ℓ)) fun j _ =>
      isDegreeLT_two_parallelepiped_apply x h (Fin.natAdd n j)
  have hB : (Nilspace.ofFiltration G hG).IsPolynomialMap B :=
    IsPolynomialMap.add_ofFiltration hG (hb.comp_addMonoidHom proj)
      (isPolynomialMap_smul_const hG hprod hg)
  obtain ⟨Φ, hΦ, hΦp, hΦB⟩ := hP.exists_periodic_lift hk hY (isHomogeneous_iff.1 hW _ _ hB)
    (periodize_isPeriodic p B)
  let Ψ : (Fin n → ℤ) → (Fin ℓ → Fin 2) → Y :=
    fun x w => Φ (Fin.append x (fun j => ((w j : ℕ) : ℤ)))
  have hPΨ : ∀ x w, P (Ψ x w) = b x + (∏ j, ((w j : ℕ) : ℤ)) • g := by
    intro x w
    have hb' := congrFun hbp.periodize_eq x
    unfold periodize at hb'
    simp only [Ψ, hΦB, B, proj, AddMonoidHom.mk'_apply, Fin.append_left,
      Fin.append_right, val_natCast_fin_two]
    rw [hb']
  have hprod0 : ∀ w : Fin ℓ → Fin 2, w ≠ 1 → (∏ j, ((w j : ℕ) : ℤ)) = 0 := by
    intro w hw
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [(fin_two_cases _).resolve_right hj]; rfl)
  have h01 : (0 : Fin ℓ → Fin 2) ≠ 1 := fun h => by
    have := congrFun h ⟨0, hℓ⟩
    simp at this
  have hP0 : ∀ x, P (Ψ x 0) = b x := fun x => by rw [hPΨ, hprod0 0 h01, zero_smul, add_zero]
  have hP1 : ∀ x, P (Ψ x 1) = b x + g := fun x => by rw [hPΨ]; simp
  let E : (Fin n → ℤ) → (Fin ℓ → Fin 2) → A₀ := fun x w => actionDifference A₀ (Ψ x 0) (Ψ x w)
  let y' : (Fin n → ℤ) → Y := fun x => (-(E x 1 - ∑ w, vertexSign w • E x w)) +ᵥ Ψ x 1
  have hy' : ∀ x, P (y' x) = P (Ψ x 0) + g := fun x => by
    simp only [y']
    rw [hP.map_vadd, hP1, hP0]
  let F : (Fin n → ℤ) → ArrowSpace A₀ P g := fun x => arrowClass ⟨(Ψ x 0, y' x), hy' x⟩
  refine ⟨F, fun m x₀ h => ?_, fun x i => ?_, fun x => hP0 x⟩
  · refine ⟨fun v => Ψ (parallelepiped x₀ h v) 0, fun v => y' (parallelepiped x₀ h v),
      fun v => hy' _, ?_, fun v => rfl⟩
    let H : Fin ℓ ⊕ Fin m → Fin (n + ℓ) → ℤ :=
      Sum.elim (fun j => Fin.append 0 (Pi.single j 1)) (fun i => Fin.append (h i) 0)
    have hpar : ∀ u : Fin ℓ ⊕ Fin m → Fin 2, parallelepiped (Fin.append x₀ 0) H u =
        Fin.append (parallelepiped x₀ h (fun i => u (Sum.inr i)))
          (fun j => ((u (Sum.inl j) : ℕ) : ℤ)) := by
      intro u
      funext l
      refine Fin.addCases (fun i => ?_) (fun j => ?_) l
      · simp [H, parallelepiped, Fintype.sum_sum_type, Finset.sum_apply]
      · simp [H, parallelepiped, Fintype.sum_sum_type, Finset.sum_apply, Pi.single_apply]
    let C : (Fin ℓ ⊕ Fin m → Fin 2) → Y :=
      fun u => Ψ (parallelepiped x₀ h (fun i => u (Sum.inr i))) (fun j => u (Sum.inl j))
    have hC : C ∈ NY.cubeOn (Fin ℓ ⊕ Fin m) := by
      have := hΦ.mem_cubeOn (Fin.append x₀ 0) H
      convert this using 1
      funext u
      show Φ _ = Φ _
      rw [hpar]
    let C₀ : (Fin ℓ ⊕ Fin m → Fin 2) → Y :=
      fun u => Ψ (parallelepiped x₀ h (fun i => u (Sum.inr i))) 0
    have hψ : IsDiscreteCubeMorphism (fun u : Fin ℓ ⊕ Fin m → Fin 2 =>
        (Sum.elim (fun _ => 0) (fun i => u (Sum.inr i)) : Fin ℓ ⊕ Fin m → Fin 2)) :=
      IsDiscreteCubeMorphism.of_forall fun j => by
        rcases j with a | b
        · exact Or.inl ⟨0, fun _ => rfl⟩
        · exact Or.inr ⟨Sum.inr b, fun x => x, fun _ => rfl⟩
    have hC₀ : C₀ ∈ NY.cubeOn (Fin ℓ ⊕ Fin m) := comp_mem_cubeOn hC hψ
    let e : (Fin ℓ ⊕ Fin m → Fin 2) → A₀ := fun u => actionDifference A₀ (C₀ u) (C u)
    have hPC : ∀ u, (¬ ∀ a, u (Sum.inl a) = 1) → P (C₀ u) = P (C u) := by
      intro u hu
      simp only [C₀, C]
      rw [hP0, hPΨ, hprod0 _ (fun h' => hu fun a => congrFun h' a), zero_smul, add_zero]
    have hface : ∀ a, IsDegreeLT (Fin ℓ ⊕ Fin m) (k + 1)
        (fun u => e (Function.update u (Sum.inl a) 0)) := by
      intro a
      have hne : ∀ u : Fin ℓ ⊕ Fin m → Fin 2,
          ¬ ∀ a', Function.update u (Sum.inl a) 0 (Sum.inl a') = 1 := fun u h' => by
        have := h' a
        simp at this
      exact hP.isDegreeLT_actionDifference
        (comp_mem_cubeOn hC₀ (IsDiscreteCubeMorphism.update (Sum.inl a) 0))
        (comp_mem_cubeOn hC (IsDiscreteCubeMorphism.update (Sum.inl a) 0))
        (fun u => hPC _ (hne u))
    have hbc := isDegreeLT_blockCompletion hk (by rw [Fintype.card_fin]; omega) hface
    have hcube := hP.vadd_mem_cubeOn hC hbc.neg
    convert hcube using 1
    funext u
    by_cases hu : ∀ a, u (Sum.inl a) = 1
    · rw [arrow_of_forall hu]
      have h1 : (fun j => u (Sum.inl j)) = (1 : Fin ℓ → Fin 2) := funext hu
      have hCu : C u = Ψ (parallelepiped x₀ h (fun i => u (Sum.inr i))) 1 := by
        show Ψ _ (fun j => u (Sum.inl j)) = _
        rw [h1]
      have heu : e u = E (parallelepiped x₀ h (fun i => u (Sum.inr i))) 1 := by
        show actionDifference A₀ (C₀ u) (C u) = _
        rw [hCu]
      have hbd : blockDerivative e (fun i => u (Sum.inr i)) =
          ∑ w, vertexSign w • E (parallelepiped x₀ h (fun i => u (Sum.inr i))) w :=
        rfl
      show y' _ = -blockCompletion e u +ᵥ C u
      rw [blockCompletion, ite_eq_left hu, heu, hbd, hCu]
    · rw [arrow_of_not hu]
      show Ψ _ 0 = -blockCompletion e u +ᵥ C u
      rw [blockCompletion_of_not hu]
      exact (vadd_eq_iff_eq_neg_vadd _).1 (hP.vadd_actionDifference (hPC u hu))
  · have hne : ∀ j : Fin ℓ, Fin.natAdd n j ≠ Fin.castAdd ℓ i := fun j h' => by
      have := congrArg Fin.val h'
      simp at this
      omega
    have key : ∀ w, Ψ (x + (p : ℤ) • unitVector i) w = Ψ x w := by
      intro w
      have hx : Fin.append (x + (p : ℤ) • unitVector i) (fun j => ((w j : ℕ) : ℤ)) =
          Fin.append x (fun j => ((w j : ℕ) : ℤ)) + (p : ℤ) • unitVector (Fin.castAdd ℓ i) := by
        funext l
        refine Fin.addCases (fun i' => ?_) (fun j => ?_) l
        · simp [unitVector]
        · simp [unitVector, hne j]
      show Φ _ = Φ _
      rw [hx, hΦp]
    have hE : y' (x + (p : ℤ) • unitVector i) = y' x := by
      simp only [y', E, key]
    show arrowClass _ = arrowClass _
    exact congrArg arrowClass (Subtype.ext (Prod.ext (key 0) hE))

theorem isHomogeneous_arrowNilspace (hk : 1 ≤ k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ + 1 ≤ k)
    (hg : g ∈ G ℓ) {p : ℕ} (hp : p.Prime) (hY : NY.IsHomogeneous p)
    (hW : (Nilspace.ofFiltration G hG).IsHomogeneous p) (hA₀ : ∀ a : A₀, p • a = 0) :
    (arrowNilspace hP hk hℓ hℓk hg).IsHomogeneous p :=
  let _ := arrowAction (g := g) hP
  (isExtension_arrowNilspace hP hk hℓ hℓk hg).isHomogeneous hp hA₀ hW
    (fun _ _ hb hbp => exists_periodic_lift_arrowNilspace hP hk hℓ hℓk hg hp hY hW hb hbp)

theorem exists_translation_of_section [Finite Y] (hk : 1 ≤ k) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ + 1 ≤ k) (hg : g ∈ G ℓ) {σ : A → ArrowSpace A₀ P g}
    (hσ : (Nilspace.ofFiltration G hG).toCubeStructure.IsMorphism
      (arrowNilspace hP hk hℓ hℓk hg).toCubeStructure σ)
    (hσP : ∀ a, arrowBase hP (σ a) = a) :
    ∃ β : Equiv.Perm Y, Nilspace.IsTranslationOfHeight NY ℓ ⇑β ∧ ∀ y, P (β y) = P y + g := by
  classical
  have hex : ∀ y, ∃ (y'' : Y) (h : P y'' = P y + g), σ (P y) = arrowClass ⟨(y, y''), h⟩ := by
    intro y
    obtain ⟨q, hq⟩ := arrowClass_surjective (σ (P y))
    have h1 : P q.1.1 = P y := by rw [← arrowBase_arrowClass hP q, hq, hσP]
    obtain ⟨a, ha⟩ := hP.exists_vadd q.1.1 y h1
    refine ⟨a +ᵥ q.1.2, by rw [hP.map_vadd, q.2, h1], ?_⟩
    rw [← hq]
    exact arrowClass_eq_iff.2 ⟨a, ha.symm, rfl⟩
  choose β hβP hβ using hex
  have huniq : ∀ (y y'' : Y) (h : P y'' = P y + g), σ (P y) = arrowClass ⟨(y, y''), h⟩ →
      y'' = β y := by
    intro y y'' h hy
    rw [hβ y] at hy
    obtain ⟨a, h1, h2⟩ := arrowClass_eq_iff.1 hy
    have ha : a = 0 := hP.eq_of_vadd_eq a 0 y (by rw [zero_vadd]; exact h1.symm)
    change y'' = a +ᵥ β y at h2
    rw [h2, ha, zero_vadd]
  have hequiv : ∀ (a : A₀) (y : Y), β (a +ᵥ y) = a +ᵥ β y := by
    intro a y
    symm
    refine huniq _ _ (by rw [hP.map_vadd, hβP, hP.map_vadd]) ?_
    have h1 : σ (P (a +ᵥ y)) = σ (P y) := by rw [hP.map_vadd]
    rw [h1, hβ y]
    exact arrowClass_eq_iff.2 ⟨a, rfl, rfl⟩
  have hinj : Injective β := by
    intro y y' h
    have h1 : P y = P y' := by
      have := congrArg P h
      rw [hβP, hβP] at this
      exact add_right_cancel this
    obtain ⟨a, ha⟩ := hP.exists_vadd y y' h1
    rw [← ha, hequiv] at h
    have ha0 : a = 0 := hP.eq_of_vadd_eq a 0 (β y) (by rw [zero_vadd]; exact h.symm)
    rw [← ha, ha0, zero_vadd]
  have hbij : Bijective β := Finite.injective_iff_bijective.1 hinj
  refine ⟨Equiv.ofBijective β hbij, fun n c hc => ?_, hβP⟩
  have hPc := hP.map_mem n c hc
  obtain ⟨c₁, c₂, h, harr, hcv⟩ := hσ n _ hPc
  have hc₁P : ∀ v, P (c₁ v) = P (c v) := fun v => by
    have := congrArg (arrowBase hP) (hcv v)
    simp only [Function.comp_apply, hσP] at this
    exact this.symm
  obtain ⟨e, he⟩ := hP.exists_vadd_fun (c := c₁) (c' := c) hc₁P
  have hc₁ := mem_cubeOn_of_arrow hℓ harr
  have hedeg := hP.isDegreeLT_of_vadd_cubeOn hc₁ (mem_cubeOn_fin.2 hc) he
  have hcube := hP.vadd_mem_cubeOn harr
    (hedeg.comp (IsDiscreteCubeMorphism.reindex (Sum.inr : Fin n → Fin ℓ ⊕ Fin n)))
  have hβc : ∀ v, β (c v) = e v +ᵥ c₂ v := fun v =>
    (huniq (c v) (e v +ᵥ c₂ v) (by rw [hP.map_vadd, h v, hc₁P]) (by
      have := hcv v
      simp only [Function.comp_apply] at this
      rw [this]
      exact arrowClass_eq_iff.2 ⟨e v, (he v).symm, rfl⟩)).symm
  convert hcube using 1
  funext u
  by_cases hu : ∀ a, u (Sum.inl a) = 1
  · rw [arrow_of_forall hu, arrow_of_forall hu]
    exact hβc _
  · rw [arrow_of_not hu, arrow_of_not hu]
    exact (he _).symm

end B0063
