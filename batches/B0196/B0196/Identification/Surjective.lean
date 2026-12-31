module

public import B0196.Identification.BlockStep

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram Statements

noncomputable section

namespace Identification

variable {α : Type*} {G : α → Type*} [∀ s, Group (G s)] {Q : Presentation α} {x z : α}
  {v : List α}

theorem whisker_congr_length {P : Presentation α} {a b p p' s s' : List α}
    (hp : p.length = p'.length) (hs : s.length = s'.length) (E : Diagram P G a b) :
    HEquivalent (whisker p s E) (whisker p' s' E) :=
  (hEquivalent_identity hp).tensor ((HEquivalent.refl E).tensor (hEquivalent_identity hs))

theorem mem_pictureProduct_of_hEquivalent {P : Presentation α}
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) {w : List α} {Λ Λ' : Diagram P G w w}
    (hΛ : Λ'.Readable .planar) (h : HEquivalent Λ' Λ) :
    PresentedGroup.of Λ ∈ pictureProduct P G .planar w := by
  rw [← (Reduces.iso h.equivalent).of_eq hn]
  exact Subgroup.subset_closure ⟨Λ', hΛ, rfl⟩

variable (hR : Rigid Q x z v)
include hR

theorem shiftLoop_mem :
    shiftLoop Q x z v (G := G) ∈ pictureProduct (wreathPresentation Q x z v) G .planar [x, z] := by
  let R₁ : Diagram (wreathPresentation Q x z v) G [x, z] (x :: (v ++ [z])) :=
    recast (elementary [x] [] _ G (WreathName.right, true))
      (by simp [Presentation.input, wreathPresentation])
      (by simp [Presentation.output, wreathPresentation])
  let R₂ : Diagram (wreathPresentation Q x z v) G (x :: (v ++ [z])) [x, z] :=
    recast (elementary [] [z] _ G (WreathName.left, false))
      (by simp [Presentation.input, wreathPresentation])
      (by simp [Presentation.output, wreathPresentation])
  have h₁ : HEquivalent R₁ (rightStep Q x z v) :=
    (hEquivalent_recast _ _ _).trans ((elementary_hEquivalent _ _ _).trans
      ((HEquivalent.refl _).tensor ((tensor_nil_right _).trans (hEquivalent_recast _ _ _).symm)))
  have h₂ : HEquivalent R₂ (leftStepInv Q x z v) :=
    (hEquivalent_recast _ _ _).trans ((elementary_hEquivalent _ _ _).trans
      ((tensor_nil_left _).trans ((hEquivalent_recast _ _ _).symm.tensor (HEquivalent.refl _))))
  exact mem_pictureProduct_of_hEquivalent (nonempty_sides Q x z v hR.nonempty_sides)
    ((Readable.recast (.elementary _ (isElementary_elementary _ _ _ G _)) _ _).comp
      (Readable.recast (.elementary _ (isElementary_elementary _ _ _ G _)) _ _)) (h₁.comp h₂)

theorem coordinate_zero_mem [∀ s, Subsingleton (G s)] {a : DiagramGroup Q G v}
    (ha : a ∈ pictureProduct Q G .planar v) :
    coordinate (x := x) (z := z) hR.nonempty_sides 0 a ∈
      pictureProduct (wreathPresentation Q x z v) G .planar [x, z] := by
  have hn := nonempty_sides Q x z v hR.nonempty_sides
  refine (Subgroup.closure_le
    ((pictureProduct (wreathPresentation Q x z v) G .planar [x, z]).comap
      (coordinate (x := x) (z := z) hR.nonempty_sides 0))).mpr ?_ ha
  rintro _ ⟨ε, hε, rfl⟩
  change zHom (x := x) (z := z) hR.nonempty_sides
    (reductionHom hR.nonempty_sides (PresentedGroup.of ε)) ∈
      pictureProduct (wreathPresentation Q x z v) G .planar [x, z]
  rw [reductionHom_of, zHom_of]
  obtain ⟨Δ', hΔ', hw⟩ := exists_readable_whisker [x] [z] (Readable.inclusion (x := x) (z := z)
    (v := v) hε)
  let E₁ : Diagram (wreathPresentation Q x z v) G [x, z] ([x] ++ v ++ [z]) :=
    recast (elementary [] [z] _ G (WreathName.left, true))
      (by simp [Presentation.input, wreathPresentation])
      (by simp [Presentation.output, wreathPresentation])
  let E₂ : Diagram (wreathPresentation Q x z v) G ([x] ++ v ++ [z]) [x, z] :=
    recast (elementary [] [z] _ G (WreathName.left, false))
      (by simp [Presentation.input, wreathPresentation])
      (by simp [Presentation.output, wreathPresentation])
  have h₁ : HEquivalent E₁ (tensor (leftCell Q x z v (G := G)) (identity _ G [z])) :=
    (hEquivalent_recast _ _ _).trans ((elementary_hEquivalent _ _ _).trans
      ((tensor_nil_left _).trans ((hEquivalent_recast _ _ _).symm.tensor (HEquivalent.refl _))))
  have h₂ : HEquivalent E₂ (tensor (leftCellInv Q x z v (G := G)) (identity _ G [z])) :=
    (hEquivalent_recast _ _ _).trans ((elementary_hEquivalent _ _ _).trans
      ((tensor_nil_left _).trans ((hEquivalent_recast _ _ _).symm.tensor (HEquivalent.refl _))))
  have hm : HEquivalent Δ' (tensor (tensor (identity _ G [x])
      (inclusion (x := x) (z := z) (v := v) ε)) (identity _ G [z])) :=
    hw.trans (tensor_assoc _ _ _).symm
  have r₁ : E₁.Readable .planar :=
    Readable.recast (.elementary _ (isElementary_elementary _ _ _ G _)) _ _
  have r₂ : E₂.Readable .planar :=
    Readable.recast (.elementary _ (isElementary_elementary _ _ _ G _)) _ _
  refine mem_pictureProduct_of_hEquivalent (Λ' := E₁.comp (Δ'.comp E₂)) hn
    (r₁.comp (hΔ'.comp r₂)) ?_
  refine (h₁.comp (hm.comp h₂)).trans ?_
  refine ((HEquivalent.refl _).comp (tensor_comp_left _ _ _)).trans ?_
  exact (tensor_comp_left _ _ _).trans
    ((Equivalent.hEquivalent (comp_assoc _ _ _).symm).tensor (HEquivalent.refl _))

omit hR in
theorem output_innerRule (q : Q.Name × Bool) :
    (wreathPresentation Q x z v).output (innerRule q) = Q.output q := by
  obtain ⟨q, d⟩ := q
  cases d <;> rfl

theorem range_wreathHom_le [∀ s, Subsingleton (G s)] :
    (wreathHom (x := x) (z := z) hR.nonempty_sides (G := G)).range ≤
      pictureProduct (wreathPresentation Q x z v) G .planar [x, z] := by
  rw [MonoidHom.range_eq_map, ← restrictedWreath.closure_single_shift, MonoidHom.map_closure,
    Subgroup.closure_le]
  rintro _ ⟨g, hg | hg, rfl⟩
  · obtain ⟨a, rfl⟩ := hg
    rw [wreathHom_single_one]
    exact coordinate_zero_mem hR a.2
  · rw [Set.mem_singleton_iff] at hg
    subst hg
    rw [wreathHom_shift]
    exact inv_mem (shiftLoop_mem hR)

theorem loop_recast_mem_range [∀ s, Subsingleton (G s)] :
    ∀ {a c : List α} (Δ : Diagram (wreathPresentation Q x z v) G a c), Δ.Readable .planar →
      ∀ (B : List (Block Q v)) (h : a = word Q x z v B), ∃ (B' : List (Block Q v))
        (h' : c = word Q x z v B'),
          loop Q x z v (recast Δ h h') ∈ (wreathHom hR.nonempty_sides (G := G)).range := by
  have hQ := hR.nonempty_sides
  intro a c Δ hΔ
  induction hΔ with
  | permutation Δ σ hp hg =>
    intro B h
    obtain ⟨hb, l, hl⟩ := straight_isomorphic Δ σ hp hg
    subst hb
    refine ⟨B, h, ?_⟩
    have hl1 : l = 1 := Subsingleton.elim _ _
    subst hl1
    have e : (recast Δ h h).Equivalent (identity _ G (word Q x z v B)) := by
      rw [← recast_identity h]
      exact Equivalent.recast (Isomorphic.equivalent hl).symm h h
    rw [loop_equivalent hQ e, loop_identity hQ]
    exact one_mem _
  | elementary Δ he =>
    intro B h
    obtain ⟨p, s, r, rfl, rfl, hc, hr, hl, hedge⟩ := he
    have hiso := elementary_isomorphic p s r Δ hc hr hl hedge
    have hE : HEquivalent Δ (whisker p s (elementary [] [] _ G r)) :=
      (Equivalent.hEquivalent (Isomorphic.equivalent hiso)).symm.trans
        (elementary_hEquivalent p s r)
    rcases step_cases hR h with ⟨q, L, C, M, s₀, s₀', rfl, rfl, hC, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨M, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨L, rfl, rfl, rfl, rfl⟩
    · let C' : Block Q v := ⟨s₀ ++ Q.output q ++ s₀', .step s₀ s₀' q (hC ▸ C.2)⟩
      let δ : Diagram Q G C.1 C'.1 := recast (elementary s₀ s₀' Q G q) hC.symm rfl
      have h' : x :: (blockWord Q v L ++ s₀) ++ (wreathPresentation Q x z v).output (innerRule q) ++
          (s₀' ++ (blockWord Q v M ++ [z])) = word Q x z v (L ++ C' :: M) := by
        rw [output_innerRule]
        simp [word, blockWord, C']
      refine ⟨L ++ C' :: M, h', ?_⟩
      have hW : HEquivalent (recast Δ h h') (whisker (x :: blockWord Q v L)
          (blockWord Q v M ++ [z]) (inclusion (x := x) (z := z) (v := v) δ)) := by
        refine (hEquivalent_recast Δ h h').trans (hE.trans ?_)
        refine (whisker_congr_length (by simp) rfl _).trans
          ((whisker_whisker _ _ s₀ s₀' _).symm.trans (HEquivalent.whisker _ _ ?_))
        exact (elementary_hEquivalent s₀ s₀' (innerRule q)).symm.trans
          ((Equivalent.hEquivalent (inclusion_elementary s₀ s₀' q)).symm.trans
            (HEquivalent.inclusion (hEquivalent_recast _ _ _).symm))
      rw [loop_block hQ L M C C' δ _ hW]
      have hmem : PresentedGroup.of (((blockPath Q v C).comp δ).comp (blockPathInv Q v C')) ∈
          pictureProduct Q G .planar v :=
        Subgroup.subset_closure ⟨_, ((blockPath_spec Q v C).1.comp (Readable.recast
          (.elementary _ (isElementary_elementary _ _ _ G _)) _ _)).comp
            (blockPath_spec Q v C').2.1, rfl⟩
      exact ⟨_, wreathHom_single hQ M.length ⟨_, hmem⟩⟩
    · have h' : [] ++ (wreathPresentation Q x z v).output (WreathName.left, true) ++
          (blockWord Q v B ++ [z]) = word Q x z v (baseBlock Q v :: B) := by
        simp [word, blockWord, baseBlock, Presentation.output, wreathPresentation]
      refine ⟨baseBlock Q v :: B, h', ?_⟩
      have hW : HEquivalent (recast Δ h h')
          (tensor (leftCell Q x z v) (identity _ G (blockWord Q v B ++ [z]))) :=
        (hEquivalent_recast _ _ _).trans (hE.trans ((tensor_nil_left _).trans
          ((hEquivalent_recast _ _ _).symm.tensor (HEquivalent.refl _))))
      rw [loop_left hQ B _ hW]
      exact one_mem _
    · have h' : [] ++ (wreathPresentation Q x z v).output (WreathName.left, false) ++
          (blockWord Q v M ++ [z]) = word Q x z v M := by
        simp [word, Presentation.output, wreathPresentation]
      refine ⟨M, h', ?_⟩
      have hW : HEquivalent (recast Δ h h')
          (tensor (leftCellInv Q x z v) (identity _ G (blockWord Q v M ++ [z]))) :=
        (hEquivalent_recast _ _ _).trans (hE.trans ((tensor_nil_left _).trans
          ((hEquivalent_recast _ _ _).symm.tensor (HEquivalent.refl _))))
      rw [loop_leftInv hQ M _ hW]
      exact one_mem _
    · have h' : x :: blockWord Q v B ++ (wreathPresentation Q x z v).output
          (WreathName.right, true) ++ [] = word Q x z v (B ++ [baseBlock Q v]) := by
        simp [word, blockWord, baseBlock, Presentation.output, wreathPresentation]
      refine ⟨B ++ [baseBlock Q v], h', ?_⟩
      have hW : HEquivalent (recast Δ h h')
          (tensor (identity _ G (x :: blockWord Q v B)) (rightCell Q x z v)) :=
        (hEquivalent_recast _ _ _).trans (hE.trans ((HEquivalent.refl _).tensor
          ((tensor_nil_right _).trans (hEquivalent_recast _ _ _).symm)))
      rw [loop_right hQ B _ hW]
      exact ⟨restrictedWreath.shift⁻¹, by rw [map_inv, wreathHom_shift, inv_inv]⟩
    · have h' : x :: blockWord Q v L ++ (wreathPresentation Q x z v).output
          (WreathName.right, false) ++ [] = word Q x z v L := by
        simp [word, Presentation.output, wreathPresentation]
      refine ⟨L, h', ?_⟩
      have hW : HEquivalent (recast Δ h h')
          (tensor (identity _ G (x :: blockWord Q v L)) (rightCellInv Q x z v)) :=
        (hEquivalent_recast _ _ _).trans (hE.trans ((HEquivalent.refl _).tensor
          ((tensor_nil_right _).trans (hEquivalent_recast _ _ _).symm)))
      rw [loop_rightInv hQ L _ hW]
      exact ⟨restrictedWreath.shift, wreathHom_shift hQ⟩
  | composite Δ₁ Δ₂ Δ _ _ hc ih₁ ih₂ =>
    intro B h
    obtain ⟨B'', h'', hm₁⟩ := ih₁ B h
    obtain ⟨B', h', hm₂⟩ := ih₂ B'' h''
    refine ⟨B', h', ?_⟩
    have e : loop Q x z v (recast Δ h h') =
        loop Q x z v (recast Δ₁ h h'') * loop Q x z v (recast Δ₂ h'' h') := by
      rw [← loop_comp hQ, recast_comp]
      exact loop_equivalent hQ (Equivalent.recast (IsComposite.equivalent hc).symm h h')
    rw [e]
    exact mul_mem hm₁ hm₂

theorem range_wreathHom [∀ s, Subsingleton (G s)] :
    (wreathHom (x := x) (z := z) hR.nonempty_sides (G := G)).range =
      pictureProduct (wreathPresentation Q x z v) G .planar [x, z] := by
  refine le_antisymm (range_wreathHom_le hR) ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨Λ, hΛ, rfl⟩
  obtain ⟨B', h', hm⟩ := loop_recast_mem_range hR Λ hΛ [] rfl
  have hB : B' = [] := by
    have hl := congrArg List.length h'
    simp only [word, List.length_cons, List.length_append, List.length_nil] at hl
    exact eq_nil_of_blockWord_eq_nil hR (List.eq_nil_of_length_eq_zero (by omega))
  subst hB
  have e : loop Q x z v (recast Λ rfl h') = PresentedGroup.of Λ :=
    loop_nil hR.nonempty_sides Λ
  rw [e] at hm
  exact hm

end Identification

end

end B0196
