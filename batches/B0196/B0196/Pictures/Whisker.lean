module

public import B0196.Pictures.Pieces
public import B0196.Pictures.Heterogeneous
public import B0190.Pictures.Relations

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ s, Group (G s)]
  {a b c a' : List α}

abbrev whisker (p s : List α) (Δ : Diagram P G a b) :
    Diagram P G (p ++ (a ++ s)) (p ++ (b ++ s)) :=
  tensor (identity P G p) (tensor Δ (identity P G s))

theorem hEquivalent_identity (h : a.length = a'.length) :
    HEquivalent (identity P G a) (identity P G a') := by
  refine ⟨h, h, Equiv.refl _, fun i => Fin.elim0 i, fun u v x y => ?_⟩
  rw [incidence_identity, incidence_identity]
  constructor
  · intro k i
    exact k ⟨i, by have := i.isLt; omega⟩
  · intro k i
    exact k ⟨i, by have := i.isLt; omega⟩

theorem HEquivalent.whisker (p s : List α) {Δ : Diagram P G a b} {Γ : Diagram P G a' c}
    (h : HEquivalent Δ Γ) : HEquivalent (whisker p s Δ) (whisker p s Γ) :=
  (HEquivalent.refl _).tensor (h.tensor (HEquivalent.refl _))

theorem whisker_identity (p s a : List α) :
    HEquivalent (whisker p s (identity P G a)) (identity P G (p ++ a ++ s)) :=
  ((HEquivalent.refl _).tensor (hEquivalent_tensor_identity a s)).trans
    ((hEquivalent_tensor_identity p (a ++ s)).trans (hEquivalent_identity (by simp)))

theorem whisker_comp (p s : List α) (Δ : Diagram P G a b) (Γ : Diagram P G b c) :
    HEquivalent ((whisker p s Δ).comp (whisker p s Γ)) (whisker p s (Δ.comp Γ)) :=
  (tensor_comp_right p _ _).trans ((HEquivalent.refl _).tensor (tensor_comp_left Δ Γ s))

theorem whisker_whisker (p s p₀ s₀ : List α) (E : Diagram P G a b) :
    HEquivalent (whisker p s (whisker p₀ s₀ E)) (whisker (p ++ p₀) (s₀ ++ s) E) := by
  refine ((HEquivalent.refl _).tensor (tensor_assoc _ _ _)).trans ?_
  refine ((HEquivalent.refl _).tensor ((HEquivalent.refl _).tensor
    (tensor_assoc _ _ _))).trans ?_
  refine (tensor_assoc _ _ _).symm.trans ?_
  exact (hEquivalent_tensor_identity p p₀).tensor
    ((HEquivalent.refl _).tensor (hEquivalent_tensor_identity s₀ s))

theorem elementary_hEquivalent (p s : List α) (r : P.Name × Bool) :
    HEquivalent (elementary p s P G r) (whisker p s (elementary [] [] P G r)) := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (elementary p s P G r).cells ≃
      Fin (whisker p s (elementary [] [] P G r)).cells,
      ∀ i, f i = Fin.natAdd _ (Fin.castAdd _ i) :=
    ⟨Equiv.refl _, fun i => Fin.ext (Nat.zero_add _).symm⟩
  refine ⟨by simp, by simp, f, fun i => ?_, fun u w X Y => ?_⟩
  · rw [hf]
    exact (tensor_rule_natAdd (identity P G p) (tensor (elementary [] [] P G r)
      (identity P G s)) (Fin.castAdd _ i)).trans
        (tensor_rule_castAdd (elementary [] [] P G r) (identity P G s) i)
  · rw [incidence_tensor, incidence_tensor, incidence_identity, incidence_identity]
    refine (and_congr Iff.rfl (and_congr (incidence_elementary_iff _ _ _ _ _ _ _) Iff.rfl)).trans
      (Iff.trans ?_ (incidence_elementary_iff _ _ _ _ _ _ _).symm)
    simp only [shiftColours, List.length_nil, List.nil_append, List.append_nil, Nat.zero_add,
      Nat.not_lt_zero, false_implies, implies_true, true_and, and_true, Fin.forall_iff,
      Nat.add_assoc, Function.comp_def, and_assoc]
    have hf0 : ∀ j : Fin 1,
        f j = Fin.natAdd (identity P G p).cells (Fin.castAdd (identity P G s).cells j) := hf
    rw [hf0]
    exact Iff.rfl

theorem exists_readable_whisker [∀ s, Subsingleton (G s)] (p s : List α) {Δ : Diagram P G a b}
    (h : Δ.Readable .planar) :
    ∃ Δ' : Diagram P G (p ++ a ++ s) (p ++ b ++ s), Δ'.Readable .planar ∧
      HEquivalent Δ' (whisker p s Δ) := by
  induction h with
  | permutation Δ σ hp hg =>
    obtain ⟨hb, l, hl⟩ := straight_isomorphic Δ σ hp hg
    subst hb
    have hl1 : l = 1 := Subsingleton.elim _ _
    subst hl1
    refine ⟨identity P G _, readable_straight G _ 1, ?_⟩
    refine (whisker_identity p s _).symm.trans ?_
    exact HEquivalent.whisker p s (Equivalent.hEquivalent (Isomorphic.equivalent hl))
  | elementary Δ he =>
    obtain ⟨p₀, s₀, r, rfl, rfl, hc, hr, hl, hedge⟩ := he
    have hiso := elementary_isomorphic p₀ s₀ r Δ hc hr hl hedge
    refine ⟨recast (elementary (p ++ p₀) (s₀ ++ s) P G r) (by simp) (by simp),
      Readable.recast (.elementary _ (isElementary_elementary _ _ _ G r)) _ _, ?_⟩
    refine (hEquivalent_recast _ _ _).trans ((elementary_hEquivalent _ _ r).trans ?_)
    refine (whisker_whisker p s p₀ s₀ _).symm.trans (HEquivalent.whisker p s ?_)
    exact (elementary_hEquivalent p₀ s₀ r).symm.trans
      (Equivalent.hEquivalent (Isomorphic.equivalent hiso))
  | composite Δ₁ Δ₂ Δ _ _ hc ih₁ ih₂ =>
    obtain ⟨Δ₁', h₁, k₁⟩ := ih₁
    obtain ⟨Δ₂', h₂, k₂⟩ := ih₂
    refine ⟨Δ₁'.comp Δ₂', h₁.comp h₂, (k₁.comp k₂).trans ((whisker_comp p s Δ₁ Δ₂).trans ?_)⟩
    exact HEquivalent.whisker p s (Equivalent.hEquivalent (IsComposite.equivalent hc))

end

end B0196
