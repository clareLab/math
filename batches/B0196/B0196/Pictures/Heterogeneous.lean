module

public import B0196.Pictures.Recast
public import B0196.Pictures.Monoidal

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d a' b' c' d' : List α}

def HEquivalent (Δ : Diagram P G a b) (Γ : Diagram P G a' b') : Prop :=
  a.length = a'.length ∧ b.length = b'.length ∧
    ∃ f : Fin Δ.cells ≃ Fin Γ.cells, (∀ i, Γ.rule (f i) = Δ.rule i) ∧
      ∀ u v x y, Γ.Incidence u v x y ↔ Δ.Incidence (u ∘ f) (v ∘ f) x y

namespace HEquivalent

theorem refl (Δ : Diagram P G a b) : HEquivalent Δ Δ :=
  ⟨rfl, rfl, Equiv.refl _, fun _ => rfl, fun _ _ _ _ => Iff.rfl⟩

theorem symm {Δ : Diagram P G a b} {Γ : Diagram P G a' b'} (h : HEquivalent Δ Γ) :
    HEquivalent Γ Δ := by
  obtain ⟨ha, hb, f, hf, hw⟩ := h
  refine ⟨ha.symm, hb.symm, f.symm, fun i => ?_, fun u v x y => ?_⟩
  · rw [← hf, Equiv.apply_symm_apply]
  · rw [hw]
    simp [Function.comp_def]

theorem trans {Δ : Diagram P G a b} {Γ : Diagram P G a' b'} {Θ : Diagram P G c d}
    (h : HEquivalent Δ Γ) (k : HEquivalent Γ Θ) : HEquivalent Δ Θ := by
  obtain ⟨ha, hb, f, hf, hw⟩ := h
  obtain ⟨ka, kb, g, hg, kw⟩ := k
  refine ⟨ha.trans ka, hb.trans kb, f.trans g, fun i => ?_, fun u v x y => ?_⟩
  · rw [Equiv.trans_apply, hg, hf]
  · rw [kw, hw]
    rfl

theorem equivalent {Δ Γ : Diagram P G a b} (h : HEquivalent Δ Γ) : Δ.Equivalent Γ :=
  h.2.2

end HEquivalent

theorem Equivalent.hEquivalent {Δ Γ : Diagram P G a b} (h : Δ.Equivalent Γ) :
    HEquivalent Δ Γ :=
  ⟨rfl, rfl, h⟩

theorem hEquivalent_recast (Δ : Diagram P G a b) (h : a = a') (h' : b = b') :
    HEquivalent (recast Δ h h') Δ :=
  ⟨by rw [h], by rw [h'], Equiv.refl _, fun _ => rfl,
    fun u v x y => (incidence_recast Δ h h' u v x y).symm⟩

theorem HEquivalent.recast_left {Δ : Diagram P G a b} {Γ : Diagram P G a' b'}
    (hΔ : HEquivalent Δ Γ) (h : a = a') (h' : b = b') : (recast Δ h h').Equivalent Γ :=
  ((hEquivalent_recast Δ h h').trans hΔ).equivalent

theorem HEquivalent.comp {Δ₁ : Diagram P G a b} {Δ₂ : Diagram P G b c}
    {Γ₁ : Diagram P G a' b'} {Γ₂ : Diagram P G b' c'} (h₁ : HEquivalent Δ₁ Γ₁)
    (h₂ : HEquivalent Δ₂ Γ₂) : HEquivalent (Δ₁.comp Δ₂) (Γ₁.comp Γ₂) := by
  obtain ⟨ha, -, f, hf, hfi⟩ := h₁
  obtain ⟨-, hc, g, hg, hgi⟩ := h₂
  obtain ⟨k, k1, k2⟩ : ∃ k : Fin (Δ₁.comp Δ₂).cells ≃ Fin (Γ₁.comp Γ₂).cells,
      (∀ i, k (Fin.castAdd _ i) = Fin.castAdd _ (f i)) ∧
      (∀ i, k (Fin.natAdd _ i) = Fin.natAdd _ (g i)) :=
    ⟨finSumCongr f g, finSumCongr_castAdd f g, finSumCongr_natAdd f g⟩
  refine ⟨ha, hc, k, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => rw [k1, comp_rule_castAdd, comp_rule_castAdd, hf]
    | right i => rw [k2, comp_rule_natAdd, comp_rule_natAdd, hg]
  · intro u v x z
    rw [incidence_comp, incidence_comp]
    refine exists_congr fun y => ?_
    rw [hfi, hgi]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨?_, ?_⟩
      · convert h₁ using 1 <;> funext i
        · exact congrArg u (k1 i)
        · exact congrArg v (k1 i)
      · convert h₂ using 1 <;> funext i
        · exact congrArg u (k2 i)
        · exact congrArg v (k2 i)
    · rintro ⟨h₁, h₂⟩
      refine ⟨?_, ?_⟩
      · convert h₁ using 1 <;> funext i
        · exact (congrArg u (k1 i)).symm
        · exact (congrArg v (k1 i)).symm
      · convert h₂ using 1 <;> funext i
        · exact (congrArg u (k2 i)).symm
        · exact (congrArg v (k2 i)).symm

omit [∀ x, Group (G x)] in
theorem shiftColours_congr {k l : ℕ} (h : k = l) (x : Colours G) :
    shiftColours k x = shiftColours l x := by
  rw [h]

theorem HEquivalent.tensor {Δ : Diagram P G a b} {Δ' : Diagram P G a' b'}
    {Γ : Diagram P G c d} {Γ' : Diagram P G c' d'} (hΔ : HEquivalent Δ Δ')
    (hΓ : HEquivalent Γ Γ') :
    HEquivalent (B0196.tensor Δ Γ)
      (B0196.tensor Δ' Γ') := by
  obtain ⟨ha, hb, f, hf, hfi⟩ := hΔ
  obtain ⟨hc, hd, g, hg, hgi⟩ := hΓ
  obtain ⟨k, k1, k2⟩ : ∃ k : Fin (B0196.tensor Δ Γ).cells ≃
      Fin (B0196.tensor Δ' Γ').cells,
      (∀ i, k (Fin.castAdd _ i) = Fin.castAdd _ (f i)) ∧
      (∀ i, k (Fin.natAdd _ i) = Fin.natAdd _ (g i)) :=
    ⟨finSumCongr f g, finSumCongr_castAdd f g, finSumCongr_natAdd f g⟩
  refine ⟨by simp [ha, hc], by simp [hb, hd], k, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => rw [k1, tensor_rule_castAdd, tensor_rule_castAdd, hf]
    | right i => rw [k2, tensor_rule_natAdd, tensor_rule_natAdd, hg]
  · intro u v x y
    rw [incidence_tensor, incidence_tensor, hfi, hgi, shiftColours_congr ha,
      shiftColours_congr hb]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨?_, ?_⟩
      · convert h₁ using 1 <;> funext i
        · exact congrArg u (k1 i)
        · exact congrArg v (k1 i)
      · convert h₂ using 1 <;> funext i
        · exact congrArg u (k2 i)
        · exact congrArg v (k2 i)
    · rintro ⟨h₁, h₂⟩
      refine ⟨?_, ?_⟩
      · convert h₁ using 1 <;> funext i
        · exact (congrArg u (k1 i)).symm
        · exact (congrArg v (k1 i)).symm
      · convert h₂ using 1 <;> funext i
        · exact (congrArg u (k2 i)).symm
        · exact (congrArg v (k2 i)).symm

omit [∀ x, Group (G x)] in
theorem shiftColours_add (k l : ℕ) (x : Colours G) :
    shiftColours (k + l) x = shiftColours l (shiftColours k x) := by
  funext i
  simp [shiftColours, Nat.add_assoc]

omit [∀ x, Group (G x)] in
theorem shiftColours_zero (x : Colours G) : shiftColours 0 x = x := by
  funext i
  simp [shiftColours]

def assocEquiv (k l m : ℕ) : Fin ((k + l) + m) ≃ Fin (k + (l + m)) :=
  finCongr (Nat.add_assoc k l m)

omit [∀ x, Group (G x)] in
theorem tensor_cells (Δ : Diagram P G a b) (Γ : Diagram P G c d) :
    (tensor Δ Γ).cells = Δ.cells + Γ.cells := rfl

theorem tensor_assoc (A : Diagram P G a a') (B : Diagram P G b b') (C : Diagram P G c c') :
    HEquivalent (tensor (tensor A B) C) (tensor A (tensor B C)) := by
  obtain ⟨k, k1, k2, k3⟩ : ∃ k : Fin (tensor (tensor A B) C).cells ≃
      Fin (tensor A (tensor B C)).cells,
      (∀ i, k (Fin.castAdd _ (Fin.castAdd _ i)) = Fin.castAdd _ i) ∧
      (∀ i, k (Fin.castAdd _ (Fin.natAdd _ i)) = Fin.natAdd _ (Fin.castAdd _ i)) ∧
      (∀ i, k (Fin.natAdd _ i) = Fin.natAdd _ (Fin.natAdd _ i)) :=
    ⟨assocEquiv A.cells B.cells C.cells, fun i => Fin.ext rfl, fun i => Fin.ext rfl,
      fun i => Fin.ext (Nat.add_assoc _ _ _)⟩
  refine ⟨by simp, by simp, k, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        rw [k1]
        simp [tensor, tensorRule]
      | right i =>
        rw [k2]
        simp [tensor, tensorRule]
    | right i =>
      rw [k3]
      simp [tensor, tensorRule]
  · intro u v x y
    simp only [incidence_tensor, List.length_append, shiftColours_add, Function.comp_def, k1, k2,
      k3, and_assoc]
    exact Iff.rfl

theorem cells_identity (a : List α) : (identity P G a).cells = 0 := rfl

theorem tensor_nil_left (Δ : Diagram P G a b) :
    HEquivalent (tensor (identity P G []) Δ) Δ := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (tensor (identity P G []) Δ).cells ≃ Fin Δ.cells,
      ∀ i, f (Fin.natAdd _ i) = i :=
    ⟨finCongr (Nat.zero_add _), fun i => Fin.ext (Nat.zero_add _)⟩
  refine ⟨rfl, rfl, f, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => exact Fin.elim0 i
    | right i => rw [tensor_rule_natAdd, hf]
  · intro u v x y
    rw [incidence_tensor, incidence_identity]
    simp only [List.length_nil, shiftColours_zero, Function.comp_def, hf]
    exact ⟨fun h => ⟨fun i => Fin.elim0 i, h⟩, fun h => h.2⟩

theorem tensor_nil_right (Δ : Diagram P G a b) :
    HEquivalent (tensor Δ (identity P G [])) Δ := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (tensor Δ (identity P G [])).cells ≃ Fin Δ.cells,
      ∀ i, f (Fin.castAdd _ i) = i :=
    ⟨finCongr (Nat.add_zero _), fun i => Fin.ext rfl⟩
  refine ⟨by simp, by simp, f, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => rw [tensor_rule_castAdd, hf]
    | right i => exact Fin.elim0 i
  · intro u v x y
    rw [incidence_tensor, incidence_identity]
    simp only [Function.comp_def, hf]
    exact ⟨fun h => ⟨h, fun i => Fin.elim0 i⟩, fun h => h.1⟩

theorem hEquivalent_tensor_identity (a c : List α) :
    HEquivalent (tensor (identity P G a) (identity P G c)) (identity P G (a ++ c)) :=
  Equivalent.hEquivalent (tensor_identity a c)

theorem hEquivalent_identity_comp (Δ : Diagram P G a b) :
    HEquivalent ((identity P G a).comp Δ) Δ :=
  Equivalent.hEquivalent (identity_comp Δ)

theorem hEquivalent_comp_identity (Δ : Diagram P G a b) :
    HEquivalent (Δ.comp (identity P G b)) Δ :=
  Equivalent.hEquivalent (comp_identity Δ)

theorem hEquivalent_comp_assoc (Δ : Diagram P G a b) (Γ : Diagram P G b c)
    (Θ : Diagram P G c d) : HEquivalent ((Δ.comp Γ).comp Θ) (Δ.comp (Γ.comp Θ)) :=
  Equivalent.hEquivalent (comp_assoc Δ Γ Θ)

theorem hEquivalent_tensor_comp (Δ : Diagram P G a b) (Δ' : Diagram P G b b')
    (Γ : Diagram P G c d) (Γ' : Diagram P G d d') :
    HEquivalent (tensor (Δ.comp Δ') (Γ.comp Γ')) ((tensor Δ Γ).comp (tensor Δ' Γ')) :=
  Equivalent.hEquivalent (tensor_comp Δ Δ' Γ Γ')

theorem tensor_comp_left (Δ : Diagram P G a b) (Δ' : Diagram P G b b') (c : List α) :
    HEquivalent ((tensor Δ (identity P G c)).comp (tensor Δ' (identity P G c)))
      (tensor (Δ.comp Δ') (identity P G c)) :=
  (hEquivalent_tensor_comp Δ Δ' (identity P G c) (identity P G c)).symm.trans
    ((HEquivalent.refl _).tensor (hEquivalent_identity_comp _))

theorem tensor_comp_right (a : List α) (Γ : Diagram P G c d) (Γ' : Diagram P G d d') :
    HEquivalent ((tensor (identity P G a) Γ).comp (tensor (identity P G a) Γ'))
      (tensor (identity P G a) (Γ.comp Γ')) :=
  (hEquivalent_tensor_comp (identity P G a) (identity P G a) Γ Γ').symm.trans
    ((hEquivalent_identity_comp _).tensor (HEquivalent.refl _))

theorem interchange_left (Δ : Diagram P G a b) (Γ : Diagram P G c d) :
    HEquivalent ((tensor Δ (identity P G c)).comp (tensor (identity P G b) Γ)) (tensor Δ Γ) :=
  (hEquivalent_tensor_comp Δ (identity P G b) (identity P G c) Γ).symm.trans
    ((hEquivalent_comp_identity Δ).tensor (hEquivalent_identity_comp Γ))

theorem interchange_right (Δ : Diagram P G a b) (Γ : Diagram P G c d) :
    HEquivalent ((tensor (identity P G a) Γ).comp (tensor Δ (identity P G d))) (tensor Δ Γ) :=
  (hEquivalent_tensor_comp (identity P G a) Δ Γ (identity P G d)).symm.trans
    ((hEquivalent_identity_comp Δ).tensor (hEquivalent_comp_identity Γ))

theorem interchange (Δ : Diagram P G a b) (Γ : Diagram P G c d) :
    HEquivalent ((tensor Δ (identity P G c)).comp (tensor (identity P G b) Γ))
      ((tensor (identity P G a) Γ).comp (tensor Δ (identity P G d))) :=
  (interchange_left Δ Γ).trans (interchange_right Δ Γ).symm

end

end B0196
