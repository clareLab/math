module

public import B0127.Groups.Folner
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace B0127.Groups

variable {G : Type*} [Group G]

open scoped Classical in
noncomputable def leftPerm (A : Finset G) (g : G) : Equiv.Perm A :=
  Equiv.extendSubtype (p := fun a : A => g * (a : G) ∈ A) (q := fun b : A => g⁻¹ * (b : G) ∈ A)
    { toFun := fun a => ⟨⟨g * a.1, a.2⟩, by simp⟩
      invFun := fun b => ⟨⟨g⁻¹ * b.1, b.2⟩, by simp⟩
      left_inv := fun a => by
        apply Subtype.ext
        apply Subtype.ext
        simp
      right_inv := fun b => by
        apply Subtype.ext
        apply Subtype.ext
        simp }

theorem leftPerm_apply_of_mem (A : Finset G) (g : G) (a : A) (h : g * (a : G) ∈ A) :
    (leftPerm A g a : G) = g * a := by
  classical
  simp only [leftPerm]
  rw [Equiv.extendSubtype_apply_of_mem _ a h]
  rfl

theorem card_filter_univ_le {α : Type*} (A : Finset α) (P : α → Prop) [DecidablePred P] :
    ((Finset.univ : Finset A).filter fun a : A => P a).card ≤ (A.filter P).card :=
  Finset.card_le_card_of_injOn Subtype.val (fun a ha => by
      rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
      exact ⟨a.2, ha.2⟩) fun a _ b _ h => Subtype.ext h

open scoped Classical in
theorem FolnerCondition.exists_perm (hG : FolnerCondition G) (F : Finset G) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : Finset G, A.Nonempty ∧
      (∀ g ∈ F, ∀ h ∈ F, (((Finset.univ : Finset A).filter fun a =>
        leftPerm A (g * h) a ≠ leftPerm A g (leftPerm A h a)).card : ℝ) ≤ 2 * ε * A.card) ∧
      ∀ g ∈ F, g ≠ 1 →
        (((Finset.univ : Finset A).filter fun a => leftPerm A g a = a).card : ℝ) ≤
          ε * A.card := by
  obtain ⟨A, hA0, hA⟩ := hG.exists_finset (F ∪ (F ×ˢ F).image fun p => p.1 * p.2) hε
  refine ⟨A, hA0, fun g hg h hh => ?_, fun g hg hg1 => ?_⟩
  · have hsub : ((Finset.univ : Finset A).filter fun a =>
        leftPerm A (g * h) a ≠ leftPerm A g (leftPerm A h a)) ⊆
        ((Finset.univ : Finset A).filter fun a => h * (a : G) ∉ A) ∪
          (Finset.univ : Finset A).filter fun a => g * h * (a : G) ∉ A := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_contra hc
      have h1 : h * (a : G) ∈ A := not_not.mp fun h1 => hc (Or.inl ⟨Finset.mem_univ _, h1⟩)
      have h2 : g * h * (a : G) ∈ A :=
        not_not.mp fun h2 => hc (Or.inr ⟨Finset.mem_univ _, h2⟩)
      apply ha.2
      apply Subtype.ext
      have e1 := leftPerm_apply_of_mem A h a h1
      have e2 : g * ((leftPerm A h a : A) : G) ∈ A := by rw [e1, ← mul_assoc]; exact h2
      rw [leftPerm_apply_of_mem A (g * h) a h2, leftPerm_apply_of_mem A g _ e2, e1, mul_assoc]
    have c1 := card_filter_univ_le A (fun x => h * x ∉ A)
    have c2 := card_filter_univ_le A (fun x => g * h * x ∉ A)
    have b1 := hA h (Finset.mem_union_left _ hh)
    have b2 := hA (g * h) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, rfl⟩))
    have c3 := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (add_le_add c1 c2)
    have c4 : ((((Finset.univ : Finset A).filter fun a =>
        leftPerm A (g * h) a ≠ leftPerm A g (leftPerm A h a)).card : ℕ) : ℝ) ≤
        ((A.filter fun x => h * x ∉ A).card : ℝ) +
          ((A.filter fun x => g * h * x ∉ A).card : ℝ) := by
      exact_mod_cast c3
    linarith
  · have hsub : ((Finset.univ : Finset A).filter fun a => leftPerm A g a = a) ⊆
        (Finset.univ : Finset A).filter fun a => g * (a : G) ∉ A := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, fun h1 => hg1 ?_⟩
      have e := leftPerm_apply_of_mem A g a h1
      rw [ha.2] at e
      exact mul_right_cancel (e.symm.trans (one_mul _).symm)
    have c1 := (Finset.card_le_card hsub).trans (card_filter_univ_le A (fun x => g * x ∉ A))
    have b1 := hA g (Finset.mem_union_left _ hg)
    have c2 : ((((Finset.univ : Finset A).filter fun a => leftPerm A g a = a).card : ℕ) : ℝ) ≤
        ((A.filter fun x => g * x ∉ A).card : ℝ) := by
      exact_mod_cast c1
    linarith

end B0127.Groups
