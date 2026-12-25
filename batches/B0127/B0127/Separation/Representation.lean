module

public import B0127.Separation.Permutation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Defs

@[expose] public section

namespace B0127

variable {m : ℕ}

@[simp] theorem translation_translation (x : ZMod 2 × ZMod 2) (u : Points m) :
    translation m x (translation m x u) = u := (translation m x).left_inv u

@[simp] theorem reflShear_reflShear (u : Points m) : reflShear m (reflShear m u) = u :=
  (reflShear m).left_inv u

@[simp] theorem reflShift_reflShift (u : Points m) : reflShift m (reflShift m u) = u :=
  (reflShift m).left_inv u

@[simp] theorem reflShift_translation (x : ZMod 2 × ZMod 2) (u : Points m) :
    reflShift m (translation m x u) = translation m x (reflShift m u) := rfl

@[simp] theorem reflShear_translation_left (u : Points m) :
    reflShear m (translation m (1, 0) (reflShear m u)) = translation m (1, 0) u :=
  Prod.ext (neg_neg _) (shear_add_shear_left u.2)

@[simp] theorem reflShear_translation_right (u : Points m) :
    reflShear m (translation m (0, 1) (reflShear m u)) = translation m (1, 1) u :=
  Prod.ext (neg_neg _) (shear_add_shear_right u.2)

attribute [simp] doubling_reflShear

theorem translation_comm (x y : ZMod 2 × ZMod 2) (u : Points m) :
    translation m x (translation m y u) = translation m y (translation m x u) :=
  Prod.ext rfl (add_right_comm _ _ _)

theorem translation_three (u : Points m) :
    translation m (1, 0) (translation m (0, 1) (translation m (1, 1) u)) = u :=
  Prod.ext rfl (add_translations u.2)

variable (m)

def permRep : KBase → Equiv.Perm (Points m × Points m)
  | .a | .a' => (translation m (1, 0)).prodCongr (Equiv.refl _)
  | .b | .b' => (translation m (0, 1)).prodCongr (Equiv.refl _)
  | .e => (translation m (1, 1)).prodCongr (Equiv.refl _)
  | .t => 1
  | .y₁ => (reflShear m).prodCongr (Equiv.refl _)
  | .y₂ => (reflShift m).prodCongr (Equiv.refl _)
  | .w => (reflShift m * reflShear m * reflShift m).prodCongr (Equiv.refl _)
  | .s | .h₂ => Equiv.prodComm _ _
  | .p' | .p => (Equiv.refl _).prodCongr (reflShear m)
  | .q | .c => (Equiv.refl _).prodCongr (reflShift m)
  | .o => (reflShift m).prodCongr (reflShift m) * Equiv.prodComm _ _
  | .d => (reflShift m).prodCongr (reflShift m)
  | .z => (reflShear m).prodCongr (reflShift m)
  | .h₁ => (doubling m).prodCongr (doubling m)⁻¹ * Equiv.prodComm _ _

variable {m}

theorem permRep_sq (v : KBase) : permRep m v * permRep m v = 1 := by
  refine Equiv.ext fun x => ?_
  obtain ⟨u, u'⟩ := x
  cases v <;> simp [permRep]

theorem permRep_lin (l : Fin 4) :
    permRep m (linScope l 0) * permRep m (linScope l 1) =
        permRep m (linScope l 1) * permRep m (linScope l 0) ∧
      permRep m (linScope l 0) * permRep m (linScope l 2) =
        permRep m (linScope l 2) * permRep m (linScope l 0) ∧
      permRep m (linScope l 1) * permRep m (linScope l 2) =
        permRep m (linScope l 2) * permRep m (linScope l 1) ∧
      permRep m (linScope l 0) * permRep m (linScope l 1) * permRep m (linScope l 2) = 1 := by
  fin_cases l
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Equiv.ext fun x => ?_ <;> obtain ⟨u, u'⟩ := x
    · exact Prod.ext (translation_comm _ _ u) rfl
    · exact Prod.ext (translation_comm _ _ u) rfl
    · exact Prod.ext (translation_comm _ _ u) rfl
    · exact Prod.ext (translation_three u) rfl
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Equiv.ext fun x => ?_ <;> obtain ⟨u, u'⟩ := x <;>
      simp [linScope, permRep]

theorem permRep_conj (κ : Fin 11) (h4 : κ ≠ 4) (h10 : κ ≠ 10) :
    permRep m (conjI κ) * permRep m (conjJ κ) * permRep m (conjI κ) = permRep m (conjK κ) := by
  refine Equiv.ext fun x => ?_
  obtain ⟨u, u'⟩ := x
  fin_cases κ <;> simp_all [conjI, conjJ, conjK, permRep]

theorem permRep_comm (κ : Fin 11) :
    permRep m (conjJ κ) * permRep m (conjK κ) = permRep m (conjK κ) * permRep m (conjJ κ) := by
  refine Equiv.ext fun x => ?_
  obtain ⟨u, u'⟩ := x
  fin_cases κ <;> simp [conjJ, conjK, permRep, translation_comm]

theorem permRep_k11_apply {u u' : Points m}
    (hu : ((doubling m)⁻¹ u).1 ≠ (m : ZMod (2 * m + 1))) :
    (permRep m .h₁ * permRep m .q * permRep m .h₁) (u, u') = permRep m .w (u, u') := by
  have h := doubling_reflShift hu
  have hd : (doubling m) ((doubling m)⁻¹ u) = u := by simp
  rw [hd] at h
  simpa [permRep] using h

theorem card_k11_le :
    (Finset.univ.filter fun x : Points m × Points m =>
      (permRep m .h₁ * permRep m .q * permRep m .h₁) x ≠ permRep m .w x).card ≤
        2 * 2 * Fintype.card (Points m) := by
  have hsub : (Finset.univ.filter fun x : Points m × Points m =>
      (permRep m .h₁ * permRep m .q * permRep m .h₁) x ≠ permRep m .w x) ⊆
        (Finset.univ : Finset ((ZMod 2 × ZMod 2) × Points m)).image
          fun p => (doubling m ((m : ZMod (2 * m + 1)), p.1), p.2) := by
    intro x hx
    obtain ⟨u, u'⟩ := x
    rw [Finset.mem_filter] at hx
    have hu : ((doubling m)⁻¹ u).1 = (m : ZMod (2 * m + 1)) := by
      by_contra hne
      exact hx.2 (permRep_k11_apply hne)
    rw [Finset.mem_image]
    refine ⟨(((doubling m)⁻¹ u).2, u'), Finset.mem_univ _, ?_⟩
    have h1 : ((m : ZMod (2 * m + 1)), ((doubling m)⁻¹ u).2) = (doubling m)⁻¹ u :=
      Prod.ext hu.symm rfl
    simp only [h1]
    simp
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset ((ZMod 2 × ZMod 2) × Points m)).card := Finset.card_image_le
    _ = 2 * 2 * Fintype.card (Points m) := by
      rw [Finset.card_univ, Fintype.card_prod (ZMod 2 × ZMod 2) (Points m),
        Fintype.card_prod (ZMod 2) (ZMod 2), ZMod.card]

end B0127
