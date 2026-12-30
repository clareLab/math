module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Algebra.Group.Action.Defs

@[expose] public section

namespace B0192

open Set

variable {A : Type*} [LinearOrder A]

noncomputable def signedCard (x y : A) : ℤ := ((Ico x y).ncard : ℤ) - (Ico y x).ncard

variable (hf : ∀ a b : A, (Ico a b).Finite)

include hf in
theorem signedCard_eq_sub {a x y : A} (hx : a ≤ x) (hy : a ≤ y) :
    signedCard x y = ((Ico a y).ncard : ℤ) - (Ico a x).ncard := by
  have he {b c : A} (h : a ≤ b) (h' : b ≤ c) :
      (Ico a c).ncard = (Ico a b).ncard + (Ico b c).ncard := by
    rw [← Ico_union_Ico_eq_Ico h h', ncard_union_eq Ico_disjoint_Ico_same (hf _ _) (hf _ _)]
  unfold signedCard
  rcases le_total x y with h | h
  · rw [Ico_eq_empty_of_le h, ncard_empty, he hx h]
    omega
  rw [Ico_eq_empty_of_le h, ncard_empty, he hy h]
  omega

include hf in
theorem signedCard_add (x y z : A) :
    signedCard x y + signedCard y z = signedCard x z := by
  let a := min x (min y z)
  have hx : a ≤ x := min_le_left _ _
  have hy : a ≤ y := (min_le_right _ _).trans (min_le_left _ _)
  have hz : a ≤ z := (min_le_right _ _).trans (min_le_right _ _)
  rw [signedCard_eq_sub hf hx hy, signedCard_eq_sub hf hy hz, signedCard_eq_sub hf hx hz]
  omega

include hf in
theorem eq_of_signedCard_eq_zero {x y : A} (h : signedCard x y = 0) : x = y := by
  unfold signedCard at h
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have := (ncard_pos (hf x y)).mpr ⟨x, le_rfl, hxy⟩
    rw [Ico_eq_empty_of_le hxy.le, ncard_empty] at h
    omega
  · exact hxy
  have := (ncard_pos (hf y x)).mpr ⟨y, le_rfl, hxy⟩
  rw [Ico_eq_empty_of_le hxy.le, ncard_empty] at h
  omega

theorem signedCard_map (f : A → A) (hs : StrictMono f) (ht : Function.Surjective f)
    (x y : A) : signedCard (f x) (f y) = signedCard x y := by
  have he (a b) : BijOn f (Ico a b) (Ico (f a) (f b)) := by
    refine ⟨fun _ h => ⟨hs.monotone h.1, hs h.2⟩, hs.injective.injOn, ?_⟩
    intro z hz
    obtain ⟨c, rfl⟩ := ht z
    exact ⟨c, ⟨hs.le_iff_le.mp hz.1, hs.lt_iff_lt.mp hz.2⟩, rfl⟩
  rw [signedCard, signedCard, (he x y).ncard_eq, (he y x).ncard_eq]

include hf in
theorem exists_character_of_ordered_action {G : Type*} [Group G] [MulAction G A]
    (x : A) (hm : ∀ g : G, StrictMono (fun a : A => g • a))
    (hx : ∀ g : G, g • x = x → g = 1) :
    ∃ χ : G →* Multiplicative ℤ, Function.Injective χ := by
  let χ (g : G) := Multiplicative.ofAdd (signedCard x (g • x))
  have he (g k : G) : χ (g * k) = χ g * χ k := by
    unfold χ
    rw [mul_smul, ← ofAdd_add, ← signedCard_add hf x (g • x) (g • k • x),
      signedCard_map (fun a => g • a) (hm g) (fun y => ⟨g⁻¹ • y, smul_inv_smul _ _⟩)]
  refine ⟨MonoidHom.mk' χ he, ?_⟩
  intro g k h
  have hh : χ (k⁻¹ * g) = 1 := by
    change MonoidHom.mk' χ he (k⁻¹ * g) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  exact inv_mul_eq_one.mp (hx _ (eq_of_signedCard_eq_zero hf (ofAdd_eq_one.mp hh)).symm) |>.symm

end B0192
