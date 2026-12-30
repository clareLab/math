module

public import B0187.Groups.Elimination

@[expose] public section

namespace B0187

noncomputable section

open Statements

variable {A R S : Type*} [Ring A] [Ring R] [Group S]

theorem corner_left_mul (f : A →+* R) {p : R}
    {c : A} {z : R} (hc : p * z * p = f c * p) (x : A) :
    f x * p * z * p = f (x * c) * p := by
  rw [mul_assoc (f x) p, mul_assoc (f x), hc, map_mul, mul_assoc]

theorem corner_right_mul (f : A →+* R) {p : R} (hp : ∀ a, p * f a = f a * p)
    {c : A} {z : R} (hc : p * z * p = f c * p) (x : A) :
    p * z * (f x * p) = f (c * x) * p := by
  rw [← hp x, ← mul_assoc, hc, mul_assoc, hp, map_mul, mul_assoc]

theorem corner_mul_ne_zero (f : A →+* R) {p : R} (hp : ∀ a, p * f a = f a * p)
    (hp' : p * p = p) (hinj : ∀ a, f a * p = 0 → a = 0)
    {y x : A} (h : y * x ≠ 0) : f y * p * (f x * p * p) ≠ 0 := by
  rw [mul_assoc (f x), hp', ← mul_assoc, mul_assoc (f y) p, hp x,
    ← mul_assoc, mul_assoc, hp', ← map_mul]
  exact fun he => h (hinj _ he)

variable [IsSimpleRing A] [IsSimpleRing R] {r : RankFunction A}

theorem trivial_of_corner (φ : ElementaryGroup 5 R →* S) (g : ElementaryGroup 5 R)
    (hg : φ g = 1) (i l j h k : Fin 5) (hil : i ≠ l) (hij : i ≠ j) (hih : i ≠ h)
    (hik : i ≠ k) (hlj : l ≠ j) (hlh : l ≠ h) (hlk : l ≠ k) (hjh : j ≠ h)
    (hjk : j ≠ k) (hhk : h ≠ k)
    (hr : IsSylvesterRank r) (hf : r.IsFaithful) (hv : IsVonNeumannRegular A)
    (f : A →+* R) (p : R) (hp : ∀ a, p * f a = f a * p) (hp' : p * p = p)
    (hinj : ∀ a, f a * p = 0 → a = 0) (a b c d : A)
    (ha : p * elementaryMatrix g i i * p = f a * p)
    (hb : p * elementaryMatrix g l i * p = f b * p)
    (hc : p * elementaryMatrix g⁻¹ j h * p = f c * p)
    (hd : p * elementaryMatrix g⁻¹ j k * p = f d * p)
    (hb' : b ≠ 0) (u : ElementaryGroup 5 R) : φ u = 1 := by
  obtain ⟨x, z, hx, hxz⟩ := exists_left_relation hr hf hv a b hb'
  obtain ⟨y, w, hyw, he⟩ := exists_right_relation hr hf hv c d
  have he₁ : f x * p * elementaryMatrix g i i * p + f z * p * elementaryMatrix g l i * p = 0 := by
    rw [corner_left_mul f ha, corner_left_mul f hb, ← add_mul, ← map_add,
      hxz, map_zero, zero_mul]
  have he₂ (v : A) : p * elementaryMatrix g⁻¹ j h * (f (y * v) * p) +
      p * elementaryMatrix g⁻¹ j k * (f (w * v) * p) = 0 := by
    rw [corner_right_mul f hp hc, corner_right_mul f hp hd, ← add_mul, ← map_add,
      ← mul_assoc, ← mul_assoc, ← add_mul, he, zero_mul, map_zero, zero_mul]
  rcases hyw with hy | hw
  · obtain ⟨v, hne⟩ := exists_mul_middle hy hx
    exact trivial_of_relations φ g hg i l j h k hil hij hih hik hlj hlh hlk hjh hjk hhk
      _ _ _ _ _ he₁ (he₂ v) (corner_mul_ne_zero f hp hp' hinj hne) u
  · obtain ⟨v, hne⟩ := exists_mul_middle hw hx
    exact trivial_of_relations φ g hg i l j k h hil hij hik hih hlj hlk hlh hjk hjh hhk.symm
      _ _ _ _ _ he₁ ((add_comm _ _).trans (he₂ v)) (corner_mul_ne_zero f hp hp' hinj hne) u

end

end B0187
