module

public import B0199.Moment.Means.PaddedMean

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Sums
open scoped BigOperators ComplexConjugate

open scoped Classical in
def restrictedValue (G : Prop) (z : ℂ) : ℂ := if G then z else 0

theorem norm_restrictedValue_le {G : Prop} {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖restrictedValue G z‖ ≤ 1 := by
  unfold restrictedValue
  split_ifs
  · exact hz
  · simp

theorem restrictedValue_of {G : Prop} (h : G) (z : ℂ) : restrictedValue G z = z := by
  unfold restrictedValue
  rw [ite_eq_left h]

theorem restricted_mean_decay (l : List Axis) (A B C E : Type) [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [Fintype C] [Fintype E] [Nonempty C] [Nonempty E]
    (D : Points l → A → B → ℂ) (P : Points l → A → B → Prop)
    (c : Points l → Points l → A → C) (d : Points l → Points l → B → E)
    (S : Points l → Points l → A → B → ℂ) (G : Points l → Points l → A → B → Prop)
    (K : Points l → Points l → Points l → ℝ)
    (hD : ∀ x a b, ‖D x a b‖ ≤ 1) (hP : ∀ x a b, ¬ P x a b → D x a b = 0)
    (hS : ∀ x y a b, ‖S x y a b‖ ≤ 1)
    (hclose : ∀ x y a r b s, apart l x y → a ≠ r → b ≠ s →
      c x y a = c x y r → d x y b = d x y s → boundary l P x y a r b s → P x a b)
    (hbox : ∀ x y a r b s, apart l x y → a ≠ r → b ≠ s →
      c x y a = c x y r → d x y b = d x y s → boundary l P x y a r b s → P x a b →
      (G x y a b ∧ G x y a s ∧ G x y r b ∧ G x y r s) ∧
      box (derivative l D x y) a r b s =
        S x y a b * conj (S x y r b) * conj (S x y a s) * S x y r s)
    (hK0 : ∀ y x z, 0 ≤ K y x z)
    (hK : ∀ y x z, apart l x y → apart l z y → apart l x z →
      majorant (derivative l (fun x' a b => restrictedValue (G x' y a b) (S x' y a b)) x z)
        (K y x z))
    {α ε β : ℝ} (hα : 1 ≤ α) (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (hcard : (Fintype.card (C × E) : ℝ) ≤ Real.exp β)
    (hmean : (𝔼 y, 𝔼 x, 𝔼 z, K y x z) + 3 * inverseSizeSum l ≤ α * Real.exp (-ε))
    (hsize : inverseSizeSum l + inverseSize A + inverseSize B ≤ α * Real.exp (-ε)) :
    ‖mean l D‖ ≤ 2 * α * Real.exp (3 * β) * Real.exp (-ε / 2 ^ (2 * l.length + 2)) :=
  padded_mean_decay l A B C E D P c d
    (fun y x a b => restrictedValue (G x y a b) (S x y a b))
    (fun y x r s a =>
      conj (restrictedValue (G x y a s) (S x y a s)) * restrictedValue (G x y r s) (S x y r s))
    (fun y x r s b => conj (restrictedValue (G x y r b) (S x y r b))) K hD hP
    (fun y x a b => norm_restrictedValue_le (hS x y a b))
    (fun y x r s a => by
      rw [norm_mul, Complex.norm_conj]
      simpa using mul_le_mul (norm_restrictedValue_le (hS x y a s))
        (norm_restrictedValue_le (hS x y r s)) (norm_nonneg _) zero_le_one)
    (fun y x r s b => by
      rw [Complex.norm_conj]
      exact norm_restrictedValue_le (hS x y r b))
    hclose
    (fun x y a r b s hxy har hbs hc hd hbd hPab => by
      obtain ⟨⟨g₁, g₂, g₃, g₄⟩, hb⟩ := hbox x y a r b s hxy har hbs hc hd hbd hPab
      show box (derivative l D x y) a r b s =
        conj (restrictedValue (G x y a s) (S x y a s)) * restrictedValue (G x y r s) (S x y r s) *
          conj (restrictedValue (G x y r b) (S x y r b)) * restrictedValue (G x y a b) (S x y a b)
      rw [hb, restrictedValue_of g₁, restrictedValue_of g₂, restrictedValue_of g₃,
          restrictedValue_of g₄]
      ring)
    hK0 hK hα hε hβ hcard hmean hsize

end B0199.Moment.Means
