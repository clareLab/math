module

public import B0188.ProP.FrattiniSubgroup

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Series

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (hp : (p : R) ∈ I)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

theorem magnus_chain (x y : X) (g : G) (hg : g * (b.generators x)⁻¹ = b.generators y) :
    magnus I hp hG b g - 1 - letter x = letter y + letter y * letter x := by
  rw [show g = b.generators y * b.generators x from (mul_inv_eq_iff_eq_mul.mp hg),
    map_mul, magnus_generator, magnus_generator, add_mul, one_mul, mul_add, mul_one]
  abel

theorem weighted_conjugation (d : X → ℕ) (hd : ∀ i, 0 < d i) (x : X) (g : G)
    (hg : (∃ y, d x < d y ∧ g * (b.generators x)⁻¹ = b.generators y) ∨
      (d x = 1 ∧ g * (b.generators x)⁻¹ ∈
        closure (Subgroup.closure (frattiniGenerators p G) : Set G))) (w : List X) :
    let a := (magnus I hp hG b g - 1 - letter x).coeff w
    ((w.map d).sum < d x → a = 0) ∧ ((w.map d).sum ≤ d x → a ∈ I) := by
  classical
  dsimp only
  rcases hg with ⟨y, hy, he⟩ | ⟨h1, he⟩
  · have hz : (w.map d).sum ≤ d x → (magnus I hp hG b g - 1 - letter x).coeff w = 0 := by
      intro hw
      rw [magnus_chain I hp hG b x y g he, coeff_add]
      cases w with
      | nil =>
        rw [coeff_letter_mul_nil]
        simp [letter]
      | cons z w =>
        have hn : z ≠ y := by
          intro h
          subst z
          simp only [List.map_cons, List.sum_cons] at hw
          omega
        rw [coeff_letter_mul]
        simp [letter, hn]
    exact ⟨fun h => hz h.le, fun h => by rw [hz h]; exact I.zero_mem⟩
  · have h0 : (magnus I hp hG b g - 1 - letter x).coeff [] = 0 := by
      simp [coeff_sub, magnus_constant, coeff_one, letter]
    cases w with
    | nil => exact ⟨fun _ => h0, fun _ => by rw [h0]; exact I.zero_mem⟩
    | cons y w =>
      simp only [List.map_cons, List.sum_cons]
      have hy := hd y
      refine ⟨fun _ => by omega, fun hw => ?_⟩
      cases w with
      | cons z w =>
        simp only [List.map_cons, List.sum_cons] at hw
        have := hd z
        omega
      | nil =>
        let h := g * (b.generators x)⁻¹
        have heq : g = h * b.generators x := by simp [h]
        have hl := magnus_linear_mem I hp hG b y h he
        rw [heq, coeff_sub, coeff_sub, magnus_linear_mul, magnus_generator, coeff_add]
        simpa [coeff_one] using hl

end B0188
