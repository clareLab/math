module

public import B0073.LazebnikUstimenko.Neighbor

@[expose] public section

namespace B0073

variable {F : Type*} [Field F]

theorem rightNeighbor_congr (y : F) :
    ∀ (m : ℕ) {l l' : ℕ → F}, (∀ i ≤ m, l i = l' i) → rightNeighbor l y m = rightNeighbor l' y m
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | t + 2, l, l', h => by
    simp only [rightNeighbor]
    rw [h (t + 2) le_rfl, h t (by omega), h 0 (by omega),
      rightNeighbor_congr y t fun i hi => h i (by omega)]

theorem rightNeighbor_add_self (l : ℕ → F) (y : F) (t : ℕ) :
    rightNeighbor l y (t + 2) + l (t + 2) =
      if (t + 2) % 4 = 2 ∨ (t + 2) % 4 = 3 then y * l t else l 0 * rightNeighbor l y t := by
  simp only [rightNeighbor]
  ring

theorem rightNeighbor_affine (l : ℕ → F) :
    ∀ m, ∃ α β : F, ∀ y, rightNeighbor l y m = α + β * y
  | 0 => ⟨0, 1, fun y => by simp [rightNeighbor]⟩
  | 1 => ⟨0, 0, fun y => by simp [rightNeighbor]⟩
  | t + 2 => by
    obtain ⟨α, β, h⟩ := rightNeighbor_affine l t
    by_cases hc : (t + 2) % 4 = 2 ∨ (t + 2) % 4 = 3
    · refine ⟨-l (t + 2), l t, fun y => ?_⟩
      simp only [rightNeighbor, ite_eq_left hc]
      ring
    · refine ⟨-l (t + 2) + l 0 * α, l 0 * β, fun y => ?_⟩
      simp only [rightNeighbor, ite_eq_right hc]
      rw [h y]
      ring

theorem leftNeighbor_congr (x : F) :
    ∀ (m : ℕ) {r r' : ℕ → F}, (∀ i ≤ max m 2, r i = r' i) →
      leftNeighbor r x m = leftNeighbor r' x m
  | 0, _, _, _ => rfl
  | 1, r, r', h => by
    simp only [leftNeighbor]
    rw [h 2 (by omega), h 0 (by omega)]
  | t + 2, r, r', h => by
    simp only [leftNeighbor]
    rw [h (t + 2) (by omega), h t (by omega), h 0 (by omega),
      leftNeighbor_congr x t fun i hi => h i (by omega)]

theorem leftNeighbor_add_self (r : ℕ → F) (x : F) (t : ℕ) :
    leftNeighbor r x (t + 2) + r (t + 2) =
      if (t + 2) % 4 = 2 ∨ (t + 2) % 4 = 3 then r 0 * leftNeighbor r x t else x * r t := by
  simp only [leftNeighbor]
  ring

theorem leftNeighbor_frobenius_affine (φ : F →+* F) (hφ : ∀ ξ, φ (φ ξ) = ξ) (r : ℕ → F) :
    ∀ m, ∃ α β : F, ∀ ξ, φ (leftNeighbor r (φ ξ) m) = α + β * ξ
  | 0 => ⟨0, 1, fun ξ => by simp [leftNeighbor, hφ]⟩
  | 1 => ⟨-φ (r 2), φ (r 0), fun ξ => by simp [leftNeighbor, hφ]⟩
  | t + 2 => by
    obtain ⟨α, β, h⟩ := leftNeighbor_frobenius_affine φ hφ r t
    by_cases hc : (t + 2) % 4 = 2 ∨ (t + 2) % 4 = 3
    · refine ⟨-φ (r (t + 2)) + φ (r 0) * α, φ (r 0) * β, fun ξ => ?_⟩
      simp only [leftNeighbor, ite_eq_left hc, map_add, map_neg, map_mul]
      rw [h ξ]
      ring
    · refine ⟨-φ (r (t + 2)), φ (r t), fun ξ => ?_⟩
      simp only [leftNeighbor, ite_eq_right hc, map_add, map_neg, map_mul, hφ]
      ring

end B0073
