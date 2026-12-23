module

public import B0075.DegreeReduction.Inverse
public import B0075.Polynomial.GroupRing

@[expose] public section

namespace B0075

open Finset

variable {Z A : Type*} [AddCommGroup Z] [Fintype Z] [DecidableEq Z] [AddCommGroup A]
  [DecidableEq A]

theorem card_le_two_pow_mul_card_support (r : ℕ) :
    ∀ f : Z → A, IsNonclassicalPoly r f → (∃ x, f x ≠ 0) →
      Fintype.card Z ≤ 2 ^ r * #(univ.filter fun x => f x ≠ 0) := by
  induction r with
  | zero =>
    intro f hf ⟨x₀, hx₀⟩
    have hc : ∀ x, f x = f 0 := isNonclassicalPoly_zero_const hf
    have h0 : f 0 ≠ 0 := by rwa [← hc x₀]
    have : (univ.filter fun x => f x ≠ 0) = univ := by
      ext x
      simp [hc x, h0]
    rw [this, pow_zero, one_mul, card_univ]
  | succ r ih =>
    intro f hf ⟨x₀, hx₀⟩
    by_cases hconst : ∀ x, f x = f 0
    · have h0 : f 0 ≠ 0 := by rwa [← hconst x₀]
      have : (univ.filter fun x => f x ≠ 0) = univ := by
        ext x
        simp [hconst x, h0]
      rw [this, card_univ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · push Not at hconst
      obtain ⟨y, hy⟩ := hconst
      have hdeg := hf.fwdDiff (y - 0)
      rw [Nat.add_sub_cancel] at hdeg
      have hne : ∃ x, fwdDiff (y - 0) f x ≠ 0 := ⟨0, by
        simp only [fwdDiff, sub_zero, zero_add]
        exact sub_ne_zero.2 hy⟩
      have h1 := ih _ hdeg hne
      have hsub : (univ.filter fun x => fwdDiff (y - 0) f x ≠ 0) ⊆
          (univ.filter fun x => f x ≠ 0) ∪
            (univ.filter fun x => f x ≠ 0).image (fun w => w - (y - 0)) := by
        intro z hz
        have hz' := (mem_filter.1 hz).2
        simp only [fwdDiff] at hz'
        by_cases hfz : f z = 0
        · rw [hfz, sub_zero] at hz'
          exact mem_union_right _ (mem_image.2 ⟨z + (y - 0), mem_filter.2 ⟨mem_univ _, hz'⟩,
            by abel⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hfz⟩)
      have h2 : #(univ.filter fun x => fwdDiff (y - 0) f x ≠ 0) ≤
          2 * #(univ.filter fun x => f x ≠ 0) := by
        have h3 := (card_le_card hsub).trans (card_union_le _ _)
        have h4 := card_image_le (s := univ.filter fun x => f x ≠ 0) (f := fun w => w - (y - 0))
        omega
      calc Fintype.card Z ≤ 2 ^ r * #(univ.filter fun x => fwdDiff (y - 0) f x ≠ 0) := h1
        _ ≤ 2 ^ r * (2 * #(univ.filter fun x => f x ≠ 0)) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ (r + 1) * #(univ.filter fun x => f x ≠ 0) := by ring

omit [DecidableEq A] in
theorem card_le_two_pow_mul_card_fibre {C : Type*} [AddCommGroup C] [Finite C] [DecidableEq C]
    {p c D : ℕ} (hp : p.Prime) (hC : Nat.card C = p ^ c) {L : Z → C}
    (hL : IsNonclassicalPoly D L) (z₀ : Z) :
    Fintype.card Z ≤ 2 ^ (D * (1 * Nat.card C ^ 2 - 1)) * #(univ.filter fun x => L x = L z₀) := by
  have hA : ∀ x : ZMod p, p ^ 1 • x = 0 := fun x => by
    rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have : Fact p.Prime := ⟨hp⟩
  have hR := isNonclassicalPoly_comp hp hC hA hL (fun c => if c = L z₀ then (1 : ZMod p) else 0)
  have h := card_le_two_pow_mul_card_support _ _ hR ⟨z₀, by simp⟩
  have hset : (univ.filter fun x => (if L x = L z₀ then (1 : ZMod p) else 0) ≠ 0) =
      univ.filter fun x => L x = L z₀ := by
    ext x
    by_cases hx : L x = L z₀ <;> simp [hx]
  rwa [hset] at h

end B0075
