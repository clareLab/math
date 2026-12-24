module

public import B0101.Certificates

@[expose] public section

namespace B0101

open Finset

def quadraticRoots (c p : ℕ) : Finset ℕ := {x ∈ range p | p ∣ x ^ 2 + c}

theorem quadraticRoots_subset (c p : ℕ) : quadraticRoots c p ⊆ range p := filter_subset _ _

theorem mem_quadraticRoots {c p x : ℕ} : x ∈ quadraticRoots c p ↔ x < p ∧ p ∣ x ^ 2 + c := by
  rw [quadraticRoots, mem_filter, mem_range]

theorem card_quadraticRoots_le_two {p : ℕ} (hp : p.Prime) (c : ℕ) :
    #(quadraticRoots c p) ≤ 2 := by
  have := Fact.mk hp
  rcases (quadraticRoots c p).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h, card_empty]
    omega
  · have hsub : quadraticRoots c p ⊆ {x₀, ((-(x₀ : ZMod p)).val)} := by
      intro x hx
      rw [mem_quadraticRoots] at hx hx₀
      have h1 : ((x : ZMod p)) ^ 2 = ((x₀ : ZMod p)) ^ 2 := by
        have e1 : ((x ^ 2 + c : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hx.2
        have e2 : ((x₀ ^ 2 + c : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hx₀.2
        push_cast at e1 e2
        linear_combination e1 - e2
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
      · rw [mem_insert]
        left
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx.1,
          Nat.mod_eq_of_lt hx₀.1] at this
      · rw [mem_insert, mem_singleton]
        right
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hx.1] at this
    exact (card_le_card hsub).trans (card_le_two)

theorem two_le_card_quadraticRoots {p c r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : ¬ p ∣ c)
    (hr : p ∣ r ^ 2 + c) : 2 ≤ #(quadraticRoots c p) := by
  have hp0 := hp.pos
  set x := r % p with hx
  have hxp : x < p := Nat.mod_lt r hp0
  have hxr : x ≡ r [MOD p] := Nat.mod_modEq r p
  have hroot : ∀ y, y ≡ r [MOD p] ∨ y + r ≡ 0 [MOD p] → p ∣ y ^ 2 + c := by
    intro y hy
    rcases hy with hy | hy
    · exact Nat.modEq_zero_iff_dvd.1 (((hy.pow 2).add_right c).trans (Nat.modEq_zero_iff_dvd.2 hr))
    · have h1 : (y ^ 2 + c : ℤ) = (y + r) * (y - r) + (r ^ 2 + c) := by ring
      have h2 : (p : ℤ) ∣ (y + r : ℕ) := Int.natCast_dvd_natCast.2 (Nat.modEq_zero_iff_dvd.1 hy)
      have h3 : (p : ℤ) ∣ (r ^ 2 + c : ℕ) := Int.natCast_dvd_natCast.2 hr
      have h4 : (p : ℤ) ∣ (y ^ 2 + c : ℕ) := by
        push_cast at h2 h3 ⊢
        rw [h1]
        exact dvd_add (dvd_mul_of_dvd_left h2 _) h3
      exact Int.natCast_dvd_natCast.1 h4
  have hx0 : x ≠ 0 := by
    intro h0
    have : p ∣ r := by
      rw [hx] at h0
      exact Nat.dvd_of_mod_eq_zero h0
    have : p ∣ r ^ 2 := dvd_pow this (by norm_num)
    exact hc ((Nat.dvd_add_right this).1 hr)
  have hmem1 : x ∈ quadraticRoots c p := mem_quadraticRoots.2 ⟨hxp, hroot x (Or.inl hxr)⟩
  have hmem2 : p - x ∈ quadraticRoots c p := by
    refine mem_quadraticRoots.2 ⟨by omega, hroot _ (Or.inr ?_)⟩
    have : p - x + r ≡ p - x + x [MOD p] := Nat.ModEq.add_left _ hxr.symm
    refine this.trans ?_
    rw [Nat.sub_add_cancel hxp.le]
    exact Nat.modEq_zero_iff_dvd.2 dvd_rfl
  have hne : x ≠ p - x := by
    intro h
    have h2 : p = 2 * x := by omega
    have : 2 ∣ p := ⟨x, h2⟩
    rcases (Nat.dvd_prime hp).1 this with h | h
    · omega
    · exact hp2 h.symm
  calc 2 = #({x, p - x} : Finset ℕ) := (card_pair hne).symm
    _ ≤ #(quadraticRoots c p) := card_le_card (by
        intro y hy
        rw [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hmem1
        · exact hmem2)

theorem card_quadraticRoots_one_eq_two {p : ℕ} (hp : p.Prime) (h4 : p ≡ 1 [MOD 4]) :
    2 ≤ #(quadraticRoots 1 p) := by
  obtain ⟨r, hr⟩ := exists_dvd_sq_add_one hp h4
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd h4 (by decide)
  exact two_le_card_quadraticRoots hp hp2 (Nat.Prime.not_dvd_one hp) hr

theorem card_quadraticRoots_three_eq_two {p : ℕ} (hp : p.Prime) (h3 : p ≡ 1 [MOD 3])
    (hp3 : 3 < p) : 2 ≤ #(quadraticRoots 3 p) := by
  obtain ⟨s, hs⟩ := exists_dvd_sq_add_three hp h3 hp3
  have hp2 : p ≠ 2 := by omega
  have hc : ¬ p ∣ 3 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  exact two_le_card_quadraticRoots hp hp2 hc hs

def productRoots (p : ℕ) : Finset ℕ := {x ∈ range p | p ∣ (x ^ 2 + 1) * (x ^ 2 + 3)}

theorem productRoots_eq_union {p : ℕ} (hp : p.Prime) :
    productRoots p = quadraticRoots 1 p ∪ quadraticRoots 3 p := by
  ext x
  simp only [productRoots, quadraticRoots, mem_filter, mem_union, mem_range,
    Nat.Prime.dvd_mul hp]
  tauto

theorem card_productRoots_le {p : ℕ} (hp : p.Prime) : #(productRoots p) ≤ 4 := by
  rw [productRoots_eq_union hp]
  exact (card_union_le _ _).trans
    (Nat.add_le_add (card_quadraticRoots_le_two hp 1) (card_quadraticRoots_le_two hp 3))

theorem productRoots_two : productRoots 2 = {1} := by decide

theorem productRoots_three : productRoots 3 = {0} := by decide

end B0101
