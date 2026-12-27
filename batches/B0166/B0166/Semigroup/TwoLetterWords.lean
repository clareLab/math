module

public import B0166.Semigroup.Example

@[expose] public section

noncomputable section

namespace B0166

open Finset

def twoLetterWord {G : Type*} [DecidableEq G] (a b : G) (k l : ℕ) : G → ℕ :=
  Pi.single a k + Pi.single b l

def threeLetterWord {G : Type*} [DecidableEq G] (a b c : G) (k l m : ℕ) : G → ℕ :=
  Pi.single a k + Pi.single b l + Pi.single c m

variable {G : Type*} [DecidableEq G]

theorem twoLetterWord_apply_left {a b : G} (hab : a ≠ b) (k l : ℕ) :
    twoLetterWord a b k l a = k := by
  simp [twoLetterWord, hab]

theorem twoLetterWord_apply_right {a b : G} (hab : a ≠ b) (k l : ℕ) :
    twoLetterWord a b k l b = l := by
  simp [twoLetterWord, Ne.symm hab]

theorem twoLetterWord_apply_other {a b c : G} (hca : c ≠ a) (hcb : c ≠ b) (k l : ℕ) :
    twoLetterWord a b k l c = 0 := by
  simp [twoLetterWord, hca, hcb]

theorem twoLetterWord_eq {x z y w : G} {k l k' l' : ℕ} (hxz : x ≠ z) (hyw : y ≠ w)
    (hk : 0 < k) (hl : 0 < l) (hk' : 0 < k') (_hl' : 0 < l')
    (h : twoLetterWord x z k l = twoLetterWord y w k' l') :
    (x = y ∧ z = w ∧ k = k' ∧ l = l') ∨ (x = w ∧ z = y ∧ k = l' ∧ l = k') := by
  have hx := congrFun h x
  rw [twoLetterWord_apply_left hxz] at hx
  by_cases hxy : x = y
  · subst hxy
    rw [twoLetterWord_apply_left hyw] at hx
    have hz := congrFun h z
    rw [twoLetterWord_apply_right hxz] at hz
    by_cases hzw : z = w
    · exact Or.inl ⟨rfl, hzw, hx, by subst hzw; rwa [twoLetterWord_apply_right hyw] at hz⟩
    · rw [twoLetterWord_apply_other (Ne.symm hxz) hzw] at hz
      omega
  · by_cases hxw : x = w
    · subst hxw
      rw [twoLetterWord_apply_right hyw] at hx
      have hy := congrFun h y
      rw [twoLetterWord_apply_left hyw] at hy
      by_cases hzy : z = y
      · subst hzy
        rw [twoLetterWord_apply_right hxz] at hy
        exact Or.inr ⟨rfl, rfl, hx, hy⟩
      · rw [twoLetterWord_apply_other (Ne.symm hxy) (Ne.symm hzy)] at hy
        omega
    · rw [twoLetterWord_apply_other hxy hxw] at hx
      omega

theorem single_ne_twoLetterWord {x y w : G} {n k l : ℕ} (hyw : y ≠ w) (hk : 0 < k)
    (hl : 0 < l) : Pi.single x n ≠ twoLetterWord y w k l := by
  intro h
  have hy := congrFun h y
  have hw := congrFun h w
  rw [twoLetterWord_apply_left hyw] at hy
  rw [twoLetterWord_apply_right hyw] at hw
  by_cases hyx : y = x
  · subst hyx
    rw [Pi.single_apply, ite_eq_right (Ne.symm hyw)] at hw
    omega
  · rw [Pi.single_apply, ite_eq_right hyx] at hy
    omega

theorem wordDegree_twoLetterWord [Fintype G] (a b : G) (k l : ℕ) :
    wordDegree (twoLetterWord a b k l) = k + l := by
  rw [twoLetterWord, wordDegree_add, WordSemigroup.wordDegree_single,
    WordSemigroup.wordDegree_single]

theorem multinomial_twoLetterWord [Fintype G] {a b : G} (hab : a ≠ b) (k l : ℕ) :
    Nat.multinomial univ (twoLetterWord a b k l) = (k + l).choose k := by
  have hspec := Nat.multinomial_spec univ (twoLetterWord a b k l)
  have hsum : ∑ g, twoLetterWord a b k l g = k + l := wordDegree_twoLetterWord a b k l
  have hprod : ∏ g, (twoLetterWord a b k l g).factorial = k.factorial * l.factorial := by
    rw [← Finset.prod_subset (subset_univ {a, b}), prod_pair hab,
      twoLetterWord_apply_left hab, twoLetterWord_apply_right hab]
    intro g _ hg
    simp only [mem_insert, mem_singleton, not_or] at hg
    rw [twoLetterWord_apply_other hg.1 hg.2, Nat.factorial_zero]
  rw [hsum, hprod] at hspec
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
  rw [Nat.add_sub_cancel_left] at hc
  have hpos : 0 < k.factorial * l.factorial := Nat.mul_pos (Nat.factorial_pos k)
    (Nat.factorial_pos l)
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [hspec, ← hc]
  ring

theorem prod_pow_twoLetterWord [Fintype G] {R : Type*} [CommMonoid R] {a b : G} (hab : a ≠ b)
    (s : G → R) (k l : ℕ) : ∏ g, s g ^ twoLetterWord a b k l g = s a ^ k * s b ^ l := by
  rw [← Finset.prod_subset (subset_univ {a, b}), prod_pair hab,
    twoLetterWord_apply_left hab, twoLetterWord_apply_right hab]
  intro g _ hg
  simp only [mem_insert, mem_singleton, not_or] at hg
  rw [twoLetterWord_apply_other hg.1 hg.2, pow_zero]

theorem prod_pow_single [Fintype G] {R : Type*} [CommMonoid R] (s : G → R) (a : G) (k : ℕ) :
    ∏ g, s g ^ (Pi.single a k : G → ℕ) g = s a ^ k := by
  rw [Fintype.prod_eq_single a]
  · rw [Pi.single_eq_same]
  · intro g hg
    rw [Pi.single_eq_of_ne hg, pow_zero]

theorem multinomial_pure [Fintype G] (a : G) (k : ℕ) :
    Nat.multinomial univ (Pi.single a k : G → ℕ) = 1 :=
  Nat.multinomial_single univ a k

end B0166
