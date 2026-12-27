module

public import B0166.Semigroup.SignedLetters
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.CharP.Basic

@[expose] public section

noncomputable section

namespace B0166

open Finset

theorem choose_prime_pow_mul_modEq (p : ℕ) [hp : Fact p.Prime] (a m : ℕ) :
    (p ^ a * m).choose (p ^ a) ≡ m [MOD p] := by
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p ^ (a + 1) * m)
      (k := p ^ (a + 1)) (p := p)
    have hp0 : 0 < p := hp.out.pos
    have e1 : p ^ (a + 1) * m % p = 0 := by
      rw [pow_succ, mul_comm (p ^ a) p, mul_assoc, Nat.mul_mod_right]
    have e2 : p ^ (a + 1) % p = 0 := by rw [pow_succ, Nat.mul_mod_left]
    have e3 : p ^ (a + 1) * m / p = p ^ a * m := by
      rw [pow_succ, mul_comm (p ^ a) p, mul_assoc, Nat.mul_div_cancel_left _ hp0]
    have e4 : p ^ (a + 1) / p = p ^ a := by
      rw [pow_succ, Nat.mul_div_cancel _ hp0]
    rw [e1, e2, e3, e4, Nat.choose_zero_right, one_mul] at h
    exact h.trans ih

section

variable (N n q j : ℕ) [NeZero N]

def cyclicClasses (x : ZMod N) : Finset (ZMod N → ℕ) :=
  insert (Pi.single x n)
    ((Icc 1 j).image fun s : ℕ => twoLetterWord x (x + (s : ZMod N)) (n - q) q)

end

variable {N n q j : ℕ} [NeZero N]

omit [NeZero N] in
theorem letter_ne_shift (x : ZMod N) {s : ℕ} (h1 : 0 < s) (h2 : s < N) :
    x ≠ x + (s : ZMod N) := by
  intro h
  have : (s : ZMod N) = 0 := by linear_combination -h
  exact natCast_zmod_ne_zero h1 h2 this

theorem cyclicClasses_disjoint (hq : 0 < q) (hqn : q < n) (hjN : 2 * j < N) :
    ∀ x y α, α ∈ cyclicClasses N n q j x → α ∈ cyclicClasses N n q j y → x = y := by
  intro x y α hx hy
  simp only [cyclicClasses, mem_insert, mem_image, mem_Icc] at hx hy
  rcases hx with rfl | ⟨s, hs, rfl⟩ <;> rcases hy with h | ⟨s', hs', h⟩
  · by_contra hne
    have := congrFun h x
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
    omega
  · exact absurd h.symm (single_ne_twoLetterWord (letter_ne_shift y (by omega) (by omega))
      (by omega) hq)
  · exact absurd h.symm (single_ne_twoLetterWord (letter_ne_shift x (by omega) (by omega))
      (by omega) hq)
  · rcases twoLetterWord_eq (letter_ne_shift y (by omega) (by omega))
      (letter_ne_shift x (by omega) (by omega)) (by omega) hq (by omega) hq h with
      ⟨e, -⟩ | ⟨e1, e2, -⟩
    · exact e.symm
    · exfalso
      have hsum : ((s + s' : ℕ) : ZMod N) = 0 := by
        push_cast
        linear_combination e2 - e1
      exact natCast_zmod_ne_zero (by omega) (by omega) hsum

omit [NeZero N] in
theorem cyclicWord_injective (hq : 0 < q) (hqn : q < n) (hjN : 2 * j < N) (x : ZMod N) :
    Set.InjOn (fun s : ℕ => twoLetterWord x (x + (s : ZMod N)) (n - q) q) (Icc 1 j) := by
  intro s hs s' hs' h
  simp only [coe_Icc, Set.mem_Icc] at hs hs'
  rcases twoLetterWord_eq (letter_ne_shift x (by omega) (by omega))
    (letter_ne_shift x (by omega) (by omega)) (by omega) hq (by omega) hq h with
    ⟨-, e2, -⟩ | ⟨e1, -⟩
  · exact natCast_zmod_inj (by omega) (by omega) (add_left_cancel e2)
  · exact absurd e1 (letter_ne_shift x (by omega) (by omega))

theorem cyclicClasses_sum {F : Type*} [Field F] (hq : 0 < q) (hqn : q < n) (hjN : 2 * j < N)
    (hrel : ((1 + j * n.choose q : ℕ) : F) = 0) (x : ZMod N) :
    ∑ α ∈ cyclicClasses N n q j x, (Nat.multinomial univ α : F) *
      ∏ g, (fun _ : ZMod N => (1 : F)) g ^ α g = 0 := by
  have hnot : Pi.single x n ∉ (Icc 1 j).image
      (fun s : ℕ => twoLetterWord x (x + (s : ZMod N)) (n - q) q) := by
    simp only [mem_image, mem_Icc, not_exists, not_and]
    intro s hs h
    exact single_ne_twoLetterWord (letter_ne_shift x (by omega) (by omega)) (by omega) hq h.symm
  rw [cyclicClasses, sum_insert hnot, sum_image (cyclicWord_injective hq hqn hjN x),
    multinomial_pure]
  have hterm : ∀ s ∈ Icc 1 j,
      (Nat.multinomial univ (twoLetterWord x (x + (s : ZMod N)) (n - q) q) : F) *
        ∏ g, (fun _ : ZMod N => (1 : F)) g ^ twoLetterWord x (x + (s : ZMod N)) (n - q) q g =
      (n.choose q : F) := by
    intro s hs
    simp only [mem_Icc] at hs
    rw [multinomial_twoLetterWord (letter_ne_shift x (by omega) (by omega))]
    simp only [one_pow, prod_const_one, mul_one]
    rw [Nat.sub_add_cancel hqn.le, Nat.choose_symm hqn.le]
  rw [sum_congr rfl hterm, sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [one_pow, prod_const_one, Nat.cast_one, one_mul, Nat.add_sub_cancel]
  push_cast at hrel ⊢
  linear_combination hrel

open scoped Classical in
theorem cyclicExample (F : Type) [Field F] (p : ℕ) [CharP F p] (hp : p.Prime) (n : ℕ)
    (hn : 0 < n) (hnp : ¬ ∃ a : ℕ, n = p ^ a) :
    ∃ (S : Type) (_ : SemigroupWithZero S),
      IsMulCommutative S ∧ Finite S ∧ ProductsVanish (fun x y : S => x * y) (n + 1) ∧
      ∃ X : Finset S, X.card = 2 * p - 1 ∧ 0 ∉ X ∧ InjectivePowers n (X : Set S) ∧
        (∑ x ∈ X, contractedOf F x) ≠ 0 ∧ contractedPow n (∑ x ∈ X, contractedOf F x) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  set N := 2 * p - 1 with hN
  have : NeZero N := ⟨by omega⟩
  set a := n.factorization p
  set q := p ^ a
  have hqdvd : q ∣ n := Nat.ordProj_dvd n p
  set m := n / q
  have hnqm : n = q * m := (Nat.mul_div_cancel' hqdvd).symm
  have hq0 : 0 < q := pow_pos hp.pos a
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hnqm; omega
  have hm1 : m ≠ 1 := fun h => hnp ⟨a, by rw [hnqm, h, mul_one]⟩
  have hqn : q < n := by
    rw [hnqm]
    have : 2 ≤ m := by omega
    nlinarith
  have hcop : Nat.Coprime p m := Nat.coprime_ordCompl hp hn.ne'
  have hb : n.choose q ≡ m [MOD p] := by
    rw [hnqm]
    exact choose_prime_pow_mul_modEq p a m
  have hbne : (n.choose q : ZMod p) ≠ 0 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hb, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp.one_lt.ne' (hcop.eq_one_of_dvd h)
  have hndvd : ¬ p ∣ n.choose q := fun h => hbne ((ZMod.natCast_eq_zero_iff _ _).mpr h)
  have hcopb : Nat.Coprime (n.choose q) p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd)
  have hinv : (n.choose q : ZMod p) * ((n.choose q : ZMod p))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ hcopb
  obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = (-((n.choose q : ZMod p))⁻¹).val := ⟨_, rfl⟩
  have hjcast : (j : ZMod p) = -((n.choose q : ZMod p))⁻¹ := by
    rw [hjdef, ZMod.natCast_zmod_val]
  have hj0 : 0 < j := by
    rw [hjdef, Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]
    intro h
    have h1 := hinv
    rw [neg_eq_zero.mp h, mul_zero] at h1
    exact zero_ne_one h1
  have hjp : j < p := by
    rw [hjdef]
    exact ZMod.val_lt _
  have hrelp : ((1 + j * n.choose q : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [hjcast]
    have h1 := hinv
    linear_combination -h1
  have hrel : ((1 + j * n.choose q : ℕ) : F) = 0 :=
    (CharP.cast_eq_zero_iff F p _).mpr ((ZMod.natCast_eq_zero_iff _ _).mp hrelp)
  have hn2 : 2 ≤ n := by omega
  have hjN : 2 * j < N := by omega
  let C := cyclicClasses N n q j
  have hdisj := cyclicClasses_disjoint (N := N) (n := n) hq0 hqn hjN
  have hdeg : ∀ x, ∀ α ∈ C x, wordDegree α = n := by
    intro x α hα
    simp only [C, cyclicClasses, mem_insert, mem_image] at hα
    rcases hα with rfl | ⟨s, -, rfl⟩
    · exact WordSemigroup.wordDegree_single x n
    · rw [wordDegree_twoLetterWord]
      omega
  have hpure : ∀ x, Pi.single x n ∈ C x := fun x => mem_insert_self _ _
  let S := WordSemigroup (ZMod N) n (WordSemigroup.classIndex C)
  let X : Finset S := univ.image (WordSemigroup.letter hn2)
  have hsum : ∑ x ∈ X, contractedOf F x =
      ∑ g, (fun _ : ZMod N => (1 : F)) g • contractedOf F (WordSemigroup.letter hn2 g : S) := by
    rw [WordSemigroup.sum_letters_image C hn2]
    simp only [one_smul]
  refine ⟨S, inferInstance, inferInstance, inferInstance,
    WordSemigroup.productsVanish (by omega), X, ?_, ?_,
    WordSemigroup.injectivePowers_letters C hn2 hdisj hpure, ?_, ?_⟩
  · rw [card_image_of_injective _ (WordSemigroup.letter_injective hn2), card_univ, ZMod.card]
  · simp only [X, mem_image, mem_univ, true_and, not_exists]
    exact fun g h => WordSemigroup.letter_ne_zero hn2 g h
  · rw [hsum]
    exact WordSemigroup.letters_sum_ne_zero C hn2 _ 0 one_ne_zero
  · rw [hsum]
    exact WordSemigroup.contractedPow_letters_zero C hn2 hdisj hdeg _
      (cyclicClasses_sum hq0 hqn hjN hrel)

end B0166
