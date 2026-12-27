module

public import B0166.Semigroup.Words
public import B0166.Contracted.Frobenius
public import Mathlib.Algebra.Order.Antidiag.Pi

@[expose] public section

noncomputable section

namespace B0166

open Finset

namespace WordSemigroup

variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ} {o : (G → ℕ) → Option G}

theorem wordDegree_single (g : G) (k : ℕ) : wordDegree (Pi.single g k) = k := by
  simp [wordDegree]

theorem classOf_single_mul (g : G) {k : ℕ} (hk : 1 ≤ k) :
    (classOf (Pi.single g 1) : WordSemigroup G n o) * classOf (Pi.single g k) =
      classOf (Pi.single g (k + 1)) := by
  rw [classOf_mul (by rw [wordDegree_single]; omega) (by rw [wordDegree_single]; omega),
    ← Pi.single_add, add_comm]

theorem semigroupPower_letter (hn : 2 ≤ n) (g : G) {k : ℕ} (hk : 1 ≤ k) :
    semigroupPower k (letter hn g : WordSemigroup G n o) = classOf (Pi.single g k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exact letter_eq_classOf hn g
    · rw [semigroupPower, positivePower_succ _ hk', ← semigroupPower, ih hk',
        letter_eq_classOf hn g, classOf_single_mul g hk']

variable {K : Type*} [CommRing K]

abbrev wordProduct (K : Type*) [CommRing K] (G : Type*) [Fintype G] (n : ℕ)
    (o : (G → ℕ) → Option G) :=
  contractedProduct K (WordSemigroup G n o)

abbrev wordUnit (K : Type*) [CommRing K] (G : Type*) [Fintype G] (n : ℕ)
    (o : (G → ℕ) → Option G) (x : ContractedSemigroupAlgebra K (WordSemigroup G n o)) :=
  toUnitization (wordProduct K G n o) contractedProduct_commAssoc x

omit [DecidableEq G] in
theorem wordUnit_add (x y : ContractedSemigroupAlgebra K (WordSemigroup G n o)) :
    wordUnit K G n o (x + y) = wordUnit K G n o x + wordUnit K G n o y :=
  toUnitization_add _ _ x y

omit [DecidableEq G] in
theorem wordUnit_zero : wordUnit K G n o 0 = 0 :=
  toUnitization_zero _ _

omit [DecidableEq G] in
theorem wordUnit_smul (c : K) (x : ContractedSemigroupAlgebra K (WordSemigroup G n o)) :
    wordUnit K G n o (c • x) = c • wordUnit K G n o x :=
  toUnitization_smul _ _ c x

omit [DecidableEq G] in
theorem wordUnit_mul (x y : ContractedSemigroupAlgebra K (WordSemigroup G n o)) :
    wordUnit K G n o (wordProduct K G n o x y) = wordUnit K G n o x * wordUnit K G n o y :=
  toUnitization_mul _ _ x y

omit [DecidableEq G] in
theorem wordUnit_pow {k : ℕ} (hk : 1 ≤ k) (x : ContractedSemigroupAlgebra K (WordSemigroup G n o)) :
    wordUnit K G n o x ^ k = wordUnit K G n o (power (wordProduct K G n o) k x) :=
  toUnitization_pow _ _ hk x

omit [DecidableEq G] in
theorem wordUnit_sum {ι : Type*} (s : Finset ι)
    (f : ι → ContractedSemigroupAlgebra K (WordSemigroup G n o)) :
    wordUnit K G n o (∑ i ∈ s, f i) = ∑ i ∈ s, wordUnit K G n o (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wordUnit_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, wordUnit_add, ih]

omit [DecidableEq G] in
theorem wordUnit_of_mul (a b : WordSemigroup G n o) :
    wordUnit K G n o (contractedOf K a) * wordUnit K G n o (contractedOf K b) =
      wordUnit K G n o (contractedOf K (a * b)) := by
  rw [← wordUnit_mul, contractedProduct_of]

theorem wordUnit_letter_pow (hn : 2 ≤ n) (g : G) {k : ℕ} (hk : 1 ≤ k) :
    wordUnit K G n o (contractedOf K (letter hn g)) ^ k =
      wordUnit K G n o (contractedOf K (classOf (Pi.single g k))) := by
  rw [wordUnit_pow hk, ← contractedOf_power, semigroupPower_letter hn g hk]

theorem wordUnit_prod_pow (hn : 2 ≤ n) (α : G → ℕ) (hα : 0 < wordDegree α) :
    ∏ g, wordUnit K G n o (contractedOf K (letter hn g)) ^ α g =
      wordUnit K G n o (contractedOf K (classOf α)) := by
  have key : ∀ s : Finset G,
      ∏ g ∈ s, wordUnit K G n o (contractedOf K (letter hn g)) ^ α g =
        if wordDegree (fun g => if g ∈ s then α g else 0) = 0 then 1
        else wordUnit K G n o (contractedOf K (classOf fun g => if g ∈ s then α g else 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [wordDegree]
    | insert a s ha ih =>
      rw [prod_insert ha, ih]
      have hsplit : (fun g => if g ∈ insert a s then α g else 0) =
          Pi.single a (α a) + fun g => if g ∈ s then α g else 0 := by
        funext g
        by_cases hg : g = a
        · subst hg; simp [ha]
        · simp [hg]
      rw [hsplit, wordDegree_add, wordDegree_single]
      rcases Nat.eq_zero_or_pos (α a) with h0 | h0
      · rw [h0, pow_zero, one_mul, Pi.single_zero, zero_add, zero_add]
      · rw [wordUnit_letter_pow hn a h0]
        by_cases hs : wordDegree (fun g => if g ∈ s then α g else 0) = 0
        · have hz : (fun g => if g ∈ s then α g else 0) = 0 := by
            funext g
            exact (Finset.sum_eq_zero_iff.mp hs) g (mem_univ g)
          rw [ite_eq_left hs, mul_one, ite_eq_right (by omega), hz, add_zero]
        · rw [ite_eq_right hs, ite_eq_right (by omega), wordUnit_of_mul,
            classOf_mul (by rw [wordDegree_single]; omega) (by omega)]
  have := key univ
  simp only [mem_univ, ite_true] at this
  rw [this, ite_eq_right (Nat.pos_iff_ne_zero.mp hα)]

theorem power_letters (hn : 2 ≤ n) (c : G → K) :
    power (wordProduct K G n o) n (∑ g, c g • contractedOf K (letter hn g)) =
      ∑ α ∈ piAntidiag univ n,
        ((Nat.multinomial univ α : K) * ∏ g, c g ^ α g) • contractedOf K (classOf α) := by
  apply toUnitization_injective (wordProduct K G n o) contractedProduct_commAssoc
  rw [← toUnitization_pow _ _ (by omega : 1 ≤ n)]
  change wordUnit K G n o _ ^ n = wordUnit K G n o _
  rw [wordUnit_sum, wordUnit_sum, sum_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun α hα => ?_
  have hdeg : 0 < wordDegree α := by
    have h := (mem_piAntidiag.mp hα).1
    unfold wordDegree
    omega
  simp only [wordUnit_smul, Algebra.smul_def, mul_pow, prod_mul_distrib, ← map_pow,
    ← map_prod]
  rw [wordUnit_prod_pow hn α hdeg, map_mul, map_natCast]
  ring

variable (C : G → Finset (G → ℕ))

open scoped Classical in
def classIndex (α : G → ℕ) : Option G :=
  if h : ∃ x, α ∈ C x then some h.choose else none

omit [DecidableEq G] in
theorem classIndex_eq (hdisj : ∀ x y α, α ∈ C x → α ∈ C y → x = y) {α : G → ℕ} {x : G}
    (h : α ∈ C x) : classIndex C α = some x := by
  have hex : ∃ x, α ∈ C x := ⟨x, h⟩
  rw [classIndex, dite_eq_left hex]
  exact congrArg some (hdisj _ _ _ hex.choose_spec h)

omit [DecidableEq G] in
theorem classIndex_none {α : G → ℕ} (h : ∀ x, α ∉ C x) : classIndex C α = none := by
  rw [classIndex, dite_eq_right]
  rintro ⟨x, hx⟩
  exact h x hx

theorem power_letters_classes (hn : 2 ≤ n) (hdisj : ∀ x y α, α ∈ C x → α ∈ C y → x = y)
    (hdeg : ∀ x, ∀ α ∈ C x, wordDegree α = n) (c : G → K) :
    power (wordProduct K G n (classIndex C)) n (∑ g, c g • contractedOf K (letter hn g)) =
      ∑ x, (∑ α ∈ C x, (Nat.multinomial univ α : K) * ∏ g, c g ^ α g) •
        contractedOf K (top x : WordSemigroup G n (classIndex C)) := by
  rw [power_letters hn c]
  have hcls : ∀ α ∈ piAntidiag univ n,
      contractedOf K (classOf α : WordSemigroup G n (classIndex C)) =
        ∑ x, if α ∈ C x then contractedOf K (top x) else 0 := by
    intro α hα
    have hd : wordDegree α = n := by
      rw [mem_piAntidiag] at hα
      exact hα.1
    rw [classOf_of_eq hd]
    by_cases hex : ∃ x, α ∈ C x
    · obtain ⟨x, hx⟩ := hex
      rw [classIndex_eq C hdisj hx, Finset.sum_eq_single x]
      · simp [hx]
      · intro y _ hyx
        rw [ite_eq_right]
        intro hy
        exact hyx (hdisj _ _ _ hy hx)
      · simp
    · push Not at hex
      rw [classIndex_none C hex]
      simp only [hex, ite_false, sum_const_zero]
      exact contractedOf_zero (K := K) (S := WordSemigroup G n (classIndex C))
  rw [sum_congr rfl fun α hα => by rw [hcls α hα]]
  simp only [smul_sum, smul_ite, smul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_smul]
  congr 1
  ext α
  simp only [mem_filter, mem_piAntidiag, mem_univ, ne_eq,
    implies_true, and_true]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨hdeg x α h, h⟩

end WordSemigroup

end B0166
