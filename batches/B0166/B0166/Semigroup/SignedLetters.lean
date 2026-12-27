module

public import B0166.Semigroup.TwoLetterWords
public import B0166.Semigroup.AlternatingBinomial
public import Mathlib.Data.ZMod.Defs

@[expose] public section

noncomputable section

namespace B0166

open Finset

section

variable (n : ℕ) [NeZero n] (a : ℕ → ℕ)

def signedLetterWord (x : Bool × ZMod n) (p : Σ _ : ℕ, ℕ) : Bool × ZMod n → ℕ :=
  twoLetterWord x (!x.1, x.2 + (p.2 : ZMod n)) (n - p.1) p.1

def signedIndex : Finset (Σ _ : ℕ, ℕ) := (Icc 1 (n / 2)).sigma fun i => Icc 1 (a i)

def signedClasses (x : Bool × ZMod n) : Finset (Bool × ZMod n → ℕ) :=
  insert (Pi.single x n) ((signedIndex n a).image (signedLetterWord n x))

def signedSign (x : Bool × ZMod n) : ℤ := if x.1 then 1 else -1

end

variable {n : ℕ} [NeZero n] {a : ℕ → ℕ}

omit [NeZero n] in
theorem letter_ne_flip (x : Bool × ZMod n) (c : ZMod n) : x ≠ (!x.1, c) := by
  intro h
  have := congrArg Prod.fst h
  cases hx : x.1 <;> simp [hx] at this

omit [NeZero n] in
theorem mem_signedIndex {p : Σ _ : ℕ, ℕ} :
    p ∈ signedIndex n a ↔ 1 ≤ p.1 ∧ p.1 ≤ n / 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ a p.1 := by
  simp only [signedIndex, mem_sigma, mem_Icc]
  tauto

omit [NeZero n] in
theorem natCast_zmod_ne_zero {k : ℕ} (h1 : 0 < k) (h2 : k < n) : (k : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h1 hd) (by omega)

omit [NeZero n] in
theorem natCast_zmod_inj {j j' : ℕ} (h : j < n) (h' : j' < n) (e : (j : ZMod n) = j') :
    j = j' := by
  have := (ZMod.natCast_eq_natCast_iff' j j' n).mp e
  rwa [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at this

theorem signedClasses_disjoint (hn : 2 ≤ n) (ha : ∀ k, 1 ≤ k → k < n / 2 → a k < n)
    (hm : a (n / 2) < n / 2) :
    ∀ x y α, α ∈ signedClasses n a x → α ∈ signedClasses n a y → x = y := by
  have hbound : ∀ p ∈ signedIndex n a, p.2 < n ∧ (p.1 = n / 2 → p.2 < n / 2) := by
    intro p hp
    rw [mem_signedIndex] at hp
    rcases Nat.lt_or_ge p.1 (n / 2) with h | h
    · have := ha p.1 hp.1 h
      exact ⟨by omega, fun h' => by omega⟩
    · have he : p.1 = n / 2 := by omega
      rw [he] at hp
      exact ⟨by omega, fun _ => by omega⟩
  intro x y α hx hy
  simp only [signedClasses, mem_insert, mem_image] at hx hy
  rcases hx with rfl | ⟨p, hp, rfl⟩ <;> rcases hy with h | ⟨q, hq, h⟩
  · by_contra hne
    have := congrFun h x
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
    omega
  · have hq' := mem_signedIndex.mp hq
    exact absurd h.symm (single_ne_twoLetterWord (letter_ne_flip y _) (by omega) (by omega))
  · have hp' := mem_signedIndex.mp hp
    exact absurd h.symm (single_ne_twoLetterWord (letter_ne_flip x _) (by omega) (by omega))
  · have hp' := mem_signedIndex.mp hp
    have hq' := mem_signedIndex.mp hq
    rcases twoLetterWord_eq (letter_ne_flip y _) (letter_ne_flip x _) (by omega) (by omega)
      (by omega) (by omega) h with ⟨e, -⟩ | ⟨e1, e2, e3, e4⟩
    · exact e.symm
    · exfalso
      have hi : p.1 = n / 2 ∧ q.1 = n / 2 := by omega
      have bp := hbound p hp
      have bq := hbound q hq
      have h2 := congrArg Prod.snd e1
      have h3 := congrArg Prod.snd e2
      simp only at h2 h3
      have hsum : ((p.2 + q.2 : ℕ) : ZMod n) = 0 := by
        push_cast
        rw [← h3] at h2
        linear_combination -h2
      exact natCast_zmod_ne_zero (n := n) (by omega) (by omega) hsum

omit [NeZero n] in
theorem signedLetterWord_injective (hn : 2 ≤ n) (ha : ∀ k, 1 ≤ k → k < n / 2 → a k < n)
    (hm : a (n / 2) < n / 2) (x : Bool × ZMod n) :
    Set.InjOn (signedLetterWord n x) (signedIndex n a) := by
  intro p hp q hq h
  have hp' := mem_signedIndex.mp hp
  have hq' := mem_signedIndex.mp hq
  have bp : p.2 < n := by
    rcases Nat.lt_or_ge p.1 (n / 2) with h' | h'
    · have := ha p.1 hp'.1 h'; omega
    · have he : p.1 = n / 2 := by omega
      rw [he] at hp'; omega
  have bq : q.2 < n := by
    rcases Nat.lt_or_ge q.1 (n / 2) with h' | h'
    · have := ha q.1 hq'.1 h'; omega
    · have he : q.1 = n / 2 := by omega
      rw [he] at hq'; omega
  rcases twoLetterWord_eq (letter_ne_flip x _) (letter_ne_flip x _) (by omega) (by omega)
    (by omega) (by omega) h with ⟨-, e2, e3, e4⟩ | ⟨e1, -⟩
  · have h2 := congrArg Prod.snd e2
    simp only [add_right_inj] at h2
    have := natCast_zmod_inj bp bq h2
    exact Sigma.ext e4 (heq_of_eq this)
  · exact absurd e1 (letter_ne_flip x _)

theorem signedClasses_sum (hn : 2 ≤ n) (ha : ∀ k, 1 ≤ k → k < n / 2 → a k < n)
    (hm : a (n / 2) < n / 2)
    (hrel : 1 + ∑ k ∈ Icc 1 (n / 2), (-1 : ℤ) ^ k * a k * n.choose k = 0)
    (x : Bool × ZMod n) :
    ∑ α ∈ signedClasses n a x, (Nat.multinomial univ α : ℤ) * ∏ g, signedSign n g ^ α g = 0 := by
  have hnot : Pi.single x n ∉ (signedIndex n a).image (signedLetterWord n x) := by
    simp only [mem_image, not_exists, not_and]
    intro p hp h
    have hp' := mem_signedIndex.mp hp
    exact single_ne_twoLetterWord (letter_ne_flip x _) (by omega) (by omega) h.symm
  rw [signedClasses, sum_insert hnot, sum_image (signedLetterWord_injective hn ha hm x),
    multinomial_pure, prod_pow_single, signedIndex, sum_sigma]
  have hterm : ∀ i ∈ Icc 1 (n / 2), ∀ j ∈ Icc 1 (a i),
      (Nat.multinomial univ (signedLetterWord n x ⟨i, j⟩) : ℤ) *
        ∏ g, signedSign n g ^ signedLetterWord n x ⟨i, j⟩ g =
      (-1) ^ i * n.choose i * signedSign n x ^ n := by
    intro i hi j _
    simp only [mem_Icc] at hi
    rw [signedLetterWord, multinomial_twoLetterWord (letter_ne_flip x _),
      prod_pow_twoLetterWord (letter_ne_flip x _)]
    have hs : signedSign n (!x.1, x.2 + (j : ZMod n)) = -signedSign n x := by
      unfold signedSign
      cases x.1 <;> simp
    rw [hs, Nat.sub_add_cancel (by omega : i ≤ n), Nat.choose_symm (by omega : i ≤ n)]
    have : signedSign n x ^ n = signedSign n x ^ (n - i) * signedSign n x ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this, neg_pow]
    ring
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => hterm i hi j hj]
  have hinner : ∀ i ∈ Icc 1 (n / 2), ∑ _j ∈ Icc 1 (a i),
      ((-1 : ℤ) ^ i * n.choose i * signedSign n x ^ n) =
      signedSign n x ^ n * ((-1 : ℤ) ^ i * a i * n.choose i) := by
    intro i _
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  rw [sum_congr rfl hinner, ← mul_sum]
  linear_combination (signedSign n x ^ n) * hrel

theorem signedExample_of_not_isPrimePow (n : ℕ) (hn : 1 < n) (hpp : ¬ IsPrimePow n) :
    SignedZeroPowerExample n (2 * n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, ha, hm, hrel⟩ := exists_alternating_binomial n hn hpp
  have hcard : Fintype.card (Bool × ZMod n) = 2 * n := by simp
  rw [← hcard]
  refine WordSemigroup.signedZeroPowerExample_of_classes (signedClasses n a) (by omega)
    (signedSign n) (fun g => by unfold signedSign; split_ifs <;> simp)
    (signedClasses_disjoint (by omega) ha hm) ?_ ?_ (signedClasses_sum (by omega) ha hm hrel)
  · intro x α hα
    simp only [signedClasses, mem_insert, mem_image] at hα
    rcases hα with rfl | ⟨p, hp, rfl⟩
    · exact WordSemigroup.wordDegree_single x n
    · have hp' := mem_signedIndex.mp hp
      rw [signedLetterWord, wordDegree_twoLetterWord]
      omega
  · intro x
    exact mem_insert_self _ _

end B0166
