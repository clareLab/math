module

public import B0166.Contracted.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi

@[expose] public section

noncomputable section

namespace B0166

open Finset

variable {G : Type*} [Fintype G]

def wordDegree (α : G → ℕ) : ℕ := Finset.univ.sum α

theorem wordDegree_add (α β : G → ℕ) : wordDegree (α + β) = wordDegree α + wordDegree β := by
  simp [wordDegree, Finset.sum_add_distrib]

inductive WordSemigroup (G : Type*) [Fintype G] (n : ℕ) (o : (G → ℕ) → Option G)
  | zero
  | short (α : G → ℕ) (h : 0 < wordDegree α ∧ wordDegree α < n)
  | top (x : G)

namespace WordSemigroup

variable {n : ℕ} {o : (G → ℕ) → Option G}

def classOf (α : G → ℕ) : WordSemigroup G n o :=
  if h : 0 < wordDegree α ∧ wordDegree α < n then short α h
  else if wordDegree α = n then (o α).elim zero top else zero

def mul : WordSemigroup G n o → WordSemigroup G n o → WordSemigroup G n o
  | short α _, short β _ => classOf (α + β)
  | _, _ => zero

instance : Mul (WordSemigroup G n o) := ⟨mul⟩

instance : Zero (WordSemigroup G n o) := ⟨zero⟩

theorem zero_def : (0 : WordSemigroup G n o) = zero := rfl

@[simp] theorem zero_mul' (a : WordSemigroup G n o) : zero * a = zero := by
  cases a <;> rfl

@[simp] theorem mul_zero' (a : WordSemigroup G n o) : a * zero = zero := by
  cases a <;> rfl

@[simp] theorem top_mul (x : G) (a : WordSemigroup G n o) : top x * a = zero := by
  cases a <;> rfl

@[simp] theorem mul_top (x : G) (a : WordSemigroup G n o) : a * top x = zero := by
  cases a <;> rfl

theorem short_mul_short (α β : G → ℕ) (hα hβ) :
    (short α hα : WordSemigroup G n o) * short β hβ = classOf (α + β) := rfl

theorem short_eq_classOf (α : G → ℕ) (h) : (short α h : WordSemigroup G n o) = classOf α := by
  simp [classOf, h]

theorem classOf_of_gt {α : G → ℕ} (h : n < wordDegree α) :
    (classOf α : WordSemigroup G n o) = zero := by
  have h1 : ¬ (0 < wordDegree α ∧ wordDegree α < n) := fun h' => by omega
  simp [classOf, h1, show wordDegree α ≠ n by omega]

theorem classOf_of_eq {α : G → ℕ} (h : wordDegree α = n) :
    (classOf α : WordSemigroup G n o) = (o α).elim zero top := by
  have h1 : ¬ (0 < wordDegree α ∧ wordDegree α < n) := fun h' => by omega
  simp [classOf, h]

theorem mul_eq_zero_of_ge {α β : G → ℕ} (_hα : 0 < wordDegree α) (_hβ : 0 < wordDegree β)
    (h : n ≤ wordDegree α ∨ n ≤ wordDegree β) :
    (classOf α : WordSemigroup G n o) * classOf β = zero := by
  rcases h with h | h
  · rcases Nat.lt_or_ge n (wordDegree α) with h' | h'
    · rw [classOf_of_gt h']; rfl
    · rw [classOf_of_eq (by omega)]
      cases o α <;> simp [Option.elim]
  · rcases Nat.lt_or_ge n (wordDegree β) with h' | h'
    · rw [classOf_of_gt (α := β) h']; simp
    · rw [classOf_of_eq (α := β) (by omega)]
      cases o β <;> simp [Option.elim]

theorem classOf_mul {α β : G → ℕ} (hα : 0 < wordDegree α) (hβ : 0 < wordDegree β) :
    (classOf α : WordSemigroup G n o) * classOf β = classOf (α + β) := by
  by_cases h : wordDegree α < n ∧ wordDegree β < n
  · rw [← short_eq_classOf α ⟨hα, h.1⟩, ← short_eq_classOf β ⟨hβ, h.2⟩]
    rfl
  · rw [mul_eq_zero_of_ge hα hβ (by omega), classOf_of_gt (by rw [wordDegree_add]; omega)]

theorem mul_assoc' (a b c : WordSemigroup G n o) : a * b * c = a * (b * c) := by
  rcases a with _ | ⟨α, hα⟩ | x <;> rcases b with _ | ⟨β, hβ⟩ | y <;>
    rcases c with _ | ⟨γ, hγ⟩ | z <;> (try simp only [zero_mul', mul_zero', top_mul, mul_top])
  rw [short_mul_short, short_mul_short, short_eq_classOf α, short_eq_classOf γ,
    classOf_mul (by rw [wordDegree_add]; omega) hγ.1, classOf_mul hα.1
      (by rw [wordDegree_add]; omega), add_assoc]

theorem mul_comm'' (a b : WordSemigroup G n o) : a * b = b * a := by
  rcases a with _ | ⟨α, hα⟩ | x <;> rcases b with _ | ⟨β, hβ⟩ | y <;>
    (try simp only [zero_mul', mul_zero', top_mul, mul_top])
  rw [short_mul_short, short_mul_short, add_comm]

instance : SemigroupWithZero (WordSemigroup G n o) where
  mul_assoc := mul_assoc'
  zero_mul := zero_mul'
  mul_zero := mul_zero'

instance : IsMulCommutative (WordSemigroup G n o) := ⟨⟨mul_comm''⟩⟩

def len : WordSemigroup G n o → ℕ
  | zero => 0
  | short α _ => wordDegree α
  | top _ => n

theorem len_mul {a b : WordSemigroup G n o} (h : a * b ≠ 0) : len (a * b) = len a + len b := by
  rcases a with _ | ⟨α, hα⟩ | x <;> rcases b with _ | ⟨β, hβ⟩ | y <;>
    (simp only [zero_mul', mul_zero', top_mul, mul_top, zero_def, ne_eq,
      not_true_eq_false] at h ⊢)
  rw [short_mul_short] at h ⊢
  unfold classOf at h ⊢
  split_ifs at h ⊢ with h1 h2
  · simp [len, wordDegree_add]
  · cases ho : o (α + β) with
    | none => simp [ho] at h
    | some x => simp [len, ← h2, wordDegree_add]
  · exact absurd rfl h

theorem len_pos {a : WordSemigroup G n o} (h : a ≠ 0) (hn : 1 ≤ n) : 1 ≤ len a := by
  rcases a with _ | ⟨α, hα⟩ | x
  · exact absurd rfl h
  · exact hα.1
  · exact hn

theorem len_le (a : WordSemigroup G n o) : len a ≤ n := by
  rcases a with _ | ⟨α, hα⟩ | x
  · exact Nat.zero_le _
  · exact hα.2.le
  · exact le_rfl

theorem len_foldr (hn : 1 ≤ n) (xs : List (WordSemigroup G n o)) (z : WordSemigroup G n o)
    (h : xs.foldr (fun x y => x * y) z ≠ 0) :
    xs.length + 1 ≤ len (xs.foldr (fun x y => x * y) z) := by
  induction xs with
  | nil => simpa using len_pos h hn
  | cons x xs ih =>
    simp only [List.foldr_cons, List.length_cons] at h ⊢
    have hx : x ≠ 0 := by rintro rfl; exact h (zero_mul _)
    have hw : xs.foldr (fun x y => x * y) z ≠ 0 := by
      intro h0; rw [h0] at h; exact h (mul_zero _)
    rw [len_mul h]
    have := len_pos hx hn
    have := ih hw
    omega

theorem productsVanish (hn : 1 ≤ n) :
    ProductsVanish (fun x y : WordSemigroup G n o => x * y) (n + 1) := by
  refine ⟨by omega, fun xs z hlen => ?_⟩
  by_contra h
  have := len_foldr hn xs z h
  have := len_le (xs.foldr (fun x y => x * y) z)
  omega

def code : WordSemigroup G n o → Option ((G → Fin (n + 1)) ⊕ G)
  | zero => none
  | short α h => some (Sum.inl fun g => ⟨α g, by
      have : α g ≤ wordDegree α := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ g)
      omega⟩)
  | top x => some (Sum.inr x)

theorem code_injective : Function.Injective (code : WordSemigroup G n o → _) := by
  intro a b h
  rcases a with _ | ⟨α, hα⟩ | x <;> rcases b with _ | ⟨β, hβ⟩ | y <;>
    simp only [code, reduceCtorEq, Option.some.injEq] at h
  · rfl
  · have h' := Sum.inl.inj h
    have : α = β := funext fun g => congrArg Fin.val (congrFun h' g)
    subst this
    rfl
  · rw [Sum.inr.inj h]

instance : Finite (WordSemigroup G n o) := Finite.of_injective _ code_injective

variable [DecidableEq G]

def letter (hn : 2 ≤ n) (g : G) : WordSemigroup G n o :=
  short (Pi.single g 1) (by simp [wordDegree]; omega)

theorem letter_eq_classOf (hn : 2 ≤ n) (g : G) :
    (letter hn g : WordSemigroup G n o) = classOf (Pi.single g 1) :=
  short_eq_classOf _ _

theorem letter_injective (hn : 2 ≤ n) :
    Function.Injective (letter hn : G → WordSemigroup G n o) := by
  intro g h hgh
  simp only [letter, short.injEq] at hgh
  by_contra hne
  have := congrFun hgh g
  simp [Ne.symm hne] at this

theorem letter_ne_zero (hn : 2 ≤ n) (g : G) : (letter hn g : WordSemigroup G n o) ≠ 0 := by
  simp [letter, zero_def]

end WordSemigroup

end B0166
